module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

/-! # Gram checks for row 30328 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram59_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75))).map Grid.toRows)
private def box30328_15_gram75_run0 : Option (Grid 12) := box30328_15_gram75_run0Rows.map Grid.ofRows
private theorem box30328_15_gram75_run0_eq : (box30328_15_gram59_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75)) = box30328_15_gram75_run0 := by decide +kernel

private theorem box30328_15_gram75_run : box30328_15_gram59_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75) = box30328_15_gram75_run0 :=
  box30328_15_gram75_run0_eq

private def box30328_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram75_run0 0 0 0 5 (91084123580941) false).map Grid.toRows)
private def box30328_15_gram75_left : Option (Grid 12) := box30328_15_gram75_leftRows.map Grid.ofRows
private theorem box30328_15_gram75_left_eq : splitChild? row30328Orientation.signs box30328_15_gram75_run0 0 0 0 5 (91084123580941) false = box30328_15_gram75_left := by decide +kernel

private def box30328_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram75_run0 0 0 0 5 (91084123580941) true).map Grid.toRows)
private def box30328_15_gram75_right : Option (Grid 12) := box30328_15_gram75_rightRows.map Grid.ofRows
private theorem box30328_15_gram75_right_eq : splitChild? row30328Orientation.signs box30328_15_gram75_run0 0 0 0 5 (91084123580941) true = box30328_15_gram75_right := by decide +kernel

private def box30328_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram75_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_15_gram76_run0 : Option (Grid 12) := box30328_15_gram76_run0Rows.map Grid.ofRows
private theorem box30328_15_gram76_run0_eq : (box30328_15_gram75_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_15_gram76_run0 := by decide +kernel

private theorem box30328_15_gram76_run : box30328_15_gram75_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_15_gram76_run0 :=
  box30328_15_gram76_run0_eq

private def box30328_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram76_run0 0 0 0 7 (137347822306155) false).map Grid.toRows)
private def box30328_15_gram76_left : Option (Grid 12) := box30328_15_gram76_leftRows.map Grid.ofRows
private theorem box30328_15_gram76_left_eq : splitChild? row30328Orientation.signs box30328_15_gram76_run0 0 0 0 7 (137347822306155) false = box30328_15_gram76_left := by decide +kernel

private def box30328_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram76_run0 0 0 0 7 (137347822306155) true).map Grid.toRows)
private def box30328_15_gram76_right : Option (Grid 12) := box30328_15_gram76_rightRows.map Grid.ofRows
private theorem box30328_15_gram76_right_eq : splitChild? row30328Orientation.signs box30328_15_gram76_run0 0 0 0 7 (137347822306155) true = box30328_15_gram76_right := by decide +kernel

private def box30328_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram76_left.bind (run row30328Orientation.signs 22 0xa1b753a771a53270712072a0a372a07272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0))).map Grid.toRows)
private def box30328_15_gram77_run0 : Option (Grid 12) := box30328_15_gram77_run0Rows.map Grid.ofRows
private theorem box30328_15_gram77_run0_eq : (box30328_15_gram76_left.bind (run row30328Orientation.signs 22 0xa1b753a771a53270712072a0a372a07272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0)) = box30328_15_gram77_run0 := by decide +kernel

private theorem box30328_15_gram77_run : box30328_15_gram76_left.bind (run row30328Orientation.signs 22 0xa1b753a771a53270712072a0a372a07272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0) = box30328_15_gram77_run0 :=
  box30328_15_gram77_run0_eq

private def box30328_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram77_run0 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram77_left : Option (Grid 12) := box30328_15_gram77_leftRows.map Grid.ofRows
private theorem box30328_15_gram77_left_eq : splitChild? row30328Orientation.signs box30328_15_gram77_run0 0 0 5 7 (-141590663774112) false = box30328_15_gram77_left := by decide +kernel

private def box30328_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram77_run0 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram77_right : Option (Grid 12) := box30328_15_gram77_rightRows.map Grid.ofRows
private theorem box30328_15_gram77_right_eq : splitChild? row30328Orientation.signs box30328_15_gram77_run0 0 0 5 7 (-141590663774112) true = box30328_15_gram77_right := by decide +kernel

private def box30328_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram77_left.bind (run row30328Orientation.signs 18 0x537075305320321053b731b7b3a5b1a5a175a372532071203120721071a5a1b771a5ba75))).map Grid.toRows)
private def box30328_15_gram78_run0 : Option (Grid 12) := box30328_15_gram78_run0Rows.map Grid.ofRows
private theorem box30328_15_gram78_run0_eq : (box30328_15_gram77_left.bind (run row30328Orientation.signs 18 0x537075305320321053b731b7b3a5b1a5a175a372532071203120721071a5a1b771a5ba75)) = box30328_15_gram78_run0 := by decide +kernel

private theorem box30328_15_gram78_run : box30328_15_gram77_left.bind (run row30328Orientation.signs 18 0x537075305320321053b731b7b3a5b1a5a175a372532071203120721071a5a1b771a5ba75) = box30328_15_gram78_run0 :=
  box30328_15_gram78_run0_eq

def box30328_15_gram78 : Tree 12 := .close 18 0x537075305320321053b731b7b3a5b1a5a175a372532071203120721071a5a1b771a5ba75
private theorem box30328_15_gram78_checked : box30328_15_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram78_run (by decide +kernel)

private def box30328_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram77_right.bind (run row30328Orientation.signs 11 0xa085a875a0758075a873a07350738753705353705320))).map Grid.toRows)
private def box30328_15_gram79_run0 : Option (Grid 12) := box30328_15_gram79_run0Rows.map Grid.ofRows
private theorem box30328_15_gram79_run0_eq : (box30328_15_gram77_right.bind (run row30328Orientation.signs 11 0xa085a875a0758075a873a07350738753705353705320)) = box30328_15_gram79_run0 := by decide +kernel

private theorem box30328_15_gram79_run : box30328_15_gram77_right.bind (run row30328Orientation.signs 11 0xa085a875a0758075a873a07350738753705353705320) = box30328_15_gram79_run0 :=
  box30328_15_gram79_run0_eq

def box30328_15_gram79 : Tree 12 := .close 11 0xa085a875a0758075a873a07350738753705353705320
private theorem box30328_15_gram79_checked : box30328_15_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram77_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram79_run (by decide +kernel)

def box30328_15_gram77 : Tree 12 := .split 22 0xa1b753a771a53270712072a0a372a07272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0 5 7 (-141590663774112) box30328_15_gram78 box30328_15_gram79
private theorem box30328_15_gram77_checked : box30328_15_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram76_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram77_run box30328_15_gram77_left_eq box30328_15_gram77_right_eq box30328_15_gram78_checked box30328_15_gram79_checked

private def box30328_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram76_right.bind (run row30328Orientation.signs 32 0x706363726072706232707260762063b8b3a56073a37260728650325065205320321063b853b731b7b3a571a560738053a3726372a13272a08650325053207120312063b853b7b3a58053a372a072607272a032708650532053a780536572a372a07272a0327053a7a372a072607272a0a07272a05320a072327072a6a073a6727230))).map Grid.toRows)
private def box30328_15_gram80_run0 : Option (Grid 12) := box30328_15_gram80_run0Rows.map Grid.ofRows
private theorem box30328_15_gram80_run0_eq : (box30328_15_gram76_right.bind (run row30328Orientation.signs 32 0x706363726072706232707260762063b8b3a56073a37260728650325065205320321063b853b731b7b3a571a560738053a3726372a13272a08650325053207120312063b853b7b3a58053a372a072607272a032708650532053a780536572a372a07272a0327053a7a372a072607272a0a07272a05320a072327072a6a073a6727230)) = box30328_15_gram80_run0 := by decide +kernel

private def box30328_15_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram80_run0.bind (run row30328Orientation.signs 32 0x706363726072706232707260762063b8b3a56073a37260728650325065205320321063b853b731b7b3a571a560738053a3726372a13272a086503250532071203120))).map Grid.toRows)
private def box30328_15_gram80_run32 : Option (Grid 12) := box30328_15_gram80_run32Rows.map Grid.ofRows
private theorem box30328_15_gram80_run32_eq : (box30328_15_gram80_run0.bind (run row30328Orientation.signs 32 0x706363726072706232707260762063b8b3a56073a37260728650325065205320321063b853b731b7b3a571a560738053a3726372a13272a086503250532071203120)) = box30328_15_gram80_run32 := by decide +kernel

private def box30328_15_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram80_run32.bind (run row30328Orientation.signs 1 0x7063))).map Grid.toRows)
private def box30328_15_gram80_run64 : Option (Grid 12) := box30328_15_gram80_run64Rows.map Grid.ofRows
private theorem box30328_15_gram80_run64_eq : (box30328_15_gram80_run32.bind (run row30328Orientation.signs 1 0x7063)) = box30328_15_gram80_run64 := by decide +kernel

private theorem box30328_15_gram80_run : box30328_15_gram76_right.bind (run row30328Orientation.signs 65 0x706363726072706232707260762063b8b3a56073a37260728650325065205320321063b853b731b7b3a571a560738053a3726372a13272a08650325053207120312063b853b7b3a58053a372a072607272a032708650532053a780536572a372a07272a0327053a7a372a072607272a0a07272a05320a072327072a6a073a6727230) = box30328_15_gram80_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x706363726072706232707260762063b8b3a56073a37260728650325065205320321063b853b731b7b3a571a560738053a3726372a13272a08650325053207120312063b853b7b3a58053a372a072607272a032708650532053a780536572a372a07272a0327053a7a372a072607272a0a07272a05320a072327072a6a073a6727230 box30328_15_gram80_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x706363726072706232707260762063b8b3a56073a37260728650325065205320321063b853b731b7b3a571a560738053a3726372a13272a086503250532071203120 box30328_15_gram80_run32_eq (box30328_15_gram80_run64_eq))

def box30328_15_gram80 : Tree 12 := .close 65 0x706363726072706232707260762063b8b3a56073a37260728650325065205320321063b853b731b7b3a571a560738053a3726372a13272a08650325053207120312063b853b7b3a58053a372a072607272a032708650532053a780536572a372a07272a0327053a7a372a072607272a0a07272a05320a072327072a6a073a6727230
private theorem box30328_15_gram80_checked : box30328_15_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram80_run (by decide +kernel)

def box30328_15_gram76 : Tree 12 := .split 1 0x2150 0 7 (137347822306155) box30328_15_gram77 box30328_15_gram80
private theorem box30328_15_gram76_checked : box30328_15_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram75_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram76_run box30328_15_gram76_left_eq box30328_15_gram76_right_eq box30328_15_gram77_checked box30328_15_gram80_checked

private def box30328_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram75_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_15_gram81_run0 : Option (Grid 12) := box30328_15_gram81_run0Rows.map Grid.ofRows
private theorem box30328_15_gram81_run0_eq : (box30328_15_gram75_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_15_gram81_run0 := by decide +kernel

private theorem box30328_15_gram81_run : box30328_15_gram75_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_15_gram81_run0 :=
  box30328_15_gram81_run0_eq

private def box30328_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram81_run0 0 0 0 7 (137347822306155) false).map Grid.toRows)
private def box30328_15_gram81_left : Option (Grid 12) := box30328_15_gram81_leftRows.map Grid.ofRows
private theorem box30328_15_gram81_left_eq : splitChild? row30328Orientation.signs box30328_15_gram81_run0 0 0 0 7 (137347822306155) false = box30328_15_gram81_left := by decide +kernel

private def box30328_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram81_run0 0 0 0 7 (137347822306155) true).map Grid.toRows)
private def box30328_15_gram81_right : Option (Grid 12) := box30328_15_gram81_rightRows.map Grid.ofRows
private theorem box30328_15_gram81_right_eq : splitChild? row30328Orientation.signs box30328_15_gram81_run0 0 0 0 7 (137347822306155) true = box30328_15_gram81_right := by decide +kernel

private def box30328_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram81_left.bind (run row30328Orientation.signs 10 0xa07272a0a1b771a5a07272a0a1b7a07272a07120))).map Grid.toRows)
private def box30328_15_gram82_run0 : Option (Grid 12) := box30328_15_gram82_run0Rows.map Grid.ofRows
private theorem box30328_15_gram82_run0_eq : (box30328_15_gram81_left.bind (run row30328Orientation.signs 10 0xa07272a0a1b771a5a07272a0a1b7a07272a07120)) = box30328_15_gram82_run0 := by decide +kernel

private theorem box30328_15_gram82_run : box30328_15_gram81_left.bind (run row30328Orientation.signs 10 0xa07272a0a1b771a5a07272a0a1b7a07272a07120) = box30328_15_gram82_run0 :=
  box30328_15_gram82_run0_eq

private def box30328_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram82_run0 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram82_left : Option (Grid 12) := box30328_15_gram82_leftRows.map Grid.ofRows
private theorem box30328_15_gram82_left_eq : splitChild? row30328Orientation.signs box30328_15_gram82_run0 0 0 5 7 (-141590663774112) false = box30328_15_gram82_left := by decide +kernel

private def box30328_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram82_run0 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram82_right : Option (Grid 12) := box30328_15_gram82_rightRows.map Grid.ofRows
private theorem box30328_15_gram82_right_eq : splitChild? row30328Orientation.signs box30328_15_gram82_run0 0 0 5 7 (-141590663774112) true = box30328_15_gram82_right := by decide +kernel

private def box30328_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram82_left.bind (run row30328Orientation.signs 9 0x53a7a3723270721071a572a0a1b771a5ba75))).map Grid.toRows)
private def box30328_15_gram83_run0 : Option (Grid 12) := box30328_15_gram83_run0Rows.map Grid.ofRows
private theorem box30328_15_gram83_run0_eq : (box30328_15_gram82_left.bind (run row30328Orientation.signs 9 0x53a7a3723270721071a572a0a1b771a5ba75)) = box30328_15_gram83_run0 := by decide +kernel

private theorem box30328_15_gram83_run : box30328_15_gram82_left.bind (run row30328Orientation.signs 9 0x53a7a3723270721071a572a0a1b771a5ba75) = box30328_15_gram83_run0 :=
  box30328_15_gram83_run0_eq

private def box30328_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram83_run0 0 0 0 5 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram83_left : Option (Grid 12) := box30328_15_gram83_leftRows.map Grid.ofRows
private theorem box30328_15_gram83_left_eq : splitChild? row30328Orientation.signs box30328_15_gram83_run0 0 0 0 5 (102650048262244) false = box30328_15_gram83_left := by decide +kernel

private def box30328_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram83_run0 0 0 0 5 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram83_right : Option (Grid 12) := box30328_15_gram83_rightRows.map Grid.ofRows
private theorem box30328_15_gram83_right_eq : splitChild? row30328Orientation.signs box30328_15_gram83_run0 0 0 0 5 (102650048262244) true = box30328_15_gram83_right := by decide +kernel

private def box30328_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram83_left.bind (run row30328Orientation.signs 28 0xb08780b670b58675b075b07387536072b352b052b271537053207210321053b731b7b3a5b1a571a5a175a372a17232707120721021505320))).map Grid.toRows)
private def box30328_15_gram84_run0 : Option (Grid 12) := box30328_15_gram84_run0Rows.map Grid.ofRows
private theorem box30328_15_gram84_run0_eq : (box30328_15_gram83_left.bind (run row30328Orientation.signs 28 0xb08780b670b58675b075b07387536072b352b052b271537053207210321053b731b7b3a5b1a571a5a175a372a17232707120721021505320)) = box30328_15_gram84_run0 := by decide +kernel

private theorem box30328_15_gram84_run : box30328_15_gram83_left.bind (run row30328Orientation.signs 28 0xb08780b670b58675b075b07387536072b352b052b271537053207210321053b731b7b3a5b1a571a5a175a372a17232707120721021505320) = box30328_15_gram84_run0 :=
  box30328_15_gram84_run0_eq

def box30328_15_gram84 : Tree 12 := .close 28 0xb08780b670b58675b075b07387536072b352b052b271537053207210321053b731b7b3a5b1a571a5a175a372a17232707120721021505320
private theorem box30328_15_gram84_checked : box30328_15_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram83_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram84_run (by decide +kernel)

private def box30328_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram83_right.bind (run row30328Orientation.signs 32 0x6532321063b853b765878675b3756583867387536372315053207210321063b853b731b7b3a571a5a175a372865053207210321053a771a56572a372a172317260723270721071a5a1727120312072102150))).map Grid.toRows)
private def box30328_15_gram85_run0 : Option (Grid 12) := box30328_15_gram85_run0Rows.map Grid.ofRows
private theorem box30328_15_gram85_run0_eq : (box30328_15_gram83_right.bind (run row30328Orientation.signs 32 0x6532321063b853b765878675b3756583867387536372315053207210321063b853b731b7b3a571a5a175a372865053207210321053a771a56572a372a172317260723270721071a5a1727120312072102150)) = box30328_15_gram85_run0 := by decide +kernel

private def box30328_15_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram85_run0.bind (run row30328Orientation.signs 9 0x6532321063b853b765878675b37565838673))).map Grid.toRows)
private def box30328_15_gram85_run32 : Option (Grid 12) := box30328_15_gram85_run32Rows.map Grid.ofRows
private theorem box30328_15_gram85_run32_eq : (box30328_15_gram85_run0.bind (run row30328Orientation.signs 9 0x6532321063b853b765878675b37565838673)) = box30328_15_gram85_run32 := by decide +kernel

private theorem box30328_15_gram85_run : box30328_15_gram83_right.bind (run row30328Orientation.signs 41 0x6532321063b853b765878675b3756583867387536372315053207210321063b853b731b7b3a571a5a175a372865053207210321053a771a56572a372a172317260723270721071a5a1727120312072102150) = box30328_15_gram85_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x6532321063b853b765878675b3756583867387536372315053207210321063b853b731b7b3a571a5a175a372865053207210321053a771a56572a372a172317260723270721071a5a1727120312072102150 box30328_15_gram85_run0_eq (box30328_15_gram85_run32_eq)

def box30328_15_gram85 : Tree 12 := .close 41 0x6532321063b853b765878675b3756583867387536372315053207210321063b853b731b7b3a571a5a175a372865053207210321053a771a56572a372a172317260723270721071a5a1727120312072102150
private theorem box30328_15_gram85_checked : box30328_15_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram83_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram85_run (by decide +kernel)

def box30328_15_gram83 : Tree 12 := .split 9 0x53a7a3723270721071a572a0a1b771a5ba75 0 5 (102650048262244) box30328_15_gram84 box30328_15_gram85
private theorem box30328_15_gram83_checked : box30328_15_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram82_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram83_run box30328_15_gram83_left_eq box30328_15_gram83_right_eq box30328_15_gram84_checked box30328_15_gram85_checked

private def box30328_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram82_right.bind (run row30328Orientation.signs 22 0x537075305320321053b731b7b3a5a37232705320721053a7b1a571a53270a1b7b3a771a5ba75a37272a03270))).map Grid.toRows)
private def box30328_15_gram86_run0 : Option (Grid 12) := box30328_15_gram86_run0Rows.map Grid.ofRows
private theorem box30328_15_gram86_run0_eq : (box30328_15_gram82_right.bind (run row30328Orientation.signs 22 0x537075305320321053b731b7b3a5a37232705320721053a7b1a571a53270a1b7b3a771a5ba75a37272a03270)) = box30328_15_gram86_run0 := by decide +kernel

private theorem box30328_15_gram86_run : box30328_15_gram82_right.bind (run row30328Orientation.signs 22 0x537075305320321053b731b7b3a5a37232705320721053a7b1a571a53270a1b7b3a771a5ba75a37272a03270) = box30328_15_gram86_run0 :=
  box30328_15_gram86_run0_eq

def box30328_15_gram86 : Tree 12 := .close 22 0x537075305320321053b731b7b3a5a37232705320721053a7b1a571a53270a1b7b3a771a5ba75a37272a03270
private theorem box30328_15_gram86_checked : box30328_15_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram82_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram86_run (by decide +kernel)

def box30328_15_gram82 : Tree 12 := .split 10 0xa07272a0a1b771a5a07272a0a1b7a07272a07120 5 7 (-141590663774112) box30328_15_gram83 box30328_15_gram86
private theorem box30328_15_gram82_checked : box30328_15_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram81_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram82_run box30328_15_gram82_left_eq box30328_15_gram82_right_eq box30328_15_gram83_checked box30328_15_gram86_checked

private def box30328_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram81_right.bind (run row30328Orientation.signs 28 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a0723270712072a6a0738073a6727230))).map Grid.toRows)
private def box30328_15_gram87_run0 : Option (Grid 12) := box30328_15_gram87_run0Rows.map Grid.ofRows
private theorem box30328_15_gram87_run0_eq : (box30328_15_gram81_right.bind (run row30328Orientation.signs 28 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a0723270712072a6a0738073a6727230)) = box30328_15_gram87_run0 := by decide +kernel

private theorem box30328_15_gram87_run : box30328_15_gram81_right.bind (run row30328Orientation.signs 28 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a0723270712072a6a0738073a6727230) = box30328_15_gram87_run0 :=
  box30328_15_gram87_run0_eq

private def box30328_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram87_run0 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram87_left : Option (Grid 12) := box30328_15_gram87_leftRows.map Grid.ofRows
private theorem box30328_15_gram87_left_eq : splitChild? row30328Orientation.signs box30328_15_gram87_run0 0 0 5 7 (-141590663774112) false = box30328_15_gram87_left := by decide +kernel

private def box30328_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram87_run0 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram87_right : Option (Grid 12) := box30328_15_gram87_rightRows.map Grid.ofRows
private theorem box30328_15_gram87_right_eq : splitChild? row30328Orientation.signs box30328_15_gram87_run0 0 0 5 7 (-141590663774112) true = box30328_15_gram87_right := by decide +kernel

private def box30328_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram87_left.bind (run row30328Orientation.signs 32 0x307676856385658360738763856370638653657263726072327072608730762065205320321063b853b731b760738052b3a08650652063b882b6b07360738053a372a0726072b052b3a086508230b21063b853b771a5b0738053b3a2b05272a063703270865053b7a1b7b2a7b3a5b2a5ba756572a372a072607272a05320))).map Grid.toRows)
private def box30328_15_gram88_run0 : Option (Grid 12) := box30328_15_gram88_run0Rows.map Grid.ofRows
private theorem box30328_15_gram88_run0_eq : (box30328_15_gram87_left.bind (run row30328Orientation.signs 32 0x307676856385658360738763856370638653657263726072327072608730762065205320321063b853b731b760738052b3a08650652063b882b6b07360738053a372a0726072b052b3a086508230b21063b853b771a5b0738053b3a2b05272a063703270865053b7a1b7b2a7b3a5b2a5ba756572a372a072607272a05320)) = box30328_15_gram88_run0 := by decide +kernel

private def box30328_15_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram88_run0.bind (run row30328Orientation.signs 31 0x307676856385658360738763856370638653657263726072327072608730762065205320321063b853b731b760738052b3a08650652063b882b6b0736073))).map Grid.toRows)
private def box30328_15_gram88_run32 : Option (Grid 12) := box30328_15_gram88_run32Rows.map Grid.ofRows
private theorem box30328_15_gram88_run32_eq : (box30328_15_gram88_run0.bind (run row30328Orientation.signs 31 0x307676856385658360738763856370638653657263726072327072608730762065205320321063b853b731b760738052b3a08650652063b882b6b0736073)) = box30328_15_gram88_run32 := by decide +kernel

private theorem box30328_15_gram88_run : box30328_15_gram87_left.bind (run row30328Orientation.signs 63 0x307676856385658360738763856370638653657263726072327072608730762065205320321063b853b731b760738052b3a08650652063b882b6b07360738053a372a0726072b052b3a086508230b21063b853b771a5b0738053b3a2b05272a063703270865053b7a1b7b2a7b3a5b2a5ba756572a372a072607272a05320) = box30328_15_gram88_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x307676856385658360738763856370638653657263726072327072608730762065205320321063b853b731b760738052b3a08650652063b882b6b07360738053a372a0726072b052b3a086508230b21063b853b771a5b0738053b3a2b05272a063703270865053b7a1b7b2a7b3a5b2a5ba756572a372a072607272a05320 box30328_15_gram88_run0_eq (box30328_15_gram88_run32_eq)

def box30328_15_gram88 : Tree 12 := .close 63 0x307676856385658360738763856370638653657263726072327072608730762065205320321063b853b731b760738052b3a08650652063b882b6b07360738053a372a0726072b052b3a086508230b21063b853b771a5b0738053b3a2b05272a063703270865053b7a1b7b2a7b3a5b2a5ba756572a372a072607272a05320
private theorem box30328_15_gram88_checked : box30328_15_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram87_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram88_run (by decide +kernel)

private def box30328_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram87_right.bind (run row30328Orientation.signs 21 0x8076768560858675876565738753805365325320321063b853b731b7b3a7b3a571a5ba7586505320a120))).map Grid.toRows)
private def box30328_15_gram89_run0 : Option (Grid 12) := box30328_15_gram89_run0Rows.map Grid.ofRows
private theorem box30328_15_gram89_run0_eq : (box30328_15_gram87_right.bind (run row30328Orientation.signs 21 0x8076768560858675876565738753805365325320321063b853b731b7b3a7b3a571a5ba7586505320a120)) = box30328_15_gram89_run0 := by decide +kernel

private theorem box30328_15_gram89_run : box30328_15_gram87_right.bind (run row30328Orientation.signs 21 0x8076768560858675876565738753805365325320321063b853b731b7b3a7b3a571a5ba7586505320a120) = box30328_15_gram89_run0 :=
  box30328_15_gram89_run0_eq

def box30328_15_gram89 : Tree 12 := .close 21 0x8076768560858675876565738753805365325320321063b853b731b7b3a7b3a571a5ba7586505320a120
private theorem box30328_15_gram89_checked : box30328_15_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram87_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram89_run (by decide +kernel)

def box30328_15_gram87 : Tree 12 := .split 28 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a0723270712072a6a0738073a6727230 5 7 (-141590663774112) box30328_15_gram88 box30328_15_gram89
private theorem box30328_15_gram87_checked : box30328_15_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram81_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram87_run box30328_15_gram87_left_eq box30328_15_gram87_right_eq box30328_15_gram88_checked box30328_15_gram89_checked

def box30328_15_gram81 : Tree 12 := .split 2 0x31202150 0 7 (137347822306155) box30328_15_gram82 box30328_15_gram87
private theorem box30328_15_gram81_checked : box30328_15_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram75_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram81_run box30328_15_gram81_left_eq box30328_15_gram81_right_eq box30328_15_gram82_checked box30328_15_gram87_checked

def box30328_15_gram75 : Tree 12 := .split 3 0x65a7a1b5ba75 0 5 (91084123580941) box30328_15_gram76 box30328_15_gram81
theorem box30328_15_gram75_checked : box30328_15_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram59_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram75_run box30328_15_gram75_left_eq box30328_15_gram75_right_eq box30328_15_gram76_checked box30328_15_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
