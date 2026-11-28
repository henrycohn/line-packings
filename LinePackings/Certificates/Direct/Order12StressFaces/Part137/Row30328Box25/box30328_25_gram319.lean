module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_25_gram319_run : box30328_25_gram305_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram305_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram305_right

private def box30328_25_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram305_right 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram319_left : Option (Grid 12) := box30328_25_gram319_leftRows.map Grid.ofRows
private theorem box30328_25_gram319_left_eq : splitChild? row30328Orientation.signs box30328_25_gram305_right 0 0 5 7 (-147067109458813) false = box30328_25_gram319_left := by decide +kernel

private def box30328_25_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram305_right 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram319_right : Option (Grid 12) := box30328_25_gram319_rightRows.map Grid.ofRows
private theorem box30328_25_gram319_right_eq : splitChild? row30328Orientation.signs box30328_25_gram305_right 0 0 5 7 (-147067109458813) true = box30328_25_gram319_right := by decide +kernel

private def box30328_25_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram319_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram320_run0 : Option (Grid 12) := box30328_25_gram320_run0Rows.map Grid.ofRows
private theorem box30328_25_gram320_run0_eq : (box30328_25_gram319_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_25_gram320_run0 := by decide +kernel

private theorem box30328_25_gram320_run : box30328_25_gram319_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_25_gram320_run0 :=
  box30328_25_gram320_run0_eq

private def box30328_25_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram320_run0 0 0 0 7 (106521794291261) false).map Grid.toRows)
private def box30328_25_gram320_left : Option (Grid 12) := box30328_25_gram320_leftRows.map Grid.ofRows
private theorem box30328_25_gram320_left_eq : splitChild? row30328Orientation.signs box30328_25_gram320_run0 0 0 0 7 (106521794291261) false = box30328_25_gram320_left := by decide +kernel

private def box30328_25_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram320_run0 0 0 0 7 (106521794291261) true).map Grid.toRows)
private def box30328_25_gram320_right : Option (Grid 12) := box30328_25_gram320_rightRows.map Grid.ofRows
private theorem box30328_25_gram320_right_eq : splitChild? row30328Orientation.signs box30328_25_gram320_run0 0 0 0 7 (106521794291261) true = box30328_25_gram320_right := by decide +kernel

private theorem box30328_25_gram321_run : box30328_25_gram320_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram320_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram320_left

private def box30328_25_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram320_left 0 0 0 5 (151885685685651) false).map Grid.toRows)
private def box30328_25_gram321_left : Option (Grid 12) := box30328_25_gram321_leftRows.map Grid.ofRows
private theorem box30328_25_gram321_left_eq : splitChild? row30328Orientation.signs box30328_25_gram320_left 0 0 0 5 (151885685685651) false = box30328_25_gram321_left := by decide +kernel

private def box30328_25_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram320_left 0 0 0 5 (151885685685651) true).map Grid.toRows)
private def box30328_25_gram321_right : Option (Grid 12) := box30328_25_gram321_rightRows.map Grid.ofRows
private theorem box30328_25_gram321_right_eq : splitChild? row30328Orientation.signs box30328_25_gram320_left 0 0 0 5 (151885685685651) true = box30328_25_gram321_right := by decide +kernel

private def box30328_25_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram321_left.bind (run row30328Orientation.signs 32 0x87328760865076208520652060b882b680b6807386536572637260728762b07165b072a063b882b6b1a5a1758673a2538253a372a07271b065a072a063b8867382738753a25363a2a3726372a0726072b370b31053103210a2b5b27572a0317072b571a53172a072b052b271b071a051a1b071b0327031207210a0b7b0a772b571a5a172b052b271a051a1b071b072a072b5a0b571a5b052b271a051a1b071b072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a07120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_25_gram322_run0 : Option (Grid 12) := box30328_25_gram322_run0Rows.map Grid.ofRows
private theorem box30328_25_gram322_run0_eq : (box30328_25_gram321_left.bind (run row30328Orientation.signs 32 0x87328760865076208520652060b882b680b6807386536572637260728762b07165b072a063b882b6b1a5a1758673a2538253a372a07271b065a072a063b8867382738753a25363a2a3726372a0726072b370b31053103210a2b5b27572a0317072b571a53172a072b052b271b071a051a1b071b0327031207210a0b7b0a772b571a5a172b052b271a051a1b071b072a072b5a0b571a5b052b271a051a1b071b072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a07120a0b5b0a5b052a0512150)) = box30328_25_gram322_run0 := by decide +kernel

private def box30328_25_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram322_run0.bind (run row30328Orientation.signs 32 0x87328760865076208520652060b882b680b6807386536572637260728762b07165b072a063b882b6b1a5a1758673a2538253a372a07271b065a072a063b8867382738753a25363a2a3726372a0726072b370b31053103210a2b5b27572a0317072b571a53172a072b052b271b071a051a1b071b0327031207210a0b7b0a772b571a5a172b052b271))).map Grid.toRows)
private def box30328_25_gram322_run32 : Option (Grid 12) := box30328_25_gram322_run32Rows.map Grid.ofRows
private theorem box30328_25_gram322_run32_eq : (box30328_25_gram322_run0.bind (run row30328Orientation.signs 32 0x87328760865076208520652060b882b680b6807386536572637260728762b07165b072a063b882b6b1a5a1758673a2538253a372a07271b065a072a063b8867382738753a25363a2a3726372a0726072b370b31053103210a2b5b27572a0317072b571a53172a072b052b271b071a051a1b071b0327031207210a0b7b0a772b571a5a172b052b271)) = box30328_25_gram322_run32 := by decide +kernel

private def box30328_25_gram322_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram322_run32.bind (run row30328Orientation.signs 32 0x87328760865076208520652060b882b680b6807386536572637260728762b07165b072a063b882b6b1a5a1758673a2538253a372a07271b065a072a063b8867382738753a25363a2))).map Grid.toRows)
private def box30328_25_gram322_run64 : Option (Grid 12) := box30328_25_gram322_run64Rows.map Grid.ofRows
private theorem box30328_25_gram322_run64_eq : (box30328_25_gram322_run32.bind (run row30328Orientation.signs 32 0x87328760865076208520652060b882b680b6807386536572637260728762b07165b072a063b882b6b1a5a1758673a2538253a372a07271b065a072a063b8867382738753a25363a2)) = box30328_25_gram322_run64 := by decide +kernel

private def box30328_25_gram322_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram322_run64.bind (run row30328Orientation.signs 4 0x8732876086507620))).map Grid.toRows)
private def box30328_25_gram322_run96 : Option (Grid 12) := box30328_25_gram322_run96Rows.map Grid.ofRows
private theorem box30328_25_gram322_run96_eq : (box30328_25_gram322_run64.bind (run row30328Orientation.signs 4 0x8732876086507620)) = box30328_25_gram322_run96 := by decide +kernel

private theorem box30328_25_gram322_run : box30328_25_gram321_left.bind (run row30328Orientation.signs 100 0x87328760865076208520652060b882b680b6807386536572637260728762b07165b072a063b882b6b1a5a1758673a2538253a372a07271b065a072a063b8867382738753a25363a2a3726372a0726072b370b31053103210a2b5b27572a0317072b571a53172a072b052b271b071a051a1b071b0327031207210a0b7b0a772b571a5a172b052b271a051a1b071b072a072b5a0b571a5b052b271a051a1b071b072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a07120a0b5b0a5b052a0512150) = box30328_25_gram322_run96 :=
  run_from_eq row30328Orientation.signs 32 68 0x87328760865076208520652060b882b680b6807386536572637260728762b07165b072a063b882b6b1a5a1758673a2538253a372a07271b065a072a063b8867382738753a25363a2a3726372a0726072b370b31053103210a2b5b27572a0317072b571a53172a072b052b271b071a051a1b071b0327031207210a0b7b0a772b571a5a172b052b271a051a1b071b072a072b5a0b571a5b052b271a051a1b071b072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a07120a0b5b0a5b052a0512150 box30328_25_gram322_run0_eq (run_from_eq row30328Orientation.signs 32 36 0x87328760865076208520652060b882b680b6807386536572637260728762b07165b072a063b882b6b1a5a1758673a2538253a372a07271b065a072a063b8867382738753a25363a2a3726372a0726072b370b31053103210a2b5b27572a0317072b571a53172a072b052b271b071a051a1b071b0327031207210a0b7b0a772b571a5a172b052b271 box30328_25_gram322_run32_eq (run_from_eq row30328Orientation.signs 32 4 0x87328760865076208520652060b882b680b6807386536572637260728762b07165b072a063b882b6b1a5a1758673a2538253a372a07271b065a072a063b8867382738753a25363a2 box30328_25_gram322_run64_eq (box30328_25_gram322_run96_eq)))

def box30328_25_gram322 : Tree 12 := .close 100 0x87328760865076208520652060b882b680b6807386536572637260728762b07165b072a063b882b6b1a5a1758673a2538253a372a07271b065a072a063b8867382738753a25363a2a3726372a0726072b370b31053103210a2b5b27572a0317072b571a53172a072b052b271b071a051a1b071b0327031207210a0b7b0a772b571a5a172b052b271a051a1b071b072a072b5a0b571a5b052b271a051a1b071b072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a07120a0b5b0a5b052a0512150
private theorem box30328_25_gram322_checked : box30328_25_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram321_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram322_run (by decide +kernel)

private def box30328_25_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram321_right.bind (run row30328Orientation.signs 32 0x72307286327676856385728565838653825353828532653272a06370873063b8658782b68672a07260728052b3a072a0873082b68673a072b052805263b882b686738253b271a05171b0b3a072a06370823063b8867380738753a372a172a072607272a0637053103210b3a03170a3723172a0726072b052b271b071a051a1b071b072a0327072b5a0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a56372b052a051a1b0b2a03270a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_25_gram323_run0 : Option (Grid 12) := box30328_25_gram323_run0Rows.map Grid.ofRows
private theorem box30328_25_gram323_run0_eq : (box30328_25_gram321_right.bind (run row30328Orientation.signs 32 0x72307286327676856385728565838653825353828532653272a06370873063b8658782b68672a07260728052b3a072a0873082b68673a072b052805263b882b686738253b271a05171b0b3a072a06370823063b8867380738753a372a172a072607272a0637053103210b3a03170a3723172a0726072b052b271b071a051a1b071b072a0327072b5a0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a56372b052a051a1b0b2a03270a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b0522150)) = box30328_25_gram323_run0 := by decide +kernel

private def box30328_25_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram323_run0.bind (run row30328Orientation.signs 32 0x72307286327676856385728565838653825353828532653272a06370873063b8658782b68672a07260728052b3a072a0873082b68673a072b052805263b882b686738253b271a05171b0b3a072a06370823063b8867380738753a372a172a072607272a0637053103210b3a03170a3723172a0726072b052b271b071a051))).map Grid.toRows)
private def box30328_25_gram323_run32 : Option (Grid 12) := box30328_25_gram323_run32Rows.map Grid.ofRows
private theorem box30328_25_gram323_run32_eq : (box30328_25_gram323_run0.bind (run row30328Orientation.signs 32 0x72307286327676856385728565838653825353828532653272a06370873063b8658782b68672a07260728052b3a072a0873082b68673a072b052805263b882b686738253b271a05171b0b3a072a06370823063b8867380738753a372a172a072607272a0637053103210b3a03170a3723172a0726072b052b271b071a051)) = box30328_25_gram323_run32 := by decide +kernel

private def box30328_25_gram323_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram323_run32.bind (run row30328Orientation.signs 31 0x72307286327676856385728565838653825353828532653272a06370873063b8658782b68672a07260728052b3a072a0873082b68673a072b052805263b8))).map Grid.toRows)
private def box30328_25_gram323_run64 : Option (Grid 12) := box30328_25_gram323_run64Rows.map Grid.ofRows
private theorem box30328_25_gram323_run64_eq : (box30328_25_gram323_run32.bind (run row30328Orientation.signs 31 0x72307286327676856385728565838653825353828532653272a06370873063b8658782b68672a07260728052b3a072a0873082b68673a072b052805263b8)) = box30328_25_gram323_run64 := by decide +kernel

private theorem box30328_25_gram323_run : box30328_25_gram321_right.bind (run row30328Orientation.signs 95 0x72307286327676856385728565838653825353828532653272a06370873063b8658782b68672a07260728052b3a072a0873082b68673a072b052805263b882b686738253b271a05171b0b3a072a06370823063b8867380738753a372a172a072607272a0637053103210b3a03170a3723172a0726072b052b271b071a051a1b071b072a0327072b5a0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a56372b052a051a1b0b2a03270a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b0522150) = box30328_25_gram323_run64 :=
  run_from_eq row30328Orientation.signs 32 63 0x72307286327676856385728565838653825353828532653272a06370873063b8658782b68672a07260728052b3a072a0873082b68673a072b052805263b882b686738253b271a05171b0b3a072a06370823063b8867380738753a372a172a072607272a0637053103210b3a03170a3723172a0726072b052b271b071a051a1b071b072a0327072b5a0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a56372b052a051a1b0b2a03270a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b0522150 box30328_25_gram323_run0_eq (run_from_eq row30328Orientation.signs 32 31 0x72307286327676856385728565838653825353828532653272a06370873063b8658782b68672a07260728052b3a072a0873082b68673a072b052805263b882b686738253b271a05171b0b3a072a06370823063b8867380738753a372a172a072607272a0637053103210b3a03170a3723172a0726072b052b271b071a051 box30328_25_gram323_run32_eq (box30328_25_gram323_run64_eq))

def box30328_25_gram323 : Tree 12 := .close 95 0x72307286327676856385728565838653825353828532653272a06370873063b8658782b68672a07260728052b3a072a0873082b68673a072b052805263b882b686738253b271a05171b0b3a072a06370823063b8867380738753a372a172a072607272a0637053103210b3a03170a3723172a0726072b052b271b071a051a1b071b072a0327072b5a0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a56372b052a051a1b0b2a03270a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b0522150
private theorem box30328_25_gram323_checked : box30328_25_gram323.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram321_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram323_run (by decide +kernel)

def box30328_25_gram321 : Tree 12 := .split 0 0x0 0 5 (151885685685651) box30328_25_gram322 box30328_25_gram323
private theorem box30328_25_gram321_checked : box30328_25_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram320_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram321_run box30328_25_gram321_left_eq box30328_25_gram321_right_eq box30328_25_gram322_checked box30328_25_gram323_checked

private def box30328_25_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram320_right.bind (run row30328Orientation.signs 12 0xb052b2a0a0b5b052b2a0a0b5b052b0a5a073637232707230))).map Grid.toRows)
private def box30328_25_gram324_run0 : Option (Grid 12) := box30328_25_gram324_run0Rows.map Grid.ofRows
private theorem box30328_25_gram324_run0_eq : (box30328_25_gram320_right.bind (run row30328Orientation.signs 12 0xb052b2a0a0b5b052b2a0a0b5b052b0a5a073637232707230)) = box30328_25_gram324_run0 := by decide +kernel

private theorem box30328_25_gram324_run : box30328_25_gram320_right.bind (run row30328Orientation.signs 12 0xb052b2a0a0b5b052b2a0a0b5b052b0a5a073637232707230) = box30328_25_gram324_run0 :=
  box30328_25_gram324_run0_eq

private def box30328_25_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram324_run0 0 0 0 5 (151885685685651) false).map Grid.toRows)
private def box30328_25_gram324_left : Option (Grid 12) := box30328_25_gram324_leftRows.map Grid.ofRows
private theorem box30328_25_gram324_left_eq : splitChild? row30328Orientation.signs box30328_25_gram324_run0 0 0 0 5 (151885685685651) false = box30328_25_gram324_left := by decide +kernel

private def box30328_25_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram324_run0 0 0 0 5 (151885685685651) true).map Grid.toRows)
private def box30328_25_gram324_right : Option (Grid 12) := box30328_25_gram324_rightRows.map Grid.ofRows
private theorem box30328_25_gram324_right_eq : splitChild? row30328Orientation.signs box30328_25_gram324_run0 0 0 0 5 (151885685685651) true = box30328_25_gram324_right := by decide +kernel

private def box30328_25_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram324_left.bind (run row30328Orientation.signs 32 0x63b882b686a0b370b073a85382538230a8b780738753a3726372a172b352531032103170317271b032a0a37272a032a0a0b5b0a5a672a3726072b052b271a05172a032a071a5a372a172a051a1b071b072a03270a0b571a5b0a5a172b052a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a071203120a0b5b052b2a02150))).map Grid.toRows)
private def box30328_25_gram325_run0 : Option (Grid 12) := box30328_25_gram325_run0Rows.map Grid.ofRows
private theorem box30328_25_gram325_run0_eq : (box30328_25_gram324_left.bind (run row30328Orientation.signs 32 0x63b882b686a0b370b073a85382538230a8b780738753a3726372a172b352531032103170317271b032a0a37272a032a0a0b5b0a5a672a3726072b052b271a05172a032a071a5a372a172a051a1b071b072a03270a0b571a5b0a5a172b052a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a071203120a0b5b052b2a02150)) = box30328_25_gram325_run0 := by decide +kernel

private def box30328_25_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram325_run0.bind (run row30328Orientation.signs 32 0x63b882b686a0b370b073a85382538230a8b780738753a3726372a172b352531032103170317271b032a0a37272a032a0a0b5b0a5a672a3726072b052b271a05172a032a071a5a372a172a051a1b0))).map Grid.toRows)
private def box30328_25_gram325_run32 : Option (Grid 12) := box30328_25_gram325_run32Rows.map Grid.ofRows
private theorem box30328_25_gram325_run32_eq : (box30328_25_gram325_run0.bind (run row30328Orientation.signs 32 0x63b882b686a0b370b073a85382538230a8b780738753a3726372a172b352531032103170317271b032a0a37272a032a0a0b5b0a5a672a3726072b052b271a05172a032a071a5a372a172a051a1b0)) = box30328_25_gram325_run32 := by decide +kernel

private def box30328_25_gram325_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram325_run32.bind (run row30328Orientation.signs 7 0x63b882b686a0b370b073a8538253))).map Grid.toRows)
private def box30328_25_gram325_run64 : Option (Grid 12) := box30328_25_gram325_run64Rows.map Grid.ofRows
private theorem box30328_25_gram325_run64_eq : (box30328_25_gram325_run32.bind (run row30328Orientation.signs 7 0x63b882b686a0b370b073a8538253)) = box30328_25_gram325_run64 := by decide +kernel

private theorem box30328_25_gram325_run : box30328_25_gram324_left.bind (run row30328Orientation.signs 71 0x63b882b686a0b370b073a85382538230a8b780738753a3726372a172b352531032103170317271b032a0a37272a032a0a0b5b0a5a672a3726072b052b271a05172a032a071a5a372a172a051a1b071b072a03270a0b571a5b0a5a172b052a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a071203120a0b5b052b2a02150) = box30328_25_gram325_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x63b882b686a0b370b073a85382538230a8b780738753a3726372a172b352531032103170317271b032a0a37272a032a0a0b5b0a5a672a3726072b052b271a05172a032a071a5a372a172a051a1b071b072a03270a0b571a5b0a5a172b052a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a071203120a0b5b052b2a02150 box30328_25_gram325_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x63b882b686a0b370b073a85382538230a8b780738753a3726372a172b352531032103170317271b032a0a37272a032a0a0b5b0a5a672a3726072b052b271a05172a032a071a5a372a172a051a1b0 box30328_25_gram325_run32_eq (box30328_25_gram325_run64_eq))

private def box30328_25_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram325_run64 0 0 5 7 (-157321016203784) false).map Grid.toRows)
private def box30328_25_gram325_left : Option (Grid 12) := box30328_25_gram325_leftRows.map Grid.ofRows
private theorem box30328_25_gram325_left_eq : splitChild? row30328Orientation.signs box30328_25_gram325_run64 0 0 5 7 (-157321016203784) false = box30328_25_gram325_left := by decide +kernel

private def box30328_25_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram325_run64 0 0 5 7 (-157321016203784) true).map Grid.toRows)
private def box30328_25_gram325_right : Option (Grid 12) := box30328_25_gram325_rightRows.map Grid.ofRows
private theorem box30328_25_gram325_right_eq : splitChild? row30328Orientation.signs box30328_25_gram325_run64 0 0 5 7 (-157321016203784) true = box30328_25_gram325_right := by decide +kernel

private def box30328_25_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram325_left.bind (run row30328Orientation.signs 32 0x327672b5768563858675b2656583726353826372873276328532653272a05310321063b882b6a2b586728732b2a072a03170873082b672b5a0b571a5b0a5ba75867387538052))).map Grid.toRows)
private def box30328_25_gram326_run0 : Option (Grid 12) := box30328_25_gram326_run0Rows.map Grid.ofRows
private theorem box30328_25_gram326_run0_eq : (box30328_25_gram325_left.bind (run row30328Orientation.signs 32 0x327672b5768563858675b2656583726353826372873276328532653272a05310321063b882b6a2b586728732b2a072a03170873082b672b5a0b571a5b0a5ba75867387538052)) = box30328_25_gram326_run0 := by decide +kernel

private def box30328_25_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram326_run0.bind (run row30328Orientation.signs 3 0x327672b57685))).map Grid.toRows)
private def box30328_25_gram326_run32 : Option (Grid 12) := box30328_25_gram326_run32Rows.map Grid.ofRows
private theorem box30328_25_gram326_run32_eq : (box30328_25_gram326_run0.bind (run row30328Orientation.signs 3 0x327672b57685)) = box30328_25_gram326_run32 := by decide +kernel

private theorem box30328_25_gram326_run : box30328_25_gram325_left.bind (run row30328Orientation.signs 35 0x327672b5768563858675b2656583726353826372873276328532653272a05310321063b882b6a2b586728732b2a072a03170873082b672b5a0b571a5b0a5ba75867387538052) = box30328_25_gram326_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x327672b5768563858675b2656583726353826372873276328532653272a05310321063b882b6a2b586728732b2a072a03170873082b672b5a0b571a5b0a5ba75867387538052 box30328_25_gram326_run0_eq (box30328_25_gram326_run32_eq)

def box30328_25_gram326 : Tree 12 := .close 35 0x327672b5768563858675b2656583726353826372873276328532653272a05310321063b882b6a2b586728732b2a072a03170873082b672b5a0b571a5b0a5ba75867387538052
private theorem box30328_25_gram326_checked : box30328_25_gram326.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram325_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram326_run (by decide +kernel)

private def box30328_25_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram325_right.bind (run row30328Orientation.signs 12 0x76535382653263b882b686538253653263b853b7b3a7ba75))).map Grid.toRows)
private def box30328_25_gram327_run0 : Option (Grid 12) := box30328_25_gram327_run0Rows.map Grid.ofRows
private theorem box30328_25_gram327_run0_eq : (box30328_25_gram325_right.bind (run row30328Orientation.signs 12 0x76535382653263b882b686538253653263b853b7b3a7ba75)) = box30328_25_gram327_run0 := by decide +kernel

private theorem box30328_25_gram327_run : box30328_25_gram325_right.bind (run row30328Orientation.signs 12 0x76535382653263b882b686538253653263b853b7b3a7ba75) = box30328_25_gram327_run0 :=
  box30328_25_gram327_run0_eq

def box30328_25_gram327 : Tree 12 := .close 12 0x76535382653263b882b686538253653263b853b7b3a7ba75
private theorem box30328_25_gram327_checked : box30328_25_gram327.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram325_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram327_run (by decide +kernel)

def box30328_25_gram325 : Tree 12 := .split 71 0x63b882b686a0b370b073a85382538230a8b780738753a3726372a172b352531032103170317271b032a0a37272a032a0a0b5b0a5a672a3726072b052b271a05172a032a071a5a372a172a051a1b071b072a03270a0b571a5b0a5a172b052a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a071203120a0b5b052b2a02150 5 7 (-157321016203784) box30328_25_gram326 box30328_25_gram327
private theorem box30328_25_gram325_checked : box30328_25_gram325.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram324_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram325_run box30328_25_gram325_left_eq box30328_25_gram325_right_eq box30328_25_gram326_checked box30328_25_gram327_checked

private def box30328_25_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram324_right.bind (run row30328Orientation.signs 8 0xa1b071a5b052a1b0b2a0a0b5b0a52150))).map Grid.toRows)
private def box30328_25_gram328_run0 : Option (Grid 12) := box30328_25_gram328_run0Rows.map Grid.ofRows
private theorem box30328_25_gram328_run0_eq : (box30328_25_gram324_right.bind (run row30328Orientation.signs 8 0xa1b071a5b052a1b0b2a0a0b5b0a52150)) = box30328_25_gram328_run0 := by decide +kernel

private theorem box30328_25_gram328_run : box30328_25_gram324_right.bind (run row30328Orientation.signs 8 0xa1b071a5b052a1b0b2a0a0b5b0a52150) = box30328_25_gram328_run0 :=
  box30328_25_gram328_run0_eq

private def box30328_25_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram328_run0 0 0 5 7 (-157321016203784) false).map Grid.toRows)
private def box30328_25_gram328_left : Option (Grid 12) := box30328_25_gram328_leftRows.map Grid.ofRows
private theorem box30328_25_gram328_left_eq : splitChild? row30328Orientation.signs box30328_25_gram328_run0 0 0 5 7 (-157321016203784) false = box30328_25_gram328_left := by decide +kernel

private def box30328_25_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram328_run0 0 0 5 7 (-157321016203784) true).map Grid.toRows)
private def box30328_25_gram328_right : Option (Grid 12) := box30328_25_gram328_rightRows.map Grid.ofRows
private theorem box30328_25_gram328_right_eq : splitChild? row30328Orientation.signs box30328_25_gram328_run0 0 0 5 7 (-157321016203784) true = box30328_25_gram328_right := by decide +kernel

private def box30328_25_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram328_left.bind (run row30328Orientation.signs 32 0x852082b68073825353828762805286b060b882b6b0a5807387538253805286a05310321082b6b0526052a051a8b0a1b086a0317082508230a8b772b5a0b571a5b0a5ba758073a8538753a672657231726072b2715370327072507150))).map Grid.toRows)
private def box30328_25_gram329_run0 : Option (Grid 12) := box30328_25_gram329_run0Rows.map Grid.ofRows
private theorem box30328_25_gram329_run0_eq : (box30328_25_gram328_left.bind (run row30328Orientation.signs 32 0x852082b68073825353828762805286b060b882b6b0a5807387538253805286a05310321082b6b0526052a051a8b0a1b086a0317082508230a8b772b5a0b571a5b0a5ba758073a8538753a672657231726072b2715370327072507150)) = box30328_25_gram329_run0 := by decide +kernel

private def box30328_25_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram329_run0.bind (run row30328Orientation.signs 14 0x852082b68073825353828762805286b060b882b6b0a5807387538253))).map Grid.toRows)
private def box30328_25_gram329_run32 : Option (Grid 12) := box30328_25_gram329_run32Rows.map Grid.ofRows
private theorem box30328_25_gram329_run32_eq : (box30328_25_gram329_run0.bind (run row30328Orientation.signs 14 0x852082b68073825353828762805286b060b882b6b0a5807387538253)) = box30328_25_gram329_run32 := by decide +kernel

private theorem box30328_25_gram329_run : box30328_25_gram328_left.bind (run row30328Orientation.signs 46 0x852082b68073825353828762805286b060b882b6b0a5807387538253805286a05310321082b6b0526052a051a8b0a1b086a0317082508230a8b772b5a0b571a5b0a5ba758073a8538753a672657231726072b2715370327072507150) = box30328_25_gram329_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x852082b68073825353828762805286b060b882b6b0a5807387538253805286a05310321082b6b0526052a051a8b0a1b086a0317082508230a8b772b5a0b571a5b0a5ba758073a8538753a672657231726072b2715370327072507150 box30328_25_gram329_run0_eq (box30328_25_gram329_run32_eq)

def box30328_25_gram329 : Tree 12 := .close 46 0x852082b68073825353828762805286b060b882b6b0a5807387538253805286a05310321082b6b0526052a051a8b0a1b086a0317082508230a8b772b5a0b571a5b0a5ba758073a8538753a672657231726072b2715370327072507150
private theorem box30328_25_gram329_checked : box30328_25_gram329.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram328_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram329_run (by decide +kernel)

private def box30328_25_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram328_right.bind (run row30328Orientation.signs 32 0x538685765376768563858675658386535382873265326370873063b882b6865382538052605286a0b37063b882b6b0a5867382738073a853875365a263a2a372a051a1b0b3a0637053103210a8b7a2b5a0b5b1a5a372b0526052a05187b0a1b0b2a072a032a03170a2b5a0b5b1a5b0a563a2a6726572a3723172b052a051a1b071b0b2a072a032a0a370b3a7a2b572b5a0b5b1a571a5b0a5ba75))).map Grid.toRows)
private def box30328_25_gram330_run0 : Option (Grid 12) := box30328_25_gram330_run0Rows.map Grid.ofRows
private theorem box30328_25_gram330_run0_eq : (box30328_25_gram328_right.bind (run row30328Orientation.signs 32 0x538685765376768563858675658386535382873265326370873063b882b6865382538052605286a0b37063b882b6b0a5867382738073a853875365a263a2a372a051a1b0b3a0637053103210a8b7a2b5a0b5b1a5a372b0526052a05187b0a1b0b2a072a032a03170a2b5a0b5b1a5b0a563a2a6726572a3723172b052a051a1b071b0b2a072a032a0a370b3a7a2b572b5a0b5b1a571a5b0a5ba75)) = box30328_25_gram330_run0 := by decide +kernel

private def box30328_25_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram330_run0.bind (run row30328Orientation.signs 32 0x538685765376768563858675658386535382873265326370873063b882b6865382538052605286a0b37063b882b6b0a5867382738073a853875365a263a2a372a051a1b0b3a0637053103210a8b7a2b5a0b5b1a5a372b0526052))).map Grid.toRows)
private def box30328_25_gram330_run32 : Option (Grid 12) := box30328_25_gram330_run32Rows.map Grid.ofRows
private theorem box30328_25_gram330_run32_eq : (box30328_25_gram330_run0.bind (run row30328Orientation.signs 32 0x538685765376768563858675658386535382873265326370873063b882b6865382538052605286a0b37063b882b6b0a5867382738073a853875365a263a2a372a051a1b0b3a0637053103210a8b7a2b5a0b5b1a5a372b0526052)) = box30328_25_gram330_run32 := by decide +kernel

private def box30328_25_gram330_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram330_run32.bind (run row30328Orientation.signs 13 0x5386857653767685638586756583865353828732653263708730))).map Grid.toRows)
private def box30328_25_gram330_run64 : Option (Grid 12) := box30328_25_gram330_run64Rows.map Grid.ofRows
private theorem box30328_25_gram330_run64_eq : (box30328_25_gram330_run32.bind (run row30328Orientation.signs 13 0x5386857653767685638586756583865353828732653263708730)) = box30328_25_gram330_run64 := by decide +kernel

private theorem box30328_25_gram330_run : box30328_25_gram328_right.bind (run row30328Orientation.signs 77 0x538685765376768563858675658386535382873265326370873063b882b6865382538052605286a0b37063b882b6b0a5867382738073a853875365a263a2a372a051a1b0b3a0637053103210a8b7a2b5a0b5b1a5a372b0526052a05187b0a1b0b2a072a032a03170a2b5a0b5b1a5b0a563a2a6726572a3723172b052a051a1b071b0b2a072a032a0a370b3a7a2b572b5a0b5b1a571a5b0a5ba75) = box30328_25_gram330_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x538685765376768563858675658386535382873265326370873063b882b6865382538052605286a0b37063b882b6b0a5867382738073a853875365a263a2a372a051a1b0b3a0637053103210a8b7a2b5a0b5b1a5a372b0526052a05187b0a1b0b2a072a032a03170a2b5a0b5b1a5b0a563a2a6726572a3723172b052a051a1b071b0b2a072a032a0a370b3a7a2b572b5a0b5b1a571a5b0a5ba75 box30328_25_gram330_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x538685765376768563858675658386535382873265326370873063b882b6865382538052605286a0b37063b882b6b0a5867382738073a853875365a263a2a372a051a1b0b3a0637053103210a8b7a2b5a0b5b1a5a372b0526052 box30328_25_gram330_run32_eq (box30328_25_gram330_run64_eq))

def box30328_25_gram330 : Tree 12 := .close 77 0x538685765376768563858675658386535382873265326370873063b882b6865382538052605286a0b37063b882b6b0a5867382738073a853875365a263a2a372a051a1b0b3a0637053103210a8b7a2b5a0b5b1a5a372b0526052a05187b0a1b0b2a072a032a03170a2b5a0b5b1a5b0a563a2a6726572a3723172b052a051a1b071b0b2a072a032a0a370b3a7a2b572b5a0b5b1a571a5b0a5ba75
private theorem box30328_25_gram330_checked : box30328_25_gram330.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram328_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram330_run (by decide +kernel)

def box30328_25_gram328 : Tree 12 := .split 8 0xa1b071a5b052a1b0b2a0a0b5b0a52150 5 7 (-157321016203784) box30328_25_gram329 box30328_25_gram330
private theorem box30328_25_gram328_checked : box30328_25_gram328.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram324_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram328_run box30328_25_gram328_left_eq box30328_25_gram328_right_eq box30328_25_gram329_checked box30328_25_gram330_checked

def box30328_25_gram324 : Tree 12 := .split 12 0xb052b2a0a0b5b052b2a0a0b5b052b0a5a073637232707230 0 5 (151885685685651) box30328_25_gram325 box30328_25_gram328
private theorem box30328_25_gram324_checked : box30328_25_gram324.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram320_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram324_run box30328_25_gram324_left_eq box30328_25_gram324_right_eq box30328_25_gram325_checked box30328_25_gram328_checked

def box30328_25_gram320 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 7 (106521794291261) box30328_25_gram321 box30328_25_gram324
private theorem box30328_25_gram320_checked : box30328_25_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram319_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram320_run box30328_25_gram320_left_eq box30328_25_gram320_right_eq box30328_25_gram321_checked box30328_25_gram324_checked

private def box30328_25_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram319_right.bind (run row30328Orientation.signs 5 0x72a065a7b3a7a0b5ba75))).map Grid.toRows)
private def box30328_25_gram331_run0 : Option (Grid 12) := box30328_25_gram331_run0Rows.map Grid.ofRows
private theorem box30328_25_gram331_run0_eq : (box30328_25_gram319_right.bind (run row30328Orientation.signs 5 0x72a065a7b3a7a0b5ba75)) = box30328_25_gram331_run0 := by decide +kernel

private theorem box30328_25_gram331_run : box30328_25_gram319_right.bind (run row30328Orientation.signs 5 0x72a065a7b3a7a0b5ba75) = box30328_25_gram331_run0 :=
  box30328_25_gram331_run0_eq

private def box30328_25_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram331_run0 0 0 0 7 (106521794291261) false).map Grid.toRows)
private def box30328_25_gram331_left : Option (Grid 12) := box30328_25_gram331_leftRows.map Grid.ofRows
private theorem box30328_25_gram331_left_eq : splitChild? row30328Orientation.signs box30328_25_gram331_run0 0 0 0 7 (106521794291261) false = box30328_25_gram331_left := by decide +kernel

private def box30328_25_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram331_run0 0 0 0 7 (106521794291261) true).map Grid.toRows)
private def box30328_25_gram331_right : Option (Grid 12) := box30328_25_gram331_rightRows.map Grid.ofRows
private theorem box30328_25_gram331_right_eq : splitChild? row30328Orientation.signs box30328_25_gram331_run0 0 0 0 7 (106521794291261) true = box30328_25_gram331_right := by decide +kernel

private def box30328_25_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram331_left.bind (run row30328Orientation.signs 2 0xb2a6a672))).map Grid.toRows)
private def box30328_25_gram332_run0 : Option (Grid 12) := box30328_25_gram332_run0Rows.map Grid.ofRows
private theorem box30328_25_gram332_run0_eq : (box30328_25_gram331_left.bind (run row30328Orientation.signs 2 0xb2a6a672)) = box30328_25_gram332_run0 := by decide +kernel

private theorem box30328_25_gram332_run : box30328_25_gram331_left.bind (run row30328Orientation.signs 2 0xb2a6a672) = box30328_25_gram332_run0 :=
  box30328_25_gram332_run0_eq

private def box30328_25_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram332_run0 0 0 0 5 (151885685685651) false).map Grid.toRows)
private def box30328_25_gram332_left : Option (Grid 12) := box30328_25_gram332_leftRows.map Grid.ofRows
private theorem box30328_25_gram332_left_eq : splitChild? row30328Orientation.signs box30328_25_gram332_run0 0 0 0 5 (151885685685651) false = box30328_25_gram332_left := by decide +kernel

private def box30328_25_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram332_run0 0 0 0 5 (151885685685651) true).map Grid.toRows)
private def box30328_25_gram332_right : Option (Grid 12) := box30328_25_gram332_rightRows.map Grid.ofRows
private theorem box30328_25_gram332_right_eq : splitChild? row30328Orientation.signs box30328_25_gram332_run0 0 0 0 5 (151885685685651) true = box30328_25_gram332_right := by decide +kernel

private def box30328_25_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram332_left.bind (run row30328Orientation.signs 13 0xa750a0b750b7b0a7a075b052a051a120b210a0b7b0a7b0522150))).map Grid.toRows)
private def box30328_25_gram333_run0 : Option (Grid 12) := box30328_25_gram333_run0Rows.map Grid.ofRows
private theorem box30328_25_gram333_run0_eq : (box30328_25_gram332_left.bind (run row30328Orientation.signs 13 0xa750a0b750b7b0a7a075b052a051a120b210a0b7b0a7b0522150)) = box30328_25_gram333_run0 := by decide +kernel

private theorem box30328_25_gram333_run : box30328_25_gram332_left.bind (run row30328Orientation.signs 13 0xa750a0b750b7b0a7a075b052a051a120b210a0b7b0a7b0522150) = box30328_25_gram333_run0 :=
  box30328_25_gram333_run0_eq

def box30328_25_gram333 : Tree 12 := .close 13 0xa750a0b750b7b0a7a075b052a051a120b210a0b7b0a7b0522150
private theorem box30328_25_gram333_checked : box30328_25_gram333.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram332_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram333_run (by decide +kernel)

private def box30328_25_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram332_right.bind (run row30328Orientation.signs 12 0xb2a6a67272b5b2a6a67272a072b5a0b5b2a6a67272a02150))).map Grid.toRows)
private def box30328_25_gram334_run0 : Option (Grid 12) := box30328_25_gram334_run0Rows.map Grid.ofRows
private theorem box30328_25_gram334_run0_eq : (box30328_25_gram332_right.bind (run row30328Orientation.signs 12 0xb2a6a67272b5b2a6a67272a072b5a0b5b2a6a67272a02150)) = box30328_25_gram334_run0 := by decide +kernel

private theorem box30328_25_gram334_run : box30328_25_gram332_right.bind (run row30328Orientation.signs 12 0xb2a6a67272b5b2a6a67272a072b5a0b5b2a6a67272a02150) = box30328_25_gram334_run0 :=
  box30328_25_gram334_run0_eq

private def box30328_25_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram334_run0 0 0 5 7 (-136813202713842) false).map Grid.toRows)
private def box30328_25_gram334_left : Option (Grid 12) := box30328_25_gram334_leftRows.map Grid.ofRows
private theorem box30328_25_gram334_left_eq : splitChild? row30328Orientation.signs box30328_25_gram334_run0 0 0 5 7 (-136813202713842) false = box30328_25_gram334_left := by decide +kernel

private def box30328_25_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram334_run0 0 0 5 7 (-136813202713842) true).map Grid.toRows)
private def box30328_25_gram334_right : Option (Grid 12) := box30328_25_gram334_rightRows.map Grid.ofRows
private theorem box30328_25_gram334_right_eq : splitChild? row30328Orientation.signs box30328_25_gram334_run0 0 0 5 7 (-136813202713842) true = box30328_25_gram334_right := by decide +kernel

private def box30328_25_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram334_left.bind (run row30328Orientation.signs 32 0x6583867363727632653272a032a063b8a3b753b7a2b58675b27587656572a05172a0b370b310a0b7b0a7a2b572b5b1a5b275a1753172b052a051a1b0b2a0327071207210a0b7b3a7b0a772b571a5b052a051a1b0b2a0b0a7a0b5ba75b052))).map Grid.toRows)
private def box30328_25_gram335_run0 : Option (Grid 12) := box30328_25_gram335_run0Rows.map Grid.ofRows
private theorem box30328_25_gram335_run0_eq : (box30328_25_gram334_left.bind (run row30328Orientation.signs 32 0x6583867363727632653272a032a063b8a3b753b7a2b58675b27587656572a05172a0b370b310a0b7b0a7a2b572b5b1a5b275a1753172b052a051a1b0b2a0327071207210a0b7b3a7b0a772b571a5b052a051a1b0b2a0b0a7a0b5ba75b052)) = box30328_25_gram335_run0 := by decide +kernel

private def box30328_25_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram335_run0.bind (run row30328Orientation.signs 15 0x6583867363727632653272a032a063b8a3b753b7a2b58675b27587656572))).map Grid.toRows)
private def box30328_25_gram335_run32 : Option (Grid 12) := box30328_25_gram335_run32Rows.map Grid.ofRows
private theorem box30328_25_gram335_run32_eq : (box30328_25_gram335_run0.bind (run row30328Orientation.signs 15 0x6583867363727632653272a032a063b8a3b753b7a2b58675b27587656572)) = box30328_25_gram335_run32 := by decide +kernel

private theorem box30328_25_gram335_run : box30328_25_gram334_left.bind (run row30328Orientation.signs 47 0x6583867363727632653272a032a063b8a3b753b7a2b58675b27587656572a05172a0b370b310a0b7b0a7a2b572b5b1a5b275a1753172b052a051a1b0b2a0327071207210a0b7b3a7b0a772b571a5b052a051a1b0b2a0b0a7a0b5ba75b052) = box30328_25_gram335_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x6583867363727632653272a032a063b8a3b753b7a2b58675b27587656572a05172a0b370b310a0b7b0a7a2b572b5b1a5b275a1753172b052a051a1b0b2a0327071207210a0b7b3a7b0a772b571a5b052a051a1b0b2a0b0a7a0b5ba75b052 box30328_25_gram335_run0_eq (box30328_25_gram335_run32_eq)

def box30328_25_gram335 : Tree 12 := .close 47 0x6583867363727632653272a032a063b8a3b753b7a2b58675b27587656572a05172a0b370b310a0b7b0a7a2b572b5b1a5b275a1753172b052a051a1b0b2a0327071207210a0b7b3a7b0a772b571a5b052a051a1b0b2a0b0a7a0b5ba75b052
private theorem box30328_25_gram335_checked : box30328_25_gram335.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram334_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram335_run (by decide +kernel)

private def box30328_25_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram334_right.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7b0a7ba75b052))).map Grid.toRows)
private def box30328_25_gram336_run0 : Option (Grid 12) := box30328_25_gram336_run0Rows.map Grid.ofRows
private theorem box30328_25_gram336_run0_eq : (box30328_25_gram334_right.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7b0a7ba75b052)) = box30328_25_gram336_run0 := by decide +kernel

private theorem box30328_25_gram336_run : box30328_25_gram334_right.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7b0a7ba75b052) = box30328_25_gram336_run0 :=
  box30328_25_gram336_run0_eq

def box30328_25_gram336 : Tree 12 := .close 10 0xb0a7b075b052a051a120b210a0b7b0a7ba75b052
private theorem box30328_25_gram336_checked : box30328_25_gram336.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram334_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram336_run (by decide +kernel)

def box30328_25_gram334 : Tree 12 := .split 12 0xb2a6a67272b5b2a6a67272a072b5a0b5b2a6a67272a02150 5 7 (-136813202713842) box30328_25_gram335 box30328_25_gram336
private theorem box30328_25_gram334_checked : box30328_25_gram334.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram332_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram334_run box30328_25_gram334_left_eq box30328_25_gram334_right_eq box30328_25_gram335_checked box30328_25_gram336_checked

def box30328_25_gram332 : Tree 12 := .split 2 0xb2a6a672 0 5 (151885685685651) box30328_25_gram333 box30328_25_gram334
private theorem box30328_25_gram332_checked : box30328_25_gram332.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram331_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram332_run box30328_25_gram332_left_eq box30328_25_gram332_right_eq box30328_25_gram333_checked box30328_25_gram334_checked

private def box30328_25_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram331_right.bind (run row30328Orientation.signs 6 0xb0a7b2a6a073637232707230))).map Grid.toRows)
private def box30328_25_gram337_run0 : Option (Grid 12) := box30328_25_gram337_run0Rows.map Grid.ofRows
private theorem box30328_25_gram337_run0_eq : (box30328_25_gram331_right.bind (run row30328Orientation.signs 6 0xb0a7b2a6a073637232707230)) = box30328_25_gram337_run0 := by decide +kernel

private theorem box30328_25_gram337_run : box30328_25_gram331_right.bind (run row30328Orientation.signs 6 0xb0a7b2a6a073637232707230) = box30328_25_gram337_run0 :=
  box30328_25_gram337_run0_eq

private def box30328_25_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram337_run0 0 0 0 5 (151885685685651) false).map Grid.toRows)
private def box30328_25_gram337_left : Option (Grid 12) := box30328_25_gram337_leftRows.map Grid.ofRows
private theorem box30328_25_gram337_left_eq : splitChild? row30328Orientation.signs box30328_25_gram337_run0 0 0 0 5 (151885685685651) false = box30328_25_gram337_left := by decide +kernel

private def box30328_25_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram337_run0 0 0 0 5 (151885685685651) true).map Grid.toRows)
private def box30328_25_gram337_right : Option (Grid 12) := box30328_25_gram337_rightRows.map Grid.ofRows
private theorem box30328_25_gram337_right_eq : splitChild? row30328Orientation.signs box30328_25_gram337_run0 0 0 0 5 (151885685685651) true = box30328_25_gram337_right := by decide +kernel

private def box30328_25_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram337_left.bind (run row30328Orientation.signs 32 0x765353826532825082305310321063b853b782b680738653657272a0b37063703170b310531063b853b7b0a7a2b572b5b1a58675b275a1758765657231726072b052a05165b071b0b3a0b2a072a032a0a370a120a0b7a2b571a5b052a051a1b0b2a0a0b7b0a7b052a051a1b0b2a0a0b76072b05271203120b2102150))).map Grid.toRows)
private def box30328_25_gram338_run0 : Option (Grid 12) := box30328_25_gram338_run0Rows.map Grid.ofRows
private theorem box30328_25_gram338_run0_eq : (box30328_25_gram337_left.bind (run row30328Orientation.signs 32 0x765353826532825082305310321063b853b782b680738653657272a0b37063703170b310531063b853b7b0a7a2b572b5b1a58675b275a1758765657231726072b052a05165b071b0b3a0b2a072a032a0a370a120a0b7a2b571a5b052a051a1b0b2a0a0b7b0a7b052a051a1b0b2a0a0b76072b05271203120b2102150)) = box30328_25_gram338_run0 := by decide +kernel

private def box30328_25_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram338_run0.bind (run row30328Orientation.signs 30 0x765353826532825082305310321063b853b782b680738653657272a0b37063703170b310531063b853b7b0a7a2b572b5b1a58675b275a17587656572))).map Grid.toRows)
private def box30328_25_gram338_run32 : Option (Grid 12) := box30328_25_gram338_run32Rows.map Grid.ofRows
private theorem box30328_25_gram338_run32_eq : (box30328_25_gram338_run0.bind (run row30328Orientation.signs 30 0x765353826532825082305310321063b853b782b680738653657272a0b37063703170b310531063b853b7b0a7a2b572b5b1a58675b275a17587656572)) = box30328_25_gram338_run32 := by decide +kernel

private theorem box30328_25_gram338_run : box30328_25_gram337_left.bind (run row30328Orientation.signs 62 0x765353826532825082305310321063b853b782b680738653657272a0b37063703170b310531063b853b7b0a7a2b572b5b1a58675b275a1758765657231726072b052a05165b071b0b3a0b2a072a032a0a370a120a0b7a2b571a5b052a051a1b0b2a0a0b7b0a7b052a051a1b0b2a0a0b76072b05271203120b2102150) = box30328_25_gram338_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x765353826532825082305310321063b853b782b680738653657272a0b37063703170b310531063b853b7b0a7a2b572b5b1a58675b275a1758765657231726072b052a05165b071b0b3a0b2a072a032a0a370a120a0b7a2b571a5b052a051a1b0b2a0a0b7b0a7b052a051a1b0b2a0a0b76072b05271203120b2102150 box30328_25_gram338_run0_eq (box30328_25_gram338_run32_eq)

def box30328_25_gram338 : Tree 12 := .close 62 0x765353826532825082305310321063b853b782b680738653657272a0b37063703170b310531063b853b7b0a7a2b572b5b1a58675b275a1758765657231726072b052a05165b071b0b3a0b2a072a032a0a370a120a0b7a2b571a5b052a051a1b0b2a0a0b7b0a7b052a051a1b0b2a0a0b76072b05271203120b2102150
private theorem box30328_25_gram338_checked : box30328_25_gram338.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram337_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram338_run (by decide +kernel)

private def box30328_25_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram337_right.bind (run row30328Orientation.signs 15 0xa372b052b2a0a0b5b052b2a03270a0b5b0a5b052b2a072a0a0b5b0522150))).map Grid.toRows)
private def box30328_25_gram339_run0 : Option (Grid 12) := box30328_25_gram339_run0Rows.map Grid.ofRows
private theorem box30328_25_gram339_run0_eq : (box30328_25_gram337_right.bind (run row30328Orientation.signs 15 0xa372b052b2a0a0b5b052b2a03270a0b5b0a5b052b2a072a0a0b5b0522150)) = box30328_25_gram339_run0 := by decide +kernel

private theorem box30328_25_gram339_run : box30328_25_gram337_right.bind (run row30328Orientation.signs 15 0xa372b052b2a0a0b5b052b2a03270a0b5b0a5b052b2a072a0a0b5b0522150) = box30328_25_gram339_run0 :=
  box30328_25_gram339_run0_eq

private def box30328_25_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram339_run0 0 0 5 7 (-136813202713842) false).map Grid.toRows)
private def box30328_25_gram339_left : Option (Grid 12) := box30328_25_gram339_leftRows.map Grid.ofRows
private theorem box30328_25_gram339_left_eq : splitChild? row30328Orientation.signs box30328_25_gram339_run0 0 0 5 7 (-136813202713842) false = box30328_25_gram339_left := by decide +kernel

private def box30328_25_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram339_run0 0 0 5 7 (-136813202713842) true).map Grid.toRows)
private def box30328_25_gram339_right : Option (Grid 12) := box30328_25_gram339_rightRows.map Grid.ofRows
private theorem box30328_25_gram339_right_eq : splitChild? row30328Orientation.signs box30328_25_gram339_run0 0 0 5 7 (-136813202713842) true = box30328_25_gram339_right := by decide +kernel

private def box30328_25_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram339_left.bind (run row30328Orientation.signs 32 0x8276768572858675827587657263873276326532873063b882b680b68673827380738753b3a063705310321063b886756572a372a0726072b052b3a072a032a03170a2b5a0b571a5b275a3723172b052a051a1b072a032707120a2b572b5a0b5b1a571a5b275b052a1b0b2a072a0b3a7a0b5b0a5ba75))).map Grid.toRows)
private def box30328_25_gram340_run0 : Option (Grid 12) := box30328_25_gram340_run0Rows.map Grid.ofRows
private theorem box30328_25_gram340_run0_eq : (box30328_25_gram339_left.bind (run row30328Orientation.signs 32 0x8276768572858675827587657263873276326532873063b882b680b68673827380738753b3a063705310321063b886756572a372a0726072b052b3a072a032a03170a2b5a0b571a5b275a3723172b052a051a1b072a032707120a2b572b5a0b5b1a571a5b275b052a1b0b2a072a0b3a7a0b5b0a5ba75)) = box30328_25_gram340_run0 := by decide +kernel

private def box30328_25_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram340_run0.bind (run row30328Orientation.signs 27 0x8276768572858675827587657263873276326532873063b882b680b68673827380738753b3a063705310321063b886756572a372a072))).map Grid.toRows)
private def box30328_25_gram340_run32 : Option (Grid 12) := box30328_25_gram340_run32Rows.map Grid.ofRows
private theorem box30328_25_gram340_run32_eq : (box30328_25_gram340_run0.bind (run row30328Orientation.signs 27 0x8276768572858675827587657263873276326532873063b882b680b68673827380738753b3a063705310321063b886756572a372a072)) = box30328_25_gram340_run32 := by decide +kernel

private theorem box30328_25_gram340_run : box30328_25_gram339_left.bind (run row30328Orientation.signs 59 0x8276768572858675827587657263873276326532873063b882b680b68673827380738753b3a063705310321063b886756572a372a0726072b052b3a072a032a03170a2b5a0b571a5b275a3723172b052a051a1b072a032707120a2b572b5a0b5b1a571a5b275b052a1b0b2a072a0b3a7a0b5b0a5ba75) = box30328_25_gram340_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x8276768572858675827587657263873276326532873063b882b680b68673827380738753b3a063705310321063b886756572a372a0726072b052b3a072a032a03170a2b5a0b571a5b275a3723172b052a051a1b072a032707120a2b572b5a0b5b1a571a5b275b052a1b0b2a072a0b3a7a0b5b0a5ba75 box30328_25_gram340_run0_eq (box30328_25_gram340_run32_eq)

def box30328_25_gram340 : Tree 12 := .close 59 0x8276768572858675827587657263873276326532873063b882b680b68673827380738753b3a063705310321063b886756572a372a0726072b052b3a072a032a03170a2b5a0b571a5b275a3723172b052a051a1b072a032707120a2b572b5a0b5b1a571a5b275b052a1b0b2a072a0b3a7a0b5b0a5ba75
private theorem box30328_25_gram340_checked : box30328_25_gram340.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram339_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram340_run (by decide +kernel)

private def box30328_25_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram339_right.bind (run row30328Orientation.signs 32 0x8276768572858675827587658763726387327632653232a063708730531063b853b7a0b782b68673a37231726072b0528052a051b3a072a032a0a37063708230a120712063b8a0b782b6a2b572b58675b275876580736572b0526052b3a0b2a072a065b7a0b7b3a7b0a787b5a2b572b5ba75b052b2a0))).map Grid.toRows)
private def box30328_25_gram341_run0 : Option (Grid 12) := box30328_25_gram341_run0Rows.map Grid.ofRows
private theorem box30328_25_gram341_run0_eq : (box30328_25_gram339_right.bind (run row30328Orientation.signs 32 0x8276768572858675827587658763726387327632653232a063708730531063b853b7a0b782b68673a37231726072b0528052a051b3a072a032a0a37063708230a120712063b8a0b782b6a2b572b58675b275876580736572b0526052b3a0b2a072a065b7a0b7b3a7b0a787b5a2b572b5ba75b052b2a0)) = box30328_25_gram341_run0 := by decide +kernel

private def box30328_25_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram341_run0.bind (run row30328Orientation.signs 27 0x8276768572858675827587658763726387327632653232a063708730531063b853b7a0b782b68673a37231726072b0528052a051b3a0))).map Grid.toRows)
private def box30328_25_gram341_run32 : Option (Grid 12) := box30328_25_gram341_run32Rows.map Grid.ofRows
private theorem box30328_25_gram341_run32_eq : (box30328_25_gram341_run0.bind (run row30328Orientation.signs 27 0x8276768572858675827587658763726387327632653232a063708730531063b853b7a0b782b68673a37231726072b0528052a051b3a0)) = box30328_25_gram341_run32 := by decide +kernel

private theorem box30328_25_gram341_run : box30328_25_gram339_right.bind (run row30328Orientation.signs 59 0x8276768572858675827587658763726387327632653232a063708730531063b853b7a0b782b68673a37231726072b0528052a051b3a072a032a0a37063708230a120712063b8a0b782b6a2b572b58675b275876580736572b0526052b3a0b2a072a065b7a0b7b3a7b0a787b5a2b572b5ba75b052b2a0) = box30328_25_gram341_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x8276768572858675827587658763726387327632653232a063708730531063b853b7a0b782b68673a37231726072b0528052a051b3a072a032a0a37063708230a120712063b8a0b782b6a2b572b58675b275876580736572b0526052b3a0b2a072a065b7a0b7b3a7b0a787b5a2b572b5ba75b052b2a0 box30328_25_gram341_run0_eq (box30328_25_gram341_run32_eq)

def box30328_25_gram341 : Tree 12 := .close 59 0x8276768572858675827587658763726387327632653232a063708730531063b853b7a0b782b68673a37231726072b0528052a051b3a072a032a0a37063708230a120712063b8a0b782b6a2b572b58675b275876580736572b0526052b3a0b2a072a065b7a0b7b3a7b0a787b5a2b572b5ba75b052b2a0
private theorem box30328_25_gram341_checked : box30328_25_gram341.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram339_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram341_run (by decide +kernel)

def box30328_25_gram339 : Tree 12 := .split 15 0xa372b052b2a0a0b5b052b2a03270a0b5b0a5b052b2a072a0a0b5b0522150 5 7 (-136813202713842) box30328_25_gram340 box30328_25_gram341
private theorem box30328_25_gram339_checked : box30328_25_gram339.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram337_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram339_run box30328_25_gram339_left_eq box30328_25_gram339_right_eq box30328_25_gram340_checked box30328_25_gram341_checked

def box30328_25_gram337 : Tree 12 := .split 6 0xb0a7b2a6a073637232707230 0 5 (151885685685651) box30328_25_gram338 box30328_25_gram339
private theorem box30328_25_gram337_checked : box30328_25_gram337.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram331_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram337_run box30328_25_gram337_left_eq box30328_25_gram337_right_eq box30328_25_gram338_checked box30328_25_gram339_checked

def box30328_25_gram331 : Tree 12 := .split 5 0x72a065a7b3a7a0b5ba75 0 7 (106521794291261) box30328_25_gram332 box30328_25_gram337
private theorem box30328_25_gram331_checked : box30328_25_gram331.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram319_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram331_run box30328_25_gram331_left_eq box30328_25_gram331_right_eq box30328_25_gram332_checked box30328_25_gram337_checked

def box30328_25_gram319 : Tree 12 := .split 0 0x0 5 7 (-147067109458813) box30328_25_gram320 box30328_25_gram331
theorem box30328_25_gram319_checked : box30328_25_gram319.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram305_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram319_run box30328_25_gram319_left_eq box30328_25_gram319_right_eq box30328_25_gram320_checked box30328_25_gram331_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
