module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram393_left.bind (run row30328Orientation.signs 3 0x6372a0723270))).map Grid.toRows)
private def box30328_30_gram394_run0 : Option (Grid 12) := box30328_30_gram394_run0Rows.map Grid.ofRows
private theorem box30328_30_gram394_run0_eq : (box30328_30_gram393_left.bind (run row30328Orientation.signs 3 0x6372a0723270)) = box30328_30_gram394_run0 := by decide +kernel

private theorem box30328_30_gram394_run : box30328_30_gram393_left.bind (run row30328Orientation.signs 3 0x6372a0723270) = box30328_30_gram394_run0 :=
  box30328_30_gram394_run0_eq

private def box30328_30_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram394_run0 0 0 0 5 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram394_left : Option (Grid 12) := box30328_30_gram394_leftRows.map Grid.ofRows
private theorem box30328_30_gram394_left_eq : splitChild? row30328Orientation.signs box30328_30_gram394_run0 0 0 0 5 (130922616308685) false = box30328_30_gram394_left := by decide +kernel

private def box30328_30_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram394_run0 0 0 0 5 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram394_right : Option (Grid 12) := box30328_30_gram394_rightRows.map Grid.ofRows
private theorem box30328_30_gram394_right_eq : splitChild? row30328Orientation.signs box30328_30_gram394_run0 0 0 0 5 (130922616308685) true = box30328_30_gram394_right := by decide +kernel

private def box30328_30_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram394_left.bind (run row30328Orientation.signs 28 0x71a5a172a072a05172a071a5a172a072a05172a0a172a072a05172a071a5a172a07272a0a05171a5a172a07272a071a5a051a12071202150))).map Grid.toRows)
private def box30328_30_gram395_run0 : Option (Grid 12) := box30328_30_gram395_run0Rows.map Grid.ofRows
private theorem box30328_30_gram395_run0_eq : (box30328_30_gram394_left.bind (run row30328Orientation.signs 28 0x71a5a172a072a05172a071a5a172a072a05172a0a172a072a05172a071a5a172a07272a0a05171a5a172a07272a071a5a051a12071202150)) = box30328_30_gram395_run0 := by decide +kernel

private theorem box30328_30_gram395_run : box30328_30_gram394_left.bind (run row30328Orientation.signs 28 0x71a5a172a072a05172a071a5a172a072a05172a0a172a072a05172a071a5a172a07272a0a05171a5a172a07272a071a5a051a12071202150) = box30328_30_gram395_run0 :=
  box30328_30_gram395_run0_eq

private def box30328_30_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram395_run0 0 0 5 7 (-179766600094222) false).map Grid.toRows)
private def box30328_30_gram395_left : Option (Grid 12) := box30328_30_gram395_leftRows.map Grid.ofRows
private theorem box30328_30_gram395_left_eq : splitChild? row30328Orientation.signs box30328_30_gram395_run0 0 0 5 7 (-179766600094222) false = box30328_30_gram395_left := by decide +kernel

private def box30328_30_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram395_run0 0 0 5 7 (-179766600094222) true).map Grid.toRows)
private def box30328_30_gram395_right : Option (Grid 12) := box30328_30_gram395_rightRows.map Grid.ofRows
private theorem box30328_30_gram395_right_eq : splitChild? row30328Orientation.signs box30328_30_gram395_run0 0 0 5 7 (-179766600094222) true = box30328_30_gram395_right := by decide +kernel

private def box30328_30_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram395_left.bind (run row30328Orientation.signs 24 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b210a8b5a0b5b0a5ba75b052b271a05172a0))).map Grid.toRows)
private def box30328_30_gram396_run0 : Option (Grid 12) := box30328_30_gram396_run0Rows.map Grid.ofRows
private theorem box30328_30_gram396_run0_eq : (box30328_30_gram395_left.bind (run row30328Orientation.signs 24 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b210a8b5a0b5b0a5ba75b052b271a05172a0)) = box30328_30_gram396_run0 := by decide +kernel

private theorem box30328_30_gram396_run : box30328_30_gram395_left.bind (run row30328Orientation.signs 24 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b210a8b5a0b5b0a5ba75b052b271a05172a0) = box30328_30_gram396_run0 :=
  box30328_30_gram396_run0_eq

private def box30328_30_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram396_run0 0 0 0 5 (125308936066736) false).map Grid.toRows)
private def box30328_30_gram396_left : Option (Grid 12) := box30328_30_gram396_leftRows.map Grid.ofRows
private theorem box30328_30_gram396_left_eq : splitChild? row30328Orientation.signs box30328_30_gram396_run0 0 0 0 5 (125308936066736) false = box30328_30_gram396_left := by decide +kernel

private def box30328_30_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram396_run0 0 0 0 5 (125308936066736) true).map Grid.toRows)
private def box30328_30_gram396_right : Option (Grid 12) := box30328_30_gram396_rightRows.map Grid.ofRows
private theorem box30328_30_gram396_right_eq : splitChild? row30328Orientation.signs box30328_30_gram396_run0 0 0 0 5 (125308936066736) true = box30328_30_gram396_right := by decide +kernel

private def box30328_30_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram396_left.bind (run row30328Orientation.signs 20 0x63b886a08073a8538753a3b753b7b37031b7b073b3a0a672a3726072327071207210b052a0512150))).map Grid.toRows)
private def box30328_30_gram397_run0 : Option (Grid 12) := box30328_30_gram397_run0Rows.map Grid.ofRows
private theorem box30328_30_gram397_run0_eq : (box30328_30_gram396_left.bind (run row30328Orientation.signs 20 0x63b886a08073a8538753a3b753b7b37031b7b073b3a0a672a3726072327071207210b052a0512150)) = box30328_30_gram397_run0 := by decide +kernel

private theorem box30328_30_gram397_run : box30328_30_gram396_left.bind (run row30328Orientation.signs 20 0x63b886a08073a8538753a3b753b7b37031b7b073b3a0a672a3726072327071207210b052a0512150) = box30328_30_gram397_run0 :=
  box30328_30_gram397_run0_eq

private def box30328_30_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram397_run0 0 0 0 7 (102854215098939) false).map Grid.toRows)
private def box30328_30_gram397_left : Option (Grid 12) := box30328_30_gram397_leftRows.map Grid.ofRows
private theorem box30328_30_gram397_left_eq : splitChild? row30328Orientation.signs box30328_30_gram397_run0 0 0 0 7 (102854215098939) false = box30328_30_gram397_left := by decide +kernel

private def box30328_30_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram397_run0 0 0 0 7 (102854215098939) true).map Grid.toRows)
private def box30328_30_gram397_right : Option (Grid 12) := box30328_30_gram397_rightRows.map Grid.ofRows
private theorem box30328_30_gram397_right_eq : splitChild? row30328Orientation.signs box30328_30_gram397_run0 0 0 0 7 (102854215098939) true = box30328_30_gram397_right := by decide +kernel

private def box30328_30_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram397_left.bind (run row30328Orientation.signs 24 0x852082767685658380738762805287328632653263b882b686538253637265b08230532032106072b071317071207210))).map Grid.toRows)
private def box30328_30_gram398_run0 : Option (Grid 12) := box30328_30_gram398_run0Rows.map Grid.ofRows
private theorem box30328_30_gram398_run0_eq : (box30328_30_gram397_left.bind (run row30328Orientation.signs 24 0x852082767685658380738762805287328632653263b882b686538253637265b08230532032106072b071317071207210)) = box30328_30_gram398_run0 := by decide +kernel

private theorem box30328_30_gram398_run : box30328_30_gram397_left.bind (run row30328Orientation.signs 24 0x852082767685658380738762805287328632653263b882b686538253637265b08230532032106072b071317071207210) = box30328_30_gram398_run0 :=
  box30328_30_gram398_run0_eq

def box30328_30_gram398 : Tree 12 := .close 24 0x852082767685658380738762805287328632653263b882b686538253637265b08230532032106072b071317071207210
private theorem box30328_30_gram398_checked : box30328_30_gram398.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram397_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram398_run (by decide +kernel)

private def box30328_30_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram397_right.bind (run row30328Orientation.signs 32 0x807676b5608587656583807385638653637287625362605287327632653263b882b66583b27386538253637265b08650823053203210b07380736572607231707230))).map Grid.toRows)
private def box30328_30_gram399_run0 : Option (Grid 12) := box30328_30_gram399_run0Rows.map Grid.ofRows
private theorem box30328_30_gram399_run0_eq : (box30328_30_gram397_right.bind (run row30328Orientation.signs 32 0x807676b5608587656583807385638653637287625362605287327632653263b882b66583b27386538253637265b08650823053203210b07380736572607231707230)) = box30328_30_gram399_run0 := by decide +kernel

private def box30328_30_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram399_run0.bind (run row30328Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30328_30_gram399_run32 : Option (Grid 12) := box30328_30_gram399_run32Rows.map Grid.ofRows
private theorem box30328_30_gram399_run32_eq : (box30328_30_gram399_run0.bind (run row30328Orientation.signs 1 0x8076)) = box30328_30_gram399_run32 := by decide +kernel

private theorem box30328_30_gram399_run : box30328_30_gram397_right.bind (run row30328Orientation.signs 33 0x807676b5608587656583807385638653637287625362605287327632653263b882b66583b27386538253637265b08650823053203210b07380736572607231707230) = box30328_30_gram399_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x807676b5608587656583807385638653637287625362605287327632653263b882b66583b27386538253637265b08650823053203210b07380736572607231707230 box30328_30_gram399_run0_eq (box30328_30_gram399_run32_eq)

def box30328_30_gram399 : Tree 12 := .close 33 0x807676b5608587656583807385638653637287625362605287327632653263b882b66583b27386538253637265b08650823053203210b07380736572607231707230
private theorem box30328_30_gram399_checked : box30328_30_gram399.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram397_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram399_run (by decide +kernel)

def box30328_30_gram397 : Tree 12 := .split 20 0x63b886a08073a8538753a3b753b7b37031b7b073b3a0a672a3726072327071207210b052a0512150 0 7 (102854215098939) box30328_30_gram398 box30328_30_gram399
private theorem box30328_30_gram397_checked : box30328_30_gram397.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram396_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram397_run box30328_30_gram397_left_eq box30328_30_gram397_right_eq box30328_30_gram398_checked box30328_30_gram399_checked

private def box30328_30_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram396_right.bind (run row30328Orientation.signs 23 0x63b886a08073a8538753a3b753b731b7b370a6726072b3a0a370712031207210a0b5b0a5b052a051b250a1502150))).map Grid.toRows)
private def box30328_30_gram400_run0 : Option (Grid 12) := box30328_30_gram400_run0Rows.map Grid.ofRows
private theorem box30328_30_gram400_run0_eq : (box30328_30_gram396_right.bind (run row30328Orientation.signs 23 0x63b886a08073a8538753a3b753b731b7b370a6726072b3a0a370712031207210a0b5b0a5b052a051b250a1502150)) = box30328_30_gram400_run0 := by decide +kernel

private theorem box30328_30_gram400_run : box30328_30_gram396_right.bind (run row30328Orientation.signs 23 0x63b886a08073a8538753a3b753b731b7b370a6726072b3a0a370712031207210a0b5b0a5b052a051b250a1502150) = box30328_30_gram400_run0 :=
  box30328_30_gram400_run0_eq

private def box30328_30_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram400_run0 0 0 0 7 (102854215098939) false).map Grid.toRows)
private def box30328_30_gram400_left : Option (Grid 12) := box30328_30_gram400_leftRows.map Grid.ofRows
private theorem box30328_30_gram400_left_eq : splitChild? row30328Orientation.signs box30328_30_gram400_run0 0 0 0 7 (102854215098939) false = box30328_30_gram400_left := by decide +kernel

private def box30328_30_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram400_run0 0 0 0 7 (102854215098939) true).map Grid.toRows)
private def box30328_30_gram400_right : Option (Grid 12) := box30328_30_gram400_rightRows.map Grid.ofRows
private theorem box30328_30_gram400_right_eq : splitChild? row30328Orientation.signs box30328_30_gram400_run0 0 0 0 7 (102854215098939) true = box30328_30_gram400_right := by decide +kernel

private def box30328_30_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram400_left.bind (run row30328Orientation.signs 32 0x8760865087307630852063b860b8658780b682768073607386535382876260528732653263b882b66583865382536372b07165b086a065a08230713053205310321065726072b071317071207210))).map Grid.toRows)
private def box30328_30_gram401_run0 : Option (Grid 12) := box30328_30_gram401_run0Rows.map Grid.ofRows
private theorem box30328_30_gram401_run0_eq : (box30328_30_gram400_left.bind (run row30328Orientation.signs 32 0x8760865087307630852063b860b8658780b682768073607386535382876260528732653263b882b66583865382536372b07165b086a065a08230713053205310321065726072b071317071207210)) = box30328_30_gram401_run0 := by decide +kernel

private def box30328_30_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram401_run0.bind (run row30328Orientation.signs 7 0x8760865087307630852063b860b8))).map Grid.toRows)
private def box30328_30_gram401_run32 : Option (Grid 12) := box30328_30_gram401_run32Rows.map Grid.ofRows
private theorem box30328_30_gram401_run32_eq : (box30328_30_gram401_run0.bind (run row30328Orientation.signs 7 0x8760865087307630852063b860b8)) = box30328_30_gram401_run32 := by decide +kernel

private theorem box30328_30_gram401_run : box30328_30_gram400_left.bind (run row30328Orientation.signs 39 0x8760865087307630852063b860b8658780b682768073607386535382876260528732653263b882b66583865382536372b07165b086a065a08230713053205310321065726072b071317071207210) = box30328_30_gram401_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x8760865087307630852063b860b8658780b682768073607386535382876260528732653263b882b66583865382536372b07165b086a065a08230713053205310321065726072b071317071207210 box30328_30_gram401_run0_eq (box30328_30_gram401_run32_eq)

def box30328_30_gram401 : Tree 12 := .close 39 0x8760865087307630852063b860b8658780b682768073607386535382876260528732653263b882b66583865382536372b07165b086a065a08230713053205310321065726072b071317071207210
private theorem box30328_30_gram401_checked : box30328_30_gram401.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram400_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram401_run (by decide +kernel)

private def box30328_30_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram400_right.bind (run row30328Orientation.signs 29 0x8073876280527632853263b88276726386538253873265325310321063b882b6865365b086a065a0637031708230807331726072327072507230))).map Grid.toRows)
private def box30328_30_gram402_run0 : Option (Grid 12) := box30328_30_gram402_run0Rows.map Grid.ofRows
private theorem box30328_30_gram402_run0_eq : (box30328_30_gram400_right.bind (run row30328Orientation.signs 29 0x8073876280527632853263b88276726386538253873265325310321063b882b6865365b086a065a0637031708230807331726072327072507230)) = box30328_30_gram402_run0 := by decide +kernel

private theorem box30328_30_gram402_run : box30328_30_gram400_right.bind (run row30328Orientation.signs 29 0x8073876280527632853263b88276726386538253873265325310321063b882b6865365b086a065a0637031708230807331726072327072507230) = box30328_30_gram402_run0 :=
  box30328_30_gram402_run0_eq

def box30328_30_gram402 : Tree 12 := .close 29 0x8073876280527632853263b88276726386538253873265325310321063b882b6865365b086a065a0637031708230807331726072327072507230
private theorem box30328_30_gram402_checked : box30328_30_gram402.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram400_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram402_run (by decide +kernel)

def box30328_30_gram400 : Tree 12 := .split 23 0x63b886a08073a8538753a3b753b731b7b370a6726072b3a0a370712031207210a0b5b0a5b052a051b250a1502150 0 7 (102854215098939) box30328_30_gram401 box30328_30_gram402
private theorem box30328_30_gram400_checked : box30328_30_gram400.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram396_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram400_run box30328_30_gram400_left_eq box30328_30_gram400_right_eq box30328_30_gram401_checked box30328_30_gram402_checked

def box30328_30_gram396 : Tree 12 := .split 24 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b210a8b5a0b5b0a5ba75b052b271a05172a0 0 5 (125308936066736) box30328_30_gram397 box30328_30_gram400
private theorem box30328_30_gram396_checked : box30328_30_gram396.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram395_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram396_run box30328_30_gram396_left_eq box30328_30_gram396_right_eq box30328_30_gram397_checked box30328_30_gram400_checked

private def box30328_30_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram395_right.bind (run row30328Orientation.signs 32 0x8076768560858675876565838073538287626052873276328532653263b882b665838653653263b8867387538253637282305320321053b780738753b370317053b731b7b071b3a071207210a0b772b571a5a372a172b052b271b071a0513270721072b571a5b0a5ba75b27172a03120))).map Grid.toRows)
private def box30328_30_gram403_run0 : Option (Grid 12) := box30328_30_gram403_run0Rows.map Grid.ofRows
private theorem box30328_30_gram403_run0_eq : (box30328_30_gram395_right.bind (run row30328Orientation.signs 32 0x8076768560858675876565838073538287626052873276328532653263b882b665838653653263b8867387538253637282305320321053b780738753b370317053b731b7b071b3a071207210a0b772b571a5a372a172b052b271b071a0513270721072b571a5b0a5ba75b27172a03120)) = box30328_30_gram403_run0 := by decide +kernel

private def box30328_30_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram403_run0.bind (run row30328Orientation.signs 24 0x8076768560858675876565838073538287626052873276328532653263b882b665838653653263b88673875382536372))).map Grid.toRows)
private def box30328_30_gram403_run32 : Option (Grid 12) := box30328_30_gram403_run32Rows.map Grid.ofRows
private theorem box30328_30_gram403_run32_eq : (box30328_30_gram403_run0.bind (run row30328Orientation.signs 24 0x8076768560858675876565838073538287626052873276328532653263b882b665838653653263b88673875382536372)) = box30328_30_gram403_run32 := by decide +kernel

private theorem box30328_30_gram403_run : box30328_30_gram395_right.bind (run row30328Orientation.signs 56 0x8076768560858675876565838073538287626052873276328532653263b882b665838653653263b8867387538253637282305320321053b780738753b370317053b731b7b071b3a071207210a0b772b571a5a372a172b052b271b071a0513270721072b571a5b0a5ba75b27172a03120) = box30328_30_gram403_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x8076768560858675876565838073538287626052873276328532653263b882b665838653653263b8867387538253637282305320321053b780738753b370317053b731b7b071b3a071207210a0b772b571a5a372a172b052b271b071a0513270721072b571a5b0a5ba75b27172a03120 box30328_30_gram403_run0_eq (box30328_30_gram403_run32_eq)

def box30328_30_gram403 : Tree 12 := .close 56 0x8076768560858675876565838073538287626052873276328532653263b882b665838653653263b8867387538253637282305320321053b780738753b370317053b731b7b071b3a071207210a0b772b571a5a372a172b052b271b071a0513270721072b571a5b0a5ba75b27172a03120
private theorem box30328_30_gram403_checked : box30328_30_gram403.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram395_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram403_run (by decide +kernel)

def box30328_30_gram395 : Tree 12 := .split 28 0x71a5a172a072a05172a071a5a172a072a05172a0a172a072a05172a071a5a172a07272a0a05171a5a172a07272a071a5a051a12071202150 5 7 (-179766600094222) box30328_30_gram396 box30328_30_gram403
private theorem box30328_30_gram395_checked : box30328_30_gram395.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram394_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram395_run box30328_30_gram395_left_eq box30328_30_gram395_right_eq box30328_30_gram396_checked box30328_30_gram403_checked

private def box30328_30_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram394_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5a051a120a0b5b052a0512150))).map Grid.toRows)
private def box30328_30_gram404_run0 : Option (Grid 12) := box30328_30_gram404_run0Rows.map Grid.ofRows
private theorem box30328_30_gram404_run0_eq : (box30328_30_gram394_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5a051a120a0b5b052a0512150)) = box30328_30_gram404_run0 := by decide +kernel

private def box30328_30_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram404_run0.bind (run row30328Orientation.signs 32 0xa0b5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0))).map Grid.toRows)
private def box30328_30_gram404_run32 : Option (Grid 12) := box30328_30_gram404_run32Rows.map Grid.ofRows
private theorem box30328_30_gram404_run32_eq : (box30328_30_gram404_run0.bind (run row30328Orientation.signs 32 0xa0b5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0)) = box30328_30_gram404_run32 := by decide +kernel

private def box30328_30_gram404_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram404_run32.bind (run row30328Orientation.signs 16 0xa0b5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a05171b0b2a0))).map Grid.toRows)
private def box30328_30_gram404_run64 : Option (Grid 12) := box30328_30_gram404_run64Rows.map Grid.ofRows
private theorem box30328_30_gram404_run64_eq : (box30328_30_gram404_run32.bind (run row30328Orientation.signs 16 0xa0b5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a05171b0b2a0)) = box30328_30_gram404_run64 := by decide +kernel

private theorem box30328_30_gram404_run : box30328_30_gram394_right.bind (run row30328Orientation.signs 80 0xa0b5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5a051a120a0b5b052a0512150) = box30328_30_gram404_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0xa0b5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5a051a120a0b5b052a0512150 box30328_30_gram404_run0_eq (run_from_eq row30328Orientation.signs 32 16 0xa0b5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0 box30328_30_gram404_run32_eq (box30328_30_gram404_run64_eq))

private def box30328_30_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram404_run64 0 0 5 7 (-179766600094222) false).map Grid.toRows)
private def box30328_30_gram404_left : Option (Grid 12) := box30328_30_gram404_leftRows.map Grid.ofRows
private theorem box30328_30_gram404_left_eq : splitChild? row30328Orientation.signs box30328_30_gram404_run64 0 0 5 7 (-179766600094222) false = box30328_30_gram404_left := by decide +kernel

private def box30328_30_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram404_run64 0 0 5 7 (-179766600094222) true).map Grid.toRows)
private def box30328_30_gram404_right : Option (Grid 12) := box30328_30_gram404_rightRows.map Grid.ofRows
private theorem box30328_30_gram404_right_eq : splitChild? row30328Orientation.signs box30328_30_gram404_run64 0 0 5 7 (-179766600094222) true = box30328_30_gram404_right := by decide +kernel

private def box30328_30_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram404_left.bind (run row30328Orientation.signs 10 0x72b5b3a0b2a0a370a8b5a0b571a5ba75a1727150))).map Grid.toRows)
private def box30328_30_gram405_run0 : Option (Grid 12) := box30328_30_gram405_run0Rows.map Grid.ofRows
private theorem box30328_30_gram405_run0_eq : (box30328_30_gram404_left.bind (run row30328Orientation.signs 10 0x72b5b3a0b2a0a370a8b5a0b571a5ba75a1727150)) = box30328_30_gram405_run0 := by decide +kernel

private theorem box30328_30_gram405_run : box30328_30_gram404_left.bind (run row30328Orientation.signs 10 0x72b5b3a0b2a0a370a8b5a0b571a5ba75a1727150) = box30328_30_gram405_run0 :=
  box30328_30_gram405_run0_eq

private def box30328_30_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram405_run0 0 0 0 5 (136536296550634) false).map Grid.toRows)
private def box30328_30_gram405_left : Option (Grid 12) := box30328_30_gram405_leftRows.map Grid.ofRows
private theorem box30328_30_gram405_left_eq : splitChild? row30328Orientation.signs box30328_30_gram405_run0 0 0 0 5 (136536296550634) false = box30328_30_gram405_left := by decide +kernel

private def box30328_30_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram405_run0 0 0 0 5 (136536296550634) true).map Grid.toRows)
private def box30328_30_gram405_right : Option (Grid 12) := box30328_30_gram405_rightRows.map Grid.ofRows
private theorem box30328_30_gram405_right_eq : splitChild? row30328Orientation.signs box30328_30_gram405_run0 0 0 0 5 (136536296550634) true = box30328_30_gram405_right := by decide +kernel

private def box30328_30_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram405_left.bind (run row30328Orientation.signs 23 0x63b886a082308073a8538753a6723172607232a0a3b753b772b571a5b370b250a1503120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_30_gram406_run0 : Option (Grid 12) := box30328_30_gram406_run0Rows.map Grid.ofRows
private theorem box30328_30_gram406_run0_eq : (box30328_30_gram405_left.bind (run row30328Orientation.signs 23 0x63b886a082308073a8538753a6723172607232a0a3b753b772b571a5b370b250a1503120a0b5b0a5b052a0512150)) = box30328_30_gram406_run0 := by decide +kernel

private theorem box30328_30_gram406_run : box30328_30_gram405_left.bind (run row30328Orientation.signs 23 0x63b886a082308073a8538753a6723172607232a0a3b753b772b571a5b370b250a1503120a0b5b0a5b052a0512150) = box30328_30_gram406_run0 :=
  box30328_30_gram406_run0_eq

private def box30328_30_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram406_run0 0 0 0 7 (102854215098939) false).map Grid.toRows)
private def box30328_30_gram406_left : Option (Grid 12) := box30328_30_gram406_leftRows.map Grid.ofRows
private theorem box30328_30_gram406_left_eq : splitChild? row30328Orientation.signs box30328_30_gram406_run0 0 0 0 7 (102854215098939) false = box30328_30_gram406_left := by decide +kernel

private def box30328_30_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram406_run0 0 0 0 7 (102854215098939) true).map Grid.toRows)
private def box30328_30_gram406_right : Option (Grid 12) := box30328_30_gram406_rightRows.map Grid.ofRows
private theorem box30328_30_gram406_right_eq : splitChild? row30328Orientation.signs box30328_30_gram406_run0 0 0 0 7 (102854215098939) true = box30328_30_gram406_right := by decide +kernel

private def box30328_30_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram406_left.bind (run row30328Orientation.signs 32 0x7063765363825382867260528250852082766385658380738653876280528732653272a063b882b68653a2538253637265b086a065a05310321053b7607272a0b37031707120))).map Grid.toRows)
private def box30328_30_gram407_run0 : Option (Grid 12) := box30328_30_gram407_run0Rows.map Grid.ofRows
private theorem box30328_30_gram407_run0_eq : (box30328_30_gram406_left.bind (run row30328Orientation.signs 32 0x7063765363825382867260528250852082766385658380738653876280528732653272a063b882b68653a2538253637265b086a065a05310321053b7607272a0b37031707120)) = box30328_30_gram407_run0 := by decide +kernel

private def box30328_30_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram407_run0.bind (run row30328Orientation.signs 3 0x706376536382))).map Grid.toRows)
private def box30328_30_gram407_run32 : Option (Grid 12) := box30328_30_gram407_run32Rows.map Grid.ofRows
private theorem box30328_30_gram407_run32_eq : (box30328_30_gram407_run0.bind (run row30328Orientation.signs 3 0x706376536382)) = box30328_30_gram407_run32 := by decide +kernel

private theorem box30328_30_gram407_run : box30328_30_gram406_left.bind (run row30328Orientation.signs 35 0x7063765363825382867260528250852082766385658380738653876280528732653272a063b882b68653a2538253637265b086a065a05310321053b7607272a0b37031707120) = box30328_30_gram407_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x7063765363825382867260528250852082766385658380738653876280528732653272a063b882b68653a2538253637265b086a065a05310321053b7607272a0b37031707120 box30328_30_gram407_run0_eq (box30328_30_gram407_run32_eq)

def box30328_30_gram407 : Tree 12 := .close 35 0x7063765363825382867260528250852082766385658380738653876280528732653272a063b882b68653a2538253637265b086a065a05310321053b7607272a0b37031707120
private theorem box30328_30_gram407_checked : box30328_30_gram407.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram406_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram407_run (by decide +kernel)

private def box30328_30_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram406_right.bind (run row30328Orientation.signs 24 0x80b6b086807360738672876280526052873263b882b6658386538253637265b086a03210607253703170725071507230))).map Grid.toRows)
private def box30328_30_gram408_run0 : Option (Grid 12) := box30328_30_gram408_run0Rows.map Grid.ofRows
private theorem box30328_30_gram408_run0_eq : (box30328_30_gram406_right.bind (run row30328Orientation.signs 24 0x80b6b086807360738672876280526052873263b882b6658386538253637265b086a03210607253703170725071507230)) = box30328_30_gram408_run0 := by decide +kernel

private theorem box30328_30_gram408_run : box30328_30_gram406_right.bind (run row30328Orientation.signs 24 0x80b6b086807360738672876280526052873263b882b6658386538253637265b086a03210607253703170725071507230) = box30328_30_gram408_run0 :=
  box30328_30_gram408_run0_eq

def box30328_30_gram408 : Tree 12 := .close 24 0x80b6b086807360738672876280526052873263b882b6658386538253637265b086a03210607253703170725071507230
private theorem box30328_30_gram408_checked : box30328_30_gram408.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram406_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram408_run (by decide +kernel)

def box30328_30_gram406 : Tree 12 := .split 23 0x63b886a082308073a8538753a6723172607232a0a3b753b772b571a5b370b250a1503120a0b5b0a5b052a0512150 0 7 (102854215098939) box30328_30_gram407 box30328_30_gram408
private theorem box30328_30_gram406_checked : box30328_30_gram406.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram405_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram406_run box30328_30_gram406_left_eq box30328_30_gram406_right_eq box30328_30_gram407_checked box30328_30_gram408_checked

private def box30328_30_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram405_right.bind (run row30328Orientation.signs 32 0x876565835382853263708730652082768073607380526052853287b0873063b865878276807386538253637280528732653287b05310321063b882b686538052317063b882b686538253317265b032a0637063b8a3b753b7605286a065a082a0b3708230a0b5b0a58073a8538753a67265726072b052a05153707250a15071502150))).map Grid.toRows)
private def box30328_30_gram409_run0 : Option (Grid 12) := box30328_30_gram409_run0Rows.map Grid.ofRows
private theorem box30328_30_gram409_run0_eq : (box30328_30_gram405_right.bind (run row30328Orientation.signs 32 0x876565835382853263708730652082768073607380526052853287b0873063b865878276807386538253637280528732653287b05310321063b882b686538052317063b882b686538253317265b032a0637063b8a3b753b7605286a065a082a0b3708230a0b5b0a58073a8538753a67265726072b052a05153707250a15071502150)) = box30328_30_gram409_run0 := by decide +kernel

private def box30328_30_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram409_run0.bind (run row30328Orientation.signs 32 0x876565835382853263708730652082768073607380526052853287b0873063b865878276807386538253637280528732653287b05310321063b882b6865380523170))).map Grid.toRows)
private def box30328_30_gram409_run32 : Option (Grid 12) := box30328_30_gram409_run32Rows.map Grid.ofRows
private theorem box30328_30_gram409_run32_eq : (box30328_30_gram409_run0.bind (run row30328Orientation.signs 32 0x876565835382853263708730652082768073607380526052853287b0873063b865878276807386538253637280528732653287b05310321063b882b6865380523170)) = box30328_30_gram409_run32 := by decide +kernel

private def box30328_30_gram409_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram409_run32.bind (run row30328Orientation.signs 1 0x8765))).map Grid.toRows)
private def box30328_30_gram409_run64 : Option (Grid 12) := box30328_30_gram409_run64Rows.map Grid.ofRows
private theorem box30328_30_gram409_run64_eq : (box30328_30_gram409_run32.bind (run row30328Orientation.signs 1 0x8765)) = box30328_30_gram409_run64 := by decide +kernel

private theorem box30328_30_gram409_run : box30328_30_gram405_right.bind (run row30328Orientation.signs 65 0x876565835382853263708730652082768073607380526052853287b0873063b865878276807386538253637280528732653287b05310321063b882b686538052317063b882b686538253317265b032a0637063b8a3b753b7605286a065a082a0b3708230a0b5b0a58073a8538753a67265726072b052a05153707250a15071502150) = box30328_30_gram409_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x876565835382853263708730652082768073607380526052853287b0873063b865878276807386538253637280528732653287b05310321063b882b686538052317063b882b686538253317265b032a0637063b8a3b753b7605286a065a082a0b3708230a0b5b0a58073a8538753a67265726072b052a05153707250a15071502150 box30328_30_gram409_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x876565835382853263708730652082768073607380526052853287b0873063b865878276807386538253637280528732653287b05310321063b882b6865380523170 box30328_30_gram409_run32_eq (box30328_30_gram409_run64_eq))

def box30328_30_gram409 : Tree 12 := .close 65 0x876565835382853263708730652082768073607380526052853287b0873063b865878276807386538253637280528732653287b05310321063b882b686538052317063b882b686538253317265b032a0637063b8a3b753b7605286a065a082a0b3708230a0b5b0a58073a8538753a67265726072b052a05153707250a15071502150
private theorem box30328_30_gram409_checked : box30328_30_gram409.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram405_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram409_run (by decide +kernel)

def box30328_30_gram405 : Tree 12 := .split 10 0x72b5b3a0b2a0a370a8b5a0b571a5ba75a1727150 0 5 (136536296550634) box30328_30_gram406 box30328_30_gram409
private theorem box30328_30_gram405_checked : box30328_30_gram405.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram404_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram405_run box30328_30_gram405_left_eq box30328_30_gram405_right_eq box30328_30_gram406_checked box30328_30_gram409_checked

private def box30328_30_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram404_right.bind (run row30328Orientation.signs 32 0x8073a853875332a0a8b7a3b753b7b3708753b3a0a37232a0a37272a032a053b772b5a0b571a5b0a5a672a3726072b052a051a1b0b3a0b2a072a032a0a37072b5a0b5ba75b052a051b2a0))).map Grid.toRows)
private def box30328_30_gram410_run0 : Option (Grid 12) := box30328_30_gram410_run0Rows.map Grid.ofRows
private theorem box30328_30_gram410_run0_eq : (box30328_30_gram404_right.bind (run row30328Orientation.signs 32 0x8073a853875332a0a8b7a3b753b7b3708753b3a0a37232a0a37272a032a053b772b5a0b571a5b0a5a672a3726072b052a051a1b0b3a0b2a072a032a0a37072b5a0b5ba75b052a051b2a0)) = box30328_30_gram410_run0 := by decide +kernel

private def box30328_30_gram410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram410_run0.bind (run row30328Orientation.signs 5 0x8073a853875332a0a8b7))).map Grid.toRows)
private def box30328_30_gram410_run32 : Option (Grid 12) := box30328_30_gram410_run32Rows.map Grid.ofRows
private theorem box30328_30_gram410_run32_eq : (box30328_30_gram410_run0.bind (run row30328Orientation.signs 5 0x8073a853875332a0a8b7)) = box30328_30_gram410_run32 := by decide +kernel

private theorem box30328_30_gram410_run : box30328_30_gram404_right.bind (run row30328Orientation.signs 37 0x8073a853875332a0a8b7a3b753b7b3708753b3a0a37232a0a37272a032a053b772b5a0b571a5b0a5a672a3726072b052a051a1b0b3a0b2a072a032a0a37072b5a0b5ba75b052a051b2a0) = box30328_30_gram410_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x8073a853875332a0a8b7a3b753b7b3708753b3a0a37232a0a37272a032a053b772b5a0b571a5b0a5a672a3726072b052a051a1b0b3a0b2a072a032a0a37072b5a0b5ba75b052a051b2a0 box30328_30_gram410_run0_eq (box30328_30_gram410_run32_eq)

private def box30328_30_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram410_run32 0 0 0 5 (136536296550634) false).map Grid.toRows)
private def box30328_30_gram410_left : Option (Grid 12) := box30328_30_gram410_leftRows.map Grid.ofRows
private theorem box30328_30_gram410_left_eq : splitChild? row30328Orientation.signs box30328_30_gram410_run32 0 0 0 5 (136536296550634) false = box30328_30_gram410_left := by decide +kernel

private def box30328_30_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram410_run32 0 0 0 5 (136536296550634) true).map Grid.toRows)
private def box30328_30_gram410_right : Option (Grid 12) := box30328_30_gram410_rightRows.map Grid.ofRows
private theorem box30328_30_gram410_right_eq : splitChild? row30328Orientation.signs box30328_30_gram410_run32 0 0 0 5 (136536296550634) true = box30328_30_gram410_right := by decide +kernel

private def box30328_30_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram410_left.bind (run row30328Orientation.signs 32 0x7086807676858675876565838073607387626052873276328532653263b882b665838653825363726532637082305310321063b886a03170712031207210a0b53172b052a0512150))).map Grid.toRows)
private def box30328_30_gram411_run0 : Option (Grid 12) := box30328_30_gram411_run0Rows.map Grid.ofRows
private theorem box30328_30_gram411_run0_eq : (box30328_30_gram410_left.bind (run row30328Orientation.signs 32 0x7086807676858675876565838073607387626052873276328532653263b882b665838653825363726532637082305310321063b886a03170712031207210a0b53172b052a0512150)) = box30328_30_gram411_run0 := by decide +kernel

private def box30328_30_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram411_run0.bind (run row30328Orientation.signs 4 0x7086807676858675))).map Grid.toRows)
private def box30328_30_gram411_run32 : Option (Grid 12) := box30328_30_gram411_run32Rows.map Grid.ofRows
private theorem box30328_30_gram411_run32_eq : (box30328_30_gram411_run0.bind (run row30328Orientation.signs 4 0x7086807676858675)) = box30328_30_gram411_run32 := by decide +kernel

private theorem box30328_30_gram411_run : box30328_30_gram410_left.bind (run row30328Orientation.signs 36 0x7086807676858675876565838073607387626052873276328532653263b882b665838653825363726532637082305310321063b886a03170712031207210a0b53172b052a0512150) = box30328_30_gram411_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x7086807676858675876565838073607387626052873276328532653263b882b665838653825363726532637082305310321063b886a03170712031207210a0b53172b052a0512150 box30328_30_gram411_run0_eq (box30328_30_gram411_run32_eq)

def box30328_30_gram411 : Tree 12 := .close 36 0x7086807676858675876565838073607387626052873276328532653263b882b665838653825363726532637082305310321063b886a03170712031207210a0b53172b052a0512150
private theorem box30328_30_gram411_checked : box30328_30_gram411.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram410_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram411_run (by decide +kernel)

private def box30328_30_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram410_right.bind (run row30328Orientation.signs 32 0x852082767685867580737263876280528732653272a063b882b68653a2538253637282305310321063b865b086a065a0317071203120a0b5b0a53172b052a0512150))).map Grid.toRows)
private def box30328_30_gram412_run0 : Option (Grid 12) := box30328_30_gram412_run0Rows.map Grid.ofRows
private theorem box30328_30_gram412_run0_eq : (box30328_30_gram410_right.bind (run row30328Orientation.signs 32 0x852082767685867580737263876280528732653272a063b882b68653a2538253637282305310321063b865b086a065a0317071203120a0b5b0a53172b052a0512150)) = box30328_30_gram412_run0 := by decide +kernel

private def box30328_30_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram412_run0.bind (run row30328Orientation.signs 1 0x8520))).map Grid.toRows)
private def box30328_30_gram412_run32 : Option (Grid 12) := box30328_30_gram412_run32Rows.map Grid.ofRows
private theorem box30328_30_gram412_run32_eq : (box30328_30_gram412_run0.bind (run row30328Orientation.signs 1 0x8520)) = box30328_30_gram412_run32 := by decide +kernel

private theorem box30328_30_gram412_run : box30328_30_gram410_right.bind (run row30328Orientation.signs 33 0x852082767685867580737263876280528732653272a063b882b68653a2538253637282305310321063b865b086a065a0317071203120a0b5b0a53172b052a0512150) = box30328_30_gram412_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x852082767685867580737263876280528732653272a063b882b68653a2538253637282305310321063b865b086a065a0317071203120a0b5b0a53172b052a0512150 box30328_30_gram412_run0_eq (box30328_30_gram412_run32_eq)

def box30328_30_gram412 : Tree 12 := .close 33 0x852082767685867580737263876280528732653272a063b882b68653a2538253637282305310321063b865b086a065a0317071203120a0b5b0a53172b052a0512150
private theorem box30328_30_gram412_checked : box30328_30_gram412.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram410_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram412_run (by decide +kernel)

def box30328_30_gram410 : Tree 12 := .split 37 0x8073a853875332a0a8b7a3b753b7b3708753b3a0a37232a0a37272a032a053b772b5a0b571a5b0a5a672a3726072b052a051a1b0b3a0b2a072a032a0a37072b5a0b5ba75b052a051b2a0 0 5 (136536296550634) box30328_30_gram411 box30328_30_gram412
private theorem box30328_30_gram410_checked : box30328_30_gram410.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram404_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram410_run box30328_30_gram410_left_eq box30328_30_gram410_right_eq box30328_30_gram411_checked box30328_30_gram412_checked

def box30328_30_gram404 : Tree 12 := .split 80 0xa0b5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a05171b0b2a072a0a0b571a5b0a5a172b052a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5a051a120a0b5b052a0512150 5 7 (-179766600094222) box30328_30_gram405 box30328_30_gram410
private theorem box30328_30_gram404_checked : box30328_30_gram404.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram394_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram404_run box30328_30_gram404_left_eq box30328_30_gram404_right_eq box30328_30_gram405_checked box30328_30_gram410_checked

def box30328_30_gram394 : Tree 12 := .split 3 0x6372a0723270 0 5 (130922616308685) box30328_30_gram395 box30328_30_gram404
theorem box30328_30_gram394_checked : box30328_30_gram394.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram393_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram394_run box30328_30_gram394_left_eq box30328_30_gram394_right_eq box30328_30_gram395_checked box30328_30_gram404_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
