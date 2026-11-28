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
private def box30328_28_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram395_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_28_gram396_run0 : Option (Grid 12) := box30328_28_gram396_run0Rows.map Grid.ofRows
private theorem box30328_28_gram396_run0_eq : (box30328_28_gram395_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_28_gram396_run0 := by decide +kernel

private theorem box30328_28_gram396_run : box30328_28_gram395_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_28_gram396_run0 :=
  box30328_28_gram396_run0_eq

private def box30328_28_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram396_run0 0 0 0 5 (152780222060810) false).map Grid.toRows)
private def box30328_28_gram396_left : Option (Grid 12) := box30328_28_gram396_leftRows.map Grid.ofRows
private theorem box30328_28_gram396_left_eq : splitChild? row30328Orientation.signs box30328_28_gram396_run0 0 0 0 5 (152780222060810) false = box30328_28_gram396_left := by decide +kernel

private def box30328_28_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram396_run0 0 0 0 5 (152780222060810) true).map Grid.toRows)
private def box30328_28_gram396_right : Option (Grid 12) := box30328_28_gram396_rightRows.map Grid.ofRows
private theorem box30328_28_gram396_right_eq : splitChild? row30328Orientation.signs box30328_28_gram396_run0 0 0 0 5 (152780222060810) true = box30328_28_gram396_right := by decide +kernel

private def box30328_28_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram396_left.bind (run row30328Orientation.signs 32 0x72b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_28_gram397_run0 : Option (Grid 12) := box30328_28_gram397_run0Rows.map Grid.ofRows
private theorem box30328_28_gram397_run0_eq : (box30328_28_gram396_left.bind (run row30328Orientation.signs 32 0x72b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b0522150)) = box30328_28_gram397_run0 := by decide +kernel

private def box30328_28_gram397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram397_run0.bind (run row30328Orientation.signs 32 0x72b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5))).map Grid.toRows)
private def box30328_28_gram397_run32 : Option (Grid 12) := box30328_28_gram397_run32Rows.map Grid.ofRows
private theorem box30328_28_gram397_run32_eq : (box30328_28_gram397_run0.bind (run row30328Orientation.signs 32 0x72b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5)) = box30328_28_gram397_run32 := by decide +kernel

private def box30328_28_gram397_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram397_run32.bind (run row30328Orientation.signs 7 0x72b5a0b5b0a5b052a051a1b0b2a0))).map Grid.toRows)
private def box30328_28_gram397_run64 : Option (Grid 12) := box30328_28_gram397_run64Rows.map Grid.ofRows
private theorem box30328_28_gram397_run64_eq : (box30328_28_gram397_run32.bind (run row30328Orientation.signs 7 0x72b5a0b5b0a5b052a051a1b0b2a0)) = box30328_28_gram397_run64 := by decide +kernel

private theorem box30328_28_gram397_run : box30328_28_gram396_left.bind (run row30328Orientation.signs 71 0x72b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b0522150) = box30328_28_gram397_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x72b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b0522150 box30328_28_gram397_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x72b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5 box30328_28_gram397_run32_eq (box30328_28_gram397_run64_eq))

private def box30328_28_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram397_run64 0 0 0 7 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram397_left : Option (Grid 12) := box30328_28_gram397_leftRows.map Grid.ofRows
private theorem box30328_28_gram397_left_eq : splitChild? row30328Orientation.signs box30328_28_gram397_run64 0 0 0 7 (107688636678228) false = box30328_28_gram397_left := by decide +kernel

private def box30328_28_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram397_run64 0 0 0 7 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram397_right : Option (Grid 12) := box30328_28_gram397_rightRows.map Grid.ofRows
private theorem box30328_28_gram397_right_eq : splitChild? row30328Orientation.signs box30328_28_gram397_run64 0 0 0 7 (107688636678228) true = box30328_28_gram397_right := by decide +kernel

private def box30328_28_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram397_left.bind (run row30328Orientation.signs 32 0x805285768276768572856583657380737263865382535382876287328532653263b882b68653653263b886a0b370a8538253a672a3726372a0726072b07172a0a8b7827380738753a253a372b3525310321031703172a072327072b571a5b275a172a051a1b071b072a07120))).map Grid.toRows)
private def box30328_28_gram398_run0 : Option (Grid 12) := box30328_28_gram398_run0Rows.map Grid.ofRows
private theorem box30328_28_gram398_run0_eq : (box30328_28_gram397_left.bind (run row30328Orientation.signs 32 0x805285768276768572856583657380737263865382535382876287328532653263b882b68653653263b886a0b370a8538253a672a3726372a0726072b07172a0a8b7827380738753a253a372b3525310321031703172a072327072b571a5b275a172a051a1b071b072a07120)) = box30328_28_gram398_run0 := by decide +kernel

private def box30328_28_gram398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram398_run0.bind (run row30328Orientation.signs 22 0x805285768276768572856583657380737263865382535382876287328532653263b882b68653653263b886a0))).map Grid.toRows)
private def box30328_28_gram398_run32 : Option (Grid 12) := box30328_28_gram398_run32Rows.map Grid.ofRows
private theorem box30328_28_gram398_run32_eq : (box30328_28_gram398_run0.bind (run row30328Orientation.signs 22 0x805285768276768572856583657380737263865382535382876287328532653263b882b68653653263b886a0)) = box30328_28_gram398_run32 := by decide +kernel

private theorem box30328_28_gram398_run : box30328_28_gram397_left.bind (run row30328Orientation.signs 54 0x805285768276768572856583657380737263865382535382876287328532653263b882b68653653263b886a0b370a8538253a672a3726372a0726072b07172a0a8b7827380738753a253a372b3525310321031703172a072327072b571a5b275a172a051a1b071b072a07120) = box30328_28_gram398_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x805285768276768572856583657380737263865382535382876287328532653263b882b68653653263b886a0b370a8538253a672a3726372a0726072b07172a0a8b7827380738753a253a372b3525310321031703172a072327072b571a5b275a172a051a1b071b072a07120 box30328_28_gram398_run0_eq (box30328_28_gram398_run32_eq)

def box30328_28_gram398 : Tree 12 := .close 54 0x805285768276768572856583657380737263865382535382876287328532653263b882b68653653263b886a0b370a8538253a672a3726372a0726072b07172a0a8b7827380738753a253a372b3525310321031703172a072327072b571a5b275a172a051a1b071b072a07120
private theorem box30328_28_gram398_checked : box30328_28_gram398.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram397_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram398_run (by decide +kernel)

private def box30328_28_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram397_right.bind (run row30328Orientation.signs 18 0xa37232a0a37232a0a372a1b072a032a0a0b5a372b052a051a1b0b2a072a032a0a3707230))).map Grid.toRows)
private def box30328_28_gram399_run0 : Option (Grid 12) := box30328_28_gram399_run0Rows.map Grid.ofRows
private theorem box30328_28_gram399_run0_eq : (box30328_28_gram397_right.bind (run row30328Orientation.signs 18 0xa37232a0a37232a0a372a1b072a032a0a0b5a372b052a051a1b0b2a072a032a0a3707230)) = box30328_28_gram399_run0 := by decide +kernel

private theorem box30328_28_gram399_run : box30328_28_gram397_right.bind (run row30328Orientation.signs 18 0xa37232a0a37232a0a372a1b072a032a0a0b5a372b052a051a1b0b2a072a032a0a3707230) = box30328_28_gram399_run0 :=
  box30328_28_gram399_run0_eq

private def box30328_28_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram399_run0 0 0 5 7 (-158874691505272) false).map Grid.toRows)
private def box30328_28_gram399_left : Option (Grid 12) := box30328_28_gram399_leftRows.map Grid.ofRows
private theorem box30328_28_gram399_left_eq : splitChild? row30328Orientation.signs box30328_28_gram399_run0 0 0 5 7 (-158874691505272) false = box30328_28_gram399_left := by decide +kernel

private def box30328_28_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram399_run0 0 0 5 7 (-158874691505272) true).map Grid.toRows)
private def box30328_28_gram399_right : Option (Grid 12) := box30328_28_gram399_rightRows.map Grid.ofRows
private theorem box30328_28_gram399_right_eq : splitChild? row30328Orientation.signs box30328_28_gram399_run0 0 0 5 7 (-158874691505272) true = box30328_28_gram399_right := by decide +kernel

private def box30328_28_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram399_left.bind (run row30328Orientation.signs 32 0x6520658787656583607353828732653263b882b68653653263b88253637286a072a0823053103210a2b58073a8538753a67260523170a8b7a3b753b7875365723172b2a072a032a0b370a3b753b771b0b3a0a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_28_gram400_run0 : Option (Grid 12) := box30328_28_gram400_run0Rows.map Grid.ofRows
private theorem box30328_28_gram400_run0_eq : (box30328_28_gram399_left.bind (run row30328Orientation.signs 32 0x6520658787656583607353828732653263b882b68653653263b88253637286a072a0823053103210a2b58073a8538753a67260523170a8b7a3b753b7875365723172b2a072a032a0b370a3b753b771b0b3a0a0b571a5b0a5ba75)) = box30328_28_gram400_run0 := by decide +kernel

private def box30328_28_gram400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram400_run0.bind (run row30328Orientation.signs 13 0x6520658787656583607353828732653263b882b68653653263b8))).map Grid.toRows)
private def box30328_28_gram400_run32 : Option (Grid 12) := box30328_28_gram400_run32Rows.map Grid.ofRows
private theorem box30328_28_gram400_run32_eq : (box30328_28_gram400_run0.bind (run row30328Orientation.signs 13 0x6520658787656583607353828732653263b882b68653653263b8)) = box30328_28_gram400_run32 := by decide +kernel

private theorem box30328_28_gram400_run : box30328_28_gram399_left.bind (run row30328Orientation.signs 45 0x6520658787656583607353828732653263b882b68653653263b88253637286a072a0823053103210a2b58073a8538753a67260523170a8b7a3b753b7875365723172b2a072a032a0b370a3b753b771b0b3a0a0b571a5b0a5ba75) = box30328_28_gram400_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x6520658787656583607353828732653263b882b68653653263b88253637286a072a0823053103210a2b58073a8538753a67260523170a8b7a3b753b7875365723172b2a072a032a0b370a3b753b771b0b3a0a0b571a5b0a5ba75 box30328_28_gram400_run0_eq (box30328_28_gram400_run32_eq)

def box30328_28_gram400 : Tree 12 := .close 45 0x6520658787656583607353828732653263b882b68653653263b88253637286a072a0823053103210a2b58073a8538753a67260523170a8b7a3b753b7875365723172b2a072a032a0b370a3b753b771b0b3a0a0b571a5b0a5ba75
private theorem box30328_28_gram400_checked : box30328_28_gram400.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram399_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram400_run (by decide +kernel)

private def box30328_28_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram399_right.bind (run row30328Orientation.signs 32 0x852082b680738653637287628052653272a063b882b6825386a082305310321053b78073a8538753a672b37031705310a8b7a3b753b7a2b587533172607271b0b3a0a3b753b7b3a772b5a0b571a5b0a5ba75b275b3a0))).map Grid.toRows)
private def box30328_28_gram401_run0 : Option (Grid 12) := box30328_28_gram401_run0Rows.map Grid.ofRows
private theorem box30328_28_gram401_run0_eq : (box30328_28_gram399_right.bind (run row30328Orientation.signs 32 0x852082b680738653637287628052653272a063b882b6825386a082305310321053b78073a8538753a672b37031705310a8b7a3b753b7a2b587533172607271b0b3a0a3b753b7b3a772b5a0b571a5b0a5ba75b275b3a0)) = box30328_28_gram401_run0 := by decide +kernel

private def box30328_28_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram401_run0.bind (run row30328Orientation.signs 11 0x852082b680738653637287628052653272a063b882b6))).map Grid.toRows)
private def box30328_28_gram401_run32 : Option (Grid 12) := box30328_28_gram401_run32Rows.map Grid.ofRows
private theorem box30328_28_gram401_run32_eq : (box30328_28_gram401_run0.bind (run row30328Orientation.signs 11 0x852082b680738653637287628052653272a063b882b6)) = box30328_28_gram401_run32 := by decide +kernel

private theorem box30328_28_gram401_run : box30328_28_gram399_right.bind (run row30328Orientation.signs 43 0x852082b680738653637287628052653272a063b882b6825386a082305310321053b78073a8538753a672b37031705310a8b7a3b753b7a2b587533172607271b0b3a0a3b753b7b3a772b5a0b571a5b0a5ba75b275b3a0) = box30328_28_gram401_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x852082b680738653637287628052653272a063b882b6825386a082305310321053b78073a8538753a672b37031705310a8b7a3b753b7a2b587533172607271b0b3a0a3b753b7b3a772b5a0b571a5b0a5ba75b275b3a0 box30328_28_gram401_run0_eq (box30328_28_gram401_run32_eq)

def box30328_28_gram401 : Tree 12 := .close 43 0x852082b680738653637287628052653272a063b882b6825386a082305310321053b78073a8538753a672b37031705310a8b7a3b753b7a2b587533172607271b0b3a0a3b753b7b3a772b5a0b571a5b0a5ba75b275b3a0
private theorem box30328_28_gram401_checked : box30328_28_gram401.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram399_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram401_run (by decide +kernel)

def box30328_28_gram399 : Tree 12 := .split 18 0xa37232a0a37232a0a372a1b072a032a0a0b5a372b052a051a1b0b2a072a032a0a3707230 5 7 (-158874691505272) box30328_28_gram400 box30328_28_gram401
private theorem box30328_28_gram399_checked : box30328_28_gram399.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram397_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram399_run box30328_28_gram399_left_eq box30328_28_gram399_right_eq box30328_28_gram400_checked box30328_28_gram401_checked

def box30328_28_gram397 : Tree 12 := .split 71 0x72b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b0522150 0 7 (107688636678228) box30328_28_gram398 box30328_28_gram399
private theorem box30328_28_gram397_checked : box30328_28_gram397.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram396_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram397_run box30328_28_gram397_left_eq box30328_28_gram397_right_eq box30328_28_gram398_checked box30328_28_gram399_checked

private def box30328_28_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram396_right.bind (run row30328Orientation.signs 25 0x6372b052a051a1b0b2a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0b052a051a1b0b2a0b052b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_28_gram402_run0 : Option (Grid 12) := box30328_28_gram402_run0Rows.map Grid.ofRows
private theorem box30328_28_gram402_run0_eq : (box30328_28_gram396_right.bind (run row30328Orientation.signs 25 0x6372b052a051a1b0b2a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0b052a051a1b0b2a0b052b2a0a0b5b0a5b0522150)) = box30328_28_gram402_run0 := by decide +kernel

private theorem box30328_28_gram402_run : box30328_28_gram396_right.bind (run row30328Orientation.signs 25 0x6372b052a051a1b0b2a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0b052a051a1b0b2a0b052b2a0a0b5b0a5b0522150) = box30328_28_gram402_run0 :=
  box30328_28_gram402_run0_eq

private def box30328_28_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram402_run0 0 0 0 7 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram402_left : Option (Grid 12) := box30328_28_gram402_leftRows.map Grid.ofRows
private theorem box30328_28_gram402_left_eq : splitChild? row30328Orientation.signs box30328_28_gram402_run0 0 0 0 7 (107688636678228) false = box30328_28_gram402_left := by decide +kernel

private def box30328_28_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram402_run0 0 0 0 7 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram402_right : Option (Grid 12) := box30328_28_gram402_rightRows.map Grid.ofRows
private theorem box30328_28_gram402_right_eq : splitChild? row30328Orientation.signs box30328_28_gram402_run0 0 0 0 7 (107688636678228) true = box30328_28_gram402_right := by decide +kernel

private def box30328_28_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram402_left.bind (run row30328Orientation.signs 3 0x71b072a07120))).map Grid.toRows)
private def box30328_28_gram403_run0 : Option (Grid 12) := box30328_28_gram403_run0Rows.map Grid.ofRows
private theorem box30328_28_gram403_run0_eq : (box30328_28_gram402_left.bind (run row30328Orientation.signs 3 0x71b072a07120)) = box30328_28_gram403_run0 := by decide +kernel

private theorem box30328_28_gram403_run : box30328_28_gram402_left.bind (run row30328Orientation.signs 3 0x71b072a07120) = box30328_28_gram403_run0 :=
  box30328_28_gram403_run0_eq

private def box30328_28_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram403_run0 0 0 5 7 (-158874691505272) false).map Grid.toRows)
private def box30328_28_gram403_left : Option (Grid 12) := box30328_28_gram403_leftRows.map Grid.ofRows
private theorem box30328_28_gram403_left_eq : splitChild? row30328Orientation.signs box30328_28_gram403_run0 0 0 5 7 (-158874691505272) false = box30328_28_gram403_left := by decide +kernel

private def box30328_28_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram403_run0 0 0 5 7 (-158874691505272) true).map Grid.toRows)
private def box30328_28_gram403_right : Option (Grid 12) := box30328_28_gram403_rightRows.map Grid.ofRows
private theorem box30328_28_gram403_right_eq : splitChild? row30328Orientation.signs box30328_28_gram403_run0 0 0 5 7 (-158874691505272) true = box30328_28_gram403_right := by decide +kernel

private def box30328_28_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram403_left.bind (run row30328Orientation.signs 32 0x6520658360738653538285326532637063b882b68653825360526532637063b853b7b3a586738273875363a26572605265a072a0b3706370b31053103210a2b5b1a5b0a56572b0526052a051a1b065a0b2a072a03170a2b5a0b5b1a5b0a5657231726072b052a051a1b071b0b2a072a032a0a37072b5a0b571a5b0a5ba755370))).map Grid.toRows)
private def box30328_28_gram404_run0 : Option (Grid 12) := box30328_28_gram404_run0Rows.map Grid.ofRows
private theorem box30328_28_gram404_run0_eq : (box30328_28_gram403_left.bind (run row30328Orientation.signs 32 0x6520658360738653538285326532637063b882b68653825360526532637063b853b7b3a586738273875363a26572605265a072a0b3706370b31053103210a2b5b1a5b0a56572b0526052a051a1b065a0b2a072a03170a2b5a0b5b1a5b0a5657231726072b052a051a1b071b0b2a072a032a0a37072b5a0b571a5b0a5ba755370)) = box30328_28_gram404_run0 := by decide +kernel

private def box30328_28_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram404_run0.bind (run row30328Orientation.signs 32 0x6520658360738653538285326532637063b882b68653825360526532637063b853b7b3a586738273875363a26572605265a072a0b3706370b31053103210a2b5))).map Grid.toRows)
private def box30328_28_gram404_run32 : Option (Grid 12) := box30328_28_gram404_run32Rows.map Grid.ofRows
private theorem box30328_28_gram404_run32_eq : (box30328_28_gram404_run0.bind (run row30328Orientation.signs 32 0x6520658360738653538285326532637063b882b68653825360526532637063b853b7b3a586738273875363a26572605265a072a0b3706370b31053103210a2b5)) = box30328_28_gram404_run32 := by decide +kernel

private theorem box30328_28_gram404_run : box30328_28_gram403_left.bind (run row30328Orientation.signs 64 0x6520658360738653538285326532637063b882b68653825360526532637063b853b7b3a586738273875363a26572605265a072a0b3706370b31053103210a2b5b1a5b0a56572b0526052a051a1b065a0b2a072a03170a2b5a0b5b1a5b0a5657231726072b052a051a1b071b0b2a072a032a0a37072b5a0b571a5b0a5ba755370) = box30328_28_gram404_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x6520658360738653538285326532637063b882b68653825360526532637063b853b7b3a586738273875363a26572605265a072a0b3706370b31053103210a2b5b1a5b0a56572b0526052a051a1b065a0b2a072a03170a2b5a0b5b1a5b0a5657231726072b052a051a1b071b0b2a072a032a0a37072b5a0b571a5b0a5ba755370 box30328_28_gram404_run0_eq (box30328_28_gram404_run32_eq)

def box30328_28_gram404 : Tree 12 := .close 64 0x6520658360738653538285326532637063b882b68653825360526532637063b853b7b3a586738273875363a26572605265a072a0b3706370b31053103210a2b5b1a5b0a56572b0526052a051a1b065a0b2a072a03170a2b5a0b5b1a5b0a5657231726072b052a051a1b071b0b2a072a032a0a37072b5a0b571a5b0a5ba755370
private theorem box30328_28_gram404_checked : box30328_28_gram404.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram403_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram404_run (by decide +kernel)

private def box30328_28_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram403_right.bind (run row30328Orientation.signs 32 0x327672b5768563858675b2656583726386535382873285326532637063b882b66073865382536572653263b853b7867382738753b3706370b31053103210b1a5a17563a26072b07171b03170b1a5a1753172b052b07171b03270b3a7a2b572b5b1a571a5b0a5ba75b275a175))).map Grid.toRows)
private def box30328_28_gram405_run0 : Option (Grid 12) := box30328_28_gram405_run0Rows.map Grid.ofRows
private theorem box30328_28_gram405_run0_eq : (box30328_28_gram403_right.bind (run row30328Orientation.signs 32 0x327672b5768563858675b2656583726386535382873285326532637063b882b66073865382536572653263b853b7867382738753b3706370b31053103210b1a5a17563a26072b07171b03170b1a5a1753172b052b07171b03270b3a7a2b572b5b1a571a5b0a5ba75b275a175)) = box30328_28_gram405_run0 := by decide +kernel

private def box30328_28_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram405_run0.bind (run row30328Orientation.signs 22 0x327672b5768563858675b2656583726386535382873285326532637063b882b66073865382536572653263b8))).map Grid.toRows)
private def box30328_28_gram405_run32 : Option (Grid 12) := box30328_28_gram405_run32Rows.map Grid.ofRows
private theorem box30328_28_gram405_run32_eq : (box30328_28_gram405_run0.bind (run row30328Orientation.signs 22 0x327672b5768563858675b2656583726386535382873285326532637063b882b66073865382536572653263b8)) = box30328_28_gram405_run32 := by decide +kernel

private theorem box30328_28_gram405_run : box30328_28_gram403_right.bind (run row30328Orientation.signs 54 0x327672b5768563858675b2656583726386535382873285326532637063b882b66073865382536572653263b853b7867382738753b3706370b31053103210b1a5a17563a26072b07171b03170b1a5a1753172b052b07171b03270b3a7a2b572b5b1a571a5b0a5ba75b275a175) = box30328_28_gram405_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x327672b5768563858675b2656583726386535382873285326532637063b882b66073865382536572653263b853b7867382738753b3706370b31053103210b1a5a17563a26072b07171b03170b1a5a1753172b052b07171b03270b3a7a2b572b5b1a571a5b0a5ba75b275a175 box30328_28_gram405_run0_eq (box30328_28_gram405_run32_eq)

def box30328_28_gram405 : Tree 12 := .close 54 0x327672b5768563858675b2656583726386535382873285326532637063b882b66073865382536572653263b853b7867382738753b3706370b31053103210b1a5a17563a26072b07171b03170b1a5a1753172b052b07171b03270b3a7a2b572b5b1a571a5b0a5ba75b275a175
private theorem box30328_28_gram405_checked : box30328_28_gram405.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram403_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram405_run (by decide +kernel)

def box30328_28_gram403 : Tree 12 := .split 3 0x71b072a07120 5 7 (-158874691505272) box30328_28_gram404 box30328_28_gram405
private theorem box30328_28_gram403_checked : box30328_28_gram403.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram402_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram403_run box30328_28_gram403_left_eq box30328_28_gram403_right_eq box30328_28_gram404_checked box30328_28_gram405_checked

private def box30328_28_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram402_right.bind (run row30328Orientation.signs 9 0xa8b7605287b08230b0a5a073807365727230))).map Grid.toRows)
private def box30328_28_gram406_run0 : Option (Grid 12) := box30328_28_gram406_run0Rows.map Grid.ofRows
private theorem box30328_28_gram406_run0_eq : (box30328_28_gram402_right.bind (run row30328Orientation.signs 9 0xa8b7605287b08230b0a5a073807365727230)) = box30328_28_gram406_run0 := by decide +kernel

private theorem box30328_28_gram406_run : box30328_28_gram402_right.bind (run row30328Orientation.signs 9 0xa8b7605287b08230b0a5a073807365727230) = box30328_28_gram406_run0 :=
  box30328_28_gram406_run0_eq

private def box30328_28_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram406_run0 0 0 5 7 (-158874691505272) false).map Grid.toRows)
private def box30328_28_gram406_left : Option (Grid 12) := box30328_28_gram406_leftRows.map Grid.ofRows
private theorem box30328_28_gram406_left_eq : splitChild? row30328Orientation.signs box30328_28_gram406_run0 0 0 5 7 (-158874691505272) false = box30328_28_gram406_left := by decide +kernel

private def box30328_28_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram406_run0 0 0 5 7 (-158874691505272) true).map Grid.toRows)
private def box30328_28_gram406_right : Option (Grid 12) := box30328_28_gram406_rightRows.map Grid.ofRows
private theorem box30328_28_gram406_right_eq : splitChild? row30328Orientation.signs box30328_28_gram406_run0 0 0 5 7 (-158874691505272) true = box30328_28_gram406_right := by decide +kernel

private def box30328_28_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram406_left.bind (run row30328Orientation.signs 25 0x805285328250321082b680b6605286b086a03170b0a5ba758073a8538753a6726572a3723172b052b2715370327072507150))).map Grid.toRows)
private def box30328_28_gram407_run0 : Option (Grid 12) := box30328_28_gram407_run0Rows.map Grid.ofRows
private theorem box30328_28_gram407_run0_eq : (box30328_28_gram406_left.bind (run row30328Orientation.signs 25 0x805285328250321082b680b6605286b086a03170b0a5ba758073a8538753a6726572a3723172b052b2715370327072507150)) = box30328_28_gram407_run0 := by decide +kernel

private theorem box30328_28_gram407_run : box30328_28_gram406_left.bind (run row30328Orientation.signs 25 0x805285328250321082b680b6605286b086a03170b0a5ba758073a8538753a6726572a3723172b052b2715370327072507150) = box30328_28_gram407_run0 :=
  box30328_28_gram407_run0_eq

def box30328_28_gram407 : Tree 12 := .close 25 0x805285328250321082b680b6605286b086a03170b0a5ba758073a8538753a6726572a3723172b052b2715370327072507150
private theorem box30328_28_gram407_checked : box30328_28_gram407.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram406_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram407_run (by decide +kernel)

private def box30328_28_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram406_right.bind (run row30328Orientation.signs 32 0x6073605263b865878675876587326532b3a0873063b882b680b6867380738753a372b3a05310321063b8a37286a0b3a072a032a063703170a2b5a0b58073a3723172b052605287b071b0b2a082a072a032a0a2b5b1a5a8758073a6726572a372b05287b0a1b0b2a072a032a0a370a8b765a7b3a7a2b572b5a0b571a5b0a5ba75a85387535370))).map Grid.toRows)
private def box30328_28_gram408_run0 : Option (Grid 12) := box30328_28_gram408_run0Rows.map Grid.ofRows
private theorem box30328_28_gram408_run0_eq : (box30328_28_gram406_right.bind (run row30328Orientation.signs 32 0x6073605263b865878675876587326532b3a0873063b882b680b6867380738753a372b3a05310321063b8a37286a0b3a072a032a063703170a2b5a0b58073a3723172b052605287b071b0b2a082a072a032a0a2b5b1a5a8758073a6726572a372b05287b0a1b0b2a072a032a0a370a8b765a7b3a7a2b572b5a0b571a5b0a5ba75a85387535370)) = box30328_28_gram408_run0 := by decide +kernel

private def box30328_28_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram408_run0.bind (run row30328Orientation.signs 32 0x6073605263b865878675876587326532b3a0873063b882b680b6867380738753a372b3a05310321063b8a37286a0b3a072a032a063703170a2b5a0b58073a3723172b0526052))).map Grid.toRows)
private def box30328_28_gram408_run32 : Option (Grid 12) := box30328_28_gram408_run32Rows.map Grid.ofRows
private theorem box30328_28_gram408_run32_eq : (box30328_28_gram408_run0.bind (run row30328Orientation.signs 32 0x6073605263b865878675876587326532b3a0873063b882b680b6867380738753a372b3a05310321063b8a37286a0b3a072a032a063703170a2b5a0b58073a3723172b0526052)) = box30328_28_gram408_run32 := by decide +kernel

private def box30328_28_gram408_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram408_run32.bind (run row30328Orientation.signs 3 0x6073605263b8))).map Grid.toRows)
private def box30328_28_gram408_run64 : Option (Grid 12) := box30328_28_gram408_run64Rows.map Grid.ofRows
private theorem box30328_28_gram408_run64_eq : (box30328_28_gram408_run32.bind (run row30328Orientation.signs 3 0x6073605263b8)) = box30328_28_gram408_run64 := by decide +kernel

private theorem box30328_28_gram408_run : box30328_28_gram406_right.bind (run row30328Orientation.signs 67 0x6073605263b865878675876587326532b3a0873063b882b680b6867380738753a372b3a05310321063b8a37286a0b3a072a032a063703170a2b5a0b58073a3723172b052605287b071b0b2a082a072a032a0a2b5b1a5a8758073a6726572a372b05287b0a1b0b2a072a032a0a370a8b765a7b3a7a2b572b5a0b571a5b0a5ba75a85387535370) = box30328_28_gram408_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x6073605263b865878675876587326532b3a0873063b882b680b6867380738753a372b3a05310321063b8a37286a0b3a072a032a063703170a2b5a0b58073a3723172b052605287b071b0b2a082a072a032a0a2b5b1a5a8758073a6726572a372b05287b0a1b0b2a072a032a0a370a8b765a7b3a7a2b572b5a0b571a5b0a5ba75a85387535370 box30328_28_gram408_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x6073605263b865878675876587326532b3a0873063b882b680b6867380738753a372b3a05310321063b8a37286a0b3a072a032a063703170a2b5a0b58073a3723172b0526052 box30328_28_gram408_run32_eq (box30328_28_gram408_run64_eq))

def box30328_28_gram408 : Tree 12 := .close 67 0x6073605263b865878675876587326532b3a0873063b882b680b6867380738753a372b3a05310321063b8a37286a0b3a072a032a063703170a2b5a0b58073a3723172b052605287b071b0b2a082a072a032a0a2b5b1a5a8758073a6726572a372b05287b0a1b0b2a072a032a0a370a8b765a7b3a7a2b572b5a0b571a5b0a5ba75a85387535370
private theorem box30328_28_gram408_checked : box30328_28_gram408.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram406_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram408_run (by decide +kernel)

def box30328_28_gram406 : Tree 12 := .split 9 0xa8b7605287b08230b0a5a073807365727230 5 7 (-158874691505272) box30328_28_gram407 box30328_28_gram408
private theorem box30328_28_gram406_checked : box30328_28_gram406.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram402_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram406_run box30328_28_gram406_left_eq box30328_28_gram406_right_eq box30328_28_gram407_checked box30328_28_gram408_checked

def box30328_28_gram402 : Tree 12 := .split 25 0x6372b052a051a1b0b2a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0b052a051a1b0b2a0b052b2a0a0b5b0a5b0522150 0 7 (107688636678228) box30328_28_gram403 box30328_28_gram406
private theorem box30328_28_gram402_checked : box30328_28_gram402.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram396_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram402_run box30328_28_gram402_left_eq box30328_28_gram402_right_eq box30328_28_gram403_checked box30328_28_gram406_checked

def box30328_28_gram396 : Tree 12 := .split 2 0xb2a5ba75 0 5 (152780222060810) box30328_28_gram397 box30328_28_gram402
theorem box30328_28_gram396_checked : box30328_28_gram396.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram395_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram396_run box30328_28_gram396_left_eq box30328_28_gram396_right_eq box30328_28_gram397_checked box30328_28_gram402_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
