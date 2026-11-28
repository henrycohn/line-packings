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
private def box30328_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram118_right.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_15_gram148_run0 : Option (Grid 12) := box30328_15_gram148_run0Rows.map Grid.ofRows
private theorem box30328_15_gram148_run0_eq : (box30328_15_gram118_right.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_15_gram148_run0 := by decide +kernel

private theorem box30328_15_gram148_run : box30328_15_gram118_right.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_15_gram148_run0 :=
  box30328_15_gram148_run0_eq

private def box30328_15_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram148_run0 0 0 0 7 (91084123580941) false).map Grid.toRows)
private def box30328_15_gram148_left : Option (Grid 12) := box30328_15_gram148_leftRows.map Grid.ofRows
private theorem box30328_15_gram148_left_eq : splitChild? row30328Orientation.signs box30328_15_gram148_run0 0 0 0 7 (91084123580941) false = box30328_15_gram148_left := by decide +kernel

private def box30328_15_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram148_run0 0 0 0 7 (91084123580941) true).map Grid.toRows)
private def box30328_15_gram148_right : Option (Grid 12) := box30328_15_gram148_rightRows.map Grid.ofRows
private theorem box30328_15_gram148_right_eq : splitChild? row30328Orientation.signs box30328_15_gram148_run0 0 0 0 7 (91084123580941) true = box30328_15_gram148_right := by decide +kernel

private theorem box30328_15_gram149_run : box30328_15_gram148_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram148_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram148_left

private def box30328_15_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram148_left 0 0 5 7 (-185025801520688) false).map Grid.toRows)
private def box30328_15_gram149_left : Option (Grid 12) := box30328_15_gram149_leftRows.map Grid.ofRows
private theorem box30328_15_gram149_left_eq : splitChild? row30328Orientation.signs box30328_15_gram148_left 0 0 5 7 (-185025801520688) false = box30328_15_gram149_left := by decide +kernel

private def box30328_15_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram148_left 0 0 5 7 (-185025801520688) true).map Grid.toRows)
private def box30328_15_gram149_right : Option (Grid 12) := box30328_15_gram149_rightRows.map Grid.ofRows
private theorem box30328_15_gram149_right_eq : splitChild? row30328Orientation.signs box30328_15_gram148_left 0 0 5 7 (-185025801520688) true = box30328_15_gram149_right := by decide +kernel

private def box30328_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram149_left.bind (run row30328Orientation.signs 27 0xa37272a032a0a372a072b052b271a051a1b072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052a051a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_15_gram150_run0 : Option (Grid 12) := box30328_15_gram150_run0Rows.map Grid.ofRows
private theorem box30328_15_gram150_run0_eq : (box30328_15_gram149_left.bind (run row30328Orientation.signs 27 0xa37272a032a0a372a072b052b271a051a1b072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052a051a1b5b2a5b0a5ba75)) = box30328_15_gram150_run0 := by decide +kernel

private theorem box30328_15_gram150_run : box30328_15_gram149_left.bind (run row30328Orientation.signs 27 0xa37272a032a0a372a072b052b271a051a1b072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052a051a1b5b2a5b0a5ba75) = box30328_15_gram150_run0 :=
  box30328_15_gram150_run0_eq

private def box30328_15_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram150_run0 0 0 0 5 (148913746987458) false).map Grid.toRows)
private def box30328_15_gram150_left : Option (Grid 12) := box30328_15_gram150_leftRows.map Grid.ofRows
private theorem box30328_15_gram150_left_eq : splitChild? row30328Orientation.signs box30328_15_gram150_run0 0 0 0 5 (148913746987458) false = box30328_15_gram150_left := by decide +kernel

private def box30328_15_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram150_run0 0 0 0 5 (148913746987458) true).map Grid.toRows)
private def box30328_15_gram150_right : Option (Grid 12) := box30328_15_gram150_rightRows.map Grid.ofRows
private theorem box30328_15_gram150_right_eq : splitChild? row30328Orientation.signs box30328_15_gram150_run0 0 0 0 5 (148913746987458) true = box30328_15_gram150_right := by decide +kernel

private def box30328_15_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram150_left.bind (run row30328Orientation.signs 32 0x86baa853a37232a090a2a37232a092a6a3726372a6b065b032a0531043b853b772a0b3703170ba5031b7a8b5a0b5b0a565b2a672a3726072b27171b0b3a072a032a0ba70b052a0512150))).map Grid.toRows)
private def box30328_15_gram151_run0 : Option (Grid 12) := box30328_15_gram151_run0Rows.map Grid.ofRows
private theorem box30328_15_gram151_run0_eq : (box30328_15_gram150_left.bind (run row30328Orientation.signs 32 0x86baa853a37232a090a2a37232a092a6a3726372a6b065b032a0531043b853b772a0b3703170ba5031b7a8b5a0b5b0a565b2a672a3726072b27171b0b3a072a032a0ba70b052a0512150)) = box30328_15_gram151_run0 := by decide +kernel

private def box30328_15_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram151_run0.bind (run row30328Orientation.signs 5 0x86baa853a37232a090a2))).map Grid.toRows)
private def box30328_15_gram151_run32 : Option (Grid 12) := box30328_15_gram151_run32Rows.map Grid.ofRows
private theorem box30328_15_gram151_run32_eq : (box30328_15_gram151_run0.bind (run row30328Orientation.signs 5 0x86baa853a37232a090a2)) = box30328_15_gram151_run32 := by decide +kernel

private theorem box30328_15_gram151_run : box30328_15_gram150_left.bind (run row30328Orientation.signs 37 0x86baa853a37232a090a2a37232a092a6a3726372a6b065b032a0531043b853b772a0b3703170ba5031b7a8b5a0b5b0a565b2a672a3726072b27171b0b3a072a032a0ba70b052a0512150) = box30328_15_gram151_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x86baa853a37232a090a2a37232a092a6a3726372a6b065b032a0531043b853b772a0b3703170ba5031b7a8b5a0b5b0a565b2a672a3726072b27171b0b3a072a032a0ba70b052a0512150 box30328_15_gram151_run0_eq (box30328_15_gram151_run32_eq)

private def box30328_15_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram151_run32 0 0 0 7 (79518198899637) false).map Grid.toRows)
private def box30328_15_gram151_left : Option (Grid 12) := box30328_15_gram151_leftRows.map Grid.ofRows
private theorem box30328_15_gram151_left_eq : splitChild? row30328Orientation.signs box30328_15_gram151_run32 0 0 0 7 (79518198899637) false = box30328_15_gram151_left := by decide +kernel

private def box30328_15_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram151_run32 0 0 0 7 (79518198899637) true).map Grid.toRows)
private def box30328_15_gram151_right : Option (Grid 12) := box30328_15_gram151_rightRows.map Grid.ofRows
private theorem box30328_15_gram151_right_eq : splitChild? row30328Orientation.signs box30328_15_gram151_run32 0 0 0 7 (79518198899637) true = box30328_15_gram151_right := by decide +kernel

private def box30328_15_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram151_left.bind (run row30328Orientation.signs 32 0x61949184987291728172617287326431823187b076b071b097a072a031708130321061a963b890a782b680b692a6865365b290a2a6726372a17291726172a0726072b271b071a6b071b097a072a0ba70a2703170))).map Grid.toRows)
private def box30328_15_gram152_run0 : Option (Grid 12) := box30328_15_gram152_run0Rows.map Grid.ofRows
private theorem box30328_15_gram152_run0_eq : (box30328_15_gram151_left.bind (run row30328Orientation.signs 32 0x61949184987291728172617287326431823187b076b071b097a072a031708130321061a963b890a782b680b692a6865365b290a2a6726372a17291726172a0726072b271b071a6b071b097a072a0ba70a2703170)) = box30328_15_gram152_run0 := by decide +kernel

private def box30328_15_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram152_run0.bind (run row30328Orientation.signs 10 0x61949184987291728172617287326431823187b0))).map Grid.toRows)
private def box30328_15_gram152_run32 : Option (Grid 12) := box30328_15_gram152_run32Rows.map Grid.ofRows
private theorem box30328_15_gram152_run32_eq : (box30328_15_gram152_run0.bind (run row30328Orientation.signs 10 0x61949184987291728172617287326431823187b0)) = box30328_15_gram152_run32 := by decide +kernel

private theorem box30328_15_gram152_run : box30328_15_gram151_left.bind (run row30328Orientation.signs 42 0x61949184987291728172617287326431823187b076b071b097a072a031708130321061a963b890a782b680b692a6865365b290a2a6726372a17291726172a0726072b271b071a6b071b097a072a0ba70a2703170) = box30328_15_gram152_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x61949184987291728172617287326431823187b076b071b097a072a031708130321061a963b890a782b680b692a6865365b290a2a6726372a17291726172a0726072b271b071a6b071b097a072a0ba70a2703170 box30328_15_gram152_run0_eq (box30328_15_gram152_run32_eq)

def box30328_15_gram152 : Tree 12 := .close 42 0x61949184987291728172617287326431823187b076b071b097a072a031708130321061a963b890a782b680b692a6865365b290a2a6726372a17291726172a0726072b271b071a6b071b097a072a0ba70a2703170
private theorem box30328_15_gram152_checked : box30328_15_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram151_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram152_run (by decide +kernel)

private def box30328_15_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram151_right.bind (run row30328Orientation.signs 22 0x61a991849872917281726172873282b68653825397a263b882b68653a2535310321063b853b7b37063703170))).map Grid.toRows)
private def box30328_15_gram153_run0 : Option (Grid 12) := box30328_15_gram153_run0Rows.map Grid.ofRows
private theorem box30328_15_gram153_run0_eq : (box30328_15_gram151_right.bind (run row30328Orientation.signs 22 0x61a991849872917281726172873282b68653825397a263b882b68653a2535310321063b853b7b37063703170)) = box30328_15_gram153_run0 := by decide +kernel

private theorem box30328_15_gram153_run : box30328_15_gram151_right.bind (run row30328Orientation.signs 22 0x61a991849872917281726172873282b68653825397a263b882b68653a2535310321063b853b7b37063703170) = box30328_15_gram153_run0 :=
  box30328_15_gram153_run0_eq

def box30328_15_gram153 : Tree 12 := .close 22 0x61a991849872917281726172873282b68653825397a263b882b68653a2535310321063b853b7b37063703170
private theorem box30328_15_gram153_checked : box30328_15_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram151_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram153_run (by decide +kernel)

def box30328_15_gram151 : Tree 12 := .split 37 0x86baa853a37232a090a2a37232a092a6a3726372a6b065b032a0531043b853b772a0b3703170ba5031b7a8b5a0b5b0a565b2a672a3726072b27171b0b3a072a032a0ba70b052a0512150 0 7 (79518198899637) box30328_15_gram152 box30328_15_gram153
private theorem box30328_15_gram151_checked : box30328_15_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram150_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram151_run box30328_15_gram151_left_eq box30328_15_gram151_right_eq box30328_15_gram152_checked box30328_15_gram153_checked

private def box30328_15_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram150_right.bind (run row30328Orientation.signs 32 0x53b792a6a0b5b0a56072b052a051a6b065b0a1b0b2a072a032a0b370a0b5b0a5a6726072b052a051a1b071b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a565b2a3726372b052a051a1b0b2a072a0a0b5b0a5b052b271a051b3a02150))).map Grid.toRows)
private def box30328_15_gram154_run0 : Option (Grid 12) := box30328_15_gram154_run0Rows.map Grid.ofRows
private theorem box30328_15_gram154_run0_eq : (box30328_15_gram150_right.bind (run row30328Orientation.signs 32 0x53b792a6a0b5b0a56072b052a051a6b065b0a1b0b2a072a032a0b370a0b5b0a5a6726072b052a051a1b071b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a565b2a3726372b052a051a1b0b2a072a0a0b5b0a5b052b271a051b3a02150)) = box30328_15_gram154_run0 := by decide +kernel

private def box30328_15_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram154_run0.bind (run row30328Orientation.signs 15 0x53b792a6a0b5b0a56072b052a051a6b065b0a1b0b2a072a032a0b370a0b5))).map Grid.toRows)
private def box30328_15_gram154_run32 : Option (Grid 12) := box30328_15_gram154_run32Rows.map Grid.ofRows
private theorem box30328_15_gram154_run32_eq : (box30328_15_gram154_run0.bind (run row30328Orientation.signs 15 0x53b792a6a0b5b0a56072b052a051a6b065b0a1b0b2a072a032a0b370a0b5)) = box30328_15_gram154_run32 := by decide +kernel

private theorem box30328_15_gram154_run : box30328_15_gram150_right.bind (run row30328Orientation.signs 47 0x53b792a6a0b5b0a56072b052a051a6b065b0a1b0b2a072a032a0b370a0b5b0a5a6726072b052a051a1b071b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a565b2a3726372b052a051a1b0b2a072a0a0b5b0a5b052b271a051b3a02150) = box30328_15_gram154_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x53b792a6a0b5b0a56072b052a051a6b065b0a1b0b2a072a032a0b370a0b5b0a5a6726072b052a051a1b071b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a565b2a3726372b052a051a1b0b2a072a0a0b5b0a5b052b271a051b3a02150 box30328_15_gram154_run0_eq (box30328_15_gram154_run32_eq)

private def box30328_15_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram154_run32 0 0 0 7 (79518198899637) false).map Grid.toRows)
private def box30328_15_gram154_left : Option (Grid 12) := box30328_15_gram154_leftRows.map Grid.ofRows
private theorem box30328_15_gram154_left_eq : splitChild? row30328Orientation.signs box30328_15_gram154_run32 0 0 0 7 (79518198899637) false = box30328_15_gram154_left := by decide +kernel

private def box30328_15_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram154_run32 0 0 0 7 (79518198899637) true).map Grid.toRows)
private def box30328_15_gram154_right : Option (Grid 12) := box30328_15_gram154_rightRows.map Grid.ofRows
private theorem box30328_15_gram154_right_eq : splitChild? row30328Orientation.signs box30328_15_gram154_run32 0 0 0 7 (79518198899637) true = box30328_15_gram154_right := by decide +kernel

private def box30328_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram154_left.bind (run row30328Orientation.signs 32 0x6194918498729172817261728732643197a082a072a061a963b843b882b692a68073a85387538653a25390a2a672a37263729172617286b1a2b1a051a6b076b065b0a1b071b097a031705310321053b731b792a6a8b5a0b5b0a5b1a290a2a1726172a0726072b052a2b1b271a6b0a1b071b072a0ba70b37031703120))).map Grid.toRows)
private def box30328_15_gram155_run0 : Option (Grid 12) := box30328_15_gram155_run0Rows.map Grid.ofRows
private theorem box30328_15_gram155_run0_eq : (box30328_15_gram154_left.bind (run row30328Orientation.signs 32 0x6194918498729172817261728732643197a082a072a061a963b843b882b692a68073a85387538653a25390a2a672a37263729172617286b1a2b1a051a6b076b065b0a1b071b097a031705310321053b731b792a6a8b5a0b5b0a5b1a290a2a1726172a0726072b052a2b1b271a6b0a1b071b072a0ba70b37031703120)) = box30328_15_gram155_run0 := by decide +kernel

private def box30328_15_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram155_run0.bind (run row30328Orientation.signs 30 0x6194918498729172817261728732643197a082a072a061a963b843b882b692a68073a85387538653a25390a2a672a37263729172617286b1a2b1a051))).map Grid.toRows)
private def box30328_15_gram155_run32 : Option (Grid 12) := box30328_15_gram155_run32Rows.map Grid.ofRows
private theorem box30328_15_gram155_run32_eq : (box30328_15_gram155_run0.bind (run row30328Orientation.signs 30 0x6194918498729172817261728732643197a082a072a061a963b843b882b692a68073a85387538653a25390a2a672a37263729172617286b1a2b1a051)) = box30328_15_gram155_run32 := by decide +kernel

private theorem box30328_15_gram155_run : box30328_15_gram154_left.bind (run row30328Orientation.signs 62 0x6194918498729172817261728732643197a082a072a061a963b843b882b692a68073a85387538653a25390a2a672a37263729172617286b1a2b1a051a6b076b065b0a1b071b097a031705310321053b731b792a6a8b5a0b5b0a5b1a290a2a1726172a0726072b052a2b1b271a6b0a1b071b072a0ba70b37031703120) = box30328_15_gram155_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x6194918498729172817261728732643197a082a072a061a963b843b882b692a68073a85387538653a25390a2a672a37263729172617286b1a2b1a051a6b076b065b0a1b071b097a031705310321053b731b792a6a8b5a0b5b0a5b1a290a2a1726172a0726072b052a2b1b271a6b0a1b071b072a0ba70b37031703120 box30328_15_gram155_run0_eq (box30328_15_gram155_run32_eq)

def box30328_15_gram155 : Tree 12 := .close 62 0x6194918498729172817261728732643197a082a072a061a963b843b882b692a68073a85387538653a25390a2a672a37263729172617286b1a2b1a051a6b076b065b0a1b071b097a031705310321053b731b792a6a8b5a0b5b0a5b1a290a2a1726172a0726072b052a2b1b271a6b0a1b071b072a0ba70b37031703120
private theorem box30328_15_gram155_checked : box30328_15_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram154_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram155_run (by decide +kernel)

private def box30328_15_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram154_right.bind (run row30328Orientation.signs 32 0x3261632132a0318061a9a0b563858194918480738653a2539872a672a372917261728762b05280528732853265328132a051a6b065b0a1b071b0b2a072a032a06370813063b882b692a6a0b58653a25397a2a672a3726072b05280526532b2a072a063b882b686738753a2538253a372315082305310321063b853b787b3867380738753b3706370537031703120))).map Grid.toRows)
private def box30328_15_gram156_run0 : Option (Grid 12) := box30328_15_gram156_run0Rows.map Grid.ofRows
private theorem box30328_15_gram156_run0_eq : (box30328_15_gram154_right.bind (run row30328Orientation.signs 32 0x3261632132a0318061a9a0b563858194918480738653a2539872a672a372917261728762b05280528732853265328132a051a6b065b0a1b071b0b2a072a032a06370813063b882b692a6a0b58653a25397a2a672a3726072b05280526532b2a072a063b882b686738753a2538253a372315082305310321063b853b787b3867380738753b3706370537031703120)) = box30328_15_gram156_run0 := by decide +kernel

private def box30328_15_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram156_run0.bind (run row30328Orientation.signs 32 0x3261632132a0318061a9a0b563858194918480738653a2539872a672a372917261728762b05280528732853265328132a051a6b065b0a1b071b0b2a072a032a06370813063b882b692a6a0b58653))).map Grid.toRows)
private def box30328_15_gram156_run32 : Option (Grid 12) := box30328_15_gram156_run32Rows.map Grid.ofRows
private theorem box30328_15_gram156_run32_eq : (box30328_15_gram156_run0.bind (run row30328Orientation.signs 32 0x3261632132a0318061a9a0b563858194918480738653a2539872a672a372917261728762b05280528732853265328132a051a6b065b0a1b071b0b2a072a032a06370813063b882b692a6a0b58653)) = box30328_15_gram156_run32 := by decide +kernel

private def box30328_15_gram156_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram156_run32.bind (run row30328Orientation.signs 7 0x3261632132a0318061a9a0b56385))).map Grid.toRows)
private def box30328_15_gram156_run64 : Option (Grid 12) := box30328_15_gram156_run64Rows.map Grid.ofRows
private theorem box30328_15_gram156_run64_eq : (box30328_15_gram156_run32.bind (run row30328Orientation.signs 7 0x3261632132a0318061a9a0b56385)) = box30328_15_gram156_run64 := by decide +kernel

private theorem box30328_15_gram156_run : box30328_15_gram154_right.bind (run row30328Orientation.signs 71 0x3261632132a0318061a9a0b563858194918480738653a2539872a672a372917261728762b05280528732853265328132a051a6b065b0a1b071b0b2a072a032a06370813063b882b692a6a0b58653a25397a2a672a3726072b05280526532b2a072a063b882b686738753a2538253a372315082305310321063b853b787b3867380738753b3706370537031703120) = box30328_15_gram156_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x3261632132a0318061a9a0b563858194918480738653a2539872a672a372917261728762b05280528732853265328132a051a6b065b0a1b071b0b2a072a032a06370813063b882b692a6a0b58653a25397a2a672a3726072b05280526532b2a072a063b882b686738753a2538253a372315082305310321063b853b787b3867380738753b3706370537031703120 box30328_15_gram156_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x3261632132a0318061a9a0b563858194918480738653a2539872a672a372917261728762b05280528732853265328132a051a6b065b0a1b071b0b2a072a032a06370813063b882b692a6a0b58653 box30328_15_gram156_run32_eq (box30328_15_gram156_run64_eq))

def box30328_15_gram156 : Tree 12 := .close 71 0x3261632132a0318061a9a0b563858194918480738653a2539872a672a372917261728762b05280528732853265328132a051a6b065b0a1b071b0b2a072a032a06370813063b882b692a6a0b58653a25397a2a672a3726072b05280526532b2a072a063b882b686738753a2538253a372315082305310321063b853b787b3867380738753b3706370537031703120
private theorem box30328_15_gram156_checked : box30328_15_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram154_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram156_run (by decide +kernel)

def box30328_15_gram154 : Tree 12 := .split 47 0x53b792a6a0b5b0a56072b052a051a6b065b0a1b0b2a072a032a0b370a0b5b0a5a6726072b052a051a1b071b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a565b2a3726372b052a051a1b0b2a072a0a0b5b0a5b052b271a051b3a02150 0 7 (79518198899637) box30328_15_gram155 box30328_15_gram156
private theorem box30328_15_gram154_checked : box30328_15_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram150_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram154_run box30328_15_gram154_left_eq box30328_15_gram154_right_eq box30328_15_gram155_checked box30328_15_gram156_checked

def box30328_15_gram150 : Tree 12 := .split 27 0xa37272a032a0a372a072b052b271a051a1b072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052a051a1b5b2a5b0a5ba75 0 5 (148913746987458) box30328_15_gram151 box30328_15_gram154
private theorem box30328_15_gram150_checked : box30328_15_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram149_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram150_run box30328_15_gram150_left_eq box30328_15_gram150_right_eq box30328_15_gram151_checked box30328_15_gram154_checked

private def box30328_15_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram149_right.bind (run row30328Orientation.signs 32 0x81949872917281728762873282b68653825397a2637271b072a032a063b853b792a686738273a253a672a3726372b071a051a6b065b0a1b071b072a032a0ba70b370a270b170531053b787656572a372a0726072b052b071a05165b0a1b071b065a0b2a072a032a0ba70b370a270b1703170a3723172a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba7072b571a5a372a072b052b271b071a051a1b071b072a032a0a37072b571a5b0a5a072b052b271a051a1b072a071a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram157_run0 : Option (Grid 12) := box30328_15_gram157_run0Rows.map Grid.ofRows
private theorem box30328_15_gram157_run0_eq : (box30328_15_gram149_right.bind (run row30328Orientation.signs 32 0x81949872917281728762873282b68653825397a2637271b072a032a063b853b792a686738273a253a672a3726372b071a051a6b065b0a1b071b072a032a0ba70b370a270b170531053b787656572a372a0726072b052b071a05165b0a1b071b065a0b2a072a032a0ba70b370a270b1703170a3723172a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba7072b571a5a372a072b052b271b071a051a1b071b072a032a0a37072b571a5b0a5a072b052b271a051a1b072a071a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75)) = box30328_15_gram157_run0 := by decide +kernel

private def box30328_15_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram157_run0.bind (run row30328Orientation.signs 32 0x81949872917281728762873282b68653825397a2637271b072a032a063b853b792a686738273a253a672a3726372b071a051a6b065b0a1b071b072a032a0ba70b370a270b170531053b787656572a372a0726072b052b071a05165b0a1b071b065a0b2a072a032a0ba70b370a270b1703170a3723172a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba7072b571a5))).map Grid.toRows)
private def box30328_15_gram157_run32 : Option (Grid 12) := box30328_15_gram157_run32Rows.map Grid.ofRows
private theorem box30328_15_gram157_run32_eq : (box30328_15_gram157_run0.bind (run row30328Orientation.signs 32 0x81949872917281728762873282b68653825397a2637271b072a032a063b853b792a686738273a253a672a3726372b071a051a6b065b0a1b071b072a032a0ba70b370a270b170531053b787656572a372a0726072b052b071a05165b0a1b071b065a0b2a072a032a0ba70b370a270b1703170a3723172a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba7072b571a5)) = box30328_15_gram157_run32 := by decide +kernel

private def box30328_15_gram157_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram157_run32.bind (run row30328Orientation.signs 32 0x81949872917281728762873282b68653825397a2637271b072a032a063b853b792a686738273a253a672a3726372b071a051a6b065b0a1b071b072a032a0ba70b370a270b170531053b787656572a372a072))).map Grid.toRows)
private def box30328_15_gram157_run64 : Option (Grid 12) := box30328_15_gram157_run64Rows.map Grid.ofRows
private theorem box30328_15_gram157_run64_eq : (box30328_15_gram157_run32.bind (run row30328Orientation.signs 32 0x81949872917281728762873282b68653825397a2637271b072a032a063b853b792a686738273a253a672a3726372b071a051a6b065b0a1b071b072a032a0ba70b370a270b170531053b787656572a372a072)) = box30328_15_gram157_run64 := by decide +kernel

private def box30328_15_gram157_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram157_run64.bind (run row30328Orientation.signs 9 0x81949872917281728762873282b686538253))).map Grid.toRows)
private def box30328_15_gram157_run96 : Option (Grid 12) := box30328_15_gram157_run96Rows.map Grid.ofRows
private theorem box30328_15_gram157_run96_eq : (box30328_15_gram157_run64.bind (run row30328Orientation.signs 9 0x81949872917281728762873282b686538253)) = box30328_15_gram157_run96 := by decide +kernel

private theorem box30328_15_gram157_run : box30328_15_gram149_right.bind (run row30328Orientation.signs 105 0x81949872917281728762873282b68653825397a2637271b072a032a063b853b792a686738273a253a672a3726372b071a051a6b065b0a1b071b072a032a0ba70b370a270b170531053b787656572a372a0726072b052b071a05165b0a1b071b065a0b2a072a032a0ba70b370a270b1703170a3723172a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba7072b571a5a372a072b052b271b071a051a1b071b072a032a0a37072b571a5b0a5a072b052b271a051a1b072a071a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75) = box30328_15_gram157_run96 :=
  run_from_eq row30328Orientation.signs 32 73 0x81949872917281728762873282b68653825397a2637271b072a032a063b853b792a686738273a253a672a3726372b071a051a6b065b0a1b071b072a032a0ba70b370a270b170531053b787656572a372a0726072b052b071a05165b0a1b071b065a0b2a072a032a0ba70b370a270b1703170a3723172a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba7072b571a5a372a072b052b271b071a051a1b071b072a032a0a37072b571a5b0a5a072b052b271a051a1b072a071a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75 box30328_15_gram157_run0_eq (run_from_eq row30328Orientation.signs 32 41 0x81949872917281728762873282b68653825397a2637271b072a032a063b853b792a686738273a253a672a3726372b071a051a6b065b0a1b071b072a032a0ba70b370a270b170531053b787656572a372a0726072b052b071a05165b0a1b071b065a0b2a072a032a0ba70b370a270b1703170a3723172a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba7072b571a5 box30328_15_gram157_run32_eq (run_from_eq row30328Orientation.signs 32 9 0x81949872917281728762873282b68653825397a2637271b072a032a063b853b792a686738273a253a672a3726372b071a051a6b065b0a1b071b072a032a0ba70b370a270b170531053b787656572a372a072 box30328_15_gram157_run64_eq (box30328_15_gram157_run96_eq)))

def box30328_15_gram157 : Tree 12 := .close 105 0x81949872917281728762873282b68653825397a2637271b072a032a063b853b792a686738273a253a672a3726372b071a051a6b065b0a1b071b072a032a0ba70b370a270b170531053b787656572a372a0726072b052b071a05165b0a1b071b065a0b2a072a032a0ba70b370a270b1703170a3723172a0726072b052b071a051a1b071b0b3a0b2a072a032a0ba7072b571a5a372a072b052b271b071a051a1b071b072a032a0a37072b571a5b0a5a072b052b271a051a1b072a071a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75
private theorem box30328_15_gram157_checked : box30328_15_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram149_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram157_run (by decide +kernel)

def box30328_15_gram149 : Tree 12 := .split 0 0x0 5 7 (-185025801520688) box30328_15_gram150 box30328_15_gram157
private theorem box30328_15_gram149_checked : box30328_15_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram148_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram149_run box30328_15_gram149_left_eq box30328_15_gram149_right_eq box30328_15_gram150_checked box30328_15_gram157_checked

private def box30328_15_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram148_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_15_gram158_run0 : Option (Grid 12) := box30328_15_gram158_run0Rows.map Grid.ofRows
private theorem box30328_15_gram158_run0_eq : (box30328_15_gram148_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_15_gram158_run0 := by decide +kernel

private theorem box30328_15_gram158_run : box30328_15_gram148_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_15_gram158_run0 :=
  box30328_15_gram158_run0_eq

private def box30328_15_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram158_run0 0 0 5 7 (-185025801520688) false).map Grid.toRows)
private def box30328_15_gram158_left : Option (Grid 12) := box30328_15_gram158_leftRows.map Grid.ofRows
private theorem box30328_15_gram158_left_eq : splitChild? row30328Orientation.signs box30328_15_gram158_run0 0 0 5 7 (-185025801520688) false = box30328_15_gram158_left := by decide +kernel

private def box30328_15_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram158_run0 0 0 5 7 (-185025801520688) true).map Grid.toRows)
private def box30328_15_gram158_right : Option (Grid 12) := box30328_15_gram158_rightRows.map Grid.ofRows
private theorem box30328_15_gram158_right_eq : splitChild? row30328Orientation.signs box30328_15_gram158_run0 0 0 5 7 (-185025801520688) true = box30328_15_gram158_right := by decide +kernel

private def box30328_15_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram158_left.bind (run row30328Orientation.signs 16 0xb052a051a1b0b2a0a370a0b5b0a5b052b271a051a8b571a5ba75a17272507150))).map Grid.toRows)
private def box30328_15_gram159_run0 : Option (Grid 12) := box30328_15_gram159_run0Rows.map Grid.ofRows
private theorem box30328_15_gram159_run0_eq : (box30328_15_gram158_left.bind (run row30328Orientation.signs 16 0xb052a051a1b0b2a0a370a0b5b0a5b052b271a051a8b571a5ba75a17272507150)) = box30328_15_gram159_run0 := by decide +kernel

private theorem box30328_15_gram159_run : box30328_15_gram158_left.bind (run row30328Orientation.signs 16 0xb052a051a1b0b2a0a370a0b5b0a5b052b271a051a8b571a5ba75a17272507150) = box30328_15_gram159_run0 :=
  box30328_15_gram159_run0_eq

private def box30328_15_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram159_run0 0 0 0 5 (148913746987458) false).map Grid.toRows)
private def box30328_15_gram159_left : Option (Grid 12) := box30328_15_gram159_leftRows.map Grid.ofRows
private theorem box30328_15_gram159_left_eq : splitChild? row30328Orientation.signs box30328_15_gram159_run0 0 0 0 5 (148913746987458) false = box30328_15_gram159_left := by decide +kernel

private def box30328_15_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram159_run0 0 0 0 5 (148913746987458) true).map Grid.toRows)
private def box30328_15_gram159_right : Option (Grid 12) := box30328_15_gram159_rightRows.map Grid.ofRows
private theorem box30328_15_gram159_right_eq : splitChild? row30328Orientation.signs box30328_15_gram159_run0 0 0 0 5 (148913746987458) true = box30328_15_gram159_right := by decide +kernel

private def box30328_15_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram159_left.bind (run row30328Orientation.signs 17 0x32a0a372605265b032a0a37272b571a5b2a032a0a0b5b0a56072b052a051b3a02150))).map Grid.toRows)
private def box30328_15_gram160_run0 : Option (Grid 12) := box30328_15_gram160_run0Rows.map Grid.ofRows
private theorem box30328_15_gram160_run0_eq : (box30328_15_gram159_left.bind (run row30328Orientation.signs 17 0x32a0a372605265b032a0a37272b571a5b2a032a0a0b5b0a56072b052a051b3a02150)) = box30328_15_gram160_run0 := by decide +kernel

private theorem box30328_15_gram160_run : box30328_15_gram159_left.bind (run row30328Orientation.signs 17 0x32a0a372605265b032a0a37272b571a5b2a032a0a0b5b0a56072b052a051b3a02150) = box30328_15_gram160_run0 :=
  box30328_15_gram160_run0_eq

private def box30328_15_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram160_run0 0 0 0 7 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram160_left : Option (Grid 12) := box30328_15_gram160_leftRows.map Grid.ofRows
private theorem box30328_15_gram160_left_eq : splitChild? row30328Orientation.signs box30328_15_gram160_run0 0 0 0 7 (102650048262244) false = box30328_15_gram160_left := by decide +kernel

private def box30328_15_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram160_run0 0 0 0 7 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram160_right : Option (Grid 12) := box30328_15_gram160_rightRows.map Grid.ofRows
private theorem box30328_15_gram160_right_eq : splitChild? row30328Orientation.signs box30328_15_gram160_run0 0 0 0 7 (102650048262244) true = box30328_15_gram160_right := by decide +kernel

private def box30328_15_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram160_left.bind (run row30328Orientation.signs 20 0x63b886a08073a8538753a372315082305310321053b780738753a672b37053703170725071503120))).map Grid.toRows)
private def box30328_15_gram161_run0 : Option (Grid 12) := box30328_15_gram161_run0Rows.map Grid.ofRows
private theorem box30328_15_gram161_run0_eq : (box30328_15_gram160_left.bind (run row30328Orientation.signs 20 0x63b886a08073a8538753a372315082305310321053b780738753a672b37053703170725071503120)) = box30328_15_gram161_run0 := by decide +kernel

private theorem box30328_15_gram161_run : box30328_15_gram160_left.bind (run row30328Orientation.signs 20 0x63b886a08073a8538753a372315082305310321053b780738753a672b37053703170725071503120) = box30328_15_gram161_run0 :=
  box30328_15_gram161_run0_eq

private def box30328_15_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram161_run0 0 0 5 7 (-195884585957332) false).map Grid.toRows)
private def box30328_15_gram161_left : Option (Grid 12) := box30328_15_gram161_leftRows.map Grid.ofRows
private theorem box30328_15_gram161_left_eq : splitChild? row30328Orientation.signs box30328_15_gram161_run0 0 0 5 7 (-195884585957332) false = box30328_15_gram161_left := by decide +kernel

private def box30328_15_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram161_run0 0 0 5 7 (-195884585957332) true).map Grid.toRows)
private def box30328_15_gram161_right : Option (Grid 12) := box30328_15_gram161_rightRows.map Grid.ofRows
private theorem box30328_15_gram161_right_eq : splitChild? row30328Orientation.signs box30328_15_gram161_run0 0 0 5 7 (-195884585957332) true = box30328_15_gram161_right := by decide +kernel

private def box30328_15_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram161_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_15_gram162_run0 : Option (Grid 12) := box30328_15_gram162_run0Rows.map Grid.ofRows
private theorem box30328_15_gram162_run0_eq : (box30328_15_gram161_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_15_gram162_run0 := by decide +kernel

private theorem box30328_15_gram162_run : box30328_15_gram161_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_15_gram162_run0 :=
  box30328_15_gram162_run0_eq

def box30328_15_gram162 : Tree 12 := .close 1 0x7150
private theorem box30328_15_gram162_checked : box30328_15_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram161_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram162_run (by decide +kernel)

private def box30328_15_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram161_right.bind (run row30328Orientation.signs 32 0x7086807676b58765658380736073865353826372876260528732853265325310321063b882b672b565838653825365b2637286a0b2a072a032a0a370317072b5a0b571a5b0a5ba7580738753a2535370))).map Grid.toRows)
private def box30328_15_gram163_run0 : Option (Grid 12) := box30328_15_gram163_run0Rows.map Grid.ofRows
private theorem box30328_15_gram163_run0_eq : (box30328_15_gram161_right.bind (run row30328Orientation.signs 32 0x7086807676b58765658380736073865353826372876260528732853265325310321063b882b672b565838653825365b2637286a0b2a072a032a0a370317072b5a0b571a5b0a5ba7580738753a2535370)) = box30328_15_gram163_run0 := by decide +kernel

private def box30328_15_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram163_run0.bind (run row30328Orientation.signs 8 0x7086807676b587656583807360738653))).map Grid.toRows)
private def box30328_15_gram163_run32 : Option (Grid 12) := box30328_15_gram163_run32Rows.map Grid.ofRows
private theorem box30328_15_gram163_run32_eq : (box30328_15_gram163_run0.bind (run row30328Orientation.signs 8 0x7086807676b587656583807360738653)) = box30328_15_gram163_run32 := by decide +kernel

private theorem box30328_15_gram163_run : box30328_15_gram161_right.bind (run row30328Orientation.signs 40 0x7086807676b58765658380736073865353826372876260528732853265325310321063b882b672b565838653825365b2637286a0b2a072a032a0a370317072b5a0b571a5b0a5ba7580738753a2535370) = box30328_15_gram163_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x7086807676b58765658380736073865353826372876260528732853265325310321063b882b672b565838653825365b2637286a0b2a072a032a0a370317072b5a0b571a5b0a5ba7580738753a2535370 box30328_15_gram163_run0_eq (box30328_15_gram163_run32_eq)

def box30328_15_gram163 : Tree 12 := .close 40 0x7086807676b58765658380736073865353826372876260528732853265325310321063b882b672b565838653825365b2637286a0b2a072a032a0a370317072b5a0b571a5b0a5ba7580738753a2535370
private theorem box30328_15_gram163_checked : box30328_15_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram161_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram163_run (by decide +kernel)

def box30328_15_gram161 : Tree 12 := .split 20 0x63b886a08073a8538753a372315082305310321053b780738753a672b37053703170725071503120 5 7 (-195884585957332) box30328_15_gram162 box30328_15_gram163
private theorem box30328_15_gram161_checked : box30328_15_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram160_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram161_run box30328_15_gram161_left_eq box30328_15_gram161_right_eq box30328_15_gram162_checked box30328_15_gram163_checked

private def box30328_15_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram160_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_15_gram164_run0 : Option (Grid 12) := box30328_15_gram164_run0Rows.map Grid.ofRows
private theorem box30328_15_gram164_run0_eq : (box30328_15_gram160_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_15_gram164_run0 := by decide +kernel

private theorem box30328_15_gram164_run : box30328_15_gram160_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_15_gram164_run0 :=
  box30328_15_gram164_run0_eq

def box30328_15_gram164 : Tree 12 := .close 1 0x7150
private theorem box30328_15_gram164_checked : box30328_15_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram160_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram164_run (by decide +kernel)

def box30328_15_gram160 : Tree 12 := .split 17 0x32a0a372605265b032a0a37272b571a5b2a032a0a0b5b0a56072b052a051b3a02150 0 7 (102650048262244) box30328_15_gram161 box30328_15_gram164
private theorem box30328_15_gram160_checked : box30328_15_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram159_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram160_run box30328_15_gram160_left_eq box30328_15_gram160_right_eq box30328_15_gram161_checked box30328_15_gram164_checked

private def box30328_15_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram159_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_15_gram165_run0 : Option (Grid 12) := box30328_15_gram165_run0Rows.map Grid.ofRows
private theorem box30328_15_gram165_run0_eq : (box30328_15_gram159_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_15_gram165_run0 := by decide +kernel

private theorem box30328_15_gram165_run : box30328_15_gram159_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_15_gram165_run0 :=
  box30328_15_gram165_run0_eq

def box30328_15_gram165 : Tree 12 := .close 1 0x7150
private theorem box30328_15_gram165_checked : box30328_15_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram159_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram165_run (by decide +kernel)

def box30328_15_gram159 : Tree 12 := .split 16 0xb052a051a1b0b2a0a370a0b5b0a5b052b271a051a8b571a5ba75a17272507150 0 5 (148913746987458) box30328_15_gram160 box30328_15_gram165
private theorem box30328_15_gram159_checked : box30328_15_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram158_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram159_run box30328_15_gram159_left_eq box30328_15_gram159_right_eq box30328_15_gram160_checked box30328_15_gram165_checked

private def box30328_15_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram158_right.bind (run row30328Orientation.signs 21 0x72b571a5a051a1b0b2a0a370a0b5b052a051a1b0b2a0b0a5a051a1b0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram166_run0 : Option (Grid 12) := box30328_15_gram166_run0Rows.map Grid.ofRows
private theorem box30328_15_gram166_run0_eq : (box30328_15_gram158_right.bind (run row30328Orientation.signs 21 0x72b571a5a051a1b0b2a0a370a0b5b052a051a1b0b2a0b0a5a051a1b0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_15_gram166_run0 := by decide +kernel

private theorem box30328_15_gram166_run : box30328_15_gram158_right.bind (run row30328Orientation.signs 21 0x72b571a5a051a1b0b2a0a370a0b5b052a051a1b0b2a0b0a5a051a1b0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_15_gram166_run0 :=
  box30328_15_gram166_run0_eq

private def box30328_15_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram166_run0 0 0 0 5 (148913746987458) false).map Grid.toRows)
private def box30328_15_gram166_left : Option (Grid 12) := box30328_15_gram166_leftRows.map Grid.ofRows
private theorem box30328_15_gram166_left_eq : splitChild? row30328Orientation.signs box30328_15_gram166_run0 0 0 0 5 (148913746987458) false = box30328_15_gram166_left := by decide +kernel

private def box30328_15_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram166_run0 0 0 0 5 (148913746987458) true).map Grid.toRows)
private def box30328_15_gram166_right : Option (Grid 12) := box30328_15_gram166_rightRows.map Grid.ofRows
private theorem box30328_15_gram166_right_eq : splitChild? row30328Orientation.signs box30328_15_gram166_run0 0 0 0 5 (148913746987458) true = box30328_15_gram166_right := by decide +kernel

private def box30328_15_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram166_left.bind (run row30328Orientation.signs 13 0x317271b0b3a072a032a03120a0b5b0a5a372b052a05132a02150))).map Grid.toRows)
private def box30328_15_gram167_run0 : Option (Grid 12) := box30328_15_gram167_run0Rows.map Grid.ofRows
private theorem box30328_15_gram167_run0_eq : (box30328_15_gram166_left.bind (run row30328Orientation.signs 13 0x317271b0b3a072a032a03120a0b5b0a5a372b052a05132a02150)) = box30328_15_gram167_run0 := by decide +kernel

private theorem box30328_15_gram167_run : box30328_15_gram166_left.bind (run row30328Orientation.signs 13 0x317271b0b3a072a032a03120a0b5b0a5a372b052a05132a02150) = box30328_15_gram167_run0 :=
  box30328_15_gram167_run0_eq

private def box30328_15_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram167_run0 0 0 0 7 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram167_left : Option (Grid 12) := box30328_15_gram167_leftRows.map Grid.ofRows
private theorem box30328_15_gram167_left_eq : splitChild? row30328Orientation.signs box30328_15_gram167_run0 0 0 0 7 (102650048262244) false = box30328_15_gram167_left := by decide +kernel

private def box30328_15_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram167_run0 0 0 0 7 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram167_right : Option (Grid 12) := box30328_15_gram167_rightRows.map Grid.ofRows
private theorem box30328_15_gram167_right_eq : splitChild? row30328Orientation.signs box30328_15_gram167_run0 0 0 0 7 (102650048262244) true = box30328_15_gram167_right := by decide +kernel

private def box30328_15_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram167_left.bind (run row30328Orientation.signs 32 0x70636352605263b8658386536572637265b072a08670321063b853b731b787b3867380738753a253a372637271b065a072a0a670b3705310321053b7a0726072b07171b072a0b3703170))).map Grid.toRows)
private def box30328_15_gram168_run0 : Option (Grid 12) := box30328_15_gram168_run0Rows.map Grid.ofRows
private theorem box30328_15_gram168_run0_eq : (box30328_15_gram167_left.bind (run row30328Orientation.signs 32 0x70636352605263b8658386536572637265b072a08670321063b853b731b787b3867380738753a253a372637271b065a072a0a670b3705310321053b7a0726072b07171b072a0b3703170)) = box30328_15_gram168_run0 := by decide +kernel

private def box30328_15_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram168_run0.bind (run row30328Orientation.signs 5 0x70636352605263b86583))).map Grid.toRows)
private def box30328_15_gram168_run32 : Option (Grid 12) := box30328_15_gram168_run32Rows.map Grid.ofRows
private theorem box30328_15_gram168_run32_eq : (box30328_15_gram168_run0.bind (run row30328Orientation.signs 5 0x70636352605263b86583)) = box30328_15_gram168_run32 := by decide +kernel

private theorem box30328_15_gram168_run : box30328_15_gram167_left.bind (run row30328Orientation.signs 37 0x70636352605263b8658386536572637265b072a08670321063b853b731b787b3867380738753a253a372637271b065a072a0a670b3705310321053b7a0726072b07171b072a0b3703170) = box30328_15_gram168_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x70636352605263b8658386536572637265b072a08670321063b853b731b787b3867380738753a253a372637271b065a072a0a670b3705310321053b7a0726072b07171b072a0b3703170 box30328_15_gram168_run0_eq (box30328_15_gram168_run32_eq)

def box30328_15_gram168 : Tree 12 := .close 37 0x70636352605263b8658386536572637265b072a08670321063b853b731b787b3867380738753a253a372637271b065a072a0a670b3705310321053b7a0726072b07171b072a0b3703170
private theorem box30328_15_gram168_checked : box30328_15_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram167_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram168_run (by decide +kernel)

private def box30328_15_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram167_right.bind (run row30328Orientation.signs 25 0x852082b6807386728762873272a082b686a0a853a2538253a672a37260728230a8b753b78073875353103210b37031707230))).map Grid.toRows)
private def box30328_15_gram169_run0 : Option (Grid 12) := box30328_15_gram169_run0Rows.map Grid.ofRows
private theorem box30328_15_gram169_run0_eq : (box30328_15_gram167_right.bind (run row30328Orientation.signs 25 0x852082b6807386728762873272a082b686a0a853a2538253a672a37260728230a8b753b78073875353103210b37031707230)) = box30328_15_gram169_run0 := by decide +kernel

private theorem box30328_15_gram169_run : box30328_15_gram167_right.bind (run row30328Orientation.signs 25 0x852082b6807386728762873272a082b686a0a853a2538253a672a37260728230a8b753b78073875353103210b37031707230) = box30328_15_gram169_run0 :=
  box30328_15_gram169_run0_eq

def box30328_15_gram169 : Tree 12 := .close 25 0x852082b6807386728762873272a082b686a0a853a2538253a672a37260728230a8b753b78073875353103210b37031707230
private theorem box30328_15_gram169_checked : box30328_15_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram167_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram169_run (by decide +kernel)

def box30328_15_gram167 : Tree 12 := .split 13 0x317271b0b3a072a032a03120a0b5b0a5a372b052a05132a02150 0 7 (102650048262244) box30328_15_gram168 box30328_15_gram169
private theorem box30328_15_gram167_checked : box30328_15_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram166_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram167_run box30328_15_gram167_left_eq box30328_15_gram167_right_eq box30328_15_gram168_checked box30328_15_gram169_checked

private def box30328_15_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram166_right.bind (run row30328Orientation.signs 18 0x3172b05272a032a0a372a051a1b071b0b3a0b2a032a0a0b5b0a5a372b05272a032a02150))).map Grid.toRows)
private def box30328_15_gram170_run0 : Option (Grid 12) := box30328_15_gram170_run0Rows.map Grid.ofRows
private theorem box30328_15_gram170_run0_eq : (box30328_15_gram166_right.bind (run row30328Orientation.signs 18 0x3172b05272a032a0a372a051a1b071b0b3a0b2a032a0a0b5b0a5a372b05272a032a02150)) = box30328_15_gram170_run0 := by decide +kernel

private theorem box30328_15_gram170_run : box30328_15_gram166_right.bind (run row30328Orientation.signs 18 0x3172b05272a032a0a372a051a1b071b0b3a0b2a032a0a0b5b0a5a372b05272a032a02150) = box30328_15_gram170_run0 :=
  box30328_15_gram170_run0_eq

private def box30328_15_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram170_run0 0 0 0 7 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram170_left : Option (Grid 12) := box30328_15_gram170_leftRows.map Grid.ofRows
private theorem box30328_15_gram170_left_eq : splitChild? row30328Orientation.signs box30328_15_gram170_run0 0 0 0 7 (102650048262244) false = box30328_15_gram170_left := by decide +kernel

private def box30328_15_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram170_run0 0 0 0 7 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram170_right : Option (Grid 12) := box30328_15_gram170_rightRows.map Grid.ofRows
private theorem box30328_15_gram170_right_eq : splitChild? row30328Orientation.signs box30328_15_gram170_run0 0 0 0 7 (102650048262244) true = box30328_15_gram170_right := by decide +kernel

private def box30328_15_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram170_left.bind (run row30328Orientation.signs 32 0x652060b86587b0a580738762b05280528732b271a05172a032a08670873082b680b6a2538253a372a172607272a032a08670827380738753a253a3726072a0515310321053b731b7a0b5a17271b072a0b3703170))).map Grid.toRows)
private def box30328_15_gram171_run0 : Option (Grid 12) := box30328_15_gram171_run0Rows.map Grid.ofRows
private theorem box30328_15_gram171_run0_eq : (box30328_15_gram170_left.bind (run row30328Orientation.signs 32 0x652060b86587b0a580738762b05280528732b271a05172a032a08670873082b680b6a2538253a372a172607272a032a08670827380738753a253a3726072a0515310321053b731b7a0b5a17271b072a0b3703170)) = box30328_15_gram171_run0 := by decide +kernel

private def box30328_15_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram171_run0.bind (run row30328Orientation.signs 10 0x652060b86587b0a580738762b05280528732b271))).map Grid.toRows)
private def box30328_15_gram171_run32 : Option (Grid 12) := box30328_15_gram171_run32Rows.map Grid.ofRows
private theorem box30328_15_gram171_run32_eq : (box30328_15_gram171_run0.bind (run row30328Orientation.signs 10 0x652060b86587b0a580738762b05280528732b271)) = box30328_15_gram171_run32 := by decide +kernel

private theorem box30328_15_gram171_run : box30328_15_gram170_left.bind (run row30328Orientation.signs 42 0x652060b86587b0a580738762b05280528732b271a05172a032a08670873082b680b6a2538253a372a172607272a032a08670827380738753a253a3726072a0515310321053b731b7a0b5a17271b072a0b3703170) = box30328_15_gram171_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x652060b86587b0a580738762b05280528732b271a05172a032a08670873082b680b6a2538253a372a172607272a032a08670827380738753a253a3726072a0515310321053b731b7a0b5a17271b072a0b3703170 box30328_15_gram171_run0_eq (box30328_15_gram171_run32_eq)

def box30328_15_gram171 : Tree 12 := .close 42 0x652060b86587b0a580738762b05280528732b271a05172a032a08670873082b680b6a2538253a372a172607272a032a08670827380738753a253a3726072a0515310321053b731b7a0b5a17271b072a0b3703170
private theorem box30328_15_gram171_checked : box30328_15_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram170_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram171_run (by decide +kernel)

private def box30328_15_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram170_right.bind (run row30328Orientation.signs 29 0x852082b680738672876280528732873082b680b686a08073a85387538253a372823053103210a8b753b780738753a6726072b370537031707230))).map Grid.toRows)
private def box30328_15_gram172_run0 : Option (Grid 12) := box30328_15_gram172_run0Rows.map Grid.ofRows
private theorem box30328_15_gram172_run0_eq : (box30328_15_gram170_right.bind (run row30328Orientation.signs 29 0x852082b680738672876280528732873082b680b686a08073a85387538253a372823053103210a8b753b780738753a6726072b370537031707230)) = box30328_15_gram172_run0 := by decide +kernel

private theorem box30328_15_gram172_run : box30328_15_gram170_right.bind (run row30328Orientation.signs 29 0x852082b680738672876280528732873082b680b686a08073a85387538253a372823053103210a8b753b780738753a6726072b370537031707230) = box30328_15_gram172_run0 :=
  box30328_15_gram172_run0_eq

def box30328_15_gram172 : Tree 12 := .close 29 0x852082b680738672876280528732873082b680b686a08073a85387538253a372823053103210a8b753b780738753a6726072b370537031707230
private theorem box30328_15_gram172_checked : box30328_15_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram170_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram172_run (by decide +kernel)

def box30328_15_gram170 : Tree 12 := .split 18 0x3172b05272a032a0a372a051a1b071b0b3a0b2a032a0a0b5b0a5a372b05272a032a02150 0 7 (102650048262244) box30328_15_gram171 box30328_15_gram172
private theorem box30328_15_gram170_checked : box30328_15_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram166_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram170_run box30328_15_gram170_left_eq box30328_15_gram170_right_eq box30328_15_gram171_checked box30328_15_gram172_checked

def box30328_15_gram166 : Tree 12 := .split 21 0x72b571a5a051a1b0b2a0a370a0b5b052a051a1b0b2a0b0a5a051a1b0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (148913746987458) box30328_15_gram167 box30328_15_gram170
private theorem box30328_15_gram166_checked : box30328_15_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram158_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram166_run box30328_15_gram166_left_eq box30328_15_gram166_right_eq box30328_15_gram167_checked box30328_15_gram170_checked

def box30328_15_gram158 : Tree 12 := .split 1 0x7230 5 7 (-185025801520688) box30328_15_gram159 box30328_15_gram166
private theorem box30328_15_gram158_checked : box30328_15_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram148_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram158_run box30328_15_gram158_left_eq box30328_15_gram158_right_eq box30328_15_gram159_checked box30328_15_gram166_checked

def box30328_15_gram148 : Tree 12 := .split 3 0xb052a0512150 0 7 (91084123580941) box30328_15_gram149 box30328_15_gram158
theorem box30328_15_gram148_checked : box30328_15_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram118_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram148_run box30328_15_gram148_left_eq box30328_15_gram148_right_eq box30328_15_gram149_checked box30328_15_gram158_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
