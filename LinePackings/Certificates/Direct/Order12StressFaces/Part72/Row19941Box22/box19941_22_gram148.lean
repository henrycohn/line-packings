module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

/-! # Gram checks for row 19941 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_22_gram148_run : box19941_22_gram147_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram147_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram147_left

private def box19941_22_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram147_left 0 0 1 11 (93948630028776) false).map Grid.toRows)
private def box19941_22_gram148_left : Option (Grid 12) := box19941_22_gram148_leftRows.map Grid.ofRows
private theorem box19941_22_gram148_left_eq : splitChild? row19941Orientation.signs box19941_22_gram147_left 0 0 1 11 (93948630028776) false = box19941_22_gram148_left := by decide +kernel

private def box19941_22_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram147_left 0 0 1 11 (93948630028776) true).map Grid.toRows)
private def box19941_22_gram148_right : Option (Grid 12) := box19941_22_gram148_rightRows.map Grid.ofRows
private theorem box19941_22_gram148_right_eq : splitChild? row19941Orientation.signs box19941_22_gram147_left 0 0 1 11 (93948630028776) true = box19941_22_gram148_right := by decide +kernel

private def box19941_22_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram148_left.bind (run row19941Orientation.signs 4 0xb652b251b731b031))).map Grid.toRows)
private def box19941_22_gram149_run0 : Option (Grid 12) := box19941_22_gram149_run0Rows.map Grid.ofRows
private theorem box19941_22_gram149_run0_eq : (box19941_22_gram148_left.bind (run row19941Orientation.signs 4 0xb652b251b731b031)) = box19941_22_gram149_run0 := by decide +kernel

private theorem box19941_22_gram149_run : box19941_22_gram148_left.bind (run row19941Orientation.signs 4 0xb652b251b731b031) = box19941_22_gram149_run0 :=
  box19941_22_gram149_run0_eq

private def box19941_22_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram149_run0 0 0 4 11 (48313523612990) false).map Grid.toRows)
private def box19941_22_gram149_left : Option (Grid 12) := box19941_22_gram149_leftRows.map Grid.ofRows
private theorem box19941_22_gram149_left_eq : splitChild? row19941Orientation.signs box19941_22_gram149_run0 0 0 4 11 (48313523612990) false = box19941_22_gram149_left := by decide +kernel

private def box19941_22_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram149_run0 0 0 4 11 (48313523612990) true).map Grid.toRows)
private def box19941_22_gram149_right : Option (Grid 12) := box19941_22_gram149_rightRows.map Grid.ofRows
private theorem box19941_22_gram149_right_eq : splitChild? row19941Orientation.signs box19941_22_gram149_run0 0 0 4 11 (48313523612990) true = box19941_22_gram149_right := by decide +kernel

private def box19941_22_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram149_left.bind (run row19941Orientation.signs 2 0xa1b443b1))).map Grid.toRows)
private def box19941_22_gram150_run0 : Option (Grid 12) := box19941_22_gram150_run0Rows.map Grid.ofRows
private theorem box19941_22_gram150_run0_eq : (box19941_22_gram149_left.bind (run row19941Orientation.signs 2 0xa1b443b1)) = box19941_22_gram150_run0 := by decide +kernel

private theorem box19941_22_gram150_run : box19941_22_gram149_left.bind (run row19941Orientation.signs 2 0xa1b443b1) = box19941_22_gram150_run0 :=
  box19941_22_gram150_run0_eq

private def box19941_22_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram150_run0 0 0 3 11 (-132758170736719) false).map Grid.toRows)
private def box19941_22_gram150_left : Option (Grid 12) := box19941_22_gram150_leftRows.map Grid.ofRows
private theorem box19941_22_gram150_left_eq : splitChild? row19941Orientation.signs box19941_22_gram150_run0 0 0 3 11 (-132758170736719) false = box19941_22_gram150_left := by decide +kernel

private def box19941_22_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram150_run0 0 0 3 11 (-132758170736719) true).map Grid.toRows)
private def box19941_22_gram150_right : Option (Grid 12) := box19941_22_gram150_rightRows.map Grid.ofRows
private theorem box19941_22_gram150_right_eq : splitChild? row19941Orientation.signs box19941_22_gram150_run0 0 0 3 11 (-132758170736719) true = box19941_22_gram150_right := by decide +kernel

private def box19941_22_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram150_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_22_gram151_run0 : Option (Grid 12) := box19941_22_gram151_run0Rows.map Grid.ofRows
private theorem box19941_22_gram151_run0_eq : (box19941_22_gram150_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_22_gram151_run0 := by decide +kernel

private theorem box19941_22_gram151_run : box19941_22_gram150_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_22_gram151_run0 :=
  box19941_22_gram151_run0_eq

def box19941_22_gram151 : Tree 12 := .close 1 0xb031
private theorem box19941_22_gram151_checked : box19941_22_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram150_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram151_run (by decide +kernel)

private def box19941_22_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram150_right.bind (run row19941Orientation.signs 11 0x65716120605250b18173b0737081403143ba87b381b3))).map Grid.toRows)
private def box19941_22_gram152_run0 : Option (Grid 12) := box19941_22_gram152_run0Rows.map Grid.ofRows
private theorem box19941_22_gram152_run0_eq : (box19941_22_gram150_right.bind (run row19941Orientation.signs 11 0x65716120605250b18173b0737081403143ba87b381b3)) = box19941_22_gram152_run0 := by decide +kernel

private theorem box19941_22_gram152_run : box19941_22_gram150_right.bind (run row19941Orientation.signs 11 0x65716120605250b18173b0737081403143ba87b381b3) = box19941_22_gram152_run0 :=
  box19941_22_gram152_run0_eq

private def box19941_22_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram152_run0 0 0 1 11 (82539853424829) false).map Grid.toRows)
private def box19941_22_gram152_left : Option (Grid 12) := box19941_22_gram152_leftRows.map Grid.ofRows
private theorem box19941_22_gram152_left_eq : splitChild? row19941Orientation.signs box19941_22_gram152_run0 0 0 1 11 (82539853424829) false = box19941_22_gram152_left := by decide +kernel

private def box19941_22_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram152_run0 0 0 1 11 (82539853424829) true).map Grid.toRows)
private def box19941_22_gram152_right : Option (Grid 12) := box19941_22_gram152_rightRows.map Grid.ofRows
private theorem box19941_22_gram152_right_eq : splitChild? row19941Orientation.signs box19941_22_gram152_run0 0 0 1 11 (82539853424829) true = box19941_22_gram152_right := by decide +kernel

private def box19941_22_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram152_left.bind (run row19941Orientation.signs 13 0x605250b16320b0736052653250b170816320a2b5a5b4b051b731))).map Grid.toRows)
private def box19941_22_gram153_run0 : Option (Grid 12) := box19941_22_gram153_run0Rows.map Grid.ofRows
private theorem box19941_22_gram153_run0_eq : (box19941_22_gram152_left.bind (run row19941Orientation.signs 13 0x605250b16320b0736052653250b170816320a2b5a5b4b051b731)) = box19941_22_gram153_run0 := by decide +kernel

private theorem box19941_22_gram153_run : box19941_22_gram152_left.bind (run row19941Orientation.signs 13 0x605250b16320b0736052653250b170816320a2b5a5b4b051b731) = box19941_22_gram153_run0 :=
  box19941_22_gram153_run0_eq

private def box19941_22_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram153_run0 0 0 4 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram153_left : Option (Grid 12) := box19941_22_gram153_leftRows.map Grid.ofRows
private theorem box19941_22_gram153_left_eq : splitChild? row19941Orientation.signs box19941_22_gram153_run0 0 0 4 11 (36904747009044) false = box19941_22_gram153_left := by decide +kernel

private def box19941_22_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram153_run0 0 0 4 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram153_right : Option (Grid 12) := box19941_22_gram153_rightRows.map Grid.ofRows
private theorem box19941_22_gram153_right_eq : splitChild? row19941Orientation.signs box19941_22_gram153_run0 0 0 4 11 (36904747009044) true = box19941_22_gram153_right := by decide +kernel

private def box19941_22_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram153_left.bind (run row19941Orientation.signs 32 0x9084906292b18490b980b940b26560b491849084906260529231503184b064b0b68021303210b6a760b4869493849184b0a380a3215360526532b671b25153419041a0315031403184b064b0a63021306320321043bab6a760b49184a8b3a0b3b7a380a3b0732153a0436052a34153415041403184b02130321043bab6a770b4a8b3b7a374a32153b671a6714351a051a34153414031612074ba43baa5b4a3b4a1b454b143b1))).map Grid.toRows)
private def box19941_22_gram154_run0 : Option (Grid 12) := box19941_22_gram154_run0Rows.map Grid.ofRows
private theorem box19941_22_gram154_run0_eq : (box19941_22_gram153_left.bind (run row19941Orientation.signs 32 0x9084906292b18490b980b940b26560b491849084906260529231503184b064b0b68021303210b6a760b4869493849184b0a380a3215360526532b671b25153419041a0315031403184b064b0a63021306320321043bab6a760b49184a8b3a0b3b7a380a3b0732153a0436052a34153415041403184b02130321043bab6a770b4a8b3b7a374a32153b671a6714351a051a34153414031612074ba43baa5b4a3b4a1b454b143b1)) = box19941_22_gram154_run0 := by decide +kernel

private def box19941_22_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram154_run0.bind (run row19941Orientation.signs 32 0x9084906292b18490b980b940b26560b491849084906260529231503184b064b0b68021303210b6a760b4869493849184b0a380a3215360526532b671b25153419041a0315031403184b064b0a63021306320321043bab6a760b49184a8b3a0b3b7a380a3b073))).map Grid.toRows)
private def box19941_22_gram154_run32 : Option (Grid 12) := box19941_22_gram154_run32Rows.map Grid.ofRows
private theorem box19941_22_gram154_run32_eq : (box19941_22_gram154_run0.bind (run row19941Orientation.signs 32 0x9084906292b18490b980b940b26560b491849084906260529231503184b064b0b68021303210b6a760b4869493849184b0a380a3215360526532b671b25153419041a0315031403184b064b0a63021306320321043bab6a760b49184a8b3a0b3b7a380a3b073)) = box19941_22_gram154_run32 := by decide +kernel

private def box19941_22_gram154_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram154_run32.bind (run row19941Orientation.signs 19 0x9084906292b18490b980b940b26560b491849084906260529231503184b064b0b68021303210))).map Grid.toRows)
private def box19941_22_gram154_run64 : Option (Grid 12) := box19941_22_gram154_run64Rows.map Grid.ofRows
private theorem box19941_22_gram154_run64_eq : (box19941_22_gram154_run32.bind (run row19941Orientation.signs 19 0x9084906292b18490b980b940b26560b491849084906260529231503184b064b0b68021303210)) = box19941_22_gram154_run64 := by decide +kernel

private theorem box19941_22_gram154_run : box19941_22_gram153_left.bind (run row19941Orientation.signs 83 0x9084906292b18490b980b940b26560b491849084906260529231503184b064b0b68021303210b6a760b4869493849184b0a380a3215360526532b671b25153419041a0315031403184b064b0a63021306320321043bab6a760b49184a8b3a0b3b7a380a3b0732153a0436052a34153415041403184b02130321043bab6a770b4a8b3b7a374a32153b671a6714351a051a34153414031612074ba43baa5b4a3b4a1b454b143b1) = box19941_22_gram154_run64 :=
  run_from_eq row19941Orientation.signs 32 51 0x9084906292b18490b980b940b26560b491849084906260529231503184b064b0b68021303210b6a760b4869493849184b0a380a3215360526532b671b25153419041a0315031403184b064b0a63021306320321043bab6a760b49184a8b3a0b3b7a380a3b0732153a0436052a34153415041403184b02130321043bab6a770b4a8b3b7a374a32153b671a6714351a051a34153414031612074ba43baa5b4a3b4a1b454b143b1 box19941_22_gram154_run0_eq (run_from_eq row19941Orientation.signs 32 19 0x9084906292b18490b980b940b26560b491849084906260529231503184b064b0b68021303210b6a760b4869493849184b0a380a3215360526532b671b25153419041a0315031403184b064b0a63021306320321043bab6a760b49184a8b3a0b3b7a380a3b073 box19941_22_gram154_run32_eq (box19941_22_gram154_run64_eq))

def box19941_22_gram154 : Tree 12 := .close 83 0x9084906292b18490b980b940b26560b491849084906260529231503184b064b0b68021303210b6a760b4869493849184b0a380a3215360526532b671b25153419041a0315031403184b064b0a63021306320321043bab6a760b49184a8b3a0b3b7a380a3b0732153a0436052a34153415041403184b02130321043bab6a770b4a8b3b7a374a32153b671a6714351a051a34153414031612074ba43baa5b4a3b4a1b454b143b1
private theorem box19941_22_gram154_checked : box19941_22_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram153_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram154_run (by decide +kernel)

private def box19941_22_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram153_right.bind (run row19941Orientation.signs 20 0x612060b4403184b043bab6a7a8b3a253a632a341a253b671a6714351a051a3416120a5b4a1b454b1))).map Grid.toRows)
private def box19941_22_gram155_run0 : Option (Grid 12) := box19941_22_gram155_run0Rows.map Grid.ofRows
private theorem box19941_22_gram155_run0_eq : (box19941_22_gram153_right.bind (run row19941Orientation.signs 20 0x612060b4403184b043bab6a7a8b3a253a632a341a253b671a6714351a051a3416120a5b4a1b454b1)) = box19941_22_gram155_run0 := by decide +kernel

private theorem box19941_22_gram155_run : box19941_22_gram153_right.bind (run row19941Orientation.signs 20 0x612060b4403184b043bab6a7a8b3a253a632a341a253b671a6714351a051a3416120a5b4a1b454b1) = box19941_22_gram155_run0 :=
  box19941_22_gram155_run0_eq

private def box19941_22_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram155_run0 0 0 3 11 (-124762176986694) false).map Grid.toRows)
private def box19941_22_gram155_left : Option (Grid 12) := box19941_22_gram155_leftRows.map Grid.ofRows
private theorem box19941_22_gram155_left_eq : splitChild? row19941Orientation.signs box19941_22_gram155_run0 0 0 3 11 (-124762176986694) false = box19941_22_gram155_left := by decide +kernel

private def box19941_22_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram155_run0 0 0 3 11 (-124762176986694) true).map Grid.toRows)
private def box19941_22_gram155_right : Option (Grid 12) := box19941_22_gram155_rightRows.map Grid.ofRows
private theorem box19941_22_gram155_right_eq : splitChild? row19941Orientation.signs box19941_22_gram155_run0 0 0 3 11 (-124762176986694) true = box19941_22_gram155_right := by decide +kernel

private def box19941_22_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram155_left.bind (run row19941Orientation.signs 32 0x8490841040988094908480a39062927197617261a0519031403184b0618043ba61b4a0b460b486949184a8b380a371838173605250b19781b671a341403184b064b0612043bab6a7a0b460b49184a8b387b381b380a3b073a632a3b143b1a0b170b1b671b731b031))).map Grid.toRows)
private def box19941_22_gram156_run0 : Option (Grid 12) := box19941_22_gram156_run0Rows.map Grid.ofRows
private theorem box19941_22_gram156_run0_eq : (box19941_22_gram155_left.bind (run row19941Orientation.signs 32 0x8490841040988094908480a39062927197617261a0519031403184b0618043ba61b4a0b460b486949184a8b380a371838173605250b19781b671a341403184b064b0612043bab6a7a0b460b49184a8b387b381b380a3b073a632a3b143b1a0b170b1b671b731b031)) = box19941_22_gram156_run0 := by decide +kernel

private def box19941_22_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram156_run0.bind (run row19941Orientation.signs 20 0x8490841040988094908480a39062927197617261a0519031403184b0618043ba61b4a0b460b48694))).map Grid.toRows)
private def box19941_22_gram156_run32 : Option (Grid 12) := box19941_22_gram156_run32Rows.map Grid.ofRows
private theorem box19941_22_gram156_run32_eq : (box19941_22_gram156_run0.bind (run row19941Orientation.signs 20 0x8490841040988094908480a39062927197617261a0519031403184b0618043ba61b4a0b460b48694)) = box19941_22_gram156_run32 := by decide +kernel

private theorem box19941_22_gram156_run : box19941_22_gram155_left.bind (run row19941Orientation.signs 52 0x8490841040988094908480a39062927197617261a0519031403184b0618043ba61b4a0b460b486949184a8b380a371838173605250b19781b671a341403184b064b0612043bab6a7a0b460b49184a8b387b381b380a3b073a632a3b143b1a0b170b1b671b731b031) = box19941_22_gram156_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x8490841040988094908480a39062927197617261a0519031403184b0618043ba61b4a0b460b486949184a8b380a371838173605250b19781b671a341403184b064b0612043bab6a7a0b460b49184a8b387b381b380a3b073a632a3b143b1a0b170b1b671b731b031 box19941_22_gram156_run0_eq (box19941_22_gram156_run32_eq)

def box19941_22_gram156 : Tree 12 := .close 52 0x8490841040988094908480a39062927197617261a0519031403184b0618043ba61b4a0b460b486949184a8b380a371838173605250b19781b671a341403184b064b0612043bab6a7a0b460b49184a8b387b381b380a3b073a632a3b143b1a0b170b1b671b731b031
private theorem box19941_22_gram156_checked : box19941_22_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram155_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram156_run (by decide +kernel)

private def box19941_22_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram155_right.bind (run row19941Orientation.signs 32 0x809480a3906284b092a0928660b486949084a964a0b3a263b051a05184b064b063b0b630b054506263519041b680618060b48694918480a3a25384b064b0b680b6a790768694a0b382a380a3b051a05184b064b0b680a630a0b35062b05160b45062b68060b4869464b0b680b6a7869484b064b0a630b6a760b480a3605250b19781b671a05164b0a630632061203210a0b460b471838173b0732153605250b1b67153414031612043ba60b49184a8b387b381b370b3b073))).map Grid.toRows)
private def box19941_22_gram157_run0 : Option (Grid 12) := box19941_22_gram157_run0Rows.map Grid.ofRows
private theorem box19941_22_gram157_run0_eq : (box19941_22_gram155_right.bind (run row19941Orientation.signs 32 0x809480a3906284b092a0928660b486949084a964a0b3a263b051a05184b064b063b0b630b054506263519041b680618060b48694918480a3a25384b064b0b680b6a790768694a0b382a380a3b051a05184b064b0b680a630a0b35062b05160b45062b68060b4869464b0b680b6a7869484b064b0a630b6a760b480a3605250b19781b671a05164b0a630632061203210a0b460b471838173b0732153605250b1b67153414031612043ba60b49184a8b387b381b370b3b073)) = box19941_22_gram157_run0 := by decide +kernel

private def box19941_22_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram157_run0.bind (run row19941Orientation.signs 32 0x809480a3906284b092a0928660b486949084a964a0b3a263b051a05184b064b063b0b630b054506263519041b680618060b48694918480a3a25384b064b0b680b6a790768694a0b382a380a3b051a05184b064b0b680a630a0b35062b05160b45062b68060b4869464b0b680b6a7869484b064b0a630b6a7))).map Grid.toRows)
private def box19941_22_gram157_run32 : Option (Grid 12) := box19941_22_gram157_run32Rows.map Grid.ofRows
private theorem box19941_22_gram157_run32_eq : (box19941_22_gram157_run0.bind (run row19941Orientation.signs 32 0x809480a3906284b092a0928660b486949084a964a0b3a263b051a05184b064b063b0b630b054506263519041b680618060b48694918480a3a25384b064b0b680b6a790768694a0b382a380a3b051a05184b064b0b680a630a0b35062b05160b45062b68060b4869464b0b680b6a7869484b064b0a630b6a7)) = box19941_22_gram157_run32 := by decide +kernel

private def box19941_22_gram157_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram157_run32.bind (run row19941Orientation.signs 28 0x809480a3906284b092a0928660b486949084a964a0b3a263b051a05184b064b063b0b630b054506263519041b680618060b48694918480a3))).map Grid.toRows)
private def box19941_22_gram157_run64 : Option (Grid 12) := box19941_22_gram157_run64Rows.map Grid.ofRows
private theorem box19941_22_gram157_run64_eq : (box19941_22_gram157_run32.bind (run row19941Orientation.signs 28 0x809480a3906284b092a0928660b486949084a964a0b3a263b051a05184b064b063b0b630b054506263519041b680618060b48694918480a3)) = box19941_22_gram157_run64 := by decide +kernel

private theorem box19941_22_gram157_run : box19941_22_gram155_right.bind (run row19941Orientation.signs 92 0x809480a3906284b092a0928660b486949084a964a0b3a263b051a05184b064b063b0b630b054506263519041b680618060b48694918480a3a25384b064b0b680b6a790768694a0b382a380a3b051a05184b064b0b680a630a0b35062b05160b45062b68060b4869464b0b680b6a7869484b064b0a630b6a760b480a3605250b19781b671a05164b0a630632061203210a0b460b471838173b0732153605250b1b67153414031612043ba60b49184a8b387b381b370b3b073) = box19941_22_gram157_run64 :=
  run_from_eq row19941Orientation.signs 32 60 0x809480a3906284b092a0928660b486949084a964a0b3a263b051a05184b064b063b0b630b054506263519041b680618060b48694918480a3a25384b064b0b680b6a790768694a0b382a380a3b051a05184b064b0b680a630a0b35062b05160b45062b68060b4869464b0b680b6a7869484b064b0a630b6a760b480a3605250b19781b671a05164b0a630632061203210a0b460b471838173b0732153605250b1b67153414031612043ba60b49184a8b387b381b370b3b073 box19941_22_gram157_run0_eq (run_from_eq row19941Orientation.signs 32 28 0x809480a3906284b092a0928660b486949084a964a0b3a263b051a05184b064b063b0b630b054506263519041b680618060b48694918480a3a25384b064b0b680b6a790768694a0b382a380a3b051a05184b064b0b680a630a0b35062b05160b45062b68060b4869464b0b680b6a7869484b064b0a630b6a7 box19941_22_gram157_run32_eq (box19941_22_gram157_run64_eq))

def box19941_22_gram157 : Tree 12 := .close 92 0x809480a3906284b092a0928660b486949084a964a0b3a263b051a05184b064b063b0b630b054506263519041b680618060b48694918480a3a25384b064b0b680b6a790768694a0b382a380a3b051a05184b064b0b680a630a0b35062b05160b45062b68060b4869464b0b680b6a7869484b064b0a630b6a760b480a3605250b19781b671a05164b0a630632061203210a0b460b471838173b0732153605250b1b67153414031612043ba60b49184a8b387b381b370b3b073
private theorem box19941_22_gram157_checked : box19941_22_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram155_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram157_run (by decide +kernel)

def box19941_22_gram155 : Tree 12 := .split 20 0x612060b4403184b043bab6a7a8b3a253a632a341a253b671a6714351a051a3416120a5b4a1b454b1 3 11 (-124762176986694) box19941_22_gram156 box19941_22_gram157
private theorem box19941_22_gram155_checked : box19941_22_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram153_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram155_run box19941_22_gram155_left_eq box19941_22_gram155_right_eq box19941_22_gram156_checked box19941_22_gram157_checked

def box19941_22_gram153 : Tree 12 := .split 13 0x605250b16320b0736052653250b170816320a2b5a5b4b051b731 4 11 (36904747009044) box19941_22_gram154 box19941_22_gram155
private theorem box19941_22_gram153_checked : box19941_22_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram152_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram153_run box19941_22_gram153_left_eq box19941_22_gram153_right_eq box19941_22_gram154_checked box19941_22_gram155_checked

private def box19941_22_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram152_right.bind (run row19941Orientation.signs 32 0x8094906292b1b980b940b26560b49062b671927197619041618061b460b486949184978184b064b0b6a7918480a37183a031403184b0a630632043ba63a7a8b3a1b387a36052653250b1a051a34163b8a5b4a1b4a1b381b3a0b3b073a04354b1a3b143b1b671b251b731b031))).map Grid.toRows)
private def box19941_22_gram158_run0 : Option (Grid 12) := box19941_22_gram158_run0Rows.map Grid.ofRows
private theorem box19941_22_gram158_run0_eq : (box19941_22_gram152_right.bind (run row19941Orientation.signs 32 0x8094906292b1b980b940b26560b49062b671927197619041618061b460b486949184978184b064b0b6a7918480a37183a031403184b0a630632043ba63a7a8b3a1b387a36052653250b1a051a34163b8a5b4a1b4a1b381b3a0b3b073a04354b1a3b143b1b671b251b731b031)) = box19941_22_gram158_run0 := by decide +kernel

private def box19941_22_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram158_run0.bind (run row19941Orientation.signs 22 0x8094906292b1b980b940b26560b49062b671927197619041618061b460b486949184978184b064b0b6a79184))).map Grid.toRows)
private def box19941_22_gram158_run32 : Option (Grid 12) := box19941_22_gram158_run32Rows.map Grid.ofRows
private theorem box19941_22_gram158_run32_eq : (box19941_22_gram158_run0.bind (run row19941Orientation.signs 22 0x8094906292b1b980b940b26560b49062b671927197619041618061b460b486949184978184b064b0b6a79184)) = box19941_22_gram158_run32 := by decide +kernel

private theorem box19941_22_gram158_run : box19941_22_gram152_right.bind (run row19941Orientation.signs 54 0x8094906292b1b980b940b26560b49062b671927197619041618061b460b486949184978184b064b0b6a7918480a37183a031403184b0a630632043ba63a7a8b3a1b387a36052653250b1a051a34163b8a5b4a1b4a1b381b3a0b3b073a04354b1a3b143b1b671b251b731b031) = box19941_22_gram158_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x8094906292b1b980b940b26560b49062b671927197619041618061b460b486949184978184b064b0b6a7918480a37183a031403184b0a630632043ba63a7a8b3a1b387a36052653250b1a051a34163b8a5b4a1b4a1b381b3a0b3b073a04354b1a3b143b1b671b251b731b031 box19941_22_gram158_run0_eq (box19941_22_gram158_run32_eq)

def box19941_22_gram158 : Tree 12 := .close 54 0x8094906292b1b980b940b26560b49062b671927197619041618061b460b486949184978184b064b0b6a7918480a37183a031403184b0a630632043ba63a7a8b3a1b387a36052653250b1a051a34163b8a5b4a1b4a1b381b3a0b3b073a04354b1a3b143b1b671b251b731b031
private theorem box19941_22_gram158_checked : box19941_22_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram152_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram158_run (by decide +kernel)

def box19941_22_gram152 : Tree 12 := .split 11 0x65716120605250b18173b0737081403143ba87b381b3 1 11 (82539853424829) box19941_22_gram153 box19941_22_gram158
private theorem box19941_22_gram152_checked : box19941_22_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram150_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram152_run box19941_22_gram152_left_eq box19941_22_gram152_right_eq box19941_22_gram153_checked box19941_22_gram158_checked

def box19941_22_gram150 : Tree 12 := .split 2 0xa1b443b1 3 11 (-132758170736719) box19941_22_gram151 box19941_22_gram152
private theorem box19941_22_gram150_checked : box19941_22_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram149_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram150_run box19941_22_gram150_left_eq box19941_22_gram150_right_eq box19941_22_gram151_checked box19941_22_gram152_checked

private def box19941_22_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram149_right.bind (run row19941Orientation.signs 7 0x708187b381b3b3414351a1b454b1))).map Grid.toRows)
private def box19941_22_gram159_run0 : Option (Grid 12) := box19941_22_gram159_run0Rows.map Grid.ofRows
private theorem box19941_22_gram159_run0_eq : (box19941_22_gram149_right.bind (run row19941Orientation.signs 7 0x708187b381b3b3414351a1b454b1)) = box19941_22_gram159_run0 := by decide +kernel

private theorem box19941_22_gram159_run : box19941_22_gram149_right.bind (run row19941Orientation.signs 7 0x708187b381b3b3414351a1b454b1) = box19941_22_gram159_run0 :=
  box19941_22_gram159_run0_eq

private def box19941_22_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram159_run0 0 0 3 11 (-128615288692052) false).map Grid.toRows)
private def box19941_22_gram159_left : Option (Grid 12) := box19941_22_gram159_leftRows.map Grid.ofRows
private theorem box19941_22_gram159_left_eq : splitChild? row19941Orientation.signs box19941_22_gram159_run0 0 0 3 11 (-128615288692052) false = box19941_22_gram159_left := by decide +kernel

private def box19941_22_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram159_run0 0 0 3 11 (-128615288692052) true).map Grid.toRows)
private def box19941_22_gram159_right : Option (Grid 12) := box19941_22_gram159_rightRows.map Grid.ofRows
private theorem box19941_22_gram159_right_eq : splitChild? row19941Orientation.signs box19941_22_gram159_run0 0 0 3 11 (-128615288692052) true = box19941_22_gram159_right := by decide +kernel

private def box19941_22_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram159_left.bind (run row19941Orientation.signs 32 0x4310409880949062605292b150b1438184b08490b980b26560b48173b0738073b25390626052653292b150b1b671b34190317031403184b064b043b0b980618063b8b6a786a79076b26560b4a6749174a8b387b381b371838173b07380736052653243b150b19781b671b34190317031403164b043b093b8b6a791a4b974a974a67487b381b371838173b073605264b143b150b1b341403174ba87b381b370b3b07365b2a3b143b1b671b731b031))).map Grid.toRows)
private def box19941_22_gram160_run0 : Option (Grid 12) := box19941_22_gram160_run0Rows.map Grid.ofRows
private theorem box19941_22_gram160_run0_eq : (box19941_22_gram159_left.bind (run row19941Orientation.signs 32 0x4310409880949062605292b150b1438184b08490b980b26560b48173b0738073b25390626052653292b150b1b671b34190317031403184b064b043b0b980618063b8b6a786a79076b26560b4a6749174a8b387b381b371838173b07380736052653243b150b19781b671b34190317031403164b043b093b8b6a791a4b974a974a67487b381b371838173b073605264b143b150b1b341403174ba87b381b370b3b07365b2a3b143b1b671b731b031)) = box19941_22_gram160_run0 := by decide +kernel

private def box19941_22_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram160_run0.bind (run row19941Orientation.signs 32 0x4310409880949062605292b150b1438184b08490b980b26560b48173b0738073b25390626052653292b150b1b671b34190317031403184b064b043b0b980618063b8b6a786a79076b26560b4a6749174a8b387b381b371838173b07380736052653243b150b19781b671b3419031))).map Grid.toRows)
private def box19941_22_gram160_run32 : Option (Grid 12) := box19941_22_gram160_run32Rows.map Grid.ofRows
private theorem box19941_22_gram160_run32_eq : (box19941_22_gram160_run0.bind (run row19941Orientation.signs 32 0x4310409880949062605292b150b1438184b08490b980b26560b48173b0738073b25390626052653292b150b1b671b34190317031403184b064b043b0b980618063b8b6a786a79076b26560b4a6749174a8b387b381b371838173b07380736052653243b150b19781b671b3419031)) = box19941_22_gram160_run32 := by decide +kernel

private def box19941_22_gram160_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram160_run32.bind (run row19941Orientation.signs 23 0x4310409880949062605292b150b1438184b08490b980b26560b48173b0738073b25390626052653292b150b1b671))).map Grid.toRows)
private def box19941_22_gram160_run64 : Option (Grid 12) := box19941_22_gram160_run64Rows.map Grid.ofRows
private theorem box19941_22_gram160_run64_eq : (box19941_22_gram160_run32.bind (run row19941Orientation.signs 23 0x4310409880949062605292b150b1438184b08490b980b26560b48173b0738073b25390626052653292b150b1b671)) = box19941_22_gram160_run64 := by decide +kernel

private theorem box19941_22_gram160_run : box19941_22_gram159_left.bind (run row19941Orientation.signs 87 0x4310409880949062605292b150b1438184b08490b980b26560b48173b0738073b25390626052653292b150b1b671b34190317031403184b064b043b0b980618063b8b6a786a79076b26560b4a6749174a8b387b381b371838173b07380736052653243b150b19781b671b34190317031403164b043b093b8b6a791a4b974a974a67487b381b371838173b073605264b143b150b1b341403174ba87b381b370b3b07365b2a3b143b1b671b731b031) = box19941_22_gram160_run64 :=
  run_from_eq row19941Orientation.signs 32 55 0x4310409880949062605292b150b1438184b08490b980b26560b48173b0738073b25390626052653292b150b1b671b34190317031403184b064b043b0b980618063b8b6a786a79076b26560b4a6749174a8b387b381b371838173b07380736052653243b150b19781b671b34190317031403164b043b093b8b6a791a4b974a974a67487b381b371838173b073605264b143b150b1b341403174ba87b381b370b3b07365b2a3b143b1b671b731b031 box19941_22_gram160_run0_eq (run_from_eq row19941Orientation.signs 32 23 0x4310409880949062605292b150b1438184b08490b980b26560b48173b0738073b25390626052653292b150b1b671b34190317031403184b064b043b0b980618063b8b6a786a79076b26560b4a6749174a8b387b381b371838173b07380736052653243b150b19781b671b3419031 box19941_22_gram160_run32_eq (box19941_22_gram160_run64_eq))

def box19941_22_gram160 : Tree 12 := .close 87 0x4310409880949062605292b150b1438184b08490b980b26560b48173b0738073b25390626052653292b150b1b671b34190317031403184b064b043b0b980618063b8b6a786a79076b26560b4a6749174a8b387b381b371838173b07380736052653243b150b19781b671b34190317031403164b043b093b8b6a791a4b974a974a67487b381b371838173b073605264b143b150b1b341403174ba87b381b370b3b07365b2a3b143b1b671b731b031
private theorem box19941_22_gram160_checked : box19941_22_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram159_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram160_run (by decide +kernel)

private def box19941_22_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram159_right.bind (run row19941Orientation.signs 16 0x8173653263206052653250b1657163206120b073605250b1708187b381b3b073))).map Grid.toRows)
private def box19941_22_gram161_run0 : Option (Grid 12) := box19941_22_gram161_run0Rows.map Grid.ofRows
private theorem box19941_22_gram161_run0_eq : (box19941_22_gram159_right.bind (run row19941Orientation.signs 16 0x8173653263206052653250b1657163206120b073605250b1708187b381b3b073)) = box19941_22_gram161_run0 := by decide +kernel

private theorem box19941_22_gram161_run : box19941_22_gram159_right.bind (run row19941Orientation.signs 16 0x8173653263206052653250b1657163206120b073605250b1708187b381b3b073) = box19941_22_gram161_run0 :=
  box19941_22_gram161_run0_eq

private def box19941_22_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram161_run0 0 0 1 11 (82539853424829) false).map Grid.toRows)
private def box19941_22_gram161_left : Option (Grid 12) := box19941_22_gram161_leftRows.map Grid.ofRows
private theorem box19941_22_gram161_left_eq : splitChild? row19941Orientation.signs box19941_22_gram161_run0 0 0 1 11 (82539853424829) false = box19941_22_gram161_left := by decide +kernel

private def box19941_22_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram161_run0 0 0 1 11 (82539853424829) true).map Grid.toRows)
private def box19941_22_gram161_right : Option (Grid 12) := box19941_22_gram161_rightRows.map Grid.ofRows
private theorem box19941_22_gram161_right_eq : splitChild? row19941Orientation.signs box19941_22_gram161_run0 0 0 1 11 (82539853424829) true = box19941_22_gram161_right := by decide +kernel

private def box19941_22_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram161_left.bind (run row19941Orientation.signs 5 0xb652605250b1b251b731))).map Grid.toRows)
private def box19941_22_gram162_run0 : Option (Grid 12) := box19941_22_gram162_run0Rows.map Grid.ofRows
private theorem box19941_22_gram162_run0_eq : (box19941_22_gram161_left.bind (run row19941Orientation.signs 5 0xb652605250b1b251b731)) = box19941_22_gram162_run0 := by decide +kernel

private theorem box19941_22_gram162_run : box19941_22_gram161_left.bind (run row19941Orientation.signs 5 0xb652605250b1b251b731) = box19941_22_gram162_run0 :=
  box19941_22_gram162_run0_eq

private def box19941_22_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram162_run0 0 0 4 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram162_left : Option (Grid 12) := box19941_22_gram162_leftRows.map Grid.ofRows
private theorem box19941_22_gram162_left_eq : splitChild? row19941Orientation.signs box19941_22_gram162_run0 0 0 4 11 (59722300216936) false = box19941_22_gram162_left := by decide +kernel

private def box19941_22_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram162_run0 0 0 4 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram162_right : Option (Grid 12) := box19941_22_gram162_rightRows.map Grid.ofRows
private theorem box19941_22_gram162_right_eq : splitChild? row19941Orientation.signs box19941_22_gram162_run0 0 0 4 11 (59722300216936) true = box19941_22_gram162_right := by decide +kernel

private def box19941_22_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram162_left.bind (run row19941Orientation.signs 10 0xa3b1a05171baa5b4a1b461b464b154b140b1b671))).map Grid.toRows)
private def box19941_22_gram163_run0 : Option (Grid 12) := box19941_22_gram163_run0Rows.map Grid.ofRows
private theorem box19941_22_gram163_run0_eq : (box19941_22_gram162_left.bind (run row19941Orientation.signs 10 0xa3b1a05171baa5b4a1b461b464b154b140b1b671)) = box19941_22_gram163_run0 := by decide +kernel

private theorem box19941_22_gram163_run : box19941_22_gram162_left.bind (run row19941Orientation.signs 10 0xa3b1a05171baa5b4a1b461b464b154b140b1b671) = box19941_22_gram163_run0 :=
  box19941_22_gram163_run0_eq

private def box19941_22_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram163_run0 0 0 3 11 (-122690735964361) false).map Grid.toRows)
private def box19941_22_gram163_left : Option (Grid 12) := box19941_22_gram163_leftRows.map Grid.ofRows
private theorem box19941_22_gram163_left_eq : splitChild? row19941Orientation.signs box19941_22_gram163_run0 0 0 3 11 (-122690735964361) false = box19941_22_gram163_left := by decide +kernel

private def box19941_22_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram163_run0 0 0 3 11 (-122690735964361) true).map Grid.toRows)
private def box19941_22_gram163_right : Option (Grid 12) := box19941_22_gram163_rightRows.map Grid.ofRows
private theorem box19941_22_gram163_right_eq : splitChild? row19941Orientation.signs box19941_22_gram163_run0 0 0 3 11 (-122690735964361) true = box19941_22_gram163_right := by decide +kernel

private def box19941_22_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram163_left.bind (run row19941Orientation.signs 32 0x80949062927197617261618061b460b486949184b67184b064b06120b6a760b48073605250b140b19781b6717031a630612071baa0b460b487b381b3b07364b1a3b1b671b731b031))).map Grid.toRows)
private def box19941_22_gram164_run0 : Option (Grid 12) := box19941_22_gram164_run0Rows.map Grid.ofRows
private theorem box19941_22_gram164_run0_eq : (box19941_22_gram163_left.bind (run row19941Orientation.signs 32 0x80949062927197617261618061b460b486949184b67184b064b06120b6a760b48073605250b140b19781b6717031a630612071baa0b460b487b381b3b07364b1a3b1b671b731b031)) = box19941_22_gram164_run0 := by decide +kernel

private def box19941_22_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram164_run0.bind (run row19941Orientation.signs 4 0x8094906292719761))).map Grid.toRows)
private def box19941_22_gram164_run32 : Option (Grid 12) := box19941_22_gram164_run32Rows.map Grid.ofRows
private theorem box19941_22_gram164_run32_eq : (box19941_22_gram164_run0.bind (run row19941Orientation.signs 4 0x8094906292719761)) = box19941_22_gram164_run32 := by decide +kernel

private theorem box19941_22_gram164_run : box19941_22_gram163_left.bind (run row19941Orientation.signs 36 0x80949062927197617261618061b460b486949184b67184b064b06120b6a760b48073605250b140b19781b6717031a630612071baa0b460b487b381b3b07364b1a3b1b671b731b031) = box19941_22_gram164_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x80949062927197617261618061b460b486949184b67184b064b06120b6a760b48073605250b140b19781b6717031a630612071baa0b460b487b381b3b07364b1a3b1b671b731b031 box19941_22_gram164_run0_eq (box19941_22_gram164_run32_eq)

def box19941_22_gram164 : Tree 12 := .close 36 0x80949062927197617261618061b460b486949184b67184b064b06120b6a760b48073605250b140b19781b6717031a630612071baa0b460b487b381b3b07364b1a3b1b671b731b031
private theorem box19941_22_gram164_checked : box19941_22_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram163_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram164_run (by decide +kernel)

private def box19941_22_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram163_right.bind (run row19941Orientation.signs 16 0xb6a761b46532b671a6306320612060b4605264b150b140b1b671612060b4b073))).map Grid.toRows)
private def box19941_22_gram165_run0 : Option (Grid 12) := box19941_22_gram165_run0Rows.map Grid.ofRows
private theorem box19941_22_gram165_run0_eq : (box19941_22_gram163_right.bind (run row19941Orientation.signs 16 0xb6a761b46532b671a6306320612060b4605264b150b140b1b671612060b4b073)) = box19941_22_gram165_run0 := by decide +kernel

private theorem box19941_22_gram165_run : box19941_22_gram163_right.bind (run row19941Orientation.signs 16 0xb6a761b46532b671a6306320612060b4605264b150b140b1b671612060b4b073) = box19941_22_gram165_run0 :=
  box19941_22_gram165_run0_eq

private def box19941_22_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram165_run0 0 0 1 11 (76835465122856) false).map Grid.toRows)
private def box19941_22_gram165_left : Option (Grid 12) := box19941_22_gram165_leftRows.map Grid.ofRows
private theorem box19941_22_gram165_left_eq : splitChild? row19941Orientation.signs box19941_22_gram165_run0 0 0 1 11 (76835465122856) false = box19941_22_gram165_left := by decide +kernel

private def box19941_22_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram165_run0 0 0 1 11 (76835465122856) true).map Grid.toRows)
private def box19941_22_gram165_right : Option (Grid 12) := box19941_22_gram165_rightRows.map Grid.ofRows
private theorem box19941_22_gram165_right_eq : splitChild? row19941Orientation.signs box19941_22_gram165_run0 0 0 1 11 (76835465122856) true = box19941_22_gram165_right := by decide +kernel

private def box19941_22_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram165_left.bind (run row19941Orientation.signs 10 0x6540652060b4605264b154b150b140b1b051b031))).map Grid.toRows)
private def box19941_22_gram166_run0 : Option (Grid 12) := box19941_22_gram166_run0Rows.map Grid.ofRows
private theorem box19941_22_gram166_run0_eq : (box19941_22_gram165_left.bind (run row19941Orientation.signs 10 0x6540652060b4605264b154b150b140b1b051b031)) = box19941_22_gram166_run0 := by decide +kernel

private theorem box19941_22_gram166_run : box19941_22_gram165_left.bind (run row19941Orientation.signs 10 0x6540652060b4605264b154b150b140b1b051b031) = box19941_22_gram166_run0 :=
  box19941_22_gram166_run0_eq

def box19941_22_gram166 : Tree 12 := .close 10 0x6540652060b4605264b154b150b140b1b051b031
private theorem box19941_22_gram166_checked : box19941_22_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram165_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram166_run (by decide +kernel)

private def box19941_22_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram165_right.bind (run row19941Orientation.signs 27 0x8094906292719761726184b0618061b460b486949184817380739781b671703184b064b0612071ba60b487b381b340b1b671b051b731))).map Grid.toRows)
private def box19941_22_gram167_run0 : Option (Grid 12) := box19941_22_gram167_run0Rows.map Grid.ofRows
private theorem box19941_22_gram167_run0_eq : (box19941_22_gram165_right.bind (run row19941Orientation.signs 27 0x8094906292719761726184b0618061b460b486949184817380739781b671703184b064b0612071ba60b487b381b340b1b671b051b731)) = box19941_22_gram167_run0 := by decide +kernel

private theorem box19941_22_gram167_run : box19941_22_gram165_right.bind (run row19941Orientation.signs 27 0x8094906292719761726184b0618061b460b486949184817380739781b671703184b064b0612071ba60b487b381b340b1b671b051b731) = box19941_22_gram167_run0 :=
  box19941_22_gram167_run0_eq

def box19941_22_gram167 : Tree 12 := .close 27 0x8094906292719761726184b0618061b460b486949184817380739781b671703184b064b0612071ba60b487b381b340b1b671b051b731
private theorem box19941_22_gram167_checked : box19941_22_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram165_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram167_run (by decide +kernel)

def box19941_22_gram165 : Tree 12 := .split 16 0xb6a761b46532b671a6306320612060b4605264b150b140b1b671612060b4b073 1 11 (76835465122856) box19941_22_gram166 box19941_22_gram167
private theorem box19941_22_gram165_checked : box19941_22_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram163_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram165_run box19941_22_gram165_left_eq box19941_22_gram165_right_eq box19941_22_gram166_checked box19941_22_gram167_checked

def box19941_22_gram163 : Tree 12 := .split 10 0xa3b1a05171baa5b4a1b461b464b154b140b1b671 3 11 (-122690735964361) box19941_22_gram164 box19941_22_gram165
private theorem box19941_22_gram163_checked : box19941_22_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram162_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram163_run box19941_22_gram163_left_eq box19941_22_gram163_right_eq box19941_22_gram164_checked box19941_22_gram165_checked

private def box19941_22_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram162_right.bind (run row19941Orientation.signs 32 0xb6a1a671b630613060a761b4a0b4b654b054b06350626532a6b164b1b6a163b061b460b4b654b05450626152653264b1b6a1637061b460b4b6546152653264b1b6716370b6a761b460b4a6536152653264b1b671b7416370612074bab6a761b460b464b1a3b1b671a671a051b7417031612074ba71baa5b4a1b454b140b1))).map Grid.toRows)
private def box19941_22_gram168_run0 : Option (Grid 12) := box19941_22_gram168_run0Rows.map Grid.ofRows
private theorem box19941_22_gram168_run0_eq : (box19941_22_gram162_right.bind (run row19941Orientation.signs 32 0xb6a1a671b630613060a761b4a0b4b654b054b06350626532a6b164b1b6a163b061b460b4b654b05450626152653264b1b6a1637061b460b4b6546152653264b1b6716370b6a761b460b4a6536152653264b1b671b7416370612074bab6a761b460b464b1a3b1b671a671a051b7417031612074ba71baa5b4a1b454b140b1)) = box19941_22_gram168_run0 := by decide +kernel

private def box19941_22_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram168_run0.bind (run row19941Orientation.signs 31 0xb6a1a671b630613060a761b4a0b4b654b054b06350626532a6b164b1b6a163b061b460b4b654b05450626152653264b1b6a1637061b460b4b65461526532))).map Grid.toRows)
private def box19941_22_gram168_run32 : Option (Grid 12) := box19941_22_gram168_run32Rows.map Grid.ofRows
private theorem box19941_22_gram168_run32_eq : (box19941_22_gram168_run0.bind (run row19941Orientation.signs 31 0xb6a1a671b630613060a761b4a0b4b654b054b06350626532a6b164b1b6a163b061b460b4b654b05450626152653264b1b6a1637061b460b4b65461526532)) = box19941_22_gram168_run32 := by decide +kernel

private theorem box19941_22_gram168_run : box19941_22_gram162_right.bind (run row19941Orientation.signs 63 0xb6a1a671b630613060a761b4a0b4b654b054b06350626532a6b164b1b6a163b061b460b4b654b05450626152653264b1b6a1637061b460b4b6546152653264b1b6716370b6a761b460b4a6536152653264b1b671b7416370612074bab6a761b460b464b1a3b1b671a671a051b7417031612074ba71baa5b4a1b454b140b1) = box19941_22_gram168_run32 :=
  run_from_eq row19941Orientation.signs 32 31 0xb6a1a671b630613060a761b4a0b4b654b054b06350626532a6b164b1b6a163b061b460b4b654b05450626152653264b1b6a1637061b460b4b6546152653264b1b6716370b6a761b460b4a6536152653264b1b671b7416370612074bab6a761b460b464b1a3b1b671a671a051b7417031612074ba71baa5b4a1b454b140b1 box19941_22_gram168_run0_eq (box19941_22_gram168_run32_eq)

def box19941_22_gram168 : Tree 12 := .close 63 0xb6a1a671b630613060a761b4a0b4b654b054b06350626532a6b164b1b6a163b061b460b4b654b05450626152653264b1b6a1637061b460b4b6546152653264b1b6716370b6a761b460b4a6536152653264b1b671b7416370612074bab6a761b460b464b1a3b1b671a671a051b7417031612074ba71baa5b4a1b454b140b1
private theorem box19941_22_gram168_checked : box19941_22_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram162_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram168_run (by decide +kernel)

def box19941_22_gram162 : Tree 12 := .split 5 0xb652605250b1b251b731 4 11 (59722300216936) box19941_22_gram163 box19941_22_gram168
private theorem box19941_22_gram162_checked : box19941_22_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram161_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram162_run box19941_22_gram162_left_eq box19941_22_gram162_right_eq box19941_22_gram163_checked box19941_22_gram168_checked

private def box19941_22_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram161_right.bind (run row19941Orientation.signs 32 0x9084906292b160814081804184b086908490b98061804098b26561b460b4917481739062605292b150b186919081b6719761904184b064b0b9806180b6a79076b26561b460b48694a6749174718381738073653240b19781b671903184b064b06180b6a786a79184b974a674a8b387b381b370b37183b0738073b671b34184b064b06320612074bab6a787b381b380b370b3a6536052a5b1a3b143b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_22_gram169_run0 : Option (Grid 12) := box19941_22_gram169_run0Rows.map Grid.ofRows
private theorem box19941_22_gram169_run0_eq : (box19941_22_gram161_right.bind (run row19941Orientation.signs 32 0x9084906292b160814081804184b086908490b98061804098b26561b460b4917481739062605292b150b186919081b6719761904184b064b0b9806180b6a79076b26561b460b48694a6749174718381738073653240b19781b671903184b064b06180b6a786a79184b974a674a8b387b381b370b37183b0738073b671b34184b064b06320612074bab6a787b381b380b370b3a6536052a5b1a3b143b150b140b1b671b251b731b031)) = box19941_22_gram169_run0 := by decide +kernel

private def box19941_22_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram169_run0.bind (run row19941Orientation.signs 32 0x9084906292b160814081804184b086908490b98061804098b26561b460b4917481739062605292b150b186919081b6719761904184b064b0b9806180b6a79076b26561b460b48694a6749174718381738073653240b19781b671903184b064b06180b6a786a79184))).map Grid.toRows)
private def box19941_22_gram169_run32 : Option (Grid 12) := box19941_22_gram169_run32Rows.map Grid.ofRows
private theorem box19941_22_gram169_run32_eq : (box19941_22_gram169_run0.bind (run row19941Orientation.signs 32 0x9084906292b160814081804184b086908490b98061804098b26561b460b4917481739062605292b150b186919081b6719761904184b064b0b9806180b6a79076b26561b460b48694a6749174718381738073653240b19781b671903184b064b06180b6a786a79184)) = box19941_22_gram169_run32 := by decide +kernel

private def box19941_22_gram169_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram169_run32.bind (run row19941Orientation.signs 20 0x9084906292b160814081804184b086908490b98061804098b26561b460b4917481739062605292b1))).map Grid.toRows)
private def box19941_22_gram169_run64 : Option (Grid 12) := box19941_22_gram169_run64Rows.map Grid.ofRows
private theorem box19941_22_gram169_run64_eq : (box19941_22_gram169_run32.bind (run row19941Orientation.signs 20 0x9084906292b160814081804184b086908490b98061804098b26561b460b4917481739062605292b1)) = box19941_22_gram169_run64 := by decide +kernel

private theorem box19941_22_gram169_run : box19941_22_gram161_right.bind (run row19941Orientation.signs 84 0x9084906292b160814081804184b086908490b98061804098b26561b460b4917481739062605292b150b186919081b6719761904184b064b0b9806180b6a79076b26561b460b48694a6749174718381738073653240b19781b671903184b064b06180b6a786a79184b974a674a8b387b381b370b37183b0738073b671b34184b064b06320612074bab6a787b381b380b370b3a6536052a5b1a3b143b150b140b1b671b251b731b031) = box19941_22_gram169_run64 :=
  run_from_eq row19941Orientation.signs 32 52 0x9084906292b160814081804184b086908490b98061804098b26561b460b4917481739062605292b150b186919081b6719761904184b064b0b9806180b6a79076b26561b460b48694a6749174718381738073653240b19781b671903184b064b06180b6a786a79184b974a674a8b387b381b370b37183b0738073b671b34184b064b06320612074bab6a787b381b380b370b3a6536052a5b1a3b143b150b140b1b671b251b731b031 box19941_22_gram169_run0_eq (run_from_eq row19941Orientation.signs 32 20 0x9084906292b160814081804184b086908490b98061804098b26561b460b4917481739062605292b150b186919081b6719761904184b064b0b9806180b6a79076b26561b460b48694a6749174718381738073653240b19781b671903184b064b06180b6a786a79184 box19941_22_gram169_run32_eq (box19941_22_gram169_run64_eq))

def box19941_22_gram169 : Tree 12 := .close 84 0x9084906292b160814081804184b086908490b98061804098b26561b460b4917481739062605292b150b186919081b6719761904184b064b0b9806180b6a79076b26561b460b48694a6749174718381738073653240b19781b671903184b064b06180b6a786a79184b974a674a8b387b381b370b37183b0738073b671b34184b064b06320612074bab6a787b381b380b370b3a6536052a5b1a3b143b150b140b1b671b251b731b031
private theorem box19941_22_gram169_checked : box19941_22_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram161_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram169_run (by decide +kernel)

def box19941_22_gram161 : Tree 12 := .split 16 0x8173653263206052653250b1657163206120b073605250b1708187b381b3b073 1 11 (82539853424829) box19941_22_gram162 box19941_22_gram169
private theorem box19941_22_gram161_checked : box19941_22_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram159_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram161_run box19941_22_gram161_left_eq box19941_22_gram161_right_eq box19941_22_gram162_checked box19941_22_gram169_checked

def box19941_22_gram159 : Tree 12 := .split 7 0x708187b381b3b3414351a1b454b1 3 11 (-128615288692052) box19941_22_gram160 box19941_22_gram161
private theorem box19941_22_gram159_checked : box19941_22_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram149_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram159_run box19941_22_gram159_left_eq box19941_22_gram159_right_eq box19941_22_gram160_checked box19941_22_gram161_checked

def box19941_22_gram149 : Tree 12 := .split 4 0xb652b251b731b031 4 11 (48313523612990) box19941_22_gram150 box19941_22_gram159
private theorem box19941_22_gram149_checked : box19941_22_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram148_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram149_run box19941_22_gram149_left_eq box19941_22_gram149_right_eq box19941_22_gram150_checked box19941_22_gram159_checked

private def box19941_22_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram148_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_22_gram170_run0 : Option (Grid 12) := box19941_22_gram170_run0Rows.map Grid.ofRows
private theorem box19941_22_gram170_run0_eq : (box19941_22_gram148_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_22_gram170_run0 := by decide +kernel

private theorem box19941_22_gram170_run : box19941_22_gram148_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_22_gram170_run0 :=
  box19941_22_gram170_run0_eq

def box19941_22_gram170 : Tree 12 := .close 1 0xb031
private theorem box19941_22_gram170_checked : box19941_22_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram148_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram170_run (by decide +kernel)

def box19941_22_gram148 : Tree 12 := .split 0 0x0 1 11 (93948630028776) box19941_22_gram149 box19941_22_gram170
theorem box19941_22_gram148_checked : box19941_22_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram147_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram148_run box19941_22_gram148_left_eq box19941_22_gram148_right_eq box19941_22_gram149_checked box19941_22_gram170_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
