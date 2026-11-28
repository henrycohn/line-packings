module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.Bounds

/-! # Gram checks for row 23830 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23830_15_gram28_run : box23830_15_gram6_right.bind (run row23830Orientation.signs 0 0x0) = box23830_15_gram6_right :=
  run_from_zero row23830Orientation.signs 0 box23830_15_gram6_right

private def box23830_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram6_right 0 0 0 5 (177467398948010) false).map Grid.toRows)
private def box23830_15_gram28_left : Option (Grid 12) := box23830_15_gram28_leftRows.map Grid.ofRows
private theorem box23830_15_gram28_left_eq : splitChild? row23830Orientation.signs box23830_15_gram6_right 0 0 0 5 (177467398948010) false = box23830_15_gram28_left := by decide +kernel

private def box23830_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram6_right 0 0 0 5 (177467398948010) true).map Grid.toRows)
private def box23830_15_gram28_right : Option (Grid 12) := box23830_15_gram28_rightRows.map Grid.ofRows
private theorem box23830_15_gram28_right_eq : splitChild? row23830Orientation.signs box23830_15_gram6_right 0 0 0 5 (177467398948010) true = box23830_15_gram28_right := by decide +kernel

private def box23830_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram28_left.bind (run row23830Orientation.signs 16 0x2130321073857532703221303210213032102130321073852130325021505310))).map Grid.toRows)
private def box23830_15_gram29_run0 : Option (Grid 12) := box23830_15_gram29_run0Rows.map Grid.ofRows
private theorem box23830_15_gram29_run0_eq : (box23830_15_gram28_left.bind (run row23830Orientation.signs 16 0x2130321073857532703221303210213032102130321073852130325021505310)) = box23830_15_gram29_run0 := by decide +kernel

private theorem box23830_15_gram29_run : box23830_15_gram28_left.bind (run row23830Orientation.signs 16 0x2130321073857532703221303210213032102130321073852130325021505310) = box23830_15_gram29_run0 :=
  box23830_15_gram29_run0_eq

private def box23830_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram29_run0 0 0 1 11 (103456097360774) false).map Grid.toRows)
private def box23830_15_gram29_left : Option (Grid 12) := box23830_15_gram29_leftRows.map Grid.ofRows
private theorem box23830_15_gram29_left_eq : splitChild? row23830Orientation.signs box23830_15_gram29_run0 0 0 1 11 (103456097360774) false = box23830_15_gram29_left := by decide +kernel

private def box23830_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram29_run0 0 0 1 11 (103456097360774) true).map Grid.toRows)
private def box23830_15_gram29_right : Option (Grid 12) := box23830_15_gram29_rightRows.map Grid.ofRows
private theorem box23830_15_gram29_right_eq : splitChild? row23830Orientation.signs box23830_15_gram29_run0 0 0 1 11 (103456097360774) true = box23830_15_gram29_right := by decide +kernel

private def box23830_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram29_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_15_gram30_run0 : Option (Grid 12) := box23830_15_gram30_run0Rows.map Grid.ofRows
private theorem box23830_15_gram30_run0_eq : (box23830_15_gram29_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_15_gram30_run0 := by decide +kernel

private theorem box23830_15_gram30_run : box23830_15_gram29_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_15_gram30_run0 :=
  box23830_15_gram30_run0_eq

private def box23830_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram30_run0 0 0 0 5 (172095489164438) false).map Grid.toRows)
private def box23830_15_gram30_left : Option (Grid 12) := box23830_15_gram30_leftRows.map Grid.ofRows
private theorem box23830_15_gram30_left_eq : splitChild? row23830Orientation.signs box23830_15_gram30_run0 0 0 0 5 (172095489164438) false = box23830_15_gram30_left := by decide +kernel

private def box23830_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram30_run0 0 0 0 5 (172095489164438) true).map Grid.toRows)
private def box23830_15_gram30_right : Option (Grid 12) := box23830_15_gram30_rightRows.map Grid.ofRows
private theorem box23830_15_gram30_right_eq : splitChild? row23830Orientation.signs box23830_15_gram30_run0 0 0 0 5 (172095489164438) true = box23830_15_gram30_right := by decide +kernel

private def box23830_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram30_left.bind (run row23830Orientation.signs 7 0x3251532032512130532032102150))).map Grid.toRows)
private def box23830_15_gram31_run0 : Option (Grid 12) := box23830_15_gram31_run0Rows.map Grid.ofRows
private theorem box23830_15_gram31_run0_eq : (box23830_15_gram30_left.bind (run row23830Orientation.signs 7 0x3251532032512130532032102150)) = box23830_15_gram31_run0 := by decide +kernel

private theorem box23830_15_gram31_run : box23830_15_gram30_left.bind (run row23830Orientation.signs 7 0x3251532032512130532032102150) = box23830_15_gram31_run0 :=
  box23830_15_gram31_run0_eq

def box23830_15_gram31 : Tree 12 := .close 7 0x3251532032512130532032102150
private theorem box23830_15_gram31_checked : box23830_15_gram31.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram31_run (by decide +kernel)

private def box23830_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram30_right.bind (run row23830Orientation.signs 28 0xa3727052b732753271322130712032107385a243a3727532b2514251b3217321213071203210738521303210a39475324351405121505310))).map Grid.toRows)
private def box23830_15_gram32_run0 : Option (Grid 12) := box23830_15_gram32_run0Rows.map Grid.ofRows
private theorem box23830_15_gram32_run0_eq : (box23830_15_gram30_right.bind (run row23830Orientation.signs 28 0xa3727052b732753271322130712032107385a243a3727532b2514251b3217321213071203210738521303210a39475324351405121505310)) = box23830_15_gram32_run0 := by decide +kernel

private theorem box23830_15_gram32_run : box23830_15_gram30_right.bind (run row23830Orientation.signs 28 0xa3727052b732753271322130712032107385a243a3727532b2514251b3217321213071203210738521303210a39475324351405121505310) = box23830_15_gram32_run0 :=
  box23830_15_gram32_run0_eq

private def box23830_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram32_run0 0 0 1 11 (98200402688833) false).map Grid.toRows)
private def box23830_15_gram32_left : Option (Grid 12) := box23830_15_gram32_leftRows.map Grid.ofRows
private theorem box23830_15_gram32_left_eq : splitChild? row23830Orientation.signs box23830_15_gram32_run0 0 0 1 11 (98200402688833) false = box23830_15_gram32_left := by decide +kernel

private def box23830_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram32_run0 0 0 1 11 (98200402688833) true).map Grid.toRows)
private def box23830_15_gram32_right : Option (Grid 12) := box23830_15_gram32_rightRows.map Grid.ofRows
private theorem box23830_15_gram32_right_eq : splitChild? row23830Orientation.signs box23830_15_gram32_run0 0 0 1 11 (98200402688833) true = box23830_15_gram32_right := by decide +kernel

private def box23830_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram32_left.bind (run row23830Orientation.signs 32 0x90646072765270427532703276a194b064b0a1b061b0b6a064a0b690ba60ba4074a971a997b873b8a1b7a0b7a1b4b7a497a4a094904365b261b2604294b064b091b0b6a064a0b690ba60a960ba40a940a0b7a0b4b7a490436072765294b0b690ba60ba4076a4a043904365b2a372a07294b064b0b690742098b3a2439043a3727432435142514051b32194b0a24354b142b1b781b251b051))).map Grid.toRows)
private def box23830_15_gram33_run0 : Option (Grid 12) := box23830_15_gram33_run0Rows.map Grid.ofRows
private theorem box23830_15_gram33_run0_eq : (box23830_15_gram32_left.bind (run row23830Orientation.signs 32 0x90646072765270427532703276a194b064b0a1b061b0b6a064a0b690ba60ba4074a971a997b873b8a1b7a0b7a1b4b7a497a4a094904365b261b2604294b064b091b0b6a064a0b690ba60a960ba40a940a0b7a0b4b7a490436072765294b0b690ba60ba4076a4a043904365b2a372a07294b064b0b690742098b3a2439043a3727432435142514051b32194b0a24354b142b1b781b251b051)) = box23830_15_gram33_run0 := by decide +kernel

private def box23830_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram33_run0.bind (run row23830Orientation.signs 32 0x90646072765270427532703276a194b064b0a1b061b0b6a064a0b690ba60ba4074a971a997b873b8a1b7a0b7a1b4b7a497a4a094904365b261b2604294b064b091b0b6a064a0b690ba60a960ba40a940a0b7a0b4b7a49043))).map Grid.toRows)
private def box23830_15_gram33_run32 : Option (Grid 12) := box23830_15_gram33_run32Rows.map Grid.ofRows
private theorem box23830_15_gram33_run32_eq : (box23830_15_gram33_run0.bind (run row23830Orientation.signs 32 0x90646072765270427532703276a194b064b0a1b061b0b6a064a0b690ba60ba4074a971a997b873b8a1b7a0b7a1b4b7a497a4a094904365b261b2604294b064b091b0b6a064a0b690ba60a960ba40a940a0b7a0b4b7a49043)) = box23830_15_gram33_run32 := by decide +kernel

private def box23830_15_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram33_run32.bind (run row23830Orientation.signs 12 0x90646072765270427532703276a194b064b0a1b061b0b6a0))).map Grid.toRows)
private def box23830_15_gram33_run64 : Option (Grid 12) := box23830_15_gram33_run64Rows.map Grid.ofRows
private theorem box23830_15_gram33_run64_eq : (box23830_15_gram33_run32.bind (run row23830Orientation.signs 12 0x90646072765270427532703276a194b064b0a1b061b0b6a0)) = box23830_15_gram33_run64 := by decide +kernel

private theorem box23830_15_gram33_run : box23830_15_gram32_left.bind (run row23830Orientation.signs 76 0x90646072765270427532703276a194b064b0a1b061b0b6a064a0b690ba60ba4074a971a997b873b8a1b7a0b7a1b4b7a497a4a094904365b261b2604294b064b091b0b6a064a0b690ba60a960ba40a940a0b7a0b4b7a490436072765294b0b690ba60ba4076a4a043904365b2a372a07294b064b0b690742098b3a2439043a3727432435142514051b32194b0a24354b142b1b781b251b051) = box23830_15_gram33_run64 :=
  run_from_eq row23830Orientation.signs 32 44 0x90646072765270427532703276a194b064b0a1b061b0b6a064a0b690ba60ba4074a971a997b873b8a1b7a0b7a1b4b7a497a4a094904365b261b2604294b064b091b0b6a064a0b690ba60a960ba40a940a0b7a0b4b7a490436072765294b0b690ba60ba4076a4a043904365b2a372a07294b064b0b690742098b3a2439043a3727432435142514051b32194b0a24354b142b1b781b251b051 box23830_15_gram33_run0_eq (run_from_eq row23830Orientation.signs 32 12 0x90646072765270427532703276a194b064b0a1b061b0b6a064a0b690ba60ba4074a971a997b873b8a1b7a0b7a1b4b7a497a4a094904365b261b2604294b064b091b0b6a064a0b690ba60a960ba40a940a0b7a0b4b7a49043 box23830_15_gram33_run32_eq (box23830_15_gram33_run64_eq))

def box23830_15_gram33 : Tree 12 := .close 76 0x90646072765270427532703276a194b064b0a1b061b0b6a064a0b690ba60ba4074a971a997b873b8a1b7a0b7a1b4b7a497a4a094904365b261b2604294b064b091b0b6a064a0b690ba60a960ba40a940a0b7a0b4b7a490436072765294b0b690ba60ba4076a4a043904365b2a372a07294b064b0b690742098b3a2439043a3727432435142514051b32194b0a24354b142b1b781b251b051
private theorem box23830_15_gram33_checked : box23830_15_gram33.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram33_run (by decide +kernel)

private def box23830_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram32_right.bind (run row23830Orientation.signs 32 0x60a4a072a2b164b0b690a296a1b4a0b4604264a0ba60ba40a9409240a0439043a372a07294b064b0b690a243904360b2a372435142514051b690a24354b142b1b251b051))).map Grid.toRows)
private def box23830_15_gram34_run0 : Option (Grid 12) := box23830_15_gram34_run0Rows.map Grid.ofRows
private theorem box23830_15_gram34_run0_eq : (box23830_15_gram32_right.bind (run row23830Orientation.signs 32 0x60a4a072a2b164b0b690a296a1b4a0b4604264a0ba60ba40a9409240a0439043a372a07294b064b0b690a243904360b2a372435142514051b690a24354b142b1b251b051)) = box23830_15_gram34_run0 := by decide +kernel

private def box23830_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram34_run0.bind (run row23830Orientation.signs 2 0x60a4a072))).map Grid.toRows)
private def box23830_15_gram34_run32 : Option (Grid 12) := box23830_15_gram34_run32Rows.map Grid.ofRows
private theorem box23830_15_gram34_run32_eq : (box23830_15_gram34_run0.bind (run row23830Orientation.signs 2 0x60a4a072)) = box23830_15_gram34_run32 := by decide +kernel

private theorem box23830_15_gram34_run : box23830_15_gram32_right.bind (run row23830Orientation.signs 34 0x60a4a072a2b164b0b690a296a1b4a0b4604264a0ba60ba40a9409240a0439043a372a07294b064b0b690a243904360b2a372435142514051b690a24354b142b1b251b051) = box23830_15_gram34_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0x60a4a072a2b164b0b690a296a1b4a0b4604264a0ba60ba40a9409240a0439043a372a07294b064b0b690a243904360b2a372435142514051b690a24354b142b1b251b051 box23830_15_gram34_run0_eq (box23830_15_gram34_run32_eq)

def box23830_15_gram34 : Tree 12 := .close 34 0x60a4a072a2b164b0b690a296a1b4a0b4604264a0ba60ba40a9409240a0439043a372a07294b064b0b690a243904360b2a372435142514051b690a24354b142b1b251b051
private theorem box23830_15_gram34_checked : box23830_15_gram34.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram34_run (by decide +kernel)

def box23830_15_gram32 : Tree 12 := .split 28 0xa3727052b732753271322130712032107385a243a3727532b2514251b3217321213071203210738521303210a39475324351405121505310 1 11 (98200402688833) box23830_15_gram33 box23830_15_gram34
private theorem box23830_15_gram32_checked : box23830_15_gram32.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram32_run box23830_15_gram32_left_eq box23830_15_gram32_right_eq box23830_15_gram33_checked box23830_15_gram34_checked

def box23830_15_gram30 : Tree 12 := .split 1 0x54b1 0 5 (172095489164438) box23830_15_gram31 box23830_15_gram32
private theorem box23830_15_gram30_checked : box23830_15_gram30.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram30_run box23830_15_gram30_left_eq box23830_15_gram30_right_eq box23830_15_gram31_checked box23830_15_gram32_checked

private def box23830_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram29_right.bind (run row23830Orientation.signs 10 0xa243a372a243a372a243a372a3944351425154b1))).map Grid.toRows)
private def box23830_15_gram35_run0 : Option (Grid 12) := box23830_15_gram35_run0Rows.map Grid.ofRows
private theorem box23830_15_gram35_run0_eq : (box23830_15_gram29_right.bind (run row23830Orientation.signs 10 0xa243a372a243a372a243a372a3944351425154b1)) = box23830_15_gram35_run0 := by decide +kernel

private theorem box23830_15_gram35_run : box23830_15_gram29_right.bind (run row23830Orientation.signs 10 0xa243a372a243a372a243a372a3944351425154b1) = box23830_15_gram35_run0 :=
  box23830_15_gram35_run0_eq

private def box23830_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram35_run0 0 0 0 5 (172095489164438) false).map Grid.toRows)
private def box23830_15_gram35_left : Option (Grid 12) := box23830_15_gram35_leftRows.map Grid.ofRows
private theorem box23830_15_gram35_left_eq : splitChild? row23830Orientation.signs box23830_15_gram35_run0 0 0 0 5 (172095489164438) false = box23830_15_gram35_left := by decide +kernel

private def box23830_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram35_run0 0 0 0 5 (172095489164438) true).map Grid.toRows)
private def box23830_15_gram35_right : Option (Grid 12) := box23830_15_gram35_rightRows.map Grid.ofRows
private theorem box23830_15_gram35_right_eq : splitChild? row23830Orientation.signs box23830_15_gram35_run0 0 0 0 5 (172095489164438) true = box23830_15_gram35_right := by decide +kernel

private def box23830_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram35_left.bind (run row23830Orientation.signs 7 0x3251532032512130532032102150))).map Grid.toRows)
private def box23830_15_gram36_run0 : Option (Grid 12) := box23830_15_gram36_run0Rows.map Grid.ofRows
private theorem box23830_15_gram36_run0_eq : (box23830_15_gram35_left.bind (run row23830Orientation.signs 7 0x3251532032512130532032102150)) = box23830_15_gram36_run0 := by decide +kernel

private theorem box23830_15_gram36_run : box23830_15_gram35_left.bind (run row23830Orientation.signs 7 0x3251532032512130532032102150) = box23830_15_gram36_run0 :=
  box23830_15_gram36_run0_eq

def box23830_15_gram36 : Tree 12 := .close 7 0x3251532032512130532032102150
private theorem box23830_15_gram36_checked : box23830_15_gram36.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram36_run (by decide +kernel)

private def box23830_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram35_right.bind (run row23830Orientation.signs 32 0x64b064a0b69060a4a094a072a2b1b251a960ba402130a296a1b4a0b492838253a072ba60ba40a940321098b3a243a043a372a0724251b321213032107385a243a372705275324251732194b064b0b6902130712032107385a2439043a37275324351b2514251b051405121505310))).map Grid.toRows)
private def box23830_15_gram37_run0 : Option (Grid 12) := box23830_15_gram37_run0Rows.map Grid.ofRows
private theorem box23830_15_gram37_run0_eq : (box23830_15_gram35_right.bind (run row23830Orientation.signs 32 0x64b064a0b69060a4a094a072a2b1b251a960ba402130a296a1b4a0b492838253a072ba60ba40a940321098b3a243a043a372a0724251b321213032107385a243a372705275324251732194b064b0b6902130712032107385a2439043a37275324351b2514251b051405121505310)) = box23830_15_gram37_run0 := by decide +kernel

private def box23830_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram37_run0.bind (run row23830Orientation.signs 23 0x64b064a0b69060a4a094a072a2b1b251a960ba402130a296a1b4a0b492838253a072ba60ba40a940321098b3a243))).map Grid.toRows)
private def box23830_15_gram37_run32 : Option (Grid 12) := box23830_15_gram37_run32Rows.map Grid.ofRows
private theorem box23830_15_gram37_run32_eq : (box23830_15_gram37_run0.bind (run row23830Orientation.signs 23 0x64b064a0b69060a4a094a072a2b1b251a960ba402130a296a1b4a0b492838253a072ba60ba40a940321098b3a243)) = box23830_15_gram37_run32 := by decide +kernel

private theorem box23830_15_gram37_run : box23830_15_gram35_right.bind (run row23830Orientation.signs 55 0x64b064a0b69060a4a094a072a2b1b251a960ba402130a296a1b4a0b492838253a072ba60ba40a940321098b3a243a043a372a0724251b321213032107385a243a372705275324251732194b064b0b6902130712032107385a2439043a37275324351b2514251b051405121505310) = box23830_15_gram37_run32 :=
  run_from_eq row23830Orientation.signs 32 23 0x64b064a0b69060a4a094a072a2b1b251a960ba402130a296a1b4a0b492838253a072ba60ba40a940321098b3a243a043a372a0724251b321213032107385a243a372705275324251732194b064b0b6902130712032107385a2439043a37275324351b2514251b051405121505310 box23830_15_gram37_run0_eq (box23830_15_gram37_run32_eq)

def box23830_15_gram37 : Tree 12 := .close 55 0x64b064a0b69060a4a094a072a2b1b251a960ba402130a296a1b4a0b492838253a072ba60ba40a940321098b3a243a043a372a0724251b321213032107385a243a372705275324251732194b064b0b6902130712032107385a2439043a37275324351b2514251b051405121505310
private theorem box23830_15_gram37_checked : box23830_15_gram37.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram37_run (by decide +kernel)

def box23830_15_gram35 : Tree 12 := .split 10 0xa243a372a243a372a243a372a3944351425154b1 0 5 (172095489164438) box23830_15_gram36 box23830_15_gram37
private theorem box23830_15_gram35_checked : box23830_15_gram35.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram35_run box23830_15_gram35_left_eq box23830_15_gram35_right_eq box23830_15_gram36_checked box23830_15_gram37_checked

def box23830_15_gram29 : Tree 12 := .split 16 0x2130321073857532703221303210213032102130321073852130325021505310 1 11 (103456097360774) box23830_15_gram30 box23830_15_gram35
private theorem box23830_15_gram29_checked : box23830_15_gram29.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram29_run box23830_15_gram29_left_eq box23830_15_gram29_right_eq box23830_15_gram30_checked box23830_15_gram35_checked

private def box23830_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram28_right.bind (run row23830Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23830_15_gram38_run0 : Option (Grid 12) := box23830_15_gram38_run0Rows.map Grid.ofRows
private theorem box23830_15_gram38_run0_eq : (box23830_15_gram28_right.bind (run row23830Orientation.signs 1 0x5310)) = box23830_15_gram38_run0 := by decide +kernel

private theorem box23830_15_gram38_run : box23830_15_gram28_right.bind (run row23830Orientation.signs 1 0x5310) = box23830_15_gram38_run0 :=
  box23830_15_gram38_run0_eq

private def box23830_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram38_run0 0 0 1 11 (103456097360774) false).map Grid.toRows)
private def box23830_15_gram38_left : Option (Grid 12) := box23830_15_gram38_leftRows.map Grid.ofRows
private theorem box23830_15_gram38_left_eq : splitChild? row23830Orientation.signs box23830_15_gram38_run0 0 0 1 11 (103456097360774) false = box23830_15_gram38_left := by decide +kernel

private def box23830_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram38_run0 0 0 1 11 (103456097360774) true).map Grid.toRows)
private def box23830_15_gram38_right : Option (Grid 12) := box23830_15_gram38_rightRows.map Grid.ofRows
private theorem box23830_15_gram38_right_eq : splitChild? row23830Orientation.signs box23830_15_gram38_run0 0 0 1 11 (103456097360774) true = box23830_15_gram38_right := by decide +kernel

private def box23830_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram38_left.bind (run row23830Orientation.signs 3 0x98b354b1b351))).map Grid.toRows)
private def box23830_15_gram39_run0 : Option (Grid 12) := box23830_15_gram39_run0Rows.map Grid.ofRows
private theorem box23830_15_gram39_run0_eq : (box23830_15_gram38_left.bind (run row23830Orientation.signs 3 0x98b354b1b351)) = box23830_15_gram39_run0 := by decide +kernel

private theorem box23830_15_gram39_run : box23830_15_gram38_left.bind (run row23830Orientation.signs 3 0x98b354b1b351) = box23830_15_gram39_run0 :=
  box23830_15_gram39_run0_eq

private def box23830_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram39_run0 0 0 0 5 (182839308731581) false).map Grid.toRows)
private def box23830_15_gram39_left : Option (Grid 12) := box23830_15_gram39_leftRows.map Grid.ofRows
private theorem box23830_15_gram39_left_eq : splitChild? row23830Orientation.signs box23830_15_gram39_run0 0 0 0 5 (182839308731581) false = box23830_15_gram39_left := by decide +kernel

private def box23830_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram39_run0 0 0 0 5 (182839308731581) true).map Grid.toRows)
private def box23830_15_gram39_right : Option (Grid 12) := box23830_15_gram39_rightRows.map Grid.ofRows
private theorem box23830_15_gram39_right_eq : splitChild? row23830Orientation.signs box23830_15_gram39_run0 0 0 0 5 (182839308731581) true = box23830_15_gram39_right := by decide +kernel

private def box23830_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram39_left.bind (run row23830Orientation.signs 23 0xa3727052753271327385753270328430b720712032107385a39490834253805370324351b0514051325021505310))).map Grid.toRows)
private def box23830_15_gram40_run0 : Option (Grid 12) := box23830_15_gram40_run0Rows.map Grid.ofRows
private theorem box23830_15_gram40_run0_eq : (box23830_15_gram39_left.bind (run row23830Orientation.signs 23 0xa3727052753271327385753270328430b720712032107385a39490834253805370324351b0514051325021505310)) = box23830_15_gram40_run0 := by decide +kernel

private theorem box23830_15_gram40_run : box23830_15_gram39_left.bind (run row23830Orientation.signs 23 0xa3727052753271327385753270328430b720712032107385a39490834253805370324351b0514051325021505310) = box23830_15_gram40_run0 :=
  box23830_15_gram40_run0_eq

private def box23830_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram40_run0 0 0 1 11 (98200402688833) false).map Grid.toRows)
private def box23830_15_gram40_left : Option (Grid 12) := box23830_15_gram40_leftRows.map Grid.ofRows
private theorem box23830_15_gram40_left_eq : splitChild? row23830Orientation.signs box23830_15_gram40_run0 0 0 1 11 (98200402688833) false = box23830_15_gram40_left := by decide +kernel

private def box23830_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram40_run0 0 0 1 11 (98200402688833) true).map Grid.toRows)
private def box23830_15_gram40_right : Option (Grid 12) := box23830_15_gram40_rightRows.map Grid.ofRows
private theorem box23830_15_gram40_right_eq : splitChild? row23830Orientation.signs box23830_15_gram40_run0 0 0 1 11 (98200402688833) true = box23830_15_gram40_right := by decide +kernel

private def box23830_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram40_left.bind (run row23830Orientation.signs 32 0x907697a476a4764264b064a0b690a96097b8a08774a6a875a8b4a5b4a0b4b7a476a46072764264b0b690ba60ba4076a4a0949043a0726072764294b064b0b6906490a960a29676a4a874a964a2439043a372a072743294b064b0b690649092407420a39480b34253a2439043a37243514251405194b0b310a24384b154b142b1b781b251b051))).map Grid.toRows)
private def box23830_15_gram41_run0 : Option (Grid 12) := box23830_15_gram41_run0Rows.map Grid.ofRows
private theorem box23830_15_gram41_run0_eq : (box23830_15_gram40_left.bind (run row23830Orientation.signs 32 0x907697a476a4764264b064a0b690a96097b8a08774a6a875a8b4a5b4a0b4b7a476a46072764264b0b690ba60ba4076a4a0949043a0726072764294b064b0b6906490a960a29676a4a874a964a2439043a372a072743294b064b0b690649092407420a39480b34253a2439043a37243514251405194b0b310a24384b154b142b1b781b251b051)) = box23830_15_gram41_run0 := by decide +kernel

private def box23830_15_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram41_run0.bind (run row23830Orientation.signs 32 0x907697a476a4764264b064a0b690a96097b8a08774a6a875a8b4a5b4a0b4b7a476a46072764264b0b690ba60ba4076a4a0949043a0726072764294b064b0b6906490a960a296))).map Grid.toRows)
private def box23830_15_gram41_run32 : Option (Grid 12) := box23830_15_gram41_run32Rows.map Grid.ofRows
private theorem box23830_15_gram41_run32_eq : (box23830_15_gram41_run0.bind (run row23830Orientation.signs 32 0x907697a476a4764264b064a0b690a96097b8a08774a6a875a8b4a5b4a0b4b7a476a46072764264b0b690ba60ba4076a4a0949043a0726072764294b064b0b6906490a960a296)) = box23830_15_gram41_run32 := by decide +kernel

private def box23830_15_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram41_run32.bind (run row23830Orientation.signs 3 0x907697a476a4))).map Grid.toRows)
private def box23830_15_gram41_run64 : Option (Grid 12) := box23830_15_gram41_run64Rows.map Grid.ofRows
private theorem box23830_15_gram41_run64_eq : (box23830_15_gram41_run32.bind (run row23830Orientation.signs 3 0x907697a476a4)) = box23830_15_gram41_run64 := by decide +kernel

private theorem box23830_15_gram41_run : box23830_15_gram40_left.bind (run row23830Orientation.signs 67 0x907697a476a4764264b064a0b690a96097b8a08774a6a875a8b4a5b4a0b4b7a476a46072764264b0b690ba60ba4076a4a0949043a0726072764294b064b0b6906490a960a29676a4a874a964a2439043a372a072743294b064b0b690649092407420a39480b34253a2439043a37243514251405194b0b310a24384b154b142b1b781b251b051) = box23830_15_gram41_run64 :=
  run_from_eq row23830Orientation.signs 32 35 0x907697a476a4764264b064a0b690a96097b8a08774a6a875a8b4a5b4a0b4b7a476a46072764264b0b690ba60ba4076a4a0949043a0726072764294b064b0b6906490a960a29676a4a874a964a2439043a372a072743294b064b0b690649092407420a39480b34253a2439043a37243514251405194b0b310a24384b154b142b1b781b251b051 box23830_15_gram41_run0_eq (run_from_eq row23830Orientation.signs 32 3 0x907697a476a4764264b064a0b690a96097b8a08774a6a875a8b4a5b4a0b4b7a476a46072764264b0b690ba60ba4076a4a0949043a0726072764294b064b0b6906490a960a296 box23830_15_gram41_run32_eq (box23830_15_gram41_run64_eq))

def box23830_15_gram41 : Tree 12 := .close 67 0x907697a476a4764264b064a0b690a96097b8a08774a6a875a8b4a5b4a0b4b7a476a46072764264b0b690ba60ba4076a4a0949043a0726072764294b064b0b6906490a960a29676a4a874a964a2439043a372a072743294b064b0b690649092407420a39480b34253a2439043a37243514251405194b0b310a24384b154b142b1b781b251b051
private theorem box23830_15_gram41_checked : box23830_15_gram41.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram41_run (by decide +kernel)

private def box23830_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram40_right.bind (run row23830Orientation.signs 31 0x60a4a072a2b1a296a1b4ba60ba40a9409240a0b4a07294b064b0ba60a243a372a072b6904253a2439043a37243514251405194b0a24354b142b1b251b051))).map Grid.toRows)
private def box23830_15_gram42_run0 : Option (Grid 12) := box23830_15_gram42_run0Rows.map Grid.ofRows
private theorem box23830_15_gram42_run0_eq : (box23830_15_gram40_right.bind (run row23830Orientation.signs 31 0x60a4a072a2b1a296a1b4ba60ba40a9409240a0b4a07294b064b0ba60a243a372a072b6904253a2439043a37243514251405194b0a24354b142b1b251b051)) = box23830_15_gram42_run0 := by decide +kernel

private theorem box23830_15_gram42_run : box23830_15_gram40_right.bind (run row23830Orientation.signs 31 0x60a4a072a2b1a296a1b4ba60ba40a9409240a0b4a07294b064b0ba60a243a372a072b6904253a2439043a37243514251405194b0a24354b142b1b251b051) = box23830_15_gram42_run0 :=
  box23830_15_gram42_run0_eq

def box23830_15_gram42 : Tree 12 := .close 31 0x60a4a072a2b1a296a1b4ba60ba40a9409240a0b4a07294b064b0ba60a243a372a072b6904253a2439043a37243514251405194b0a24354b142b1b251b051
private theorem box23830_15_gram42_checked : box23830_15_gram42.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram42_run (by decide +kernel)

def box23830_15_gram40 : Tree 12 := .split 23 0xa3727052753271327385753270328430b720712032107385a39490834253805370324351b0514051325021505310 1 11 (98200402688833) box23830_15_gram41 box23830_15_gram42
private theorem box23830_15_gram40_checked : box23830_15_gram40.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram40_run box23830_15_gram40_left_eq box23830_15_gram40_right_eq box23830_15_gram41_checked box23830_15_gram42_checked

private def box23830_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram39_right.bind (run row23830Orientation.signs 24 0xa372a243a3727385a243a37270527532738575327032712032107385a394908342538053703243514051325021505310))).map Grid.toRows)
private def box23830_15_gram43_run0 : Option (Grid 12) := box23830_15_gram43_run0Rows.map Grid.ofRows
private theorem box23830_15_gram43_run0_eq : (box23830_15_gram39_right.bind (run row23830Orientation.signs 24 0xa372a243a3727385a243a37270527532738575327032712032107385a394908342538053703243514051325021505310)) = box23830_15_gram43_run0 := by decide +kernel

private theorem box23830_15_gram43_run : box23830_15_gram39_right.bind (run row23830Orientation.signs 24 0xa372a243a3727385a243a37270527532738575327032712032107385a394908342538053703243514051325021505310) = box23830_15_gram43_run0 :=
  box23830_15_gram43_run0_eq

private def box23830_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram43_run0 0 0 1 11 (98200402688833) false).map Grid.toRows)
private def box23830_15_gram43_left : Option (Grid 12) := box23830_15_gram43_leftRows.map Grid.ofRows
private theorem box23830_15_gram43_left_eq : splitChild? row23830Orientation.signs box23830_15_gram43_run0 0 0 1 11 (98200402688833) false = box23830_15_gram43_left := by decide +kernel

private def box23830_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram43_run0 0 0 1 11 (98200402688833) true).map Grid.toRows)
private def box23830_15_gram43_right : Option (Grid 12) := box23830_15_gram43_rightRows.map Grid.ofRows
private theorem box23830_15_gram43_right_eq : splitChild? row23830Orientation.signs box23830_15_gram43_run0 0 0 1 11 (98200402688833) true = box23830_15_gram43_right := by decide +kernel

private def box23830_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram43_left.bind (run row23830Orientation.signs 32 0xa964a943a372a27164b0a3b0b690ba6071ba73b864a774a6a296a276a1b4a0b4b7a476a46072b762764264b0b690ba60ba40924064a774a676a4a094a0726072764294b064b0b6906490a96074a6a29676a4a964a2439043a372a0727642743294b064b0b690924074204253a24390434351405194b0b310425354b1b251b051))).map Grid.toRows)
private def box23830_15_gram44_run0 : Option (Grid 12) := box23830_15_gram44_run0Rows.map Grid.ofRows
private theorem box23830_15_gram44_run0_eq : (box23830_15_gram43_left.bind (run row23830Orientation.signs 32 0xa964a943a372a27164b0a3b0b690ba6071ba73b864a774a6a296a276a1b4a0b4b7a476a46072b762764264b0b690ba60ba40924064a774a676a4a094a0726072764294b064b0b6906490a96074a6a29676a4a964a2439043a372a0727642743294b064b0b690924074204253a24390434351405194b0b310425354b1b251b051)) = box23830_15_gram44_run0 := by decide +kernel

private def box23830_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram44_run0.bind (run row23830Orientation.signs 32 0xa964a943a372a27164b0a3b0b690ba6071ba73b864a774a6a296a276a1b4a0b4b7a476a46072b762764264b0b690ba60ba40924064a774a676a4a094a0726072))).map Grid.toRows)
private def box23830_15_gram44_run32 : Option (Grid 12) := box23830_15_gram44_run32Rows.map Grid.ofRows
private theorem box23830_15_gram44_run32_eq : (box23830_15_gram44_run0.bind (run row23830Orientation.signs 32 0xa964a943a372a27164b0a3b0b690ba6071ba73b864a774a6a296a276a1b4a0b4b7a476a46072b762764264b0b690ba60ba40924064a774a676a4a094a0726072)) = box23830_15_gram44_run32 := by decide +kernel

private theorem box23830_15_gram44_run : box23830_15_gram43_left.bind (run row23830Orientation.signs 64 0xa964a943a372a27164b0a3b0b690ba6071ba73b864a774a6a296a276a1b4a0b4b7a476a46072b762764264b0b690ba60ba40924064a774a676a4a094a0726072764294b064b0b6906490a96074a6a29676a4a964a2439043a372a0727642743294b064b0b690924074204253a24390434351405194b0b310425354b1b251b051) = box23830_15_gram44_run32 :=
  run_from_eq row23830Orientation.signs 32 32 0xa964a943a372a27164b0a3b0b690ba6071ba73b864a774a6a296a276a1b4a0b4b7a476a46072b762764264b0b690ba60ba40924064a774a676a4a094a0726072764294b064b0b6906490a96074a6a29676a4a964a2439043a372a0727642743294b064b0b690924074204253a24390434351405194b0b310425354b1b251b051 box23830_15_gram44_run0_eq (box23830_15_gram44_run32_eq)

def box23830_15_gram44 : Tree 12 := .close 64 0xa964a943a372a27164b0a3b0b690ba6071ba73b864a774a6a296a276a1b4a0b4b7a476a46072b762764264b0b690ba60ba40924064a774a676a4a094a0726072764294b064b0b6906490a96074a6a29676a4a964a2439043a372a0727642743294b064b0b690924074204253a24390434351405194b0b310425354b1b251b051
private theorem box23830_15_gram44_checked : box23830_15_gram44.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram44_run (by decide +kernel)

private def box23830_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram43_right.bind (run row23830Orientation.signs 32 0xa154a573a153a543a372a5327532a271a321a24071ba73b8a296a1b4a0b4b7a4a594a394ba60a960ba40a9409240a0b49043a0726072764294b064b0b690ba6076a4a2439043a372a072743294b064b0b6907420a3944253a2439043a3724351405194b0b7204253a24354b142b1b351b251b051))).map Grid.toRows)
private def box23830_15_gram45_run0 : Option (Grid 12) := box23830_15_gram45_run0Rows.map Grid.ofRows
private theorem box23830_15_gram45_run0_eq : (box23830_15_gram43_right.bind (run row23830Orientation.signs 32 0xa154a573a153a543a372a5327532a271a321a24071ba73b8a296a1b4a0b4b7a4a594a394ba60a960ba40a9409240a0b49043a0726072764294b064b0b690ba6076a4a2439043a372a072743294b064b0b6907420a3944253a2439043a3724351405194b0b7204253a24354b142b1b351b251b051)) = box23830_15_gram45_run0 := by decide +kernel

private def box23830_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram45_run0.bind (run row23830Orientation.signs 26 0xa154a573a153a543a372a5327532a271a321a24071ba73b8a296a1b4a0b4b7a4a594a394ba60a960ba40a9409240a0b49043a072))).map Grid.toRows)
private def box23830_15_gram45_run32 : Option (Grid 12) := box23830_15_gram45_run32Rows.map Grid.ofRows
private theorem box23830_15_gram45_run32_eq : (box23830_15_gram45_run0.bind (run row23830Orientation.signs 26 0xa154a573a153a543a372a5327532a271a321a24071ba73b8a296a1b4a0b4b7a4a594a394ba60a960ba40a9409240a0b49043a072)) = box23830_15_gram45_run32 := by decide +kernel

private theorem box23830_15_gram45_run : box23830_15_gram43_right.bind (run row23830Orientation.signs 58 0xa154a573a153a543a372a5327532a271a321a24071ba73b8a296a1b4a0b4b7a4a594a394ba60a960ba40a9409240a0b49043a0726072764294b064b0b690ba6076a4a2439043a372a072743294b064b0b6907420a3944253a2439043a3724351405194b0b7204253a24354b142b1b351b251b051) = box23830_15_gram45_run32 :=
  run_from_eq row23830Orientation.signs 32 26 0xa154a573a153a543a372a5327532a271a321a24071ba73b8a296a1b4a0b4b7a4a594a394ba60a960ba40a9409240a0b49043a0726072764294b064b0b690ba6076a4a2439043a372a072743294b064b0b6907420a3944253a2439043a3724351405194b0b7204253a24354b142b1b351b251b051 box23830_15_gram45_run0_eq (box23830_15_gram45_run32_eq)

def box23830_15_gram45 : Tree 12 := .close 58 0xa154a573a153a543a372a5327532a271a321a24071ba73b8a296a1b4a0b4b7a4a594a394ba60a960ba40a9409240a0b49043a0726072764294b064b0b690ba6076a4a2439043a372a072743294b064b0b6907420a3944253a2439043a3724351405194b0b7204253a24354b142b1b351b251b051
private theorem box23830_15_gram45_checked : box23830_15_gram45.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram45_run (by decide +kernel)

def box23830_15_gram43 : Tree 12 := .split 24 0xa372a243a3727385a243a37270527532738575327032712032107385a394908342538053703243514051325021505310 1 11 (98200402688833) box23830_15_gram44 box23830_15_gram45
private theorem box23830_15_gram43_checked : box23830_15_gram43.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram43_run box23830_15_gram43_left_eq box23830_15_gram43_right_eq box23830_15_gram44_checked box23830_15_gram45_checked

def box23830_15_gram39 : Tree 12 := .split 3 0x98b354b1b351 0 5 (182839308731581) box23830_15_gram40 box23830_15_gram43
private theorem box23830_15_gram39_checked : box23830_15_gram39.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram39_run box23830_15_gram39_left_eq box23830_15_gram39_right_eq box23830_15_gram40_checked box23830_15_gram43_checked

private def box23830_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram38_right.bind (run row23830Orientation.signs 2 0x98b154b1))).map Grid.toRows)
private def box23830_15_gram46_run0 : Option (Grid 12) := box23830_15_gram46_run0Rows.map Grid.ofRows
private theorem box23830_15_gram46_run0_eq : (box23830_15_gram38_right.bind (run row23830Orientation.signs 2 0x98b154b1)) = box23830_15_gram46_run0 := by decide +kernel

private theorem box23830_15_gram46_run : box23830_15_gram38_right.bind (run row23830Orientation.signs 2 0x98b154b1) = box23830_15_gram46_run0 :=
  box23830_15_gram46_run0_eq

private def box23830_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram46_run0 0 0 0 5 (182839308731581) false).map Grid.toRows)
private def box23830_15_gram46_left : Option (Grid 12) := box23830_15_gram46_leftRows.map Grid.ofRows
private theorem box23830_15_gram46_left_eq : splitChild? row23830Orientation.signs box23830_15_gram46_run0 0 0 0 5 (182839308731581) false = box23830_15_gram46_left := by decide +kernel

private def box23830_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram46_run0 0 0 0 5 (182839308731581) true).map Grid.toRows)
private def box23830_15_gram46_right : Option (Grid 12) := box23830_15_gram46_rightRows.map Grid.ofRows
private theorem box23830_15_gram46_right_eq : splitChild? row23830Orientation.signs box23830_15_gram46_run0 0 0 0 5 (182839308731581) true = box23830_15_gram46_right := by decide +kernel

private def box23830_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram46_left.bind (run row23830Orientation.signs 21 0xa372a072a243a372705275327385a243a3727532703232107385a3949083805343514251405121505310))).map Grid.toRows)
private def box23830_15_gram47_run0 : Option (Grid 12) := box23830_15_gram47_run0Rows.map Grid.ofRows
private theorem box23830_15_gram47_run0_eq : (box23830_15_gram46_left.bind (run row23830Orientation.signs 21 0xa372a072a243a372705275327385a243a3727532703232107385a3949083805343514251405121505310)) = box23830_15_gram47_run0 := by decide +kernel

private theorem box23830_15_gram47_run : box23830_15_gram46_left.bind (run row23830Orientation.signs 21 0xa372a072a243a372705275327385a243a3727532703232107385a3949083805343514251405121505310) = box23830_15_gram47_run0 :=
  box23830_15_gram47_run0_eq

private def box23830_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram47_run0 0 0 1 11 (108711792032715) false).map Grid.toRows)
private def box23830_15_gram47_left : Option (Grid 12) := box23830_15_gram47_leftRows.map Grid.ofRows
private theorem box23830_15_gram47_left_eq : splitChild? row23830Orientation.signs box23830_15_gram47_run0 0 0 1 11 (108711792032715) false = box23830_15_gram47_left := by decide +kernel

private def box23830_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram47_run0 0 0 1 11 (108711792032715) true).map Grid.toRows)
private def box23830_15_gram47_right : Option (Grid 12) := box23830_15_gram47_rightRows.map Grid.ofRows
private theorem box23830_15_gram47_right_eq : splitChild? row23830Orientation.signs box23830_15_gram47_run0 0 0 1 11 (108711792032715) true = box23830_15_gram47_right := by decide +kernel

private def box23830_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram47_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a072a2b1a9b064b064a0b690ba60a960ba40a296a1b4a0b4904360b2a07294b064b0b690ba60a94092404253a243a043904360b2a07243514251405194b0a3b0b690ba40a24354b142b1b351b251b051))).map Grid.toRows)
private def box23830_15_gram48_run0 : Option (Grid 12) := box23830_15_gram48_run0Rows.map Grid.ofRows
private theorem box23830_15_gram48_run0_eq : (box23830_15_gram47_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a072a2b1a9b064b064a0b690ba60a960ba40a296a1b4a0b4904360b2a07294b064b0b690ba60a94092404253a243a043904360b2a07243514251405194b0a3b0b690ba40a24354b142b1b351b251b051)) = box23830_15_gram48_run0 := by decide +kernel

private def box23830_15_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram48_run0.bind (run row23830Orientation.signs 11 0x40a6a09660a4a072a2b1a9b064b064a0b690ba60a960))).map Grid.toRows)
private def box23830_15_gram48_run32 : Option (Grid 12) := box23830_15_gram48_run32Rows.map Grid.ofRows
private theorem box23830_15_gram48_run32_eq : (box23830_15_gram48_run0.bind (run row23830Orientation.signs 11 0x40a6a09660a4a072a2b1a9b064b064a0b690ba60a960)) = box23830_15_gram48_run32 := by decide +kernel

private theorem box23830_15_gram48_run : box23830_15_gram47_left.bind (run row23830Orientation.signs 43 0x40a6a09660a4a072a2b1a9b064b064a0b690ba60a960ba40a296a1b4a0b4904360b2a07294b064b0b690ba60a94092404253a243a043904360b2a07243514251405194b0a3b0b690ba40a24354b142b1b351b251b051) = box23830_15_gram48_run32 :=
  run_from_eq row23830Orientation.signs 32 11 0x40a6a09660a4a072a2b1a9b064b064a0b690ba60a960ba40a296a1b4a0b4904360b2a07294b064b0b690ba60a94092404253a243a043904360b2a07243514251405194b0a3b0b690ba40a24354b142b1b351b251b051 box23830_15_gram48_run0_eq (box23830_15_gram48_run32_eq)

def box23830_15_gram48 : Tree 12 := .close 43 0x40a6a09660a4a072a2b1a9b064b064a0b690ba60a960ba40a296a1b4a0b4904360b2a07294b064b0b690ba60a94092404253a243a043904360b2a07243514251405194b0a3b0b690ba40a24354b142b1b351b251b051
private theorem box23830_15_gram48_checked : box23830_15_gram48.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram48_run (by decide +kernel)

private def box23830_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram47_right.bind (run row23830Orientation.signs 32 0xa064a0726042a2b164b064a0b690ba40a296a1b4a0b4a072604264a0ba60a9409240a243a04360b2a07243514251405194b064b0a3b0b690ba40b310a24354b142b1b251b051))).map Grid.toRows)
private def box23830_15_gram49_run0 : Option (Grid 12) := box23830_15_gram49_run0Rows.map Grid.ofRows
private theorem box23830_15_gram49_run0_eq : (box23830_15_gram47_right.bind (run row23830Orientation.signs 32 0xa064a0726042a2b164b064a0b690ba40a296a1b4a0b4a072604264a0ba60a9409240a243a04360b2a07243514251405194b064b0a3b0b690ba40b310a24354b142b1b251b051)) = box23830_15_gram49_run0 := by decide +kernel

private def box23830_15_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram49_run0.bind (run row23830Orientation.signs 3 0xa064a0726042))).map Grid.toRows)
private def box23830_15_gram49_run32 : Option (Grid 12) := box23830_15_gram49_run32Rows.map Grid.ofRows
private theorem box23830_15_gram49_run32_eq : (box23830_15_gram49_run0.bind (run row23830Orientation.signs 3 0xa064a0726042)) = box23830_15_gram49_run32 := by decide +kernel

private theorem box23830_15_gram49_run : box23830_15_gram47_right.bind (run row23830Orientation.signs 35 0xa064a0726042a2b164b064a0b690ba40a296a1b4a0b4a072604264a0ba60a9409240a243a04360b2a07243514251405194b064b0a3b0b690ba40b310a24354b142b1b251b051) = box23830_15_gram49_run32 :=
  run_from_eq row23830Orientation.signs 32 3 0xa064a0726042a2b164b064a0b690ba40a296a1b4a0b4a072604264a0ba60a9409240a243a04360b2a07243514251405194b064b0a3b0b690ba40b310a24354b142b1b251b051 box23830_15_gram49_run0_eq (box23830_15_gram49_run32_eq)

def box23830_15_gram49 : Tree 12 := .close 35 0xa064a0726042a2b164b064a0b690ba40a296a1b4a0b4a072604264a0ba60a9409240a243a04360b2a07243514251405194b064b0a3b0b690ba40b310a24354b142b1b251b051
private theorem box23830_15_gram49_checked : box23830_15_gram49.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram49_run (by decide +kernel)

def box23830_15_gram47 : Tree 12 := .split 21 0xa372a072a243a372705275327385a243a3727532703232107385a3949083805343514251405121505310 1 11 (108711792032715) box23830_15_gram48 box23830_15_gram49
private theorem box23830_15_gram47_checked : box23830_15_gram47.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram47_run box23830_15_gram47_left_eq box23830_15_gram47_right_eq box23830_15_gram48_checked box23830_15_gram49_checked

private def box23830_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram46_right.bind (run row23830Orientation.signs 31 0xa372a243a3727385a243a372a072705275327385a243a372753273854253a243a37275327032b69032107385a3949083805343514251b051405121505310))).map Grid.toRows)
private def box23830_15_gram50_run0 : Option (Grid 12) := box23830_15_gram50_run0Rows.map Grid.ofRows
private theorem box23830_15_gram50_run0_eq : (box23830_15_gram46_right.bind (run row23830Orientation.signs 31 0xa372a243a3727385a243a372a072705275327385a243a372753273854253a243a37275327032b69032107385a3949083805343514251b051405121505310)) = box23830_15_gram50_run0 := by decide +kernel

private theorem box23830_15_gram50_run : box23830_15_gram46_right.bind (run row23830Orientation.signs 31 0xa372a243a3727385a243a372a072705275327385a243a372753273854253a243a37275327032b69032107385a3949083805343514251b051405121505310) = box23830_15_gram50_run0 :=
  box23830_15_gram50_run0_eq

private def box23830_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram50_run0 0 0 1 11 (108711792032715) false).map Grid.toRows)
private def box23830_15_gram50_left : Option (Grid 12) := box23830_15_gram50_leftRows.map Grid.ofRows
private theorem box23830_15_gram50_left_eq : splitChild? row23830Orientation.signs box23830_15_gram50_run0 0 0 1 11 (108711792032715) false = box23830_15_gram50_left := by decide +kernel

private def box23830_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram50_run0 0 0 1 11 (108711792032715) true).map Grid.toRows)
private def box23830_15_gram50_right : Option (Grid 12) := box23830_15_gram50_rightRows.map Grid.ofRows
private theorem box23830_15_gram50_right_eq : splitChild? row23830Orientation.signs box23830_15_gram50_run0 0 0 1 11 (108711792032715) true = box23830_15_gram50_right := by decide +kernel

private def box23830_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram50_left.bind (run row23830Orientation.signs 32 0x64b064a0b690a0b460a49043a07294b064b0b690ba60a296a0b4a243904360b2a372a072a9b094b0b690ba60ba4092404253a243904360b2a372a07243514251405194b0b690a24360b254b142b1b251b051))).map Grid.toRows)
private def box23830_15_gram51_run0 : Option (Grid 12) := box23830_15_gram51_run0Rows.map Grid.ofRows
private theorem box23830_15_gram51_run0_eq : (box23830_15_gram50_left.bind (run row23830Orientation.signs 32 0x64b064a0b690a0b460a49043a07294b064b0b690ba60a296a0b4a243904360b2a372a072a9b094b0b690ba60ba4092404253a243904360b2a372a07243514251405194b0b690a24360b254b142b1b251b051)) = box23830_15_gram51_run0 := by decide +kernel

private def box23830_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram51_run0.bind (run row23830Orientation.signs 9 0x64b064a0b690a0b460a49043a07294b064b0))).map Grid.toRows)
private def box23830_15_gram51_run32 : Option (Grid 12) := box23830_15_gram51_run32Rows.map Grid.ofRows
private theorem box23830_15_gram51_run32_eq : (box23830_15_gram51_run0.bind (run row23830Orientation.signs 9 0x64b064a0b690a0b460a49043a07294b064b0)) = box23830_15_gram51_run32 := by decide +kernel

private theorem box23830_15_gram51_run : box23830_15_gram50_left.bind (run row23830Orientation.signs 41 0x64b064a0b690a0b460a49043a07294b064b0b690ba60a296a0b4a243904360b2a372a072a9b094b0b690ba60ba4092404253a243904360b2a372a07243514251405194b0b690a24360b254b142b1b251b051) = box23830_15_gram51_run32 :=
  run_from_eq row23830Orientation.signs 32 9 0x64b064a0b690a0b460a49043a07294b064b0b690ba60a296a0b4a243904360b2a372a072a9b094b0b690ba60ba4092404253a243904360b2a372a07243514251405194b0b690a24360b254b142b1b251b051 box23830_15_gram51_run0_eq (box23830_15_gram51_run32_eq)

def box23830_15_gram51 : Tree 12 := .close 41 0x64b064a0b690a0b460a49043a07294b064b0b690ba60a296a0b4a243904360b2a372a072a9b094b0b690ba60ba4092404253a243904360b2a372a07243514251405194b0b690a24360b254b142b1b251b051
private theorem box23830_15_gram51_checked : box23830_15_gram51.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram50_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram51_run (by decide +kernel)

private def box23830_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram50_right.bind (run row23830Orientation.signs 32 0xa94343a2a342a2b1a321a3b0ba60a96042a6a296a1b4a0b4a2946042a9b094b064b064a0b6906490ba60a960ba40a9409240a0b44253904360b2a0724351405194b0b690ba60a24360b254b142b1b351b251b051))).map Grid.toRows)
private def box23830_15_gram52_run0 : Option (Grid 12) := box23830_15_gram52_run0Rows.map Grid.ofRows
private theorem box23830_15_gram52_run0_eq : (box23830_15_gram50_right.bind (run row23830Orientation.signs 32 0xa94343a2a342a2b1a321a3b0ba60a96042a6a296a1b4a0b4a2946042a9b094b064b064a0b6906490ba60a960ba40a9409240a0b44253904360b2a0724351405194b0b690ba60a24360b254b142b1b351b251b051)) = box23830_15_gram52_run0 := by decide +kernel

private def box23830_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram52_run0.bind (run row23830Orientation.signs 10 0xa94343a2a342a2b1a321a3b0ba60a96042a6a296))).map Grid.toRows)
private def box23830_15_gram52_run32 : Option (Grid 12) := box23830_15_gram52_run32Rows.map Grid.ofRows
private theorem box23830_15_gram52_run32_eq : (box23830_15_gram52_run0.bind (run row23830Orientation.signs 10 0xa94343a2a342a2b1a321a3b0ba60a96042a6a296)) = box23830_15_gram52_run32 := by decide +kernel

private theorem box23830_15_gram52_run : box23830_15_gram50_right.bind (run row23830Orientation.signs 42 0xa94343a2a342a2b1a321a3b0ba60a96042a6a296a1b4a0b4a2946042a9b094b064b064a0b6906490ba60a960ba40a9409240a0b44253904360b2a0724351405194b0b690ba60a24360b254b142b1b351b251b051) = box23830_15_gram52_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0xa94343a2a342a2b1a321a3b0ba60a96042a6a296a1b4a0b4a2946042a9b094b064b064a0b6906490ba60a960ba40a9409240a0b44253904360b2a0724351405194b0b690ba60a24360b254b142b1b351b251b051 box23830_15_gram52_run0_eq (box23830_15_gram52_run32_eq)

def box23830_15_gram52 : Tree 12 := .close 42 0xa94343a2a342a2b1a321a3b0ba60a96042a6a296a1b4a0b4a2946042a9b094b064b064a0b6906490ba60a960ba40a9409240a0b44253904360b2a0724351405194b0b690ba60a24360b254b142b1b351b251b051
private theorem box23830_15_gram52_checked : box23830_15_gram52.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram52_run (by decide +kernel)

def box23830_15_gram50 : Tree 12 := .split 31 0xa372a243a3727385a243a372a072705275327385a243a372753273854253a243a37275327032b69032107385a3949083805343514251b051405121505310 1 11 (108711792032715) box23830_15_gram51 box23830_15_gram52
private theorem box23830_15_gram50_checked : box23830_15_gram50.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram50_run box23830_15_gram50_left_eq box23830_15_gram50_right_eq box23830_15_gram51_checked box23830_15_gram52_checked

def box23830_15_gram46 : Tree 12 := .split 2 0x98b154b1 0 5 (182839308731581) box23830_15_gram47 box23830_15_gram50
private theorem box23830_15_gram46_checked : box23830_15_gram46.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram46_run box23830_15_gram46_left_eq box23830_15_gram46_right_eq box23830_15_gram47_checked box23830_15_gram50_checked

def box23830_15_gram38 : Tree 12 := .split 1 0x5310 1 11 (103456097360774) box23830_15_gram39 box23830_15_gram46
private theorem box23830_15_gram38_checked : box23830_15_gram38.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram38_run box23830_15_gram38_left_eq box23830_15_gram38_right_eq box23830_15_gram39_checked box23830_15_gram46_checked

def box23830_15_gram28 : Tree 12 := .split 0 0x0 0 5 (177467398948010) box23830_15_gram29 box23830_15_gram38
theorem box23830_15_gram28_checked : box23830_15_gram28.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram28_run box23830_15_gram28_left_eq box23830_15_gram28_right_eq box23830_15_gram29_checked box23830_15_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
