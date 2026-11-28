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
private theorem box23830_15_gram133_run : box23830_15_gram115_right.bind (run row23830Orientation.signs 0 0x0) = box23830_15_gram115_right :=
  run_from_zero row23830Orientation.signs 0 box23830_15_gram115_right

private def box23830_15_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram115_right 0 0 1 11 (134990265392419) false).map Grid.toRows)
private def box23830_15_gram133_left : Option (Grid 12) := box23830_15_gram133_leftRows.map Grid.ofRows
private theorem box23830_15_gram133_left_eq : splitChild? row23830Orientation.signs box23830_15_gram115_right 0 0 1 11 (134990265392419) false = box23830_15_gram133_left := by decide +kernel

private def box23830_15_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram115_right 0 0 1 11 (134990265392419) true).map Grid.toRows)
private def box23830_15_gram133_right : Option (Grid 12) := box23830_15_gram133_rightRows.map Grid.ofRows
private theorem box23830_15_gram133_right_eq : splitChild? row23830Orientation.signs box23830_15_gram115_right 0 0 1 11 (134990265392419) true = box23830_15_gram133_right := by decide +kernel

private theorem box23830_15_gram134_run : box23830_15_gram133_left.bind (run row23830Orientation.signs 0 0x0) = box23830_15_gram133_left :=
  run_from_zero row23830Orientation.signs 0 box23830_15_gram133_left

private def box23830_15_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram133_left 0 0 0 5 (198955038082296) false).map Grid.toRows)
private def box23830_15_gram134_left : Option (Grid 12) := box23830_15_gram134_leftRows.map Grid.ofRows
private theorem box23830_15_gram134_left_eq : splitChild? row23830Orientation.signs box23830_15_gram133_left 0 0 0 5 (198955038082296) false = box23830_15_gram134_left := by decide +kernel

private def box23830_15_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram133_left 0 0 0 5 (198955038082296) true).map Grid.toRows)
private def box23830_15_gram134_right : Option (Grid 12) := box23830_15_gram134_rightRows.map Grid.ofRows
private theorem box23830_15_gram134_right_eq : splitChild? row23830Orientation.signs box23830_15_gram133_left 0 0 0 5 (198955038082296) true = box23830_15_gram134_right := by decide +kernel

private def box23830_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram134_left.bind (run row23830Orientation.signs 7 0x3210738590838053805121505310))).map Grid.toRows)
private def box23830_15_gram135_run0 : Option (Grid 12) := box23830_15_gram135_run0Rows.map Grid.ofRows
private theorem box23830_15_gram135_run0_eq : (box23830_15_gram134_left.bind (run row23830Orientation.signs 7 0x3210738590838053805121505310)) = box23830_15_gram135_run0 := by decide +kernel

private theorem box23830_15_gram135_run : box23830_15_gram134_left.bind (run row23830Orientation.signs 7 0x3210738590838053805121505310) = box23830_15_gram135_run0 :=
  box23830_15_gram135_run0_eq

private def box23830_15_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram135_run0 0 0 1 11 (124478876048537) false).map Grid.toRows)
private def box23830_15_gram135_left : Option (Grid 12) := box23830_15_gram135_leftRows.map Grid.ofRows
private theorem box23830_15_gram135_left_eq : splitChild? row23830Orientation.signs box23830_15_gram135_run0 0 0 1 11 (124478876048537) false = box23830_15_gram135_left := by decide +kernel

private def box23830_15_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram135_run0 0 0 1 11 (124478876048537) true).map Grid.toRows)
private def box23830_15_gram135_right : Option (Grid 12) := box23830_15_gram135_rightRows.map Grid.ofRows
private theorem box23830_15_gram135_right_eq : splitChild? row23830Orientation.signs box23830_15_gram135_run0 0 0 1 11 (124478876048537) true = box23830_15_gram135_right := by decide +kernel

private def box23830_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram135_left.bind (run row23830Orientation.signs 10 0xa243a372a243a372a243a372a3944351425154b1))).map Grid.toRows)
private def box23830_15_gram136_run0 : Option (Grid 12) := box23830_15_gram136_run0Rows.map Grid.ofRows
private theorem box23830_15_gram136_run0_eq : (box23830_15_gram135_left.bind (run row23830Orientation.signs 10 0xa243a372a243a372a243a372a3944351425154b1)) = box23830_15_gram136_run0 := by decide +kernel

private theorem box23830_15_gram136_run : box23830_15_gram135_left.bind (run row23830Orientation.signs 10 0xa243a372a243a372a243a372a3944351425154b1) = box23830_15_gram136_run0 :=
  box23830_15_gram136_run0_eq

private def box23830_15_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram136_run0 0 0 0 5 (193583128298724) false).map Grid.toRows)
private def box23830_15_gram136_left : Option (Grid 12) := box23830_15_gram136_leftRows.map Grid.ofRows
private theorem box23830_15_gram136_left_eq : splitChild? row23830Orientation.signs box23830_15_gram136_run0 0 0 0 5 (193583128298724) false = box23830_15_gram136_left := by decide +kernel

private def box23830_15_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram136_run0 0 0 0 5 (193583128298724) true).map Grid.toRows)
private def box23830_15_gram136_right : Option (Grid 12) := box23830_15_gram136_rightRows.map Grid.ofRows
private theorem box23830_15_gram136_right_eq : splitChild? row23830Orientation.signs box23830_15_gram136_run0 0 0 0 5 (193583128298724) true = box23830_15_gram136_right := by decide +kernel

private def box23830_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram136_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a07264b0b690a960a940a296a094a24360b2a372a072b690a960a9407385a964928382534253a24360b2a372a07270527532703294b064b0b6903210738590838053a2439043a37275324351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_15_gram137_run0 : Option (Grid 12) := box23830_15_gram137_run0Rows.map Grid.ofRows
private theorem box23830_15_gram137_run0_eq : (box23830_15_gram136_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a07264b0b690a960a940a296a094a24360b2a372a072b690a960a9407385a964928382534253a24360b2a372a07270527532703294b064b0b6903210738590838053a2439043a37275324351b2514251b0514051325021505310)) = box23830_15_gram137_run0 := by decide +kernel

private def box23830_15_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram137_run0.bind (run row23830Orientation.signs 17 0x40a6a09660a4a094a07264b0b690a960a940a296a094a24360b2a372a072b690a960))).map Grid.toRows)
private def box23830_15_gram137_run32 : Option (Grid 12) := box23830_15_gram137_run32Rows.map Grid.ofRows
private theorem box23830_15_gram137_run32_eq : (box23830_15_gram137_run0.bind (run row23830Orientation.signs 17 0x40a6a09660a4a094a07264b0b690a960a940a296a094a24360b2a372a072b690a960)) = box23830_15_gram137_run32 := by decide +kernel

private theorem box23830_15_gram137_run : box23830_15_gram136_left.bind (run row23830Orientation.signs 49 0x40a6a09660a4a094a07264b0b690a960a940a296a094a24360b2a372a072b690a960a9407385a964928382534253a24360b2a372a07270527532703294b064b0b6903210738590838053a2439043a37275324351b2514251b0514051325021505310) = box23830_15_gram137_run32 :=
  run_from_eq row23830Orientation.signs 32 17 0x40a6a09660a4a094a07264b0b690a960a940a296a094a24360b2a372a072b690a960a9407385a964928382534253a24360b2a372a07270527532703294b064b0b6903210738590838053a2439043a37275324351b2514251b0514051325021505310 box23830_15_gram137_run0_eq (box23830_15_gram137_run32_eq)

def box23830_15_gram137 : Tree 12 := .close 49 0x40a6a09660a4a094a07264b0b690a960a940a296a094a24360b2a372a072b690a960a9407385a964928382534253a24360b2a372a07270527532703294b064b0b6903210738590838053a2439043a37275324351b2514251b0514051325021505310
private theorem box23830_15_gram137_checked : box23830_15_gram137.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram136_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram137_run (by decide +kernel)

private def box23830_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram136_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a07264b0a960a296a094a24360b2a372b690a960a9407385a072705292838253a24360b2a3727532703294b0b69032107385908342538053a243a37275324351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_15_gram138_run0 : Option (Grid 12) := box23830_15_gram138_run0Rows.map Grid.ofRows
private theorem box23830_15_gram138_run0_eq : (box23830_15_gram136_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a07264b0a960a296a094a24360b2a372b690a960a9407385a072705292838253a24360b2a3727532703294b0b69032107385908342538053a243a37275324351b2514251b0514051325021505310)) = box23830_15_gram138_run0 := by decide +kernel

private def box23830_15_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram138_run0.bind (run row23830Orientation.signs 10 0x40a6a09660a4a07264b0a960a296a094a24360b2))).map Grid.toRows)
private def box23830_15_gram138_run32 : Option (Grid 12) := box23830_15_gram138_run32Rows.map Grid.ofRows
private theorem box23830_15_gram138_run32_eq : (box23830_15_gram138_run0.bind (run row23830Orientation.signs 10 0x40a6a09660a4a07264b0a960a296a094a24360b2)) = box23830_15_gram138_run32 := by decide +kernel

private theorem box23830_15_gram138_run : box23830_15_gram136_right.bind (run row23830Orientation.signs 42 0x40a6a09660a4a07264b0a960a296a094a24360b2a372b690a960a9407385a072705292838253a24360b2a3727532703294b0b69032107385908342538053a243a37275324351b2514251b0514051325021505310) = box23830_15_gram138_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0x40a6a09660a4a07264b0a960a296a094a24360b2a372b690a960a9407385a072705292838253a24360b2a3727532703294b0b69032107385908342538053a243a37275324351b2514251b0514051325021505310 box23830_15_gram138_run0_eq (box23830_15_gram138_run32_eq)

def box23830_15_gram138 : Tree 12 := .close 42 0x40a6a09660a4a07264b0a960a296a094a24360b2a372b690a960a9407385a072705292838253a24360b2a3727532703294b0b69032107385908342538053a243a37275324351b2514251b0514051325021505310
private theorem box23830_15_gram138_checked : box23830_15_gram138.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram136_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram138_run (by decide +kernel)

def box23830_15_gram136 : Tree 12 := .split 10 0xa243a372a243a372a243a372a3944351425154b1 0 5 (193583128298724) box23830_15_gram137 box23830_15_gram138
private theorem box23830_15_gram136_checked : box23830_15_gram136.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram135_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram136_run box23830_15_gram136_left_eq box23830_15_gram136_right_eq box23830_15_gram137_checked box23830_15_gram138_checked

private def box23830_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram135_right.bind (run row23830Orientation.signs 11 0xa243a372a243a372a394435142514051b69054b1b051))).map Grid.toRows)
private def box23830_15_gram139_run0 : Option (Grid 12) := box23830_15_gram139_run0Rows.map Grid.ofRows
private theorem box23830_15_gram139_run0_eq : (box23830_15_gram135_right.bind (run row23830Orientation.signs 11 0xa243a372a243a372a394435142514051b69054b1b051)) = box23830_15_gram139_run0 := by decide +kernel

private theorem box23830_15_gram139_run : box23830_15_gram135_right.bind (run row23830Orientation.signs 11 0xa243a372a243a372a394435142514051b69054b1b051) = box23830_15_gram139_run0 :=
  box23830_15_gram139_run0_eq

private def box23830_15_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram139_run0 0 0 0 5 (193583128298724) false).map Grid.toRows)
private def box23830_15_gram139_left : Option (Grid 12) := box23830_15_gram139_leftRows.map Grid.ofRows
private theorem box23830_15_gram139_left_eq : splitChild? row23830Orientation.signs box23830_15_gram139_run0 0 0 0 5 (193583128298724) false = box23830_15_gram139_left := by decide +kernel

private def box23830_15_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram139_run0 0 0 0 5 (193583128298724) true).map Grid.toRows)
private def box23830_15_gram139_right : Option (Grid 12) := box23830_15_gram139_rightRows.map Grid.ofRows
private theorem box23830_15_gram139_right_eq : splitChild? row23830Orientation.signs box23830_15_gram139_run0 0 0 0 5 (193583128298724) true = box23830_15_gram139_right := by decide +kernel

private def box23830_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram139_left.bind (run row23830Orientation.signs 23 0x94a664b0b690a94060b2a072703294b0b69090838053a243904360b2a3724351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_15_gram140_run0 : Option (Grid 12) := box23830_15_gram140_run0Rows.map Grid.ofRows
private theorem box23830_15_gram140_run0_eq : (box23830_15_gram139_left.bind (run row23830Orientation.signs 23 0x94a664b0b690a94060b2a072703294b0b69090838053a243904360b2a3724351b2514251b0514051325021505310)) = box23830_15_gram140_run0 := by decide +kernel

private theorem box23830_15_gram140_run : box23830_15_gram139_left.bind (run row23830Orientation.signs 23 0x94a664b0b690a94060b2a072703294b0b69090838053a243904360b2a3724351b2514251b0514051325021505310) = box23830_15_gram140_run0 :=
  box23830_15_gram140_run0_eq

def box23830_15_gram140 : Tree 12 := .close 23 0x94a664b0b690a94060b2a072703294b0b69090838053a243904360b2a3724351b2514251b0514051325021505310
private theorem box23830_15_gram140_checked : box23830_15_gram140.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram139_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram140_run (by decide +kernel)

private def box23830_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram139_right.bind (run row23830Orientation.signs 32 0xa942a2b14251a190ba60a960ba409240542094a692a642a6a296a1b460a4a094a243a372a07264b064a0b6906490ba60a960a9407385928382534253a24360b2a372a0727052753294b091b0b6903210738590838053a243904360b2a372753270324351b2514251b051325021505310))).map Grid.toRows)
private def box23830_15_gram141_run0 : Option (Grid 12) := box23830_15_gram141_run0Rows.map Grid.ofRows
private theorem box23830_15_gram141_run0_eq : (box23830_15_gram139_right.bind (run row23830Orientation.signs 32 0xa942a2b14251a190ba60a960ba409240542094a692a642a6a296a1b460a4a094a243a372a07264b064a0b6906490ba60a960a9407385928382534253a24360b2a372a0727052753294b091b0b6903210738590838053a243904360b2a372753270324351b2514251b051325021505310)) = box23830_15_gram141_run0 := by decide +kernel

private def box23830_15_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram141_run0.bind (run row23830Orientation.signs 24 0xa942a2b14251a190ba60a960ba409240542094a692a642a6a296a1b460a4a094a243a372a07264b064a0b6906490ba60))).map Grid.toRows)
private def box23830_15_gram141_run32 : Option (Grid 12) := box23830_15_gram141_run32Rows.map Grid.ofRows
private theorem box23830_15_gram141_run32_eq : (box23830_15_gram141_run0.bind (run row23830Orientation.signs 24 0xa942a2b14251a190ba60a960ba409240542094a692a642a6a296a1b460a4a094a243a372a07264b064a0b6906490ba60)) = box23830_15_gram141_run32 := by decide +kernel

private theorem box23830_15_gram141_run : box23830_15_gram139_right.bind (run row23830Orientation.signs 56 0xa942a2b14251a190ba60a960ba409240542094a692a642a6a296a1b460a4a094a243a372a07264b064a0b6906490ba60a960a9407385928382534253a24360b2a372a0727052753294b091b0b6903210738590838053a243904360b2a372753270324351b2514251b051325021505310) = box23830_15_gram141_run32 :=
  run_from_eq row23830Orientation.signs 32 24 0xa942a2b14251a190ba60a960ba409240542094a692a642a6a296a1b460a4a094a243a372a07264b064a0b6906490ba60a960a9407385928382534253a24360b2a372a0727052753294b091b0b6903210738590838053a243904360b2a372753270324351b2514251b051325021505310 box23830_15_gram141_run0_eq (box23830_15_gram141_run32_eq)

def box23830_15_gram141 : Tree 12 := .close 56 0xa942a2b14251a190ba60a960ba409240542094a692a642a6a296a1b460a4a094a243a372a07264b064a0b6906490ba60a960a9407385928382534253a24360b2a372a0727052753294b091b0b6903210738590838053a243904360b2a372753270324351b2514251b051325021505310
private theorem box23830_15_gram141_checked : box23830_15_gram141.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram139_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram141_run (by decide +kernel)

def box23830_15_gram139 : Tree 12 := .split 11 0xa243a372a243a372a394435142514051b69054b1b051 0 5 (193583128298724) box23830_15_gram140 box23830_15_gram141
private theorem box23830_15_gram139_checked : box23830_15_gram139.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram135_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram139_run box23830_15_gram139_left_eq box23830_15_gram139_right_eq box23830_15_gram140_checked box23830_15_gram141_checked

def box23830_15_gram135 : Tree 12 := .split 7 0x3210738590838053805121505310 1 11 (124478876048537) box23830_15_gram136 box23830_15_gram139
private theorem box23830_15_gram135_checked : box23830_15_gram135.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram134_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram135_run box23830_15_gram135_left_eq box23830_15_gram135_right_eq box23830_15_gram136_checked box23830_15_gram139_checked

private def box23830_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram134_right.bind (run row23830Orientation.signs 8 0x80213210738582532153325021505310))).map Grid.toRows)
private def box23830_15_gram142_run0 : Option (Grid 12) := box23830_15_gram142_run0Rows.map Grid.ofRows
private theorem box23830_15_gram142_run0_eq : (box23830_15_gram134_right.bind (run row23830Orientation.signs 8 0x80213210738582532153325021505310)) = box23830_15_gram142_run0 := by decide +kernel

private theorem box23830_15_gram142_run : box23830_15_gram134_right.bind (run row23830Orientation.signs 8 0x80213210738582532153325021505310) = box23830_15_gram142_run0 :=
  box23830_15_gram142_run0_eq

private def box23830_15_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram142_run0 0 0 1 11 (124478876048537) false).map Grid.toRows)
private def box23830_15_gram142_left : Option (Grid 12) := box23830_15_gram142_leftRows.map Grid.ofRows
private theorem box23830_15_gram142_left_eq : splitChild? row23830Orientation.signs box23830_15_gram142_run0 0 0 1 11 (124478876048537) false = box23830_15_gram142_left := by decide +kernel

private def box23830_15_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram142_run0 0 0 1 11 (124478876048537) true).map Grid.toRows)
private def box23830_15_gram142_right : Option (Grid 12) := box23830_15_gram142_rightRows.map Grid.ofRows
private theorem box23830_15_gram142_right_eq : splitChild? row23830Orientation.signs box23830_15_gram142_run0 0 0 1 11 (124478876048537) true = box23830_15_gram142_right := by decide +kernel

private def box23830_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram142_left.bind (run row23830Orientation.signs 8 0xa243a372a243a372a3944253435154b1))).map Grid.toRows)
private def box23830_15_gram143_run0 : Option (Grid 12) := box23830_15_gram143_run0Rows.map Grid.ofRows
private theorem box23830_15_gram143_run0_eq : (box23830_15_gram142_left.bind (run row23830Orientation.signs 8 0xa243a372a243a372a3944253435154b1)) = box23830_15_gram143_run0 := by decide +kernel

private theorem box23830_15_gram143_run : box23830_15_gram142_left.bind (run row23830Orientation.signs 8 0xa243a372a243a372a3944253435154b1) = box23830_15_gram143_run0 :=
  box23830_15_gram143_run0_eq

private def box23830_15_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram143_run0 0 0 0 5 (204326947865867) false).map Grid.toRows)
private def box23830_15_gram143_left : Option (Grid 12) := box23830_15_gram143_leftRows.map Grid.ofRows
private theorem box23830_15_gram143_left_eq : splitChild? row23830Orientation.signs box23830_15_gram143_run0 0 0 0 5 (204326947865867) false = box23830_15_gram143_left := by decide +kernel

private def box23830_15_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram143_run0 0 0 0 5 (204326947865867) true).map Grid.toRows)
private def box23830_15_gram143_right : Option (Grid 12) := box23830_15_gram143_rightRows.map Grid.ofRows
private theorem box23830_15_gram143_right_eq : splitChild? row23830Orientation.signs box23830_15_gram143_run0 0 0 0 5 (204326947865867) true = box23830_15_gram143_right := by decide +kernel

private def box23830_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram143_left.bind (run row23830Orientation.signs 32 0xa09660a4a094a072a2b164b0a1b0b6a0ba60a960ba40a940a296a1b4a094a072b690ba60a960a940a296a09460b2a072b690a960a940a296a24360b2a372a07270527532b690a940a964a24360b2a372a07264b0b6907385928382534253a243a3727532703294b032107385908342538053a243a37275324351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_15_gram144_run0 : Option (Grid 12) := box23830_15_gram144_run0Rows.map Grid.ofRows
private theorem box23830_15_gram144_run0_eq : (box23830_15_gram143_left.bind (run row23830Orientation.signs 32 0xa09660a4a094a072a2b164b0a1b0b6a0ba60a960ba40a940a296a1b4a094a072b690ba60a960a940a296a09460b2a072b690a960a940a296a24360b2a372a07270527532b690a940a964a24360b2a372a07264b0b6907385928382534253a243a3727532703294b032107385908342538053a243a37275324351b2514251b0514051325021505310)) = box23830_15_gram144_run0 := by decide +kernel

private def box23830_15_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram144_run0.bind (run row23830Orientation.signs 32 0xa09660a4a094a072a2b164b0a1b0b6a0ba60a960ba40a940a296a1b4a094a072b690ba60a960a940a296a09460b2a072b690a960a940a296a24360b2a372a07270527532b690a940))).map Grid.toRows)
private def box23830_15_gram144_run32 : Option (Grid 12) := box23830_15_gram144_run32Rows.map Grid.ofRows
private theorem box23830_15_gram144_run32_eq : (box23830_15_gram144_run0.bind (run row23830Orientation.signs 32 0xa09660a4a094a072a2b164b0a1b0b6a0ba60a960ba40a940a296a1b4a094a072b690ba60a960a940a296a09460b2a072b690a960a940a296a24360b2a372a07270527532b690a940)) = box23830_15_gram144_run32 := by decide +kernel

private def box23830_15_gram144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram144_run32.bind (run row23830Orientation.signs 4 0xa09660a4a094a072))).map Grid.toRows)
private def box23830_15_gram144_run64 : Option (Grid 12) := box23830_15_gram144_run64Rows.map Grid.ofRows
private theorem box23830_15_gram144_run64_eq : (box23830_15_gram144_run32.bind (run row23830Orientation.signs 4 0xa09660a4a094a072)) = box23830_15_gram144_run64 := by decide +kernel

private theorem box23830_15_gram144_run : box23830_15_gram143_left.bind (run row23830Orientation.signs 68 0xa09660a4a094a072a2b164b0a1b0b6a0ba60a960ba40a940a296a1b4a094a072b690ba60a960a940a296a09460b2a072b690a960a940a296a24360b2a372a07270527532b690a940a964a24360b2a372a07264b0b6907385928382534253a243a3727532703294b032107385908342538053a243a37275324351b2514251b0514051325021505310) = box23830_15_gram144_run64 :=
  run_from_eq row23830Orientation.signs 32 36 0xa09660a4a094a072a2b164b0a1b0b6a0ba60a960ba40a940a296a1b4a094a072b690ba60a960a940a296a09460b2a072b690a960a940a296a24360b2a372a07270527532b690a940a964a24360b2a372a07264b0b6907385928382534253a243a3727532703294b032107385908342538053a243a37275324351b2514251b0514051325021505310 box23830_15_gram144_run0_eq (run_from_eq row23830Orientation.signs 32 4 0xa09660a4a094a072a2b164b0a1b0b6a0ba60a960ba40a940a296a1b4a094a072b690ba60a960a940a296a09460b2a072b690a960a940a296a24360b2a372a07270527532b690a940 box23830_15_gram144_run32_eq (box23830_15_gram144_run64_eq))

def box23830_15_gram144 : Tree 12 := .close 68 0xa09660a4a094a072a2b164b0a1b0b6a0ba60a960ba40a940a296a1b4a094a072b690ba60a960a940a296a09460b2a072b690a960a940a296a24360b2a372a07270527532b690a940a964a24360b2a372a07264b0b6907385928382534253a243a3727532703294b032107385908342538053a243a37275324351b2514251b0514051325021505310
private theorem box23830_15_gram144_checked : box23830_15_gram144.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram143_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram144_run (by decide +kernel)

private def box23830_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram143_right.bind (run row23830Orientation.signs 32 0xa0424051542042a6a296a094a24364b0b6a064a0b6906490a960ba40a940a340a394a09460b2a072a2b1b6a0a960ba40a1b4a094ba60a960ba40a094b690a96060b2a072a0b1b690ba40a24360b2a372a172a072a96270527532713294b0b6907385ba949283908382534253a243924360b2a372753294b0b69071203210738580b39083b253425380537032b3514351b251b0514051325021505310))).map Grid.toRows)
private def box23830_15_gram145_run0 : Option (Grid 12) := box23830_15_gram145_run0Rows.map Grid.ofRows
private theorem box23830_15_gram145_run0_eq : (box23830_15_gram143_right.bind (run row23830Orientation.signs 32 0xa0424051542042a6a296a094a24364b0b6a064a0b6906490a960ba40a940a340a394a09460b2a072a2b1b6a0a960ba40a1b4a094ba60a960ba40a094b690a96060b2a072a0b1b690ba40a24360b2a372a172a072a96270527532713294b0b6907385ba949283908382534253a243924360b2a372753294b0b69071203210738580b39083b253425380537032b3514351b251b0514051325021505310)) = box23830_15_gram145_run0 := by decide +kernel

private def box23830_15_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram145_run0.bind (run row23830Orientation.signs 32 0xa0424051542042a6a296a094a24364b0b6a064a0b6906490a960ba40a940a340a394a09460b2a072a2b1b6a0a960ba40a1b4a094ba60a960ba40a094b690a96060b2a072a0b1b690ba40a24360b2a372a172a072a962705275327132))).map Grid.toRows)
private def box23830_15_gram145_run32 : Option (Grid 12) := box23830_15_gram145_run32Rows.map Grid.ofRows
private theorem box23830_15_gram145_run32_eq : (box23830_15_gram145_run0.bind (run row23830Orientation.signs 32 0xa0424051542042a6a296a094a24364b0b6a064a0b6906490a960ba40a940a340a394a09460b2a072a2b1b6a0a960ba40a1b4a094ba60a960ba40a094b690a96060b2a072a0b1b690ba40a24360b2a372a172a072a962705275327132)) = box23830_15_gram145_run32 := by decide +kernel

private def box23830_15_gram145_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram145_run32.bind (run row23830Orientation.signs 14 0xa0424051542042a6a296a094a24364b0b6a064a0b6906490a960ba40))).map Grid.toRows)
private def box23830_15_gram145_run64 : Option (Grid 12) := box23830_15_gram145_run64Rows.map Grid.ofRows
private theorem box23830_15_gram145_run64_eq : (box23830_15_gram145_run32.bind (run row23830Orientation.signs 14 0xa0424051542042a6a296a094a24364b0b6a064a0b6906490a960ba40)) = box23830_15_gram145_run64 := by decide +kernel

private theorem box23830_15_gram145_run : box23830_15_gram143_right.bind (run row23830Orientation.signs 78 0xa0424051542042a6a296a094a24364b0b6a064a0b6906490a960ba40a940a340a394a09460b2a072a2b1b6a0a960ba40a1b4a094ba60a960ba40a094b690a96060b2a072a0b1b690ba40a24360b2a372a172a072a96270527532713294b0b6907385ba949283908382534253a243924360b2a372753294b0b69071203210738580b39083b253425380537032b3514351b251b0514051325021505310) = box23830_15_gram145_run64 :=
  run_from_eq row23830Orientation.signs 32 46 0xa0424051542042a6a296a094a24364b0b6a064a0b6906490a960ba40a940a340a394a09460b2a072a2b1b6a0a960ba40a1b4a094ba60a960ba40a094b690a96060b2a072a0b1b690ba40a24360b2a372a172a072a96270527532713294b0b6907385ba949283908382534253a243924360b2a372753294b0b69071203210738580b39083b253425380537032b3514351b251b0514051325021505310 box23830_15_gram145_run0_eq (run_from_eq row23830Orientation.signs 32 14 0xa0424051542042a6a296a094a24364b0b6a064a0b6906490a960ba40a940a340a394a09460b2a072a2b1b6a0a960ba40a1b4a094ba60a960ba40a094b690a96060b2a072a0b1b690ba40a24360b2a372a172a072a962705275327132 box23830_15_gram145_run32_eq (box23830_15_gram145_run64_eq))

def box23830_15_gram145 : Tree 12 := .close 78 0xa0424051542042a6a296a094a24364b0b6a064a0b6906490a960ba40a940a340a394a09460b2a072a2b1b6a0a960ba40a1b4a094ba60a960ba40a094b690a96060b2a072a0b1b690ba40a24360b2a372a172a072a96270527532713294b0b6907385ba949283908382534253a243924360b2a372753294b0b69071203210738580b39083b253425380537032b3514351b251b0514051325021505310
private theorem box23830_15_gram145_checked : box23830_15_gram145.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram143_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram145_run (by decide +kernel)

def box23830_15_gram143 : Tree 12 := .split 8 0xa243a372a243a372a3944253435154b1 0 5 (204326947865867) box23830_15_gram144 box23830_15_gram145
private theorem box23830_15_gram143_checked : box23830_15_gram143.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram142_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram143_run box23830_15_gram143_left_eq box23830_15_gram143_right_eq box23830_15_gram144_checked box23830_15_gram145_checked

private def box23830_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram142_right.bind (run row23830Orientation.signs 15 0xa243a372a243a372a243a372a243a37294b0a39442534351405154b1b051))).map Grid.toRows)
private def box23830_15_gram146_run0 : Option (Grid 12) := box23830_15_gram146_run0Rows.map Grid.ofRows
private theorem box23830_15_gram146_run0_eq : (box23830_15_gram142_right.bind (run row23830Orientation.signs 15 0xa243a372a243a372a243a372a243a37294b0a39442534351405154b1b051)) = box23830_15_gram146_run0 := by decide +kernel

private theorem box23830_15_gram146_run : box23830_15_gram142_right.bind (run row23830Orientation.signs 15 0xa243a372a243a372a243a372a243a37294b0a39442534351405154b1b051) = box23830_15_gram146_run0 :=
  box23830_15_gram146_run0_eq

private def box23830_15_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram146_run0 0 0 0 5 (204326947865867) false).map Grid.toRows)
private def box23830_15_gram146_left : Option (Grid 12) := box23830_15_gram146_leftRows.map Grid.ofRows
private theorem box23830_15_gram146_left_eq : splitChild? row23830Orientation.signs box23830_15_gram146_run0 0 0 0 5 (204326947865867) false = box23830_15_gram146_left := by decide +kernel

private def box23830_15_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram146_run0 0 0 0 5 (204326947865867) true).map Grid.toRows)
private def box23830_15_gram146_right : Option (Grid 12) := box23830_15_gram146_rightRows.map Grid.ofRows
private theorem box23830_15_gram146_right_eq : splitChild? row23830Orientation.signs box23830_15_gram146_run0 0 0 0 5 (204326947865867) true = box23830_15_gram146_right := by decide +kernel

private def box23830_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram146_left.bind (run row23830Orientation.signs 32 0x60a4a07264b0b690a296a094a24360b2a372b690a960a940738592838253425360b2a07270527532703294b0b690321090838053a2439043a3724351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_15_gram147_run0 : Option (Grid 12) := box23830_15_gram147_run0Rows.map Grid.ofRows
private theorem box23830_15_gram147_run0_eq : (box23830_15_gram146_left.bind (run row23830Orientation.signs 32 0x60a4a07264b0b690a296a094a24360b2a372b690a960a940738592838253425360b2a07270527532703294b0b690321090838053a2439043a3724351b2514251b0514051325021505310)) = box23830_15_gram147_run0 := by decide +kernel

private def box23830_15_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram147_run0.bind (run row23830Orientation.signs 5 0x60a4a07264b0b690a296))).map Grid.toRows)
private def box23830_15_gram147_run32 : Option (Grid 12) := box23830_15_gram147_run32Rows.map Grid.ofRows
private theorem box23830_15_gram147_run32_eq : (box23830_15_gram147_run0.bind (run row23830Orientation.signs 5 0x60a4a07264b0b690a296)) = box23830_15_gram147_run32 := by decide +kernel

private theorem box23830_15_gram147_run : box23830_15_gram146_left.bind (run row23830Orientation.signs 37 0x60a4a07264b0b690a296a094a24360b2a372b690a960a940738592838253425360b2a07270527532703294b0b690321090838053a2439043a3724351b2514251b0514051325021505310) = box23830_15_gram147_run32 :=
  run_from_eq row23830Orientation.signs 32 5 0x60a4a07264b0b690a296a094a24360b2a372b690a960a940738592838253425360b2a07270527532703294b0b690321090838053a2439043a3724351b2514251b0514051325021505310 box23830_15_gram147_run0_eq (box23830_15_gram147_run32_eq)

def box23830_15_gram147 : Tree 12 := .close 37 0x60a4a07264b0b690a296a094a24360b2a372b690a960a940738592838253425360b2a07270527532703294b0b690321090838053a2439043a3724351b2514251b0514051325021505310
private theorem box23830_15_gram147_checked : box23830_15_gram147.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram146_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram147_run (by decide +kernel)

private def box23830_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram146_right.bind (run row23830Orientation.signs 32 0x50425432405143213240542042a6a296a29464b064a0b690a960a940a09460b2a07294b0b690a960a9649283908382534253a2439243904360b2a372a07270527532703294b064b0b6903210738580b39083b25342538053a2439043a3727532b3514351b2514251b051325021505310))).map Grid.toRows)
private def box23830_15_gram148_run0 : Option (Grid 12) := box23830_15_gram148_run0Rows.map Grid.ofRows
private theorem box23830_15_gram148_run0_eq : (box23830_15_gram146_right.bind (run row23830Orientation.signs 32 0x50425432405143213240542042a6a296a29464b064a0b690a960a940a09460b2a07294b0b690a960a9649283908382534253a2439243904360b2a372a07270527532703294b064b0b6903210738580b39083b25342538053a2439043a3727532b3514351b2514251b051325021505310)) = box23830_15_gram148_run0 := by decide +kernel

private def box23830_15_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram148_run0.bind (run row23830Orientation.signs 24 0x50425432405143213240542042a6a296a29464b064a0b690a960a940a09460b2a07294b0b690a960a964928390838253))).map Grid.toRows)
private def box23830_15_gram148_run32 : Option (Grid 12) := box23830_15_gram148_run32Rows.map Grid.ofRows
private theorem box23830_15_gram148_run32_eq : (box23830_15_gram148_run0.bind (run row23830Orientation.signs 24 0x50425432405143213240542042a6a296a29464b064a0b690a960a940a09460b2a07294b0b690a960a964928390838253)) = box23830_15_gram148_run32 := by decide +kernel

private theorem box23830_15_gram148_run : box23830_15_gram146_right.bind (run row23830Orientation.signs 56 0x50425432405143213240542042a6a296a29464b064a0b690a960a940a09460b2a07294b0b690a960a9649283908382534253a2439243904360b2a372a07270527532703294b064b0b6903210738580b39083b25342538053a2439043a3727532b3514351b2514251b051325021505310) = box23830_15_gram148_run32 :=
  run_from_eq row23830Orientation.signs 32 24 0x50425432405143213240542042a6a296a29464b064a0b690a960a940a09460b2a07294b0b690a960a9649283908382534253a2439243904360b2a372a07270527532703294b064b0b6903210738580b39083b25342538053a2439043a3727532b3514351b2514251b051325021505310 box23830_15_gram148_run0_eq (box23830_15_gram148_run32_eq)

def box23830_15_gram148 : Tree 12 := .close 56 0x50425432405143213240542042a6a296a29464b064a0b690a960a940a09460b2a07294b0b690a960a9649283908382534253a2439243904360b2a372a07270527532703294b064b0b6903210738580b39083b25342538053a2439043a3727532b3514351b2514251b051325021505310
private theorem box23830_15_gram148_checked : box23830_15_gram148.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram146_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram148_run (by decide +kernel)

def box23830_15_gram146 : Tree 12 := .split 15 0xa243a372a243a372a243a372a243a37294b0a39442534351405154b1b051 0 5 (204326947865867) box23830_15_gram147 box23830_15_gram148
private theorem box23830_15_gram146_checked : box23830_15_gram146.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram142_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram146_run box23830_15_gram146_left_eq box23830_15_gram146_right_eq box23830_15_gram147_checked box23830_15_gram148_checked

def box23830_15_gram142 : Tree 12 := .split 8 0x80213210738582532153325021505310 1 11 (124478876048537) box23830_15_gram143 box23830_15_gram146
private theorem box23830_15_gram142_checked : box23830_15_gram142.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram134_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram142_run box23830_15_gram142_left_eq box23830_15_gram142_right_eq box23830_15_gram143_checked box23830_15_gram146_checked

def box23830_15_gram134 : Tree 12 := .split 0 0x0 0 5 (198955038082296) box23830_15_gram135 box23830_15_gram142
private theorem box23830_15_gram134_checked : box23830_15_gram134.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram133_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram134_run box23830_15_gram134_left_eq box23830_15_gram134_right_eq box23830_15_gram135_checked box23830_15_gram142_checked

private theorem box23830_15_gram149_run : box23830_15_gram133_right.bind (run row23830Orientation.signs 0 0x0) = box23830_15_gram133_right :=
  run_from_zero row23830Orientation.signs 0 box23830_15_gram133_right

private def box23830_15_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram133_right 0 0 0 5 (198955038082296) false).map Grid.toRows)
private def box23830_15_gram149_left : Option (Grid 12) := box23830_15_gram149_leftRows.map Grid.ofRows
private theorem box23830_15_gram149_left_eq : splitChild? row23830Orientation.signs box23830_15_gram133_right 0 0 0 5 (198955038082296) false = box23830_15_gram149_left := by decide +kernel

private def box23830_15_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram133_right 0 0 0 5 (198955038082296) true).map Grid.toRows)
private def box23830_15_gram149_right : Option (Grid 12) := box23830_15_gram149_rightRows.map Grid.ofRows
private theorem box23830_15_gram149_right_eq : splitChild? row23830Orientation.signs box23830_15_gram133_right 0 0 0 5 (198955038082296) true = box23830_15_gram149_right := by decide +kernel

private theorem box23830_15_gram150_run : box23830_15_gram149_left.bind (run row23830Orientation.signs 0 0x0) = box23830_15_gram149_left :=
  run_from_zero row23830Orientation.signs 0 box23830_15_gram149_left

private def box23830_15_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram149_left 0 0 1 11 (145501654736301) false).map Grid.toRows)
private def box23830_15_gram150_left : Option (Grid 12) := box23830_15_gram150_leftRows.map Grid.ofRows
private theorem box23830_15_gram150_left_eq : splitChild? row23830Orientation.signs box23830_15_gram149_left 0 0 1 11 (145501654736301) false = box23830_15_gram150_left := by decide +kernel

private def box23830_15_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram149_left 0 0 1 11 (145501654736301) true).map Grid.toRows)
private def box23830_15_gram150_right : Option (Grid 12) := box23830_15_gram150_rightRows.map Grid.ofRows
private theorem box23830_15_gram150_right_eq : splitChild? row23830Orientation.signs box23830_15_gram149_left 0 0 1 11 (145501654736301) true = box23830_15_gram150_right := by decide +kernel

private theorem box23830_15_gram151_run : box23830_15_gram150_left.bind (run row23830Orientation.signs 0 0x0) = box23830_15_gram150_left :=
  run_from_zero row23830Orientation.signs 0 box23830_15_gram150_left

private def box23830_15_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram150_left 0 0 0 5 (193583128298724) false).map Grid.toRows)
private def box23830_15_gram151_left : Option (Grid 12) := box23830_15_gram151_leftRows.map Grid.ofRows
private theorem box23830_15_gram151_left_eq : splitChild? row23830Orientation.signs box23830_15_gram150_left 0 0 0 5 (193583128298724) false = box23830_15_gram151_left := by decide +kernel

private def box23830_15_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram150_left 0 0 0 5 (193583128298724) true).map Grid.toRows)
private def box23830_15_gram151_right : Option (Grid 12) := box23830_15_gram151_rightRows.map Grid.ofRows
private theorem box23830_15_gram151_right_eq : splitChild? row23830Orientation.signs box23830_15_gram150_left 0 0 0 5 (193583128298724) true = box23830_15_gram151_right := by decide +kernel

private def box23830_15_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram151_left.bind (run row23830Orientation.signs 7 0xb031b39898b3b39898b3b3515310))).map Grid.toRows)
private def box23830_15_gram152_run0 : Option (Grid 12) := box23830_15_gram152_run0Rows.map Grid.ofRows
private theorem box23830_15_gram152_run0_eq : (box23830_15_gram151_left.bind (run row23830Orientation.signs 7 0xb031b39898b3b39898b3b3515310)) = box23830_15_gram152_run0 := by decide +kernel

private theorem box23830_15_gram152_run : box23830_15_gram151_left.bind (run row23830Orientation.signs 7 0xb031b39898b3b39898b3b3515310) = box23830_15_gram152_run0 :=
  box23830_15_gram152_run0_eq

def box23830_15_gram152 : Tree 12 := .close 7 0xb031b39898b3b39898b3b3515310
private theorem box23830_15_gram152_checked : box23830_15_gram152.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram151_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram152_run (by decide +kernel)

private def box23830_15_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram151_right.bind (run row23830Orientation.signs 7 0xb031b39898b3b39898b3b3515310))).map Grid.toRows)
private def box23830_15_gram153_run0 : Option (Grid 12) := box23830_15_gram153_run0Rows.map Grid.ofRows
private theorem box23830_15_gram153_run0_eq : (box23830_15_gram151_right.bind (run row23830Orientation.signs 7 0xb031b39898b3b39898b3b3515310)) = box23830_15_gram153_run0 := by decide +kernel

private theorem box23830_15_gram153_run : box23830_15_gram151_right.bind (run row23830Orientation.signs 7 0xb031b39898b3b39898b3b3515310) = box23830_15_gram153_run0 :=
  box23830_15_gram153_run0_eq

def box23830_15_gram153 : Tree 12 := .close 7 0xb031b39898b3b39898b3b3515310
private theorem box23830_15_gram153_checked : box23830_15_gram153.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram151_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram153_run (by decide +kernel)

def box23830_15_gram151 : Tree 12 := .split 0 0x0 0 5 (193583128298724) box23830_15_gram152 box23830_15_gram153
private theorem box23830_15_gram151_checked : box23830_15_gram151.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram150_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram151_run box23830_15_gram151_left_eq box23830_15_gram151_right_eq box23830_15_gram152_checked box23830_15_gram153_checked

private def box23830_15_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram150_right.bind (run row23830Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box23830_15_gram154_run0 : Option (Grid 12) := box23830_15_gram154_run0Rows.map Grid.ofRows
private theorem box23830_15_gram154_run0_eq : (box23830_15_gram150_right.bind (run row23830Orientation.signs 1 0x98b1)) = box23830_15_gram154_run0 := by decide +kernel

private theorem box23830_15_gram154_run : box23830_15_gram150_right.bind (run row23830Orientation.signs 1 0x98b1) = box23830_15_gram154_run0 :=
  box23830_15_gram154_run0_eq

def box23830_15_gram154 : Tree 12 := .close 1 0x98b1
private theorem box23830_15_gram154_checked : box23830_15_gram154.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram150_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram154_run (by decide +kernel)

def box23830_15_gram150 : Tree 12 := .split 0 0x0 1 11 (145501654736301) box23830_15_gram151 box23830_15_gram154
private theorem box23830_15_gram150_checked : box23830_15_gram150.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram149_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram150_run box23830_15_gram150_left_eq box23830_15_gram150_right_eq box23830_15_gram151_checked box23830_15_gram154_checked

private def box23830_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram149_right.bind (run row23830Orientation.signs 6 0xb39898b3b39898b3b3515310))).map Grid.toRows)
private def box23830_15_gram155_run0 : Option (Grid 12) := box23830_15_gram155_run0Rows.map Grid.ofRows
private theorem box23830_15_gram155_run0_eq : (box23830_15_gram149_right.bind (run row23830Orientation.signs 6 0xb39898b3b39898b3b3515310)) = box23830_15_gram155_run0 := by decide +kernel

private theorem box23830_15_gram155_run : box23830_15_gram149_right.bind (run row23830Orientation.signs 6 0xb39898b3b39898b3b3515310) = box23830_15_gram155_run0 :=
  box23830_15_gram155_run0_eq

private def box23830_15_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram155_run0 0 0 1 11 (145501654736301) false).map Grid.toRows)
private def box23830_15_gram155_left : Option (Grid 12) := box23830_15_gram155_leftRows.map Grid.ofRows
private theorem box23830_15_gram155_left_eq : splitChild? row23830Orientation.signs box23830_15_gram155_run0 0 0 1 11 (145501654736301) false = box23830_15_gram155_left := by decide +kernel

private def box23830_15_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram155_run0 0 0 1 11 (145501654736301) true).map Grid.toRows)
private def box23830_15_gram155_right : Option (Grid 12) := box23830_15_gram155_rightRows.map Grid.ofRows
private theorem box23830_15_gram155_right_eq : splitChild? row23830Orientation.signs box23830_15_gram155_run0 0 0 1 11 (145501654736301) true = box23830_15_gram155_right := by decide +kernel

private theorem box23830_15_gram156_run : box23830_15_gram155_left.bind (run row23830Orientation.signs 0 0x0) = box23830_15_gram155_left :=
  run_from_zero row23830Orientation.signs 0 box23830_15_gram155_left

private def box23830_15_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram155_left 0 0 0 5 (204326947865867) false).map Grid.toRows)
private def box23830_15_gram156_left : Option (Grid 12) := box23830_15_gram156_leftRows.map Grid.ofRows
private theorem box23830_15_gram156_left_eq : splitChild? row23830Orientation.signs box23830_15_gram155_left 0 0 0 5 (204326947865867) false = box23830_15_gram156_left := by decide +kernel

private def box23830_15_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram155_left 0 0 0 5 (204326947865867) true).map Grid.toRows)
private def box23830_15_gram156_right : Option (Grid 12) := box23830_15_gram156_rightRows.map Grid.ofRows
private theorem box23830_15_gram156_right_eq : splitChild? row23830Orientation.signs box23830_15_gram155_left 0 0 0 5 (204326947865867) true = box23830_15_gram156_right := by decide +kernel

private def box23830_15_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram156_left.bind (run row23830Orientation.signs 7 0xb031b39898b3b39898b3b3515310))).map Grid.toRows)
private def box23830_15_gram157_run0 : Option (Grid 12) := box23830_15_gram157_run0Rows.map Grid.ofRows
private theorem box23830_15_gram157_run0_eq : (box23830_15_gram156_left.bind (run row23830Orientation.signs 7 0xb031b39898b3b39898b3b3515310)) = box23830_15_gram157_run0 := by decide +kernel

private theorem box23830_15_gram157_run : box23830_15_gram156_left.bind (run row23830Orientation.signs 7 0xb031b39898b3b39898b3b3515310) = box23830_15_gram157_run0 :=
  box23830_15_gram157_run0_eq

def box23830_15_gram157 : Tree 12 := .close 7 0xb031b39898b3b39898b3b3515310
private theorem box23830_15_gram157_checked : box23830_15_gram157.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram156_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram157_run (by decide +kernel)

private def box23830_15_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram156_right.bind (run row23830Orientation.signs 5 0xb031b39898b3b3515310))).map Grid.toRows)
private def box23830_15_gram158_run0 : Option (Grid 12) := box23830_15_gram158_run0Rows.map Grid.ofRows
private theorem box23830_15_gram158_run0_eq : (box23830_15_gram156_right.bind (run row23830Orientation.signs 5 0xb031b39898b3b3515310)) = box23830_15_gram158_run0 := by decide +kernel

private theorem box23830_15_gram158_run : box23830_15_gram156_right.bind (run row23830Orientation.signs 5 0xb031b39898b3b3515310) = box23830_15_gram158_run0 :=
  box23830_15_gram158_run0_eq

def box23830_15_gram158 : Tree 12 := .close 5 0xb031b39898b3b3515310
private theorem box23830_15_gram158_checked : box23830_15_gram158.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram156_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram158_run (by decide +kernel)

def box23830_15_gram156 : Tree 12 := .split 0 0x0 0 5 (204326947865867) box23830_15_gram157 box23830_15_gram158
private theorem box23830_15_gram156_checked : box23830_15_gram156.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram155_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram156_run box23830_15_gram156_left_eq box23830_15_gram156_right_eq box23830_15_gram157_checked box23830_15_gram158_checked

private def box23830_15_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram155_right.bind (run row23830Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23830_15_gram159_run0 : Option (Grid 12) := box23830_15_gram159_run0Rows.map Grid.ofRows
private theorem box23830_15_gram159_run0_eq : (box23830_15_gram155_right.bind (run row23830Orientation.signs 1 0xb031)) = box23830_15_gram159_run0 := by decide +kernel

private theorem box23830_15_gram159_run : box23830_15_gram155_right.bind (run row23830Orientation.signs 1 0xb031) = box23830_15_gram159_run0 :=
  box23830_15_gram159_run0_eq

def box23830_15_gram159 : Tree 12 := .close 1 0xb031
private theorem box23830_15_gram159_checked : box23830_15_gram159.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram155_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram159_run (by decide +kernel)

def box23830_15_gram155 : Tree 12 := .split 6 0xb39898b3b39898b3b3515310 1 11 (145501654736301) box23830_15_gram156 box23830_15_gram159
private theorem box23830_15_gram155_checked : box23830_15_gram155.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram149_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram155_run box23830_15_gram155_left_eq box23830_15_gram155_right_eq box23830_15_gram156_checked box23830_15_gram159_checked

def box23830_15_gram149 : Tree 12 := .split 0 0x0 0 5 (198955038082296) box23830_15_gram150 box23830_15_gram155
private theorem box23830_15_gram149_checked : box23830_15_gram149.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram133_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram149_run box23830_15_gram149_left_eq box23830_15_gram149_right_eq box23830_15_gram150_checked box23830_15_gram155_checked

def box23830_15_gram133 : Tree 12 := .split 0 0x0 1 11 (134990265392419) box23830_15_gram134 box23830_15_gram149
theorem box23830_15_gram133_checked : box23830_15_gram133.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram115_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram133_run box23830_15_gram133_left_eq box23830_15_gram133_right_eq box23830_15_gram134_checked box23830_15_gram149_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
