module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box09.Bounds

/-! # Gram checks for row 23830 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23830_9_gram27_run : box23830_9_gram5_right.bind (run row23830Orientation.signs 0 0x0) = box23830_9_gram5_right :=
  run_from_zero row23830Orientation.signs 0 box23830_9_gram5_right

private def box23830_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram5_right 0 0 0 5 (185989286465910) false).map Grid.toRows)
private def box23830_9_gram27_left : Option (Grid 12) := box23830_9_gram27_leftRows.map Grid.ofRows
private theorem box23830_9_gram27_left_eq : splitChild? row23830Orientation.signs box23830_9_gram5_right 0 0 0 5 (185989286465910) false = box23830_9_gram27_left := by decide +kernel

private def box23830_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram5_right 0 0 0 5 (185989286465910) true).map Grid.toRows)
private def box23830_9_gram27_right : Option (Grid 12) := box23830_9_gram27_rightRows.map Grid.ofRows
private theorem box23830_9_gram27_right_eq : splitChild? row23830Orientation.signs box23830_9_gram5_right 0 0 0 5 (185989286465910) true = box23830_9_gram27_right := by decide +kernel

private def box23830_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram27_left.bind (run row23830Orientation.signs 8 0x21303210213032107385703221505310))).map Grid.toRows)
private def box23830_9_gram28_run0 : Option (Grid 12) := box23830_9_gram28_run0Rows.map Grid.ofRows
private theorem box23830_9_gram28_run0_eq : (box23830_9_gram27_left.bind (run row23830Orientation.signs 8 0x21303210213032107385703221505310)) = box23830_9_gram28_run0 := by decide +kernel

private theorem box23830_9_gram28_run : box23830_9_gram27_left.bind (run row23830Orientation.signs 8 0x21303210213032107385703221505310) = box23830_9_gram28_run0 :=
  box23830_9_gram28_run0_eq

private def box23830_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram28_run0 0 0 1 11 (102154704173667) false).map Grid.toRows)
private def box23830_9_gram28_left : Option (Grid 12) := box23830_9_gram28_leftRows.map Grid.ofRows
private theorem box23830_9_gram28_left_eq : splitChild? row23830Orientation.signs box23830_9_gram28_run0 0 0 1 11 (102154704173667) false = box23830_9_gram28_left := by decide +kernel

private def box23830_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram28_run0 0 0 1 11 (102154704173667) true).map Grid.toRows)
private def box23830_9_gram28_right : Option (Grid 12) := box23830_9_gram28_rightRows.map Grid.ofRows
private theorem box23830_9_gram28_right_eq : splitChild? row23830Orientation.signs box23830_9_gram28_run0 0 0 1 11 (102154704173667) true = box23830_9_gram28_right := by decide +kernel

private def box23830_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram28_left.bind (run row23830Orientation.signs 4 0x86b9b69054b1b051))).map Grid.toRows)
private def box23830_9_gram29_run0 : Option (Grid 12) := box23830_9_gram29_run0Rows.map Grid.ofRows
private theorem box23830_9_gram29_run0_eq : (box23830_9_gram28_left.bind (run row23830Orientation.signs 4 0x86b9b69054b1b051)) = box23830_9_gram29_run0 := by decide +kernel

private theorem box23830_9_gram29_run : box23830_9_gram28_left.bind (run row23830Orientation.signs 4 0x86b9b69054b1b051) = box23830_9_gram29_run0 :=
  box23830_9_gram29_run0_eq

private def box23830_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram29_run0 0 0 0 5 (175242808594945) false).map Grid.toRows)
private def box23830_9_gram29_left : Option (Grid 12) := box23830_9_gram29_leftRows.map Grid.ofRows
private theorem box23830_9_gram29_left_eq : splitChild? row23830Orientation.signs box23830_9_gram29_run0 0 0 0 5 (175242808594945) false = box23830_9_gram29_left := by decide +kernel

private def box23830_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram29_run0 0 0 0 5 (175242808594945) true).map Grid.toRows)
private def box23830_9_gram29_right : Option (Grid 12) := box23830_9_gram29_rightRows.map Grid.ofRows
private theorem box23830_9_gram29_right_eq : splitChild? row23830Orientation.signs box23830_9_gram29_run0 0 0 0 5 (175242808594945) true = box23830_9_gram29_right := by decide +kernel

private def box23830_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram29_left.bind (run row23830Orientation.signs 32 0x906460727042764064a774a67685867576a465726052753286b1654164b0b69064a774a6738576a465726172765260527532654174207120321064a774a6738576a461b2657261727652753242516541213074203210738576a461b286726172753271328691b25142512130742071203210738576a47532425194b064b091b061b0b690213074203210738598b38253425370537532b35143514251b0514051325021505310))).map Grid.toRows)
private def box23830_9_gram30_run0 : Option (Grid 12) := box23830_9_gram30_run0Rows.map Grid.ofRows
private theorem box23830_9_gram30_run0_eq : (box23830_9_gram29_left.bind (run row23830Orientation.signs 32 0x906460727042764064a774a67685867576a465726052753286b1654164b0b69064a774a6738576a465726172765260527532654174207120321064a774a6738576a461b2657261727652753242516541213074203210738576a461b286726172753271328691b25142512130742071203210738576a47532425194b064b091b061b0b690213074203210738598b38253425370537532b35143514251b0514051325021505310)) = box23830_9_gram30_run0 := by decide +kernel

private def box23830_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram30_run0.bind (run row23830Orientation.signs 32 0x906460727042764064a774a67685867576a465726052753286b1654164b0b69064a774a6738576a465726172765260527532654174207120321064a774a6738576a461b2657261727652753242516541213074203210738576a461b286726172753271328691))).map Grid.toRows)
private def box23830_9_gram30_run32 : Option (Grid 12) := box23830_9_gram30_run32Rows.map Grid.ofRows
private theorem box23830_9_gram30_run32_eq : (box23830_9_gram30_run0.bind (run row23830Orientation.signs 32 0x906460727042764064a774a67685867576a465726052753286b1654164b0b69064a774a6738576a465726172765260527532654174207120321064a774a6738576a461b2657261727652753242516541213074203210738576a461b286726172753271328691)) = box23830_9_gram30_run32 := by decide +kernel

private def box23830_9_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram30_run32.bind (run row23830Orientation.signs 19 0x906460727042764064a774a67685867576a465726052753286b1654164b0b69064a774a67385))).map Grid.toRows)
private def box23830_9_gram30_run64 : Option (Grid 12) := box23830_9_gram30_run64Rows.map Grid.ofRows
private theorem box23830_9_gram30_run64_eq : (box23830_9_gram30_run32.bind (run row23830Orientation.signs 19 0x906460727042764064a774a67685867576a465726052753286b1654164b0b69064a774a67385)) = box23830_9_gram30_run64 := by decide +kernel

private theorem box23830_9_gram30_run : box23830_9_gram29_left.bind (run row23830Orientation.signs 83 0x906460727042764064a774a67685867576a465726052753286b1654164b0b69064a774a6738576a465726172765260527532654174207120321064a774a6738576a461b2657261727652753242516541213074203210738576a461b286726172753271328691b25142512130742071203210738576a47532425194b064b091b061b0b690213074203210738598b38253425370537532b35143514251b0514051325021505310) = box23830_9_gram30_run64 :=
  run_from_eq row23830Orientation.signs 32 51 0x906460727042764064a774a67685867576a465726052753286b1654164b0b69064a774a6738576a465726172765260527532654174207120321064a774a6738576a461b2657261727652753242516541213074203210738576a461b286726172753271328691b25142512130742071203210738576a47532425194b064b091b061b0b690213074203210738598b38253425370537532b35143514251b0514051325021505310 box23830_9_gram30_run0_eq (run_from_eq row23830Orientation.signs 32 19 0x906460727042764064a774a67685867576a465726052753286b1654164b0b69064a774a6738576a465726172765260527532654174207120321064a774a6738576a461b2657261727652753242516541213074203210738576a461b286726172753271328691 box23830_9_gram30_run32_eq (box23830_9_gram30_run64_eq))

def box23830_9_gram30 : Tree 12 := .close 83 0x906460727042764064a774a67685867576a465726052753286b1654164b0b69064a774a6738576a465726172765260527532654174207120321064a774a6738576a461b2657261727652753242516541213074203210738576a461b286726172753271328691b25142512130742071203210738576a47532425194b064b091b061b0b690213074203210738598b38253425370537532b35143514251b0514051325021505310
private theorem box23830_9_gram30_checked : box23830_9_gram30.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box23830_9_gram30_run (by decide +kernel)

private def box23830_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram29_right.bind (run row23830Orientation.signs 10 0x7385753273857532321073854351405121505310))).map Grid.toRows)
private def box23830_9_gram31_run0 : Option (Grid 12) := box23830_9_gram31_run0Rows.map Grid.ofRows
private theorem box23830_9_gram31_run0_eq : (box23830_9_gram29_right.bind (run row23830Orientation.signs 10 0x7385753273857532321073854351405121505310)) = box23830_9_gram31_run0 := by decide +kernel

private theorem box23830_9_gram31_run : box23830_9_gram29_right.bind (run row23830Orientation.signs 10 0x7385753273857532321073854351405121505310) = box23830_9_gram31_run0 :=
  box23830_9_gram31_run0_eq

private def box23830_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram31_run0 0 0 1 11 (96523468651399) false).map Grid.toRows)
private def box23830_9_gram31_left : Option (Grid 12) := box23830_9_gram31_leftRows.map Grid.ofRows
private theorem box23830_9_gram31_left_eq : splitChild? row23830Orientation.signs box23830_9_gram31_run0 0 0 1 11 (96523468651399) false = box23830_9_gram31_left := by decide +kernel

private def box23830_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram31_run0 0 0 1 11 (96523468651399) true).map Grid.toRows)
private def box23830_9_gram31_right : Option (Grid 12) := box23830_9_gram31_rightRows.map Grid.ofRows
private theorem box23830_9_gram31_right_eq : splitChild? row23830Orientation.signs box23830_9_gram31_run0 0 0 1 11 (96523468651399) true = box23830_9_gram31_right := by decide +kernel

private def box23830_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram31_left.bind (run row23830Orientation.signs 32 0x9462924064a742a774a6a296a27676a442539043764294b064b0b69092403240742064a774a676a44253904376424351405194b064b0b69074204253705354b1b051))).map Grid.toRows)
private def box23830_9_gram32_run0 : Option (Grid 12) := box23830_9_gram32_run0Rows.map Grid.ofRows
private theorem box23830_9_gram32_run0_eq : (box23830_9_gram31_left.bind (run row23830Orientation.signs 32 0x9462924064a742a774a6a296a27676a442539043764294b064b0b69092403240742064a774a676a44253904376424351405194b064b0b69074204253705354b1b051)) = box23830_9_gram32_run0 := by decide +kernel

private def box23830_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram32_run0.bind (run row23830Orientation.signs 1 0x9462))).map Grid.toRows)
private def box23830_9_gram32_run32 : Option (Grid 12) := box23830_9_gram32_run32Rows.map Grid.ofRows
private theorem box23830_9_gram32_run32_eq : (box23830_9_gram32_run0.bind (run row23830Orientation.signs 1 0x9462)) = box23830_9_gram32_run32 := by decide +kernel

private theorem box23830_9_gram32_run : box23830_9_gram31_left.bind (run row23830Orientation.signs 33 0x9462924064a742a774a6a296a27676a442539043764294b064b0b69092403240742064a774a676a44253904376424351405194b064b0b69074204253705354b1b051) = box23830_9_gram32_run32 :=
  run_from_eq row23830Orientation.signs 32 1 0x9462924064a742a774a6a296a27676a442539043764294b064b0b69092403240742064a774a676a44253904376424351405194b064b0b69074204253705354b1b051 box23830_9_gram32_run0_eq (box23830_9_gram32_run32_eq)

def box23830_9_gram32 : Tree 12 := .close 33 0x9462924064a742a774a6a296a27676a442539043764294b064b0b69092403240742064a774a676a44253904376424351405194b064b0b69074204253705354b1b051
private theorem box23830_9_gram32_checked : box23830_9_gram32.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box23830_9_gram32_run (by decide +kernel)

private def box23830_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram31_right.bind (run row23830Orientation.signs 24 0x60a4a0946094a964a07264a774a6a296a27676a4764294b064b0b690924074204253705390434351405194b054b1b051))).map Grid.toRows)
private def box23830_9_gram33_run0 : Option (Grid 12) := box23830_9_gram33_run0Rows.map Grid.ofRows
private theorem box23830_9_gram33_run0_eq : (box23830_9_gram31_right.bind (run row23830Orientation.signs 24 0x60a4a0946094a964a07264a774a6a296a27676a4764294b064b0b690924074204253705390434351405194b054b1b051)) = box23830_9_gram33_run0 := by decide +kernel

private theorem box23830_9_gram33_run : box23830_9_gram31_right.bind (run row23830Orientation.signs 24 0x60a4a0946094a964a07264a774a6a296a27676a4764294b064b0b690924074204253705390434351405194b054b1b051) = box23830_9_gram33_run0 :=
  box23830_9_gram33_run0_eq

def box23830_9_gram33 : Tree 12 := .close 24 0x60a4a0946094a964a07264a774a6a296a27676a4764294b064b0b690924074204253705390434351405194b054b1b051
private theorem box23830_9_gram33_checked : box23830_9_gram33.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box23830_9_gram33_run (by decide +kernel)

def box23830_9_gram31 : Tree 12 := .split 10 0x7385753273857532321073854351405121505310 1 11 (96523468651399) box23830_9_gram32 box23830_9_gram33
private theorem box23830_9_gram31_checked : box23830_9_gram31.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box23830_9_gram31_run box23830_9_gram31_left_eq box23830_9_gram31_right_eq box23830_9_gram32_checked box23830_9_gram33_checked

def box23830_9_gram29 : Tree 12 := .split 4 0x86b9b69054b1b051 0 5 (175242808594945) box23830_9_gram30 box23830_9_gram31
private theorem box23830_9_gram29_checked : box23830_9_gram29.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box23830_9_gram29_run box23830_9_gram29_left_eq box23830_9_gram29_right_eq box23830_9_gram30_checked box23830_9_gram31_checked

private def box23830_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram28_right.bind (run row23830Orientation.signs 4 0xa394b69054b1b051))).map Grid.toRows)
private def box23830_9_gram34_run0 : Option (Grid 12) := box23830_9_gram34_run0Rows.map Grid.ofRows
private theorem box23830_9_gram34_run0_eq : (box23830_9_gram28_right.bind (run row23830Orientation.signs 4 0xa394b69054b1b051)) = box23830_9_gram34_run0 := by decide +kernel

private theorem box23830_9_gram34_run : box23830_9_gram28_right.bind (run row23830Orientation.signs 4 0xa394b69054b1b051) = box23830_9_gram34_run0 :=
  box23830_9_gram34_run0_eq

private def box23830_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram34_run0 0 0 0 5 (175242808594945) false).map Grid.toRows)
private def box23830_9_gram34_left : Option (Grid 12) := box23830_9_gram34_leftRows.map Grid.ofRows
private theorem box23830_9_gram34_left_eq : splitChild? row23830Orientation.signs box23830_9_gram34_run0 0 0 0 5 (175242808594945) false = box23830_9_gram34_left := by decide +kernel

private def box23830_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram34_run0 0 0 0 5 (175242808594945) true).map Grid.toRows)
private def box23830_9_gram34_right : Option (Grid 12) := box23830_9_gram34_rightRows.map Grid.ofRows
private theorem box23830_9_gram34_right_eq : splitChild? row23830Orientation.signs box23830_9_gram34_run0 0 0 0 5 (175242808594945) true = box23830_9_gram34_right := by decide +kernel

private def box23830_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram34_left.bind (run row23830Orientation.signs 21 0x94a6a940a072a243a372425194b064b0b69021303210a3947053a243a37243514251b051405121505310))).map Grid.toRows)
private def box23830_9_gram35_run0 : Option (Grid 12) := box23830_9_gram35_run0Rows.map Grid.ofRows
private theorem box23830_9_gram35_run0_eq : (box23830_9_gram34_left.bind (run row23830Orientation.signs 21 0x94a6a940a072a243a372425194b064b0b69021303210a3947053a243a37243514251b051405121505310)) = box23830_9_gram35_run0 := by decide +kernel

private theorem box23830_9_gram35_run : box23830_9_gram34_left.bind (run row23830Orientation.signs 21 0x94a6a940a072a243a372425194b064b0b69021303210a3947053a243a37243514251b051405121505310) = box23830_9_gram35_run0 :=
  box23830_9_gram35_run0_eq

def box23830_9_gram35 : Tree 12 := .close 21 0x94a6a940a072a243a372425194b064b0b69021303210a3947053a243a37243514251b051405121505310
private theorem box23830_9_gram35_checked : box23830_9_gram35.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box23830_9_gram35_run (by decide +kernel)

private def box23830_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram34_right.bind (run row23830Orientation.signs 32 0x94a6a94094a6a072a940a243a372a072a296a243a372a940a0727053a243a3727385a243a3727532924073854253a243a372753294b064b03210738543514251b051405121505310))).map Grid.toRows)
private def box23830_9_gram36_run0 : Option (Grid 12) := box23830_9_gram36_run0Rows.map Grid.ofRows
private theorem box23830_9_gram36_run0_eq : (box23830_9_gram34_right.bind (run row23830Orientation.signs 32 0x94a6a94094a6a072a940a243a372a072a296a243a372a940a0727053a243a3727385a243a3727532924073854253a243a372753294b064b03210738543514251b051405121505310)) = box23830_9_gram36_run0 := by decide +kernel

private def box23830_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram36_run0.bind (run row23830Orientation.signs 4 0x94a6a94094a6a072))).map Grid.toRows)
private def box23830_9_gram36_run32 : Option (Grid 12) := box23830_9_gram36_run32Rows.map Grid.ofRows
private theorem box23830_9_gram36_run32_eq : (box23830_9_gram36_run0.bind (run row23830Orientation.signs 4 0x94a6a94094a6a072)) = box23830_9_gram36_run32 := by decide +kernel

private theorem box23830_9_gram36_run : box23830_9_gram34_right.bind (run row23830Orientation.signs 36 0x94a6a94094a6a072a940a243a372a072a296a243a372a940a0727053a243a3727385a243a3727532924073854253a243a372753294b064b03210738543514251b051405121505310) = box23830_9_gram36_run32 :=
  run_from_eq row23830Orientation.signs 32 4 0x94a6a94094a6a072a940a243a372a072a296a243a372a940a0727053a243a3727385a243a3727532924073854253a243a372753294b064b03210738543514251b051405121505310 box23830_9_gram36_run0_eq (box23830_9_gram36_run32_eq)

def box23830_9_gram36 : Tree 12 := .close 36 0x94a6a94094a6a072a940a243a372a072a296a243a372a940a0727053a243a3727385a243a3727532924073854253a243a372753294b064b03210738543514251b051405121505310
private theorem box23830_9_gram36_checked : box23830_9_gram36.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box23830_9_gram36_run (by decide +kernel)

def box23830_9_gram34 : Tree 12 := .split 4 0xa394b69054b1b051 0 5 (175242808594945) box23830_9_gram35 box23830_9_gram36
private theorem box23830_9_gram34_checked : box23830_9_gram34.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box23830_9_gram34_run box23830_9_gram34_left_eq box23830_9_gram34_right_eq box23830_9_gram35_checked box23830_9_gram36_checked

def box23830_9_gram28 : Tree 12 := .split 8 0x21303210213032107385703221505310 1 11 (102154704173667) box23830_9_gram29 box23830_9_gram34
private theorem box23830_9_gram28_checked : box23830_9_gram28.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram27_left = true :=
  Tree.checkToFrom_split_eq box23830_9_gram28_run box23830_9_gram28_left_eq box23830_9_gram28_right_eq box23830_9_gram29_checked box23830_9_gram34_checked

private theorem box23830_9_gram37_run : box23830_9_gram27_right.bind (run row23830Orientation.signs 0 0x0) = box23830_9_gram27_right :=
  run_from_zero row23830Orientation.signs 0 box23830_9_gram27_right

private def box23830_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram27_right 0 0 1 11 (102154704173667) false).map Grid.toRows)
private def box23830_9_gram37_left : Option (Grid 12) := box23830_9_gram37_leftRows.map Grid.ofRows
private theorem box23830_9_gram37_left_eq : splitChild? row23830Orientation.signs box23830_9_gram27_right 0 0 1 11 (102154704173667) false = box23830_9_gram37_left := by decide +kernel

private def box23830_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram27_right 0 0 1 11 (102154704173667) true).map Grid.toRows)
private def box23830_9_gram37_right : Option (Grid 12) := box23830_9_gram37_rightRows.map Grid.ofRows
private theorem box23830_9_gram37_right_eq : splitChild? row23830Orientation.signs box23830_9_gram27_right 0 0 1 11 (102154704173667) true = box23830_9_gram37_right := by decide +kernel

private def box23830_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram37_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_9_gram38_run0 : Option (Grid 12) := box23830_9_gram38_run0Rows.map Grid.ofRows
private theorem box23830_9_gram38_run0_eq : (box23830_9_gram37_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_9_gram38_run0 := by decide +kernel

private theorem box23830_9_gram38_run : box23830_9_gram37_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_9_gram38_run0 :=
  box23830_9_gram38_run0_eq

private def box23830_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram38_run0 0 0 0 5 (196735764336875) false).map Grid.toRows)
private def box23830_9_gram38_left : Option (Grid 12) := box23830_9_gram38_leftRows.map Grid.ofRows
private theorem box23830_9_gram38_left_eq : splitChild? row23830Orientation.signs box23830_9_gram38_run0 0 0 0 5 (196735764336875) false = box23830_9_gram38_left := by decide +kernel

private def box23830_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram38_run0 0 0 0 5 (196735764336875) true).map Grid.toRows)
private def box23830_9_gram38_right : Option (Grid 12) := box23830_9_gram38_rightRows.map Grid.ofRows
private theorem box23830_9_gram38_right_eq : splitChild? row23830Orientation.signs box23830_9_gram38_run0 0 0 0 5 (196735764336875) true = box23830_9_gram38_right := by decide +kernel

private def box23830_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram38_left.bind (run row23830Orientation.signs 17 0x6490904394b0904394b07053904394b03210738570324351b0514051325021505310))).map Grid.toRows)
private def box23830_9_gram39_run0 : Option (Grid 12) := box23830_9_gram39_run0Rows.map Grid.ofRows
private theorem box23830_9_gram39_run0_eq : (box23830_9_gram38_left.bind (run row23830Orientation.signs 17 0x6490904394b0904394b07053904394b03210738570324351b0514051325021505310)) = box23830_9_gram39_run0 := by decide +kernel

private theorem box23830_9_gram39_run : box23830_9_gram38_left.bind (run row23830Orientation.signs 17 0x6490904394b0904394b07053904394b03210738570324351b0514051325021505310) = box23830_9_gram39_run0 :=
  box23830_9_gram39_run0_eq

private def box23830_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram39_run0 0 0 1 11 (96523468651399) false).map Grid.toRows)
private def box23830_9_gram39_left : Option (Grid 12) := box23830_9_gram39_leftRows.map Grid.ofRows
private theorem box23830_9_gram39_left_eq : splitChild? row23830Orientation.signs box23830_9_gram39_run0 0 0 1 11 (96523468651399) false = box23830_9_gram39_left := by decide +kernel

private def box23830_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram39_run0 0 0 1 11 (96523468651399) true).map Grid.toRows)
private def box23830_9_gram39_right : Option (Grid 12) := box23830_9_gram39_rightRows.map Grid.ofRows
private theorem box23830_9_gram39_right_eq : splitChild? row23830Orientation.signs box23830_9_gram39_run0 0 0 1 11 (96523468651399) true = box23830_9_gram39_right := by decide +kernel

private def box23830_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram39_left.bind (run row23830Orientation.signs 31 0x7640742064a742a774a6a296a27676a47642703264b0b69092403240742064a774a676a44253904376424351405194b064b0b69032407420425354b1b051))).map Grid.toRows)
private def box23830_9_gram40_run0 : Option (Grid 12) := box23830_9_gram40_run0Rows.map Grid.ofRows
private theorem box23830_9_gram40_run0_eq : (box23830_9_gram39_left.bind (run row23830Orientation.signs 31 0x7640742064a742a774a6a296a27676a47642703264b0b69092403240742064a774a676a44253904376424351405194b064b0b69032407420425354b1b051)) = box23830_9_gram40_run0 := by decide +kernel

private theorem box23830_9_gram40_run : box23830_9_gram39_left.bind (run row23830Orientation.signs 31 0x7640742064a742a774a6a296a27676a47642703264b0b69092403240742064a774a676a44253904376424351405194b064b0b69032407420425354b1b051) = box23830_9_gram40_run0 :=
  box23830_9_gram40_run0_eq

def box23830_9_gram40 : Tree 12 := .close 31 0x7640742064a742a774a6a296a27676a47642703264b0b69092403240742064a774a676a44253904376424351405194b064b0b69032407420425354b1b051
private theorem box23830_9_gram40_checked : box23830_9_gram40.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box23830_9_gram40_run (by decide +kernel)

private def box23830_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram39_right.bind (run row23830Orientation.signs 22 0xa094a964a07264a774a6a296a27676a4764294b064b0b690649092407420425390434351405194b054b1b051))).map Grid.toRows)
private def box23830_9_gram41_run0 : Option (Grid 12) := box23830_9_gram41_run0Rows.map Grid.ofRows
private theorem box23830_9_gram41_run0_eq : (box23830_9_gram39_right.bind (run row23830Orientation.signs 22 0xa094a964a07264a774a6a296a27676a4764294b064b0b690649092407420425390434351405194b054b1b051)) = box23830_9_gram41_run0 := by decide +kernel

private theorem box23830_9_gram41_run : box23830_9_gram39_right.bind (run row23830Orientation.signs 22 0xa094a964a07264a774a6a296a27676a4764294b064b0b690649092407420425390434351405194b054b1b051) = box23830_9_gram41_run0 :=
  box23830_9_gram41_run0_eq

def box23830_9_gram41 : Tree 12 := .close 22 0xa094a964a07264a774a6a296a27676a4764294b064b0b690649092407420425390434351405194b054b1b051
private theorem box23830_9_gram41_checked : box23830_9_gram41.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box23830_9_gram41_run (by decide +kernel)

def box23830_9_gram39 : Tree 12 := .split 17 0x6490904394b0904394b07053904394b03210738570324351b0514051325021505310 1 11 (96523468651399) box23830_9_gram40 box23830_9_gram41
private theorem box23830_9_gram39_checked : box23830_9_gram39.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box23830_9_gram39_run box23830_9_gram39_left_eq box23830_9_gram39_right_eq box23830_9_gram40_checked box23830_9_gram41_checked

private def box23830_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram38_right.bind (run row23830Orientation.signs 17 0x9043703294b0649032102153904394b0904394b0321073854351b051405121505310))).map Grid.toRows)
private def box23830_9_gram42_run0 : Option (Grid 12) := box23830_9_gram42_run0Rows.map Grid.ofRows
private theorem box23830_9_gram42_run0_eq : (box23830_9_gram38_right.bind (run row23830Orientation.signs 17 0x9043703294b0649032102153904394b0904394b0321073854351b051405121505310)) = box23830_9_gram42_run0 := by decide +kernel

private theorem box23830_9_gram42_run : box23830_9_gram38_right.bind (run row23830Orientation.signs 17 0x9043703294b0649032102153904394b0904394b0321073854351b051405121505310) = box23830_9_gram42_run0 :=
  box23830_9_gram42_run0_eq

private def box23830_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram42_run0 0 0 1 11 (96523468651399) false).map Grid.toRows)
private def box23830_9_gram42_left : Option (Grid 12) := box23830_9_gram42_leftRows.map Grid.ofRows
private theorem box23830_9_gram42_left_eq : splitChild? row23830Orientation.signs box23830_9_gram42_run0 0 0 1 11 (96523468651399) false = box23830_9_gram42_left := by decide +kernel

private def box23830_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram42_run0 0 0 1 11 (96523468651399) true).map Grid.toRows)
private def box23830_9_gram42_right : Option (Grid 12) := box23830_9_gram42_rightRows.map Grid.ofRows
private theorem box23830_9_gram42_right_eq : splitChild? row23830Orientation.signs box23830_9_gram42_run0 0 0 1 11 (96523468651399) true = box23830_9_gram42_right := by decide +kernel

private def box23830_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram42_left.bind (run row23830Orientation.signs 32 0xa0646493a072607276427042742063b864a742a774a6a296a276867576a4867265727642753286b1654194b064b061b0b690649092403240742086b963b974a676a4425390437652703243514051654194b064b061b0b690324074208253425385b154b1b351b051))).map Grid.toRows)
private def box23830_9_gram43_run0 : Option (Grid 12) := box23830_9_gram43_run0Rows.map Grid.ofRows
private theorem box23830_9_gram43_run0_eq : (box23830_9_gram42_left.bind (run row23830Orientation.signs 32 0xa0646493a072607276427042742063b864a742a774a6a296a276867576a4867265727642753286b1654194b064b061b0b690649092403240742086b963b974a676a4425390437652703243514051654194b064b061b0b690324074208253425385b154b1b351b051)) = box23830_9_gram43_run0 := by decide +kernel

private def box23830_9_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram43_run0.bind (run row23830Orientation.signs 20 0xa0646493a072607276427042742063b864a742a774a6a296a276867576a4867265727642753286b1))).map Grid.toRows)
private def box23830_9_gram43_run32 : Option (Grid 12) := box23830_9_gram43_run32Rows.map Grid.ofRows
private theorem box23830_9_gram43_run32_eq : (box23830_9_gram43_run0.bind (run row23830Orientation.signs 20 0xa0646493a072607276427042742063b864a742a774a6a296a276867576a4867265727642753286b1)) = box23830_9_gram43_run32 := by decide +kernel

private theorem box23830_9_gram43_run : box23830_9_gram42_left.bind (run row23830Orientation.signs 52 0xa0646493a072607276427042742063b864a742a774a6a296a276867576a4867265727642753286b1654194b064b061b0b690649092403240742086b963b974a676a4425390437652703243514051654194b064b061b0b690324074208253425385b154b1b351b051) = box23830_9_gram43_run32 :=
  run_from_eq row23830Orientation.signs 32 20 0xa0646493a072607276427042742063b864a742a774a6a296a276867576a4867265727642753286b1654194b064b061b0b690649092403240742086b963b974a676a4425390437652703243514051654194b064b061b0b690324074208253425385b154b1b351b051 box23830_9_gram43_run0_eq (box23830_9_gram43_run32_eq)

def box23830_9_gram43 : Tree 12 := .close 52 0xa0646493a072607276427042742063b864a742a774a6a296a276867576a4867265727642753286b1654194b064b061b0b690649092403240742086b963b974a676a4425390437652703243514051654194b064b061b0b690324074208253425385b154b1b351b051
private theorem box23830_9_gram43_checked : box23830_9_gram43.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram42_left = true :=
  Tree.checkToFrom_close_eq box23830_9_gram43_run (by decide +kernel)

private def box23830_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram42_right.bind (run row23830Orientation.signs 32 0xa974a96497649783734294b064b0b690742064a742a774a6a296a2767385976576a44253904365727652654194b064b061b0b6906490924032407420951074a676a44253904397627652703243514051654194b064b091b061b0b69092403240742098b3425385b154b1b351b051))).map Grid.toRows)
private def box23830_9_gram44_run0 : Option (Grid 12) := box23830_9_gram44_run0Rows.map Grid.ofRows
private theorem box23830_9_gram44_run0_eq : (box23830_9_gram42_right.bind (run row23830Orientation.signs 32 0xa974a96497649783734294b064b0b690742064a742a774a6a296a2767385976576a44253904365727652654194b064b061b0b6906490924032407420951074a676a44253904397627652703243514051654194b064b091b061b0b69092403240742098b3425385b154b1b351b051)) = box23830_9_gram44_run0 := by decide +kernel

private def box23830_9_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram44_run0.bind (run row23830Orientation.signs 23 0xa974a96497649783734294b064b0b690742064a742a774a6a296a2767385976576a44253904365727652654194b0))).map Grid.toRows)
private def box23830_9_gram44_run32 : Option (Grid 12) := box23830_9_gram44_run32Rows.map Grid.ofRows
private theorem box23830_9_gram44_run32_eq : (box23830_9_gram44_run0.bind (run row23830Orientation.signs 23 0xa974a96497649783734294b064b0b690742064a742a774a6a296a2767385976576a44253904365727652654194b0)) = box23830_9_gram44_run32 := by decide +kernel

private theorem box23830_9_gram44_run : box23830_9_gram42_right.bind (run row23830Orientation.signs 55 0xa974a96497649783734294b064b0b690742064a742a774a6a296a2767385976576a44253904365727652654194b064b061b0b6906490924032407420951074a676a44253904397627652703243514051654194b064b091b061b0b69092403240742098b3425385b154b1b351b051) = box23830_9_gram44_run32 :=
  run_from_eq row23830Orientation.signs 32 23 0xa974a96497649783734294b064b0b690742064a742a774a6a296a2767385976576a44253904365727652654194b064b061b0b6906490924032407420951074a676a44253904397627652703243514051654194b064b091b061b0b69092403240742098b3425385b154b1b351b051 box23830_9_gram44_run0_eq (box23830_9_gram44_run32_eq)

def box23830_9_gram44 : Tree 12 := .close 55 0xa974a96497649783734294b064b0b690742064a742a774a6a296a2767385976576a44253904365727652654194b064b061b0b6906490924032407420951074a676a44253904397627652703243514051654194b064b091b061b0b69092403240742098b3425385b154b1b351b051
private theorem box23830_9_gram44_checked : box23830_9_gram44.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box23830_9_gram44_run (by decide +kernel)

def box23830_9_gram42 : Tree 12 := .split 17 0x9043703294b0649032102153904394b0904394b0321073854351b051405121505310 1 11 (96523468651399) box23830_9_gram43 box23830_9_gram44
private theorem box23830_9_gram42_checked : box23830_9_gram42.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram38_right = true :=
  Tree.checkToFrom_split_eq box23830_9_gram42_run box23830_9_gram42_left_eq box23830_9_gram42_right_eq box23830_9_gram43_checked box23830_9_gram44_checked

def box23830_9_gram38 : Tree 12 := .split 1 0x54b1 0 5 (196735764336875) box23830_9_gram39 box23830_9_gram42
private theorem box23830_9_gram38_checked : box23830_9_gram38.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box23830_9_gram38_run box23830_9_gram38_left_eq box23830_9_gram38_right_eq box23830_9_gram39_checked box23830_9_gram42_checked

private def box23830_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram37_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_9_gram45_run0 : Option (Grid 12) := box23830_9_gram45_run0Rows.map Grid.ofRows
private theorem box23830_9_gram45_run0_eq : (box23830_9_gram37_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_9_gram45_run0 := by decide +kernel

private theorem box23830_9_gram45_run : box23830_9_gram37_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_9_gram45_run0 :=
  box23830_9_gram45_run0_eq

private def box23830_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram45_run0 0 0 0 5 (196735764336875) false).map Grid.toRows)
private def box23830_9_gram45_left : Option (Grid 12) := box23830_9_gram45_leftRows.map Grid.ofRows
private theorem box23830_9_gram45_left_eq : splitChild? row23830Orientation.signs box23830_9_gram45_run0 0 0 0 5 (196735764336875) false = box23830_9_gram45_left := by decide +kernel

private def box23830_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram45_run0 0 0 0 5 (196735764336875) true).map Grid.toRows)
private def box23830_9_gram45_right : Option (Grid 12) := box23830_9_gram45_rightRows.map Grid.ofRows
private theorem box23830_9_gram45_right_eq : splitChild? row23830Orientation.signs box23830_9_gram45_run0 0 0 0 5 (196735764336875) true = box23830_9_gram45_right := by decide +kernel

private def box23830_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram45_left.bind (run row23830Orientation.signs 16 0xa243a37242537053a243a37232107385a3944253703243514051325021505310))).map Grid.toRows)
private def box23830_9_gram46_run0 : Option (Grid 12) := box23830_9_gram46_run0Rows.map Grid.ofRows
private theorem box23830_9_gram46_run0_eq : (box23830_9_gram45_left.bind (run row23830Orientation.signs 16 0xa243a37242537053a243a37232107385a3944253703243514051325021505310)) = box23830_9_gram46_run0 := by decide +kernel

private theorem box23830_9_gram46_run : box23830_9_gram45_left.bind (run row23830Orientation.signs 16 0xa243a37242537053a243a37232107385a3944253703243514051325021505310) = box23830_9_gram46_run0 :=
  box23830_9_gram46_run0_eq

private def box23830_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram46_run0 0 0 1 11 (107785939695935) false).map Grid.toRows)
private def box23830_9_gram46_left : Option (Grid 12) := box23830_9_gram46_leftRows.map Grid.ofRows
private theorem box23830_9_gram46_left_eq : splitChild? row23830Orientation.signs box23830_9_gram46_run0 0 0 1 11 (107785939695935) false = box23830_9_gram46_left := by decide +kernel

private def box23830_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram46_run0 0 0 1 11 (107785939695935) true).map Grid.toRows)
private def box23830_9_gram46_right : Option (Grid 12) := box23830_9_gram46_rightRows.map Grid.ofRows
private theorem box23830_9_gram46_right_eq : splitChild? row23830Orientation.signs box23830_9_gram46_run0 0 0 1 11 (107785939695935) true = box23830_9_gram46_right := by decide +kernel

private def box23830_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram46_left.bind (run row23830Orientation.signs 32 0xa096a07676a470a460a4a094a964a0727652654194b064b061b0b690a94064a774a6a296a27676a49043a0727652654194b064b061b0b6906490924074204253a2439043a3724351405194b03240425354b1b051))).map Grid.toRows)
private def box23830_9_gram47_run0 : Option (Grid 12) := box23830_9_gram47_run0Rows.map Grid.ofRows
private theorem box23830_9_gram47_run0_eq : (box23830_9_gram46_left.bind (run row23830Orientation.signs 32 0xa096a07676a470a460a4a094a964a0727652654194b064b061b0b690a94064a774a6a296a27676a49043a0727652654194b064b061b0b6906490924074204253a2439043a3724351405194b03240425354b1b051)) = box23830_9_gram47_run0 := by decide +kernel

private def box23830_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram47_run0.bind (run row23830Orientation.signs 10 0xa096a07676a470a460a4a094a964a07276526541))).map Grid.toRows)
private def box23830_9_gram47_run32 : Option (Grid 12) := box23830_9_gram47_run32Rows.map Grid.ofRows
private theorem box23830_9_gram47_run32_eq : (box23830_9_gram47_run0.bind (run row23830Orientation.signs 10 0xa096a07676a470a460a4a094a964a07276526541)) = box23830_9_gram47_run32 := by decide +kernel

private theorem box23830_9_gram47_run : box23830_9_gram46_left.bind (run row23830Orientation.signs 42 0xa096a07676a470a460a4a094a964a0727652654194b064b061b0b690a94064a774a6a296a27676a49043a0727652654194b064b061b0b6906490924074204253a2439043a3724351405194b03240425354b1b051) = box23830_9_gram47_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0xa096a07676a470a460a4a094a964a0727652654194b064b061b0b690a94064a774a6a296a27676a49043a0727652654194b064b061b0b6906490924074204253a2439043a3724351405194b03240425354b1b051 box23830_9_gram47_run0_eq (box23830_9_gram47_run32_eq)

def box23830_9_gram47 : Tree 12 := .close 42 0xa096a07676a470a460a4a094a964a0727652654194b064b061b0b690a94064a774a6a296a27676a49043a0727652654194b064b061b0b6906490924074204253a2439043a3724351405194b03240425354b1b051
private theorem box23830_9_gram47_checked : box23830_9_gram47.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box23830_9_gram47_run (by decide +kernel)

private def box23830_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram46_right.bind (run row23830Orientation.signs 26 0x42a6a296a27676a4a940924064a774a676a4a0727652654194b064b061b0b69074204253a24390434351405194b0425354b1b051))).map Grid.toRows)
private def box23830_9_gram48_run0 : Option (Grid 12) := box23830_9_gram48_run0Rows.map Grid.ofRows
private theorem box23830_9_gram48_run0_eq : (box23830_9_gram46_right.bind (run row23830Orientation.signs 26 0x42a6a296a27676a4a940924064a774a676a4a0727652654194b064b061b0b69074204253a24390434351405194b0425354b1b051)) = box23830_9_gram48_run0 := by decide +kernel

private theorem box23830_9_gram48_run : box23830_9_gram46_right.bind (run row23830Orientation.signs 26 0x42a6a296a27676a4a940924064a774a676a4a0727652654194b064b061b0b69074204253a24390434351405194b0425354b1b051) = box23830_9_gram48_run0 :=
  box23830_9_gram48_run0_eq

def box23830_9_gram48 : Tree 12 := .close 26 0x42a6a296a27676a4a940924064a774a676a4a0727652654194b064b061b0b69074204253a24390434351405194b0425354b1b051
private theorem box23830_9_gram48_checked : box23830_9_gram48.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box23830_9_gram48_run (by decide +kernel)

def box23830_9_gram46 : Tree 12 := .split 16 0xa243a37242537053a243a37232107385a3944253703243514051325021505310 1 11 (107785939695935) box23830_9_gram47 box23830_9_gram48
private theorem box23830_9_gram46_checked : box23830_9_gram46.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box23830_9_gram46_run box23830_9_gram46_left_eq box23830_9_gram46_right_eq box23830_9_gram47_checked box23830_9_gram48_checked

private def box23830_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram45_right.bind (run row23830Orientation.signs 16 0xa2439043a37294b032404253904394b032107385a3944351b051405121505310))).map Grid.toRows)
private def box23830_9_gram49_run0 : Option (Grid 12) := box23830_9_gram49_run0Rows.map Grid.ofRows
private theorem box23830_9_gram49_run0_eq : (box23830_9_gram45_right.bind (run row23830Orientation.signs 16 0xa2439043a37294b032404253904394b032107385a3944351b051405121505310)) = box23830_9_gram49_run0 := by decide +kernel

private theorem box23830_9_gram49_run : box23830_9_gram45_right.bind (run row23830Orientation.signs 16 0xa2439043a37294b032404253904394b032107385a3944351b051405121505310) = box23830_9_gram49_run0 :=
  box23830_9_gram49_run0_eq

private def box23830_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram49_run0 0 0 1 11 (107785939695935) false).map Grid.toRows)
private def box23830_9_gram49_left : Option (Grid 12) := box23830_9_gram49_leftRows.map Grid.ofRows
private theorem box23830_9_gram49_left_eq : splitChild? row23830Orientation.signs box23830_9_gram49_run0 0 0 1 11 (107785939695935) false = box23830_9_gram49_left := by decide +kernel

private def box23830_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram49_run0 0 0 1 11 (107785939695935) true).map Grid.toRows)
private def box23830_9_gram49_right : Option (Grid 12) := box23830_9_gram49_rightRows.map Grid.ofRows
private theorem box23830_9_gram49_right_eq : splitChild? row23830Orientation.signs box23830_9_gram49_run0 0 0 1 11 (107785939695935) true = box23830_9_gram49_right := by decide +kernel

private def box23830_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram49_left.bind (run row23830Orientation.signs 31 0x60a4a094a964a07264b0b69064a774a6a296a27676a490437652654194b064b061b0b6906490924074204253904370324351405194b03240425354b1b051))).map Grid.toRows)
private def box23830_9_gram50_run0 : Option (Grid 12) := box23830_9_gram50_run0Rows.map Grid.ofRows
private theorem box23830_9_gram50_run0_eq : (box23830_9_gram49_left.bind (run row23830Orientation.signs 31 0x60a4a094a964a07264b0b69064a774a6a296a27676a490437652654194b064b061b0b6906490924074204253904370324351405194b03240425354b1b051)) = box23830_9_gram50_run0 := by decide +kernel

private theorem box23830_9_gram50_run : box23830_9_gram49_left.bind (run row23830Orientation.signs 31 0x60a4a094a964a07264b0b69064a774a6a296a27676a490437652654194b064b061b0b6906490924074204253904370324351405194b03240425354b1b051) = box23830_9_gram50_run0 :=
  box23830_9_gram50_run0_eq

def box23830_9_gram50 : Tree 12 := .close 31 0x60a4a094a964a07264b0b69064a774a6a296a27676a490437652654194b064b061b0b6906490924074204253904370324351405194b03240425354b1b051
private theorem box23830_9_gram50_checked : box23830_9_gram50.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram49_left = true :=
  Tree.checkToFrom_close_eq box23830_9_gram50_run (by decide +kernel)

private def box23830_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram49_right.bind (run row23830Orientation.signs 32 0xa09660a4a964a064a072a0b1a041a1b0ba40a94064a774a676a4a164a243a372a07276527032654194b064b061b0b690649032407420ba94a2439043a37270324351405194b03240425354b1b051))).map Grid.toRows)
private def box23830_9_gram51_run0 : Option (Grid 12) := box23830_9_gram51_run0Rows.map Grid.ofRows
private theorem box23830_9_gram51_run0_eq : (box23830_9_gram49_right.bind (run row23830Orientation.signs 32 0xa09660a4a964a064a072a0b1a041a1b0ba40a94064a774a676a4a164a243a372a07276527032654194b064b061b0b690649032407420ba94a2439043a37270324351405194b03240425354b1b051)) = box23830_9_gram51_run0 := by decide +kernel

private def box23830_9_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram51_run0.bind (run row23830Orientation.signs 7 0xa09660a4a964a064a072a0b1a041))).map Grid.toRows)
private def box23830_9_gram51_run32 : Option (Grid 12) := box23830_9_gram51_run32Rows.map Grid.ofRows
private theorem box23830_9_gram51_run32_eq : (box23830_9_gram51_run0.bind (run row23830Orientation.signs 7 0xa09660a4a964a064a072a0b1a041)) = box23830_9_gram51_run32 := by decide +kernel

private theorem box23830_9_gram51_run : box23830_9_gram49_right.bind (run row23830Orientation.signs 39 0xa09660a4a964a064a072a0b1a041a1b0ba40a94064a774a676a4a164a243a372a07276527032654194b064b061b0b690649032407420ba94a2439043a37270324351405194b03240425354b1b051) = box23830_9_gram51_run32 :=
  run_from_eq row23830Orientation.signs 32 7 0xa09660a4a964a064a072a0b1a041a1b0ba40a94064a774a676a4a164a243a372a07276527032654194b064b061b0b690649032407420ba94a2439043a37270324351405194b03240425354b1b051 box23830_9_gram51_run0_eq (box23830_9_gram51_run32_eq)

def box23830_9_gram51 : Tree 12 := .close 39 0xa09660a4a964a064a072a0b1a041a1b0ba40a94064a774a676a4a164a243a372a07276527032654194b064b061b0b690649032407420ba94a2439043a37270324351405194b03240425354b1b051
private theorem box23830_9_gram51_checked : box23830_9_gram51.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box23830_9_gram51_run (by decide +kernel)

def box23830_9_gram49 : Tree 12 := .split 16 0xa2439043a37294b032404253904394b032107385a3944351b051405121505310 1 11 (107785939695935) box23830_9_gram50 box23830_9_gram51
private theorem box23830_9_gram49_checked : box23830_9_gram49.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram45_right = true :=
  Tree.checkToFrom_split_eq box23830_9_gram49_run box23830_9_gram49_left_eq box23830_9_gram49_right_eq box23830_9_gram50_checked box23830_9_gram51_checked

def box23830_9_gram45 : Tree 12 := .split 1 0x54b1 0 5 (196735764336875) box23830_9_gram46 box23830_9_gram49
private theorem box23830_9_gram45_checked : box23830_9_gram45.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram37_right = true :=
  Tree.checkToFrom_split_eq box23830_9_gram45_run box23830_9_gram45_left_eq box23830_9_gram45_right_eq box23830_9_gram46_checked box23830_9_gram49_checked

def box23830_9_gram37 : Tree 12 := .split 0 0x0 1 11 (102154704173667) box23830_9_gram38 box23830_9_gram45
private theorem box23830_9_gram37_checked : box23830_9_gram37.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box23830_9_gram37_run box23830_9_gram37_left_eq box23830_9_gram37_right_eq box23830_9_gram38_checked box23830_9_gram45_checked

def box23830_9_gram27 : Tree 12 := .split 0 0x0 0 5 (185989286465910) box23830_9_gram28 box23830_9_gram37
theorem box23830_9_gram27_checked : box23830_9_gram27.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box23830_9_gram27_run box23830_9_gram27_left_eq box23830_9_gram27_right_eq box23830_9_gram28_checked box23830_9_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
