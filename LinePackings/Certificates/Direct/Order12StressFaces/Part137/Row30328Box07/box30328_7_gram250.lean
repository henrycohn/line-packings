module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

/-! # Gram checks for row 30328 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_7_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram249_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_7_gram250_run0 : Option (Grid 12) := box30328_7_gram250_run0Rows.map Grid.ofRows
private theorem box30328_7_gram250_run0_eq : (box30328_7_gram249_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_7_gram250_run0 := by decide +kernel

private theorem box30328_7_gram250_run : box30328_7_gram249_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_7_gram250_run0 :=
  box30328_7_gram250_run0_eq

private def box30328_7_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram250_run0 0 0 0 7 (134803401766387) false).map Grid.toRows)
private def box30328_7_gram250_left : Option (Grid 12) := box30328_7_gram250_leftRows.map Grid.ofRows
private theorem box30328_7_gram250_left_eq : splitChild? row30328Orientation.signs box30328_7_gram250_run0 0 0 0 7 (134803401766387) false = box30328_7_gram250_left := by decide +kernel

private def box30328_7_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram250_run0 0 0 0 7 (134803401766387) true).map Grid.toRows)
private def box30328_7_gram250_right : Option (Grid 12) := box30328_7_gram250_rightRows.map Grid.ofRows
private theorem box30328_7_gram250_right_eq : splitChild? row30328Orientation.signs box30328_7_gram250_run0 0 0 0 7 (134803401766387) true = box30328_7_gram250_right := by decide +kernel

private theorem box30328_7_gram251_run : box30328_7_gram250_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram250_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram250_left

private def box30328_7_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram250_left 0 0 5 7 (-137600055727039) false).map Grid.toRows)
private def box30328_7_gram251_left : Option (Grid 12) := box30328_7_gram251_leftRows.map Grid.ofRows
private theorem box30328_7_gram251_left_eq : splitChild? row30328Orientation.signs box30328_7_gram250_left 0 0 5 7 (-137600055727039) false = box30328_7_gram251_left := by decide +kernel

private def box30328_7_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram250_left 0 0 5 7 (-137600055727039) true).map Grid.toRows)
private def box30328_7_gram251_right : Option (Grid 12) := box30328_7_gram251_rightRows.map Grid.ofRows
private theorem box30328_7_gram251_right_eq : splitChild? row30328Orientation.signs box30328_7_gram250_left 0 0 5 7 (-137600055727039) true = box30328_7_gram251_right := by decide +kernel

private def box30328_7_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram251_left.bind (run row30328Orientation.signs 20 0x72a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a071a5a07272a0a1b5b2a5ba75a072))).map Grid.toRows)
private def box30328_7_gram252_run0 : Option (Grid 12) := box30328_7_gram252_run0Rows.map Grid.ofRows
private theorem box30328_7_gram252_run0_eq : (box30328_7_gram251_left.bind (run row30328Orientation.signs 20 0x72a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a071a5a07272a0a1b5b2a5ba75a072)) = box30328_7_gram252_run0 := by decide +kernel

private theorem box30328_7_gram252_run : box30328_7_gram251_left.bind (run row30328Orientation.signs 20 0x72a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a071a5a07272a0a1b5b2a5ba75a072) = box30328_7_gram252_run0 :=
  box30328_7_gram252_run0_eq

private def box30328_7_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram252_run0 0 0 0 5 (123059697599744) false).map Grid.toRows)
private def box30328_7_gram252_left : Option (Grid 12) := box30328_7_gram252_leftRows.map Grid.ofRows
private theorem box30328_7_gram252_left_eq : splitChild? row30328Orientation.signs box30328_7_gram252_run0 0 0 0 5 (123059697599744) false = box30328_7_gram252_left := by decide +kernel

private def box30328_7_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram252_run0 0 0 0 5 (123059697599744) true).map Grid.toRows)
private def box30328_7_gram252_right : Option (Grid 12) := box30328_7_gram252_rightRows.map Grid.ofRows
private theorem box30328_7_gram252_right_eq : splitChild? row30328Orientation.signs box30328_7_gram252_run0 0 0 0 5 (123059697599744) true = box30328_7_gram252_right := by decide +kernel

private def box30328_7_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram252_left.bind (run row30328Orientation.signs 32 0xb26565838653637265b086505320b210321063b853b731b772b5b1a5a175b07380536072b352b052865071305310b2107210321053b771a5b073a17231726072b3a032707210b0a771a5a372a172a072b052b271a05132707210a1b771a5a172712031202150))).map Grid.toRows)
private def box30328_7_gram253_run0 : Option (Grid 12) := box30328_7_gram253_run0Rows.map Grid.ofRows
private theorem box30328_7_gram253_run0_eq : (box30328_7_gram252_left.bind (run row30328Orientation.signs 32 0xb26565838653637265b086505320b210321063b853b731b772b5b1a5a175b07380536072b352b052865071305310b2107210321053b771a5b073a17231726072b3a032707210b0a771a5a372a172a072b052b271a05132707210a1b771a5a172712031202150)) = box30328_7_gram253_run0 := by decide +kernel

private def box30328_7_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram253_run0.bind (run row30328Orientation.signs 19 0xb26565838653637265b086505320b210321063b853b731b772b5b1a5a175b07380536072b352))).map Grid.toRows)
private def box30328_7_gram253_run32 : Option (Grid 12) := box30328_7_gram253_run32Rows.map Grid.ofRows
private theorem box30328_7_gram253_run32_eq : (box30328_7_gram253_run0.bind (run row30328Orientation.signs 19 0xb26565838653637265b086505320b210321063b853b731b772b5b1a5a175b07380536072b352)) = box30328_7_gram253_run32 := by decide +kernel

private theorem box30328_7_gram253_run : box30328_7_gram252_left.bind (run row30328Orientation.signs 51 0xb26565838653637265b086505320b210321063b853b731b772b5b1a5a175b07380536072b352b052865071305310b2107210321053b771a5b073a17231726072b3a032707210b0a771a5a372a172a072b052b271a05132707210a1b771a5a172712031202150) = box30328_7_gram253_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0xb26565838653637265b086505320b210321063b853b731b772b5b1a5a175b07380536072b352b052865071305310b2107210321053b771a5b073a17231726072b3a032707210b0a771a5a372a172a072b052b271a05132707210a1b771a5a172712031202150 box30328_7_gram253_run0_eq (box30328_7_gram253_run32_eq)

def box30328_7_gram253 : Tree 12 := .close 51 0xb26565838653637265b086505320b210321063b853b731b772b5b1a5a175b07380536072b352b052865071305310b2107210321053b771a5b073a17231726072b3a032707210b0a771a5a372a172a072b052b271a05132707210a1b771a5a172712031202150
private theorem box30328_7_gram253_checked : box30328_7_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram252_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram253_run (by decide +kernel)

private def box30328_7_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram252_right.bind (run row30328Orientation.signs 32 0xa0b5b073b052a051b3a072a0b210a0b5b073a372a172b052a051b3a072a03270b210a0b571a5b073a372a172b052b271a051b3a072a03270b0a5a372a172b052b271a05172a03270a0b571a5a172b052b271a05172a0a0b571a5a172b052b271a05172a071a5a172a05172a071a5a172a05172a071a5a172a05171a5b3a2a372a172327071a5a17272a071203120a0b5b0522150))).map Grid.toRows)
private def box30328_7_gram254_run0 : Option (Grid 12) := box30328_7_gram254_run0Rows.map Grid.ofRows
private theorem box30328_7_gram254_run0_eq : (box30328_7_gram252_right.bind (run row30328Orientation.signs 32 0xa0b5b073b052a051b3a072a0b210a0b5b073a372a172b052a051b3a072a03270b210a0b571a5b073a372a172b052b271a051b3a072a03270b0a5a372a172b052b271a05172a03270a0b571a5a172b052b271a05172a0a0b571a5a172b052b271a05172a071a5a172a05172a071a5a172a05172a071a5a172a05171a5b3a2a372a172327071a5a17272a071203120a0b5b0522150)) = box30328_7_gram254_run0 := by decide +kernel

private def box30328_7_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram254_run0.bind (run row30328Orientation.signs 32 0xa0b5b073b052a051b3a072a0b210a0b5b073a372a172b052a051b3a072a03270b210a0b571a5b073a372a172b052b271a051b3a072a03270b0a5a372a172b052b271a05172a03270a0b571a5a172b052b271a051))).map Grid.toRows)
private def box30328_7_gram254_run32 : Option (Grid 12) := box30328_7_gram254_run32Rows.map Grid.ofRows
private theorem box30328_7_gram254_run32_eq : (box30328_7_gram254_run0.bind (run row30328Orientation.signs 32 0xa0b5b073b052a051b3a072a0b210a0b5b073a372a172b052a051b3a072a03270b210a0b571a5b073a372a172b052b271a051b3a072a03270b0a5a372a172b052b271a05172a03270a0b571a5a172b052b271a051)) = box30328_7_gram254_run32 := by decide +kernel

private def box30328_7_gram254_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram254_run32.bind (run row30328Orientation.signs 10 0xa0b5b073b052a051b3a072a0b210a0b5b073a372))).map Grid.toRows)
private def box30328_7_gram254_run64 : Option (Grid 12) := box30328_7_gram254_run64Rows.map Grid.ofRows
private theorem box30328_7_gram254_run64_eq : (box30328_7_gram254_run32.bind (run row30328Orientation.signs 10 0xa0b5b073b052a051b3a072a0b210a0b5b073a372)) = box30328_7_gram254_run64 := by decide +kernel

private theorem box30328_7_gram254_run : box30328_7_gram252_right.bind (run row30328Orientation.signs 74 0xa0b5b073b052a051b3a072a0b210a0b5b073a372a172b052a051b3a072a03270b210a0b571a5b073a372a172b052b271a051b3a072a03270b0a5a372a172b052b271a05172a03270a0b571a5a172b052b271a05172a0a0b571a5a172b052b271a05172a071a5a172a05172a071a5a172a05172a071a5a172a05171a5b3a2a372a172327071a5a17272a071203120a0b5b0522150) = box30328_7_gram254_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0xa0b5b073b052a051b3a072a0b210a0b5b073a372a172b052a051b3a072a03270b210a0b571a5b073a372a172b052b271a051b3a072a03270b0a5a372a172b052b271a05172a03270a0b571a5a172b052b271a05172a0a0b571a5a172b052b271a05172a071a5a172a05172a071a5a172a05172a071a5a172a05171a5b3a2a372a172327071a5a17272a071203120a0b5b0522150 box30328_7_gram254_run0_eq (run_from_eq row30328Orientation.signs 32 10 0xa0b5b073b052a051b3a072a0b210a0b5b073a372a172b052a051b3a072a03270b210a0b571a5b073a372a172b052b271a051b3a072a03270b0a5a372a172b052b271a05172a03270a0b571a5a172b052b271a051 box30328_7_gram254_run32_eq (box30328_7_gram254_run64_eq))

private def box30328_7_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram254_run64 0 0 0 7 (123059697599744) false).map Grid.toRows)
private def box30328_7_gram254_left : Option (Grid 12) := box30328_7_gram254_leftRows.map Grid.ofRows
private theorem box30328_7_gram254_left_eq : splitChild? row30328Orientation.signs box30328_7_gram254_run64 0 0 0 7 (123059697599744) false = box30328_7_gram254_left := by decide +kernel

private def box30328_7_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram254_run64 0 0 0 7 (123059697599744) true).map Grid.toRows)
private def box30328_7_gram254_right : Option (Grid 12) := box30328_7_gram254_rightRows.map Grid.ofRows
private theorem box30328_7_gram254_right_eq : splitChild? row30328Orientation.signs box30328_7_gram254_run64 0 0 0 7 (123059697599744) true = box30328_7_gram254_right := by decide +kernel

private def box30328_7_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram254_left.bind (run row30328Orientation.signs 28 0x8276867565838673875382536372635265b05320321053b7b07331708230b310721071a5b073b3a2a17231726072b052b271327071207210))).map Grid.toRows)
private def box30328_7_gram255_run0 : Option (Grid 12) := box30328_7_gram255_run0Rows.map Grid.ofRows
private theorem box30328_7_gram255_run0_eq : (box30328_7_gram254_left.bind (run row30328Orientation.signs 28 0x8276867565838673875382536372635265b05320321053b7b07331708230b310721071a5b073b3a2a17231726072b052b271327071207210)) = box30328_7_gram255_run0 := by decide +kernel

private theorem box30328_7_gram255_run : box30328_7_gram254_left.bind (run row30328Orientation.signs 28 0x8276867565838673875382536372635265b05320321053b7b07331708230b310721071a5b073b3a2a17231726072b052b271327071207210) = box30328_7_gram255_run0 :=
  box30328_7_gram255_run0_eq

def box30328_7_gram255 : Tree 12 := .close 28 0x8276867565838673875382536372635265b05320321053b7b07331708230b310721071a5b073b3a2a17231726072b052b271327071207210
private theorem box30328_7_gram255_checked : box30328_7_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram254_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram255_run (by decide +kernel)

private def box30328_7_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram254_right.bind (run row30328Orientation.signs 32 0x20b5b265b06565836073865363726072653265b072a0b2505310321063b853b731b7b1a571a5a175b073a0726072b052a1b0b3a072a086507120b210b073a0738073b3a26572a372a0726072b05272a032707230b210))).map Grid.toRows)
private def box30328_7_gram256_run0 : Option (Grid 12) := box30328_7_gram256_run0Rows.map Grid.ofRows
private theorem box30328_7_gram256_run0_eq : (box30328_7_gram254_right.bind (run row30328Orientation.signs 32 0x20b5b265b06565836073865363726072653265b072a0b2505310321063b853b731b7b1a571a5a175b073a0726072b052a1b0b3a072a086507120b210b073a0738073b3a26572a372a0726072b05272a032707230b210)) = box30328_7_gram256_run0 := by decide +kernel

private def box30328_7_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram256_run0.bind (run row30328Orientation.signs 11 0x20b5b265b06565836073865363726072653265b072a0))).map Grid.toRows)
private def box30328_7_gram256_run32 : Option (Grid 12) := box30328_7_gram256_run32Rows.map Grid.ofRows
private theorem box30328_7_gram256_run32_eq : (box30328_7_gram256_run0.bind (run row30328Orientation.signs 11 0x20b5b265b06565836073865363726072653265b072a0)) = box30328_7_gram256_run32 := by decide +kernel

private theorem box30328_7_gram256_run : box30328_7_gram254_right.bind (run row30328Orientation.signs 43 0x20b5b265b06565836073865363726072653265b072a0b2505310321063b853b731b7b1a571a5a175b073a0726072b052a1b0b3a072a086507120b210b073a0738073b3a26572a372a0726072b05272a032707230b210) = box30328_7_gram256_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x20b5b265b06565836073865363726072653265b072a0b2505310321063b853b731b7b1a571a5a175b073a0726072b052a1b0b3a072a086507120b210b073a0738073b3a26572a372a0726072b05272a032707230b210 box30328_7_gram256_run0_eq (box30328_7_gram256_run32_eq)

def box30328_7_gram256 : Tree 12 := .close 43 0x20b5b265b06565836073865363726072653265b072a0b2505310321063b853b731b7b1a571a5a175b073a0726072b052a1b0b3a072a086507120b210b073a0738073b3a26572a372a0726072b05272a032707230b210
private theorem box30328_7_gram256_checked : box30328_7_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram254_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram256_run (by decide +kernel)

def box30328_7_gram254 : Tree 12 := .split 74 0xa0b5b073b052a051b3a072a0b210a0b5b073a372a172b052a051b3a072a03270b210a0b571a5b073a372a172b052b271a051b3a072a03270b0a5a372a172b052b271a05172a03270a0b571a5a172b052b271a05172a0a0b571a5a172b052b271a05172a071a5a172a05172a071a5a172a05172a071a5a172a05171a5b3a2a372a172327071a5a17272a071203120a0b5b0522150 0 7 (123059697599744) box30328_7_gram255 box30328_7_gram256
private theorem box30328_7_gram254_checked : box30328_7_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram252_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram254_run box30328_7_gram254_left_eq box30328_7_gram254_right_eq box30328_7_gram255_checked box30328_7_gram256_checked

def box30328_7_gram252 : Tree 12 := .split 20 0x72a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a071a5a07272a0a1b5b2a5ba75a072 0 5 (123059697599744) box30328_7_gram253 box30328_7_gram254
private theorem box30328_7_gram252_checked : box30328_7_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram251_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram252_run box30328_7_gram252_left_eq box30328_7_gram252_right_eq box30328_7_gram253_checked box30328_7_gram254_checked

private def box30328_7_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram251_right.bind (run row30328Orientation.signs 32 0x856386536372653265b072a032a05320321063b8a3b753b731b7a0b7a2b572b5a0b5b1a571a5b275b073b05271b0b3a072a08650a120b210a0b7b0a7a3726072b052a05172a032a0a370a120b210a0b7b0a78073b052a051b21065b7a1b765a7b3a7b0a787b5ba75a07272a07120))).map Grid.toRows)
private def box30328_7_gram257_run0 : Option (Grid 12) := box30328_7_gram257_run0Rows.map Grid.ofRows
private theorem box30328_7_gram257_run0_eq : (box30328_7_gram251_right.bind (run row30328Orientation.signs 32 0x856386536372653265b072a032a05320321063b8a3b753b731b7a0b7a2b572b5a0b5b1a571a5b275b073b05271b0b3a072a08650a120b210a0b7b0a7a3726072b052a05172a032a0a370a120b210a0b7b0a78073b052a051b21065b7a1b765a7b3a7b0a787b5ba75a07272a07120)) = box30328_7_gram257_run0 := by decide +kernel

private def box30328_7_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram257_run0.bind (run row30328Orientation.signs 23 0x856386536372653265b072a032a05320321063b8a3b753b731b7a0b7a2b572b5a0b5b1a571a5b275b073b05271b0))).map Grid.toRows)
private def box30328_7_gram257_run32 : Option (Grid 12) := box30328_7_gram257_run32Rows.map Grid.ofRows
private theorem box30328_7_gram257_run32_eq : (box30328_7_gram257_run0.bind (run row30328Orientation.signs 23 0x856386536372653265b072a032a05320321063b8a3b753b731b7a0b7a2b572b5a0b5b1a571a5b275b073b05271b0)) = box30328_7_gram257_run32 := by decide +kernel

private theorem box30328_7_gram257_run : box30328_7_gram251_right.bind (run row30328Orientation.signs 55 0x856386536372653265b072a032a05320321063b8a3b753b731b7a0b7a2b572b5a0b5b1a571a5b275b073b05271b0b3a072a08650a120b210a0b7b0a7a3726072b052a05172a032a0a370a120b210a0b7b0a78073b052a051b21065b7a1b765a7b3a7b0a787b5ba75a07272a07120) = box30328_7_gram257_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x856386536372653265b072a032a05320321063b8a3b753b731b7a0b7a2b572b5a0b5b1a571a5b275b073b05271b0b3a072a08650a120b210a0b7b0a7a3726072b052a05172a032a0a370a120b210a0b7b0a78073b052a051b21065b7a1b765a7b3a7b0a787b5ba75a07272a07120 box30328_7_gram257_run0_eq (box30328_7_gram257_run32_eq)

def box30328_7_gram257 : Tree 12 := .close 55 0x856386536372653265b072a032a05320321063b8a3b753b731b7a0b7a2b572b5a0b5b1a571a5b275b073b05271b0b3a072a08650a120b210a0b7b0a7a3726072b052a05172a032a0a370a120b210a0b7b0a78073b052a051b21065b7a1b765a7b3a7b0a787b5ba75a07272a07120
private theorem box30328_7_gram257_checked : box30328_7_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram251_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram257_run (by decide +kernel)

def box30328_7_gram251 : Tree 12 := .split 0 0x0 5 7 (-137600055727039) box30328_7_gram252 box30328_7_gram257
private theorem box30328_7_gram251_checked : box30328_7_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram250_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram251_run box30328_7_gram251_left_eq box30328_7_gram251_right_eq box30328_7_gram252_checked box30328_7_gram257_checked

private def box30328_7_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram250_right.bind (run row30328Orientation.signs 32 0x53a76572a372607272a032a0a372a07272a032a0a372a07272a032a0a372a07272a0a07272a0a07272a03120a07272a0a07272a06372a07272a0a073807332707230))).map Grid.toRows)
private def box30328_7_gram258_run0 : Option (Grid 12) := box30328_7_gram258_run0Rows.map Grid.ofRows
private theorem box30328_7_gram258_run0_eq : (box30328_7_gram250_right.bind (run row30328Orientation.signs 32 0x53a76572a372607272a032a0a372a07272a032a0a372a07272a032a0a372a07272a0a07272a0a07272a03120a07272a0a07272a06372a07272a0a073807332707230)) = box30328_7_gram258_run0 := by decide +kernel

private def box30328_7_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram258_run0.bind (run row30328Orientation.signs 1 0x53a7))).map Grid.toRows)
private def box30328_7_gram258_run32 : Option (Grid 12) := box30328_7_gram258_run32Rows.map Grid.ofRows
private theorem box30328_7_gram258_run32_eq : (box30328_7_gram258_run0.bind (run row30328Orientation.signs 1 0x53a7)) = box30328_7_gram258_run32 := by decide +kernel

private theorem box30328_7_gram258_run : box30328_7_gram250_right.bind (run row30328Orientation.signs 33 0x53a76572a372607272a032a0a372a07272a032a0a372a07272a032a0a372a07272a0a07272a0a07272a03120a07272a0a07272a06372a07272a0a073807332707230) = box30328_7_gram258_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x53a76572a372607272a032a0a372a07272a032a0a372a07272a032a0a372a07272a0a07272a0a07272a03120a07272a0a07272a06372a07272a0a073807332707230 box30328_7_gram258_run0_eq (box30328_7_gram258_run32_eq)

private def box30328_7_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram258_run32 0 0 5 7 (-137600055727039) false).map Grid.toRows)
private def box30328_7_gram258_left : Option (Grid 12) := box30328_7_gram258_leftRows.map Grid.ofRows
private theorem box30328_7_gram258_left_eq : splitChild? row30328Orientation.signs box30328_7_gram258_run32 0 0 5 7 (-137600055727039) false = box30328_7_gram258_left := by decide +kernel

private def box30328_7_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram258_run32 0 0 5 7 (-137600055727039) true).map Grid.toRows)
private def box30328_7_gram258_right : Option (Grid 12) := box30328_7_gram258_rightRows.map Grid.ofRows
private theorem box30328_7_gram258_right_eq : splitChild? row30328Orientation.signs box30328_7_gram258_run32 0 0 5 7 (-137600055727039) true = box30328_7_gram258_right := by decide +kernel

private def box30328_7_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram258_left.bind (run row30328Orientation.signs 20 0x706363b88653b3a063708650652053b76073b0526052b21063b8b073b3a286505320b2a7ba756572))).map Grid.toRows)
private def box30328_7_gram259_run0 : Option (Grid 12) := box30328_7_gram259_run0Rows.map Grid.ofRows
private theorem box30328_7_gram259_run0_eq : (box30328_7_gram258_left.bind (run row30328Orientation.signs 20 0x706363b88653b3a063708650652053b76073b0526052b21063b8b073b3a286505320b2a7ba756572)) = box30328_7_gram259_run0 := by decide +kernel

private theorem box30328_7_gram259_run : box30328_7_gram258_left.bind (run row30328Orientation.signs 20 0x706363b88653b3a063708650652053b76073b0526052b21063b8b073b3a286505320b2a7ba756572) = box30328_7_gram259_run0 :=
  box30328_7_gram259_run0_eq

def box30328_7_gram259 : Tree 12 := .close 20 0x706363b88653b3a063708650652053b76073b0526052b21063b8b073b3a286505320b2a7ba756572
private theorem box30328_7_gram259_checked : box30328_7_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram258_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram259_run (by decide +kernel)

private def box30328_7_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram258_right.bind (run row30328Orientation.signs 29 0x6583637272608650762065205310321063b853b7b3a56073315232a063708650532063b8a3b753b765a7b3a7b3a5ba75a372a07232a086505320))).map Grid.toRows)
private def box30328_7_gram260_run0 : Option (Grid 12) := box30328_7_gram260_run0Rows.map Grid.ofRows
private theorem box30328_7_gram260_run0_eq : (box30328_7_gram258_right.bind (run row30328Orientation.signs 29 0x6583637272608650762065205310321063b853b7b3a56073315232a063708650532063b8a3b753b765a7b3a7b3a5ba75a372a07232a086505320)) = box30328_7_gram260_run0 := by decide +kernel

private theorem box30328_7_gram260_run : box30328_7_gram258_right.bind (run row30328Orientation.signs 29 0x6583637272608650762065205310321063b853b7b3a56073315232a063708650532063b8a3b753b765a7b3a7b3a5ba75a372a07232a086505320) = box30328_7_gram260_run0 :=
  box30328_7_gram260_run0_eq

def box30328_7_gram260 : Tree 12 := .close 29 0x6583637272608650762065205310321063b853b7b3a56073315232a063708650532063b8a3b753b765a7b3a7b3a5ba75a372a07232a086505320
private theorem box30328_7_gram260_checked : box30328_7_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram258_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram260_run (by decide +kernel)

def box30328_7_gram258 : Tree 12 := .split 33 0x53a76572a372607272a032a0a372a07272a032a0a372a07272a032a0a372a07272a0a07272a0a07272a03120a07272a0a07272a06372a07272a0a073807332707230 5 7 (-137600055727039) box30328_7_gram259 box30328_7_gram260
private theorem box30328_7_gram258_checked : box30328_7_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram250_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram258_run box30328_7_gram258_left_eq box30328_7_gram258_right_eq box30328_7_gram259_checked box30328_7_gram260_checked

def box30328_7_gram250 : Tree 12 := .split 1 0x2150 0 7 (134803401766387) box30328_7_gram251 box30328_7_gram258
theorem box30328_7_gram250_checked : box30328_7_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram249_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram250_run box30328_7_gram250_left_eq box30328_7_gram250_right_eq box30328_7_gram251_checked box30328_7_gram258_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
