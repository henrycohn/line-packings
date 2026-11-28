module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box11.Bounds

/-! # Gram checks for row 11663 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram29_left.bind (run row11663Orientation.signs 1 0xb286))).map Grid.toRows)
private def box11663_11_gram30_run0 : Option (Grid 12) := box11663_11_gram30_run0Rows.map Grid.ofRows
private theorem box11663_11_gram30_run0_eq : (box11663_11_gram29_left.bind (run row11663Orientation.signs 1 0xb286)) = box11663_11_gram30_run0 := by decide +kernel

private theorem box11663_11_gram30_run : box11663_11_gram29_left.bind (run row11663Orientation.signs 1 0xb286) = box11663_11_gram30_run0 :=
  box11663_11_gram30_run0_eq

private def box11663_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram30_run0 0 0 0 11 (137605077452749) false).map Grid.toRows)
private def box11663_11_gram30_left : Option (Grid 12) := box11663_11_gram30_leftRows.map Grid.ofRows
private theorem box11663_11_gram30_left_eq : splitChild? row11663Orientation.signs box11663_11_gram30_run0 0 0 0 11 (137605077452749) false = box11663_11_gram30_left := by decide +kernel

private def box11663_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram30_run0 0 0 0 11 (137605077452749) true).map Grid.toRows)
private def box11663_11_gram30_right : Option (Grid 12) := box11663_11_gram30_rightRows.map Grid.ofRows
private theorem box11663_11_gram30_right_eq : splitChild? row11663Orientation.signs box11663_11_gram30_run0 0 0 0 11 (137605077452749) true = box11663_11_gram30_right := by decide +kernel

private theorem box11663_11_gram31_run : box11663_11_gram30_left.bind (run row11663Orientation.signs 0 0x0) = box11663_11_gram30_left :=
  run_from_zero row11663Orientation.signs 0 box11663_11_gram30_left

private def box11663_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram30_left 0 0 3 11 (71177256309250) false).map Grid.toRows)
private def box11663_11_gram31_left : Option (Grid 12) := box11663_11_gram31_leftRows.map Grid.ofRows
private theorem box11663_11_gram31_left_eq : splitChild? row11663Orientation.signs box11663_11_gram30_left 0 0 3 11 (71177256309250) false = box11663_11_gram31_left := by decide +kernel

private def box11663_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram30_left 0 0 3 11 (71177256309250) true).map Grid.toRows)
private def box11663_11_gram31_right : Option (Grid 12) := box11663_11_gram31_rightRows.map Grid.ofRows
private theorem box11663_11_gram31_right_eq : splitChild? row11663Orientation.signs box11663_11_gram30_left 0 0 3 11 (71177256309250) true = box11663_11_gram31_right := by decide +kernel

private def box11663_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram31_left.bind (run row11663Orientation.signs 1 0x32b0))).map Grid.toRows)
private def box11663_11_gram32_run0 : Option (Grid 12) := box11663_11_gram32_run0Rows.map Grid.ofRows
private theorem box11663_11_gram32_run0_eq : (box11663_11_gram31_left.bind (run row11663Orientation.signs 1 0x32b0)) = box11663_11_gram32_run0 := by decide +kernel

private theorem box11663_11_gram32_run : box11663_11_gram31_left.bind (run row11663Orientation.signs 1 0x32b0) = box11663_11_gram32_run0 :=
  box11663_11_gram32_run0_eq

private def box11663_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram32_run0 0 0 8 11 (-159830800097918) false).map Grid.toRows)
private def box11663_11_gram32_left : Option (Grid 12) := box11663_11_gram32_leftRows.map Grid.ofRows
private theorem box11663_11_gram32_left_eq : splitChild? row11663Orientation.signs box11663_11_gram32_run0 0 0 8 11 (-159830800097918) false = box11663_11_gram32_left := by decide +kernel

private def box11663_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram32_run0 0 0 8 11 (-159830800097918) true).map Grid.toRows)
private def box11663_11_gram32_right : Option (Grid 12) := box11663_11_gram32_rightRows.map Grid.ofRows
private theorem box11663_11_gram32_right_eq : splitChild? row11663Orientation.signs box11663_11_gram32_run0 0 0 8 11 (-159830800097918) true = box11663_11_gram32_right := by decide +kernel

private def box11663_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram32_left.bind (run row11663Orientation.signs 3 0xb3a8b3a7ba83))).map Grid.toRows)
private def box11663_11_gram33_run0 : Option (Grid 12) := box11663_11_gram33_run0Rows.map Grid.ofRows
private theorem box11663_11_gram33_run0_eq : (box11663_11_gram32_left.bind (run row11663Orientation.signs 3 0xb3a8b3a7ba83)) = box11663_11_gram33_run0 := by decide +kernel

private theorem box11663_11_gram33_run : box11663_11_gram32_left.bind (run row11663Orientation.signs 3 0xb3a8b3a7ba83) = box11663_11_gram33_run0 :=
  box11663_11_gram33_run0_eq

def box11663_11_gram33 : Tree 12 := .close 3 0xb3a8b3a7ba83
private theorem box11663_11_gram33_checked : box11663_11_gram33.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram33_run (by decide +kernel)

private def box11663_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram32_right.bind (run row11663Orientation.signs 2 0x84b996b8))).map Grid.toRows)
private def box11663_11_gram34_run0 : Option (Grid 12) := box11663_11_gram34_run0Rows.map Grid.ofRows
private theorem box11663_11_gram34_run0_eq : (box11663_11_gram32_right.bind (run row11663Orientation.signs 2 0x84b996b8)) = box11663_11_gram34_run0 := by decide +kernel

private theorem box11663_11_gram34_run : box11663_11_gram32_right.bind (run row11663Orientation.signs 2 0x84b996b8) = box11663_11_gram34_run0 :=
  box11663_11_gram34_run0_eq

private def box11663_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram34_run0 0 0 0 11 (102297059168270) false).map Grid.toRows)
private def box11663_11_gram34_left : Option (Grid 12) := box11663_11_gram34_leftRows.map Grid.ofRows
private theorem box11663_11_gram34_left_eq : splitChild? row11663Orientation.signs box11663_11_gram34_run0 0 0 0 11 (102297059168270) false = box11663_11_gram34_left := by decide +kernel

private def box11663_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram34_run0 0 0 0 11 (102297059168270) true).map Grid.toRows)
private def box11663_11_gram34_right : Option (Grid 12) := box11663_11_gram34_rightRows.map Grid.ofRows
private theorem box11663_11_gram34_right_eq : splitChild? row11663Orientation.signs box11663_11_gram34_run0 0 0 0 11 (102297059168270) true = box11663_11_gram34_right := by decide +kernel

private def box11663_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram34_left.bind (run row11663Orientation.signs 28 0x9041403180b69183b2636032438132b09380813090b880b6b263603232b0b26332b0b26332b090b6b263603232b081b360b3b26332b0b130))).map Grid.toRows)
private def box11663_11_gram35_run0 : Option (Grid 12) := box11663_11_gram35_run0Rows.map Grid.ofRows
private theorem box11663_11_gram35_run0_eq : (box11663_11_gram34_left.bind (run row11663Orientation.signs 28 0x9041403180b69183b2636032438132b09380813090b880b6b263603232b0b26332b0b26332b090b6b263603232b081b360b3b26332b0b130)) = box11663_11_gram35_run0 := by decide +kernel

private theorem box11663_11_gram35_run : box11663_11_gram34_left.bind (run row11663Orientation.signs 28 0x9041403180b69183b2636032438132b09380813090b880b6b263603232b0b26332b0b26332b090b6b263603232b081b360b3b26332b0b130) = box11663_11_gram35_run0 :=
  box11663_11_gram35_run0_eq

private def box11663_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram35_run0 0 0 3 11 (48336613357174) false).map Grid.toRows)
private def box11663_11_gram35_left : Option (Grid 12) := box11663_11_gram35_leftRows.map Grid.ofRows
private theorem box11663_11_gram35_left_eq : splitChild? row11663Orientation.signs box11663_11_gram35_run0 0 0 3 11 (48336613357174) false = box11663_11_gram35_left := by decide +kernel

private def box11663_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram35_run0 0 0 3 11 (48336613357174) true).map Grid.toRows)
private def box11663_11_gram35_right : Option (Grid 12) := box11663_11_gram35_rightRows.map Grid.ofRows
private theorem box11663_11_gram35_right_eq : splitChild? row11663Orientation.signs box11663_11_gram35_run0 0 0 3 11 (48336613357174) true = box11663_11_gram35_right := by decide +kernel

private def box11663_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram35_left.bind (run row11663Orientation.signs 19 0x81b991b891b6613232b0b19861989183b2638130213080b661b360b3603232b09380b230b130))).map Grid.toRows)
private def box11663_11_gram36_run0 : Option (Grid 12) := box11663_11_gram36_run0Rows.map Grid.ofRows
private theorem box11663_11_gram36_run0_eq : (box11663_11_gram35_left.bind (run row11663Orientation.signs 19 0x81b991b891b6613232b0b19861989183b2638130213080b661b360b3603232b09380b230b130)) = box11663_11_gram36_run0 := by decide +kernel

private theorem box11663_11_gram36_run : box11663_11_gram35_left.bind (run row11663Orientation.signs 19 0x81b991b891b6613232b0b19861989183b2638130213080b661b360b3603232b09380b230b130) = box11663_11_gram36_run0 :=
  box11663_11_gram36_run0_eq

def box11663_11_gram36 : Tree 12 := .close 19 0x81b991b891b6613232b0b19861989183b2638130213080b661b360b3603232b09380b230b130
private theorem box11663_11_gram36_checked : box11663_11_gram36.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram36_run (by decide +kernel)

private def box11663_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram35_right.bind (run row11663Orientation.signs 32 0x64b3b4936493b481938143818431938084b981b991b890b86498b19891b684319031b4a0ba8091ba81b9b198619891b680b6a0b3a183a07361326032403132b081302130a3b893b8b198619880b661b370b3ba839183b2636032438132b09380b1308130))).map Grid.toRows)
private def box11663_11_gram37_run0 : Option (Grid 12) := box11663_11_gram37_run0Rows.map Grid.ofRows
private theorem box11663_11_gram37_run0_eq : (box11663_11_gram35_right.bind (run row11663Orientation.signs 32 0x64b3b4936493b481938143818431938084b981b991b890b86498b19891b684319031b4a0ba8091ba81b9b198619891b680b6a0b3a183a07361326032403132b081302130a3b893b8b198619880b661b370b3ba839183b2636032438132b09380b1308130)) = box11663_11_gram37_run0 := by decide +kernel

private def box11663_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram37_run0.bind (run row11663Orientation.signs 18 0x64b3b4936493b481938143818431938084b981b991b890b86498b19891b684319031b4a0))).map Grid.toRows)
private def box11663_11_gram37_run32 : Option (Grid 12) := box11663_11_gram37_run32Rows.map Grid.ofRows
private theorem box11663_11_gram37_run32_eq : (box11663_11_gram37_run0.bind (run row11663Orientation.signs 18 0x64b3b4936493b481938143818431938084b981b991b890b86498b19891b684319031b4a0)) = box11663_11_gram37_run32 := by decide +kernel

private theorem box11663_11_gram37_run : box11663_11_gram35_right.bind (run row11663Orientation.signs 50 0x64b3b4936493b481938143818431938084b981b991b890b86498b19891b684319031b4a0ba8091ba81b9b198619891b680b6a0b3a183a07361326032403132b081302130a3b893b8b198619880b661b370b3ba839183b2636032438132b09380b1308130) = box11663_11_gram37_run32 :=
  run_from_eq row11663Orientation.signs 32 18 0x64b3b4936493b481938143818431938084b981b991b890b86498b19891b684319031b4a0ba8091ba81b9b198619891b680b6a0b3a183a07361326032403132b081302130a3b893b8b198619880b661b370b3ba839183b2636032438132b09380b1308130 box11663_11_gram37_run0_eq (box11663_11_gram37_run32_eq)

def box11663_11_gram37 : Tree 12 := .close 50 0x64b3b4936493b481938143818431938084b981b991b890b86498b19891b684319031b4a0ba8091ba81b9b198619891b680b6a0b3a183a07361326032403132b081302130a3b893b8b198619880b661b370b3ba839183b2636032438132b09380b1308130
private theorem box11663_11_gram37_checked : box11663_11_gram37.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box11663_11_gram37_run (by decide +kernel)

def box11663_11_gram35 : Tree 12 := .split 28 0x9041403180b69183b2636032438132b09380813090b880b6b263603232b0b26332b0b26332b090b6b263603232b081b360b3b26332b0b130 3 11 (48336613357174) box11663_11_gram36 box11663_11_gram37
private theorem box11663_11_gram35_checked : box11663_11_gram35.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram35_run box11663_11_gram35_left_eq box11663_11_gram35_right_eq box11663_11_gram36_checked box11663_11_gram37_checked

private def box11663_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram34_right.bind (run row11663Orientation.signs 25 0x6082603282312130321082b62183b2302130321082b6218332b0b2308130213082b680b681b360b3b263603232b0b230b130))).map Grid.toRows)
private def box11663_11_gram38_run0 : Option (Grid 12) := box11663_11_gram38_run0Rows.map Grid.ofRows
private theorem box11663_11_gram38_run0_eq : (box11663_11_gram34_right.bind (run row11663Orientation.signs 25 0x6082603282312130321082b62183b2302130321082b6218332b0b2308130213082b680b681b360b3b263603232b0b230b130)) = box11663_11_gram38_run0 := by decide +kernel

private theorem box11663_11_gram38_run : box11663_11_gram34_right.bind (run row11663Orientation.signs 25 0x6082603282312130321082b62183b2302130321082b6218332b0b2308130213082b680b681b360b3b263603232b0b230b130) = box11663_11_gram38_run0 :=
  box11663_11_gram38_run0_eq

def box11663_11_gram38 : Tree 12 := .close 25 0x6082603282312130321082b62183b2302130321082b6218332b0b2308130213082b680b681b360b3b263603232b0b230b130
private theorem box11663_11_gram38_checked : box11663_11_gram38.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box11663_11_gram38_run (by decide +kernel)

def box11663_11_gram34 : Tree 12 := .split 2 0x84b996b8 0 11 (102297059168270) box11663_11_gram35 box11663_11_gram38
private theorem box11663_11_gram34_checked : box11663_11_gram34.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram34_run box11663_11_gram34_left_eq box11663_11_gram34_right_eq box11663_11_gram35_checked box11663_11_gram38_checked

def box11663_11_gram32 : Tree 12 := .split 1 0x32b0 8 11 (-159830800097918) box11663_11_gram33 box11663_11_gram34
private theorem box11663_11_gram32_checked : box11663_11_gram32.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram32_run box11663_11_gram32_left_eq box11663_11_gram32_right_eq box11663_11_gram33_checked box11663_11_gram34_checked

private def box11663_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram31_right.bind (run row11663Orientation.signs 19 0x90a191ba90baa1839183a07381b37083ba73603232b0b13084b9a3b890b687b396b370b3b083))).map Grid.toRows)
private def box11663_11_gram39_run0 : Option (Grid 12) := box11663_11_gram39_run0Rows.map Grid.ofRows
private theorem box11663_11_gram39_run0_eq : (box11663_11_gram31_right.bind (run row11663Orientation.signs 19 0x90a191ba90baa1839183a07381b37083ba73603232b0b13084b9a3b890b687b396b370b3b083)) = box11663_11_gram39_run0 := by decide +kernel

private theorem box11663_11_gram39_run : box11663_11_gram31_right.bind (run row11663Orientation.signs 19 0x90a191ba90baa1839183a07381b37083ba73603232b0b13084b9a3b890b687b396b370b3b083) = box11663_11_gram39_run0 :=
  box11663_11_gram39_run0_eq

private def box11663_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram39_run0 0 0 8 11 (-144800836854199) false).map Grid.toRows)
private def box11663_11_gram39_left : Option (Grid 12) := box11663_11_gram39_leftRows.map Grid.ofRows
private theorem box11663_11_gram39_left_eq : splitChild? row11663Orientation.signs box11663_11_gram39_run0 0 0 8 11 (-144800836854199) false = box11663_11_gram39_left := by decide +kernel

private def box11663_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram39_run0 0 0 8 11 (-144800836854199) true).map Grid.toRows)
private def box11663_11_gram39_right : Option (Grid 12) := box11663_11_gram39_rightRows.map Grid.ofRows
private theorem box11663_11_gram39_right_eq : splitChild? row11663Orientation.signs box11663_11_gram39_run0 0 0 8 11 (-144800836854199) true = box11663_11_gram39_right := by decide +kernel

private def box11663_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram39_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_11_gram40_run0 : Option (Grid 12) := box11663_11_gram40_run0Rows.map Grid.ofRows
private theorem box11663_11_gram40_run0_eq : (box11663_11_gram39_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_11_gram40_run0 := by decide +kernel

private theorem box11663_11_gram40_run : box11663_11_gram39_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_11_gram40_run0 :=
  box11663_11_gram40_run0_eq

def box11663_11_gram40 : Tree 12 := .close 1 0xb083
private theorem box11663_11_gram40_checked : box11663_11_gram40.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram40_run (by decide +kernel)

private def box11663_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram39_right.bind (run row11663Orientation.signs 32 0x42a5a254a293429392639632438184319231932132b0a480938092808130213084b990b863a8b098409880b6a08392632163603290a1843182314031932132b0a690a980b380b260b4308130213063206198b0986098409880b6a183a0839263603290a143818431403132b091a08490a980b380938092806170b2608130632090b8609892b680b676b3a183a083603290a143818431403132b0b380b260813090b86198609880b6a08343919380a6b896b893b891b890b860b880b6))).map Grid.toRows)
private def box11663_11_gram41_run0 : Option (Grid 12) := box11663_11_gram41_run0Rows.map Grid.ofRows
private theorem box11663_11_gram41_run0_eq : (box11663_11_gram39_right.bind (run row11663Orientation.signs 32 0x42a5a254a293429392639632438184319231932132b0a480938092808130213084b990b863a8b098409880b6a08392632163603290a1843182314031932132b0a690a980b380b260b4308130213063206198b0986098409880b6a183a0839263603290a143818431403132b091a08490a980b380938092806170b2608130632090b8609892b680b676b3a183a083603290a143818431403132b0b380b260813090b86198609880b6a08343919380a6b896b893b891b890b860b880b6)) = box11663_11_gram41_run0 := by decide +kernel

private def box11663_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram41_run0.bind (run row11663Orientation.signs 32 0x42a5a254a293429392639632438184319231932132b0a480938092808130213084b990b863a8b098409880b6a08392632163603290a1843182314031932132b0a690a980b380b260b4308130213063206198b0986098409880b6a183a0839263603290a143818431403132b091a08490a980b380938092806170b260))).map Grid.toRows)
private def box11663_11_gram41_run32 : Option (Grid 12) := box11663_11_gram41_run32Rows.map Grid.ofRows
private theorem box11663_11_gram41_run32_eq : (box11663_11_gram41_run0.bind (run row11663Orientation.signs 32 0x42a5a254a293429392639632438184319231932132b0a480938092808130213084b990b863a8b098409880b6a08392632163603290a1843182314031932132b0a690a980b380b260b4308130213063206198b0986098409880b6a183a0839263603290a143818431403132b091a08490a980b380938092806170b260)) = box11663_11_gram41_run32 := by decide +kernel

private def box11663_11_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram41_run32.bind (run row11663Orientation.signs 30 0x42a5a254a293429392639632438184319231932132b0a480938092808130213084b990b863a8b098409880b6a08392632163603290a1843182314031))).map Grid.toRows)
private def box11663_11_gram41_run64 : Option (Grid 12) := box11663_11_gram41_run64Rows.map Grid.ofRows
private theorem box11663_11_gram41_run64_eq : (box11663_11_gram41_run32.bind (run row11663Orientation.signs 30 0x42a5a254a293429392639632438184319231932132b0a480938092808130213084b990b863a8b098409880b6a08392632163603290a1843182314031)) = box11663_11_gram41_run64 := by decide +kernel

private theorem box11663_11_gram41_run : box11663_11_gram39_right.bind (run row11663Orientation.signs 94 0x42a5a254a293429392639632438184319231932132b0a480938092808130213084b990b863a8b098409880b6a08392632163603290a1843182314031932132b0a690a980b380b260b4308130213063206198b0986098409880b6a183a0839263603290a143818431403132b091a08490a980b380938092806170b2608130632090b8609892b680b676b3a183a083603290a143818431403132b0b380b260813090b86198609880b6a08343919380a6b896b893b891b890b860b880b6) = box11663_11_gram41_run64 :=
  run_from_eq row11663Orientation.signs 32 62 0x42a5a254a293429392639632438184319231932132b0a480938092808130213084b990b863a8b098409880b6a08392632163603290a1843182314031932132b0a690a980b380b260b4308130213063206198b0986098409880b6a183a0839263603290a143818431403132b091a08490a980b380938092806170b2608130632090b8609892b680b676b3a183a083603290a143818431403132b0b380b260813090b86198609880b6a08343919380a6b896b893b891b890b860b880b6 box11663_11_gram41_run0_eq (run_from_eq row11663Orientation.signs 32 30 0x42a5a254a293429392639632438184319231932132b0a480938092808130213084b990b863a8b098409880b6a08392632163603290a1843182314031932132b0a690a980b380b260b4308130213063206198b0986098409880b6a183a0839263603290a143818431403132b091a08490a980b380938092806170b260 box11663_11_gram41_run32_eq (box11663_11_gram41_run64_eq))

def box11663_11_gram41 : Tree 12 := .close 94 0x42a5a254a293429392639632438184319231932132b0a480938092808130213084b990b863a8b098409880b6a08392632163603290a1843182314031932132b0a690a980b380b260b4308130213063206198b0986098409880b6a183a0839263603290a143818431403132b091a08490a980b380938092806170b2608130632090b8609892b680b676b3a183a083603290a143818431403132b0b380b260813090b86198609880b6a08343919380a6b896b893b891b890b860b880b6
private theorem box11663_11_gram41_checked : box11663_11_gram41.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box11663_11_gram41_run (by decide +kernel)

def box11663_11_gram39 : Tree 12 := .split 19 0x90a191ba90baa1839183a07381b37083ba73603232b0b13084b9a3b890b687b396b370b3b083 8 11 (-144800836854199) box11663_11_gram40 box11663_11_gram41
private theorem box11663_11_gram39_checked : box11663_11_gram39.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram39_run box11663_11_gram39_left_eq box11663_11_gram39_right_eq box11663_11_gram40_checked box11663_11_gram41_checked

def box11663_11_gram31 : Tree 12 := .split 0 0x0 3 11 (71177256309250) box11663_11_gram32 box11663_11_gram39
private theorem box11663_11_gram31_checked : box11663_11_gram31.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram31_run box11663_11_gram31_left_eq box11663_11_gram31_right_eq box11663_11_gram32_checked box11663_11_gram39_checked

private def box11663_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram30_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_11_gram42_run0 : Option (Grid 12) := box11663_11_gram42_run0Rows.map Grid.ofRows
private theorem box11663_11_gram42_run0_eq : (box11663_11_gram30_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_11_gram42_run0 := by decide +kernel

private theorem box11663_11_gram42_run : box11663_11_gram30_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_11_gram42_run0 :=
  box11663_11_gram42_run0_eq

private def box11663_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram42_run0 0 0 3 11 (71177256309250) false).map Grid.toRows)
private def box11663_11_gram42_left : Option (Grid 12) := box11663_11_gram42_leftRows.map Grid.ofRows
private theorem box11663_11_gram42_left_eq : splitChild? row11663Orientation.signs box11663_11_gram42_run0 0 0 3 11 (71177256309250) false = box11663_11_gram42_left := by decide +kernel

private def box11663_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram42_run0 0 0 3 11 (71177256309250) true).map Grid.toRows)
private def box11663_11_gram42_right : Option (Grid 12) := box11663_11_gram42_rightRows.map Grid.ofRows
private theorem box11663_11_gram42_right_eq : splitChild? row11663Orientation.signs box11663_11_gram42_run0 0 0 3 11 (71177256309250) true = box11663_11_gram42_right := by decide +kernel

private def box11663_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram42_left.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_11_gram43_run0 : Option (Grid 12) := box11663_11_gram43_run0Rows.map Grid.ofRows
private theorem box11663_11_gram43_run0_eq : (box11663_11_gram42_left.bind (run row11663Orientation.signs 1 0xb230)) = box11663_11_gram43_run0 := by decide +kernel

private theorem box11663_11_gram43_run : box11663_11_gram42_left.bind (run row11663Orientation.signs 1 0xb230) = box11663_11_gram43_run0 :=
  box11663_11_gram43_run0_eq

private def box11663_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram43_run0 0 0 8 11 (-159830800097918) false).map Grid.toRows)
private def box11663_11_gram43_left : Option (Grid 12) := box11663_11_gram43_leftRows.map Grid.ofRows
private theorem box11663_11_gram43_left_eq : splitChild? row11663Orientation.signs box11663_11_gram43_run0 0 0 8 11 (-159830800097918) false = box11663_11_gram43_left := by decide +kernel

private def box11663_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram43_run0 0 0 8 11 (-159830800097918) true).map Grid.toRows)
private def box11663_11_gram43_right : Option (Grid 12) := box11663_11_gram43_rightRows.map Grid.ofRows
private theorem box11663_11_gram43_right_eq : splitChild? row11663Orientation.signs box11663_11_gram43_run0 0 0 8 11 (-159830800097918) true = box11663_11_gram43_right := by decide +kernel

private def box11663_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram43_left.bind (run row11663Orientation.signs 3 0xb3a8b3a7ba83))).map Grid.toRows)
private def box11663_11_gram44_run0 : Option (Grid 12) := box11663_11_gram44_run0Rows.map Grid.ofRows
private theorem box11663_11_gram44_run0_eq : (box11663_11_gram43_left.bind (run row11663Orientation.signs 3 0xb3a8b3a7ba83)) = box11663_11_gram44_run0 := by decide +kernel

private theorem box11663_11_gram44_run : box11663_11_gram43_left.bind (run row11663Orientation.signs 3 0xb3a8b3a7ba83) = box11663_11_gram44_run0 :=
  box11663_11_gram44_run0_eq

def box11663_11_gram44 : Tree 12 := .close 3 0xb3a8b3a7ba83
private theorem box11663_11_gram44_checked : box11663_11_gram44.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram44_run (by decide +kernel)

private theorem box11663_11_gram45_run : box11663_11_gram43_right.bind (run row11663Orientation.signs 0 0x0) = box11663_11_gram43_right :=
  run_from_zero row11663Orientation.signs 0 box11663_11_gram43_right

private def box11663_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram43_right 0 0 0 11 (172913095737228) false).map Grid.toRows)
private def box11663_11_gram45_left : Option (Grid 12) := box11663_11_gram45_leftRows.map Grid.ofRows
private theorem box11663_11_gram45_left_eq : splitChild? row11663Orientation.signs box11663_11_gram43_right 0 0 0 11 (172913095737228) false = box11663_11_gram45_left := by decide +kernel

private def box11663_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram43_right 0 0 0 11 (172913095737228) true).map Grid.toRows)
private def box11663_11_gram45_right : Option (Grid 12) := box11663_11_gram45_rightRows.map Grid.ofRows
private theorem box11663_11_gram45_right_eq : splitChild? row11663Orientation.signs box11663_11_gram43_right 0 0 0 11 (172913095737228) true = box11663_11_gram45_right := by decide +kernel

private def box11663_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram45_left.bind (run row11663Orientation.signs 7 0xb32032b6b26332b0b230b26332b0))).map Grid.toRows)
private def box11663_11_gram46_run0 : Option (Grid 12) := box11663_11_gram46_run0Rows.map Grid.ofRows
private theorem box11663_11_gram46_run0_eq : (box11663_11_gram45_left.bind (run row11663Orientation.signs 7 0xb32032b6b26332b0b230b26332b0)) = box11663_11_gram46_run0 := by decide +kernel

private theorem box11663_11_gram46_run : box11663_11_gram45_left.bind (run row11663Orientation.signs 7 0xb32032b6b26332b0b230b26332b0) = box11663_11_gram46_run0 :=
  box11663_11_gram46_run0_eq

def box11663_11_gram46 : Tree 12 := .close 7 0xb32032b6b26332b0b230b26332b0
private theorem box11663_11_gram46_checked : box11663_11_gram46.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram46_run (by decide +kernel)

private def box11663_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram45_right.bind (run row11663Orientation.signs 6 0x312032b621b3b230b130b320))).map Grid.toRows)
private def box11663_11_gram47_run0 : Option (Grid 12) := box11663_11_gram47_run0Rows.map Grid.ofRows
private theorem box11663_11_gram47_run0_eq : (box11663_11_gram45_right.bind (run row11663Orientation.signs 6 0x312032b621b3b230b130b320)) = box11663_11_gram47_run0 := by decide +kernel

private theorem box11663_11_gram47_run : box11663_11_gram45_right.bind (run row11663Orientation.signs 6 0x312032b621b3b230b130b320) = box11663_11_gram47_run0 :=
  box11663_11_gram47_run0_eq

def box11663_11_gram47 : Tree 12 := .close 6 0x312032b621b3b230b130b320
private theorem box11663_11_gram47_checked : box11663_11_gram47.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box11663_11_gram47_run (by decide +kernel)

def box11663_11_gram45 : Tree 12 := .split 0 0x0 0 11 (172913095737228) box11663_11_gram46 box11663_11_gram47
private theorem box11663_11_gram45_checked : box11663_11_gram45.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram45_run box11663_11_gram45_left_eq box11663_11_gram45_right_eq box11663_11_gram46_checked box11663_11_gram47_checked

def box11663_11_gram43 : Tree 12 := .split 1 0xb230 8 11 (-159830800097918) box11663_11_gram44 box11663_11_gram45
private theorem box11663_11_gram43_checked : box11663_11_gram43.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram42_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram43_run box11663_11_gram43_left_eq box11663_11_gram43_right_eq box11663_11_gram44_checked box11663_11_gram45_checked

private def box11663_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram42_right.bind (run row11663Orientation.signs 6 0xa0737083a38782b687b3b863))).map Grid.toRows)
private def box11663_11_gram48_run0 : Option (Grid 12) := box11663_11_gram48_run0Rows.map Grid.ofRows
private theorem box11663_11_gram48_run0_eq : (box11663_11_gram42_right.bind (run row11663Orientation.signs 6 0xa0737083a38782b687b3b863)) = box11663_11_gram48_run0 := by decide +kernel

private theorem box11663_11_gram48_run : box11663_11_gram42_right.bind (run row11663Orientation.signs 6 0xa0737083a38782b687b3b863) = box11663_11_gram48_run0 :=
  box11663_11_gram48_run0_eq

private def box11663_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram48_run0 0 0 8 11 (-151810836606590) false).map Grid.toRows)
private def box11663_11_gram48_left : Option (Grid 12) := box11663_11_gram48_leftRows.map Grid.ofRows
private theorem box11663_11_gram48_left_eq : splitChild? row11663Orientation.signs box11663_11_gram48_run0 0 0 8 11 (-151810836606590) false = box11663_11_gram48_left := by decide +kernel

private def box11663_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram48_run0 0 0 8 11 (-151810836606590) true).map Grid.toRows)
private def box11663_11_gram48_right : Option (Grid 12) := box11663_11_gram48_rightRows.map Grid.ofRows
private theorem box11663_11_gram48_right_eq : splitChild? row11663Orientation.signs box11663_11_gram48_run0 0 0 8 11 (-151810836606590) true = box11663_11_gram48_right := by decide +kernel

private def box11663_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram48_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_11_gram49_run0 : Option (Grid 12) := box11663_11_gram49_run0Rows.map Grid.ofRows
private theorem box11663_11_gram49_run0_eq : (box11663_11_gram48_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_11_gram49_run0 := by decide +kernel

private theorem box11663_11_gram49_run : box11663_11_gram48_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_11_gram49_run0 :=
  box11663_11_gram49_run0_eq

def box11663_11_gram49 : Tree 12 := .close 1 0xb083
private theorem box11663_11_gram49_checked : box11663_11_gram49.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram49_run (by decide +kernel)

private def box11663_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram48_right.bind (run row11663Orientation.signs 1 0xa6b8))).map Grid.toRows)
private def box11663_11_gram50_run0 : Option (Grid 12) := box11663_11_gram50_run0Rows.map Grid.ofRows
private theorem box11663_11_gram50_run0_eq : (box11663_11_gram48_right.bind (run row11663Orientation.signs 1 0xa6b8)) = box11663_11_gram50_run0 := by decide +kernel

private theorem box11663_11_gram50_run : box11663_11_gram48_right.bind (run row11663Orientation.signs 1 0xa6b8) = box11663_11_gram50_run0 :=
  box11663_11_gram50_run0_eq

private def box11663_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram50_run0 0 0 0 11 (172913095737228) false).map Grid.toRows)
private def box11663_11_gram50_left : Option (Grid 12) := box11663_11_gram50_leftRows.map Grid.ofRows
private theorem box11663_11_gram50_left_eq : splitChild? row11663Orientation.signs box11663_11_gram50_run0 0 0 0 11 (172913095737228) false = box11663_11_gram50_left := by decide +kernel

private def box11663_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram50_run0 0 0 0 11 (172913095737228) true).map Grid.toRows)
private def box11663_11_gram50_right : Option (Grid 12) := box11663_11_gram50_rightRows.map Grid.ofRows
private theorem box11663_11_gram50_right_eq : splitChild? row11663Orientation.signs box11663_11_gram50_run0 0 0 0 11 (172913095737228) true = box11663_11_gram50_right := by decide +kernel

private def box11663_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram50_left.bind (run row11663Orientation.signs 12 0x83212130321021838132213032102183213081b332b0b130))).map Grid.toRows)
private def box11663_11_gram51_run0 : Option (Grid 12) := box11663_11_gram51_run0Rows.map Grid.ofRows
private theorem box11663_11_gram51_run0_eq : (box11663_11_gram50_left.bind (run row11663Orientation.signs 12 0x83212130321021838132213032102183213081b332b0b130)) = box11663_11_gram51_run0 := by decide +kernel

private theorem box11663_11_gram51_run : box11663_11_gram50_left.bind (run row11663Orientation.signs 12 0x83212130321021838132213032102183213081b332b0b130) = box11663_11_gram51_run0 :=
  box11663_11_gram51_run0_eq

def box11663_11_gram51 : Tree 12 := .close 12 0x83212130321021838132213032102183213081b332b0b130
private theorem box11663_11_gram51_checked : box11663_11_gram51.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram50_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram51_run (by decide +kernel)

private def box11663_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram50_right.bind (run row11663Orientation.signs 12 0x632032a860a8a073a682a082a280a2b8a0b882b670b3b230))).map Grid.toRows)
private def box11663_11_gram52_run0 : Option (Grid 12) := box11663_11_gram52_run0Rows.map Grid.ofRows
private theorem box11663_11_gram52_run0_eq : (box11663_11_gram50_right.bind (run row11663Orientation.signs 12 0x632032a860a8a073a682a082a280a2b8a0b882b670b3b230)) = box11663_11_gram52_run0 := by decide +kernel

private theorem box11663_11_gram52_run : box11663_11_gram50_right.bind (run row11663Orientation.signs 12 0x632032a860a8a073a682a082a280a2b8a0b882b670b3b230) = box11663_11_gram52_run0 :=
  box11663_11_gram52_run0_eq

def box11663_11_gram52 : Tree 12 := .close 12 0x632032a860a8a073a682a082a280a2b8a0b882b670b3b230
private theorem box11663_11_gram52_checked : box11663_11_gram52.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box11663_11_gram52_run (by decide +kernel)

def box11663_11_gram50 : Tree 12 := .split 1 0xa6b8 0 11 (172913095737228) box11663_11_gram51 box11663_11_gram52
private theorem box11663_11_gram50_checked : box11663_11_gram50.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram50_run box11663_11_gram50_left_eq box11663_11_gram50_right_eq box11663_11_gram51_checked box11663_11_gram52_checked

def box11663_11_gram48 : Tree 12 := .split 6 0xa0737083a38782b687b3b863 8 11 (-151810836606590) box11663_11_gram49 box11663_11_gram50
private theorem box11663_11_gram48_checked : box11663_11_gram48.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram48_run box11663_11_gram48_left_eq box11663_11_gram48_right_eq box11663_11_gram49_checked box11663_11_gram50_checked

def box11663_11_gram42 : Tree 12 := .split 1 0xb230 3 11 (71177256309250) box11663_11_gram43 box11663_11_gram48
private theorem box11663_11_gram42_checked : box11663_11_gram42.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram42_run box11663_11_gram42_left_eq box11663_11_gram42_right_eq box11663_11_gram43_checked box11663_11_gram48_checked

def box11663_11_gram30 : Tree 12 := .split 1 0xb286 0 11 (137605077452749) box11663_11_gram31 box11663_11_gram42
theorem box11663_11_gram30_checked : box11663_11_gram30.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram30_run box11663_11_gram30_left_eq box11663_11_gram30_right_eq box11663_11_gram31_checked box11663_11_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
