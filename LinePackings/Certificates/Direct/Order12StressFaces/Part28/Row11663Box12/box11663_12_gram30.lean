module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box12.Bounds

/-! # Gram checks for row 11663 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram29_left.bind (run row11663Orientation.signs 1 0xb286))).map Grid.toRows)
private def box11663_12_gram30_run0 : Option (Grid 12) := box11663_12_gram30_run0Rows.map Grid.ofRows
private theorem box11663_12_gram30_run0_eq : (box11663_12_gram29_left.bind (run row11663Orientation.signs 1 0xb286)) = box11663_12_gram30_run0 := by decide +kernel

private theorem box11663_12_gram30_run : box11663_12_gram29_left.bind (run row11663Orientation.signs 1 0xb286) = box11663_12_gram30_run0 :=
  box11663_12_gram30_run0_eq

private def box11663_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram30_run0 0 0 0 11 (138796424582922) false).map Grid.toRows)
private def box11663_12_gram30_left : Option (Grid 12) := box11663_12_gram30_leftRows.map Grid.ofRows
private theorem box11663_12_gram30_left_eq : splitChild? row11663Orientation.signs box11663_12_gram30_run0 0 0 0 11 (138796424582922) false = box11663_12_gram30_left := by decide +kernel

private def box11663_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram30_run0 0 0 0 11 (138796424582922) true).map Grid.toRows)
private def box11663_12_gram30_right : Option (Grid 12) := box11663_12_gram30_rightRows.map Grid.ofRows
private theorem box11663_12_gram30_right_eq : splitChild? row11663Orientation.signs box11663_12_gram30_run0 0 0 0 11 (138796424582922) true = box11663_12_gram30_right := by decide +kernel

private theorem box11663_12_gram31_run : box11663_12_gram30_left.bind (run row11663Orientation.signs 0 0x0) = box11663_12_gram30_left :=
  run_from_zero row11663Orientation.signs 0 box11663_12_gram30_left

private def box11663_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram30_left 0 0 3 11 (72088758595503) false).map Grid.toRows)
private def box11663_12_gram31_left : Option (Grid 12) := box11663_12_gram31_leftRows.map Grid.ofRows
private theorem box11663_12_gram31_left_eq : splitChild? row11663Orientation.signs box11663_12_gram30_left 0 0 3 11 (72088758595503) false = box11663_12_gram31_left := by decide +kernel

private def box11663_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram30_left 0 0 3 11 (72088758595503) true).map Grid.toRows)
private def box11663_12_gram31_right : Option (Grid 12) := box11663_12_gram31_rightRows.map Grid.ofRows
private theorem box11663_12_gram31_right_eq : splitChild? row11663Orientation.signs box11663_12_gram30_left 0 0 3 11 (72088758595503) true = box11663_12_gram31_right := by decide +kernel

private def box11663_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram31_left.bind (run row11663Orientation.signs 1 0x32b0))).map Grid.toRows)
private def box11663_12_gram32_run0 : Option (Grid 12) := box11663_12_gram32_run0Rows.map Grid.ofRows
private theorem box11663_12_gram32_run0_eq : (box11663_12_gram31_left.bind (run row11663Orientation.signs 1 0x32b0)) = box11663_12_gram32_run0 := by decide +kernel

private theorem box11663_12_gram32_run : box11663_12_gram31_left.bind (run row11663Orientation.signs 1 0x32b0) = box11663_12_gram32_run0 :=
  box11663_12_gram32_run0_eq

private def box11663_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram32_run0 0 0 8 11 (-159407277986785) false).map Grid.toRows)
private def box11663_12_gram32_left : Option (Grid 12) := box11663_12_gram32_leftRows.map Grid.ofRows
private theorem box11663_12_gram32_left_eq : splitChild? row11663Orientation.signs box11663_12_gram32_run0 0 0 8 11 (-159407277986785) false = box11663_12_gram32_left := by decide +kernel

private def box11663_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram32_run0 0 0 8 11 (-159407277986785) true).map Grid.toRows)
private def box11663_12_gram32_right : Option (Grid 12) := box11663_12_gram32_rightRows.map Grid.ofRows
private theorem box11663_12_gram32_right_eq : splitChild? row11663Orientation.signs box11663_12_gram32_run0 0 0 8 11 (-159407277986785) true = box11663_12_gram32_right := by decide +kernel

private def box11663_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram32_left.bind (run row11663Orientation.signs 2 0xb3a8ba83))).map Grid.toRows)
private def box11663_12_gram33_run0 : Option (Grid 12) := box11663_12_gram33_run0Rows.map Grid.ofRows
private theorem box11663_12_gram33_run0_eq : (box11663_12_gram32_left.bind (run row11663Orientation.signs 2 0xb3a8ba83)) = box11663_12_gram33_run0 := by decide +kernel

private theorem box11663_12_gram33_run : box11663_12_gram32_left.bind (run row11663Orientation.signs 2 0xb3a8ba83) = box11663_12_gram33_run0 :=
  box11663_12_gram33_run0_eq

def box11663_12_gram33 : Tree 12 := .close 2 0xb3a8ba83
private theorem box11663_12_gram33_checked : box11663_12_gram33.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram33_run (by decide +kernel)

private def box11663_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram32_right.bind (run row11663Orientation.signs 2 0x84b996b8))).map Grid.toRows)
private def box11663_12_gram34_run0 : Option (Grid 12) := box11663_12_gram34_run0Rows.map Grid.ofRows
private theorem box11663_12_gram34_run0_eq : (box11663_12_gram32_right.bind (run row11663Orientation.signs 2 0x84b996b8)) = box11663_12_gram34_run0 := by decide +kernel

private theorem box11663_12_gram34_run : box11663_12_gram32_right.bind (run row11663Orientation.signs 2 0x84b996b8) = box11663_12_gram34_run0 :=
  box11663_12_gram34_run0_eq

private def box11663_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram34_run0 0 0 0 11 (103899361910063) false).map Grid.toRows)
private def box11663_12_gram34_left : Option (Grid 12) := box11663_12_gram34_leftRows.map Grid.ofRows
private theorem box11663_12_gram34_left_eq : splitChild? row11663Orientation.signs box11663_12_gram34_run0 0 0 0 11 (103899361910063) false = box11663_12_gram34_left := by decide +kernel

private def box11663_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram34_run0 0 0 0 11 (103899361910063) true).map Grid.toRows)
private def box11663_12_gram34_right : Option (Grid 12) := box11663_12_gram34_rightRows.map Grid.ofRows
private theorem box11663_12_gram34_right_eq : splitChild? row11663Orientation.signs box11663_12_gram34_run0 0 0 0 11 (103899361910063) true = box11663_12_gram34_right := by decide +kernel

private def box11663_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram34_left.bind (run row11663Orientation.signs 17 0x80b6603232b0b26332b0b26332b0b26332b090b6b26332b060b881b3b26332b0b130))).map Grid.toRows)
private def box11663_12_gram35_run0 : Option (Grid 12) := box11663_12_gram35_run0Rows.map Grid.ofRows
private theorem box11663_12_gram35_run0_eq : (box11663_12_gram34_left.bind (run row11663Orientation.signs 17 0x80b6603232b0b26332b0b26332b0b26332b090b6b26332b060b881b3b26332b0b130)) = box11663_12_gram35_run0 := by decide +kernel

private theorem box11663_12_gram35_run : box11663_12_gram34_left.bind (run row11663Orientation.signs 17 0x80b6603232b0b26332b0b26332b0b26332b090b6b26332b060b881b3b26332b0b130) = box11663_12_gram35_run0 :=
  box11663_12_gram35_run0_eq

private def box11663_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram35_run0 0 0 3 11 (49338460039980) false).map Grid.toRows)
private def box11663_12_gram35_left : Option (Grid 12) := box11663_12_gram35_leftRows.map Grid.ofRows
private theorem box11663_12_gram35_left_eq : splitChild? row11663Orientation.signs box11663_12_gram35_run0 0 0 3 11 (49338460039980) false = box11663_12_gram35_left := by decide +kernel

private def box11663_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram35_run0 0 0 3 11 (49338460039980) true).map Grid.toRows)
private def box11663_12_gram35_right : Option (Grid 12) := box11663_12_gram35_rightRows.map Grid.ofRows
private theorem box11663_12_gram35_right_eq : splitChild? row11663Orientation.signs box11663_12_gram35_run0 0 0 3 11 (49338460039980) true = box11663_12_gram35_right := by decide +kernel

private def box11663_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram35_left.bind (run row11663Orientation.signs 32 0x81b991b8b19891b681b9b198619891b69183613232b093808130213061b890b8b198619880b69183b26360329041403132b09380813090b880b661b3b26360324381904132b0b230b1308130))).map Grid.toRows)
private def box11663_12_gram36_run0 : Option (Grid 12) := box11663_12_gram36_run0Rows.map Grid.ofRows
private theorem box11663_12_gram36_run0_eq : (box11663_12_gram35_left.bind (run row11663Orientation.signs 32 0x81b991b8b19891b681b9b198619891b69183613232b093808130213061b890b8b198619880b69183b26360329041403132b09380813090b880b661b3b26360324381904132b0b230b1308130)) = box11663_12_gram36_run0 := by decide +kernel

private def box11663_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram36_run0.bind (run row11663Orientation.signs 6 0x81b991b8b19891b681b9b198))).map Grid.toRows)
private def box11663_12_gram36_run32 : Option (Grid 12) := box11663_12_gram36_run32Rows.map Grid.ofRows
private theorem box11663_12_gram36_run32_eq : (box11663_12_gram36_run0.bind (run row11663Orientation.signs 6 0x81b991b8b19891b681b9b198)) = box11663_12_gram36_run32 := by decide +kernel

private theorem box11663_12_gram36_run : box11663_12_gram35_left.bind (run row11663Orientation.signs 38 0x81b991b8b19891b681b9b198619891b69183613232b093808130213061b890b8b198619880b69183b26360329041403132b09380813090b880b661b3b26360324381904132b0b230b1308130) = box11663_12_gram36_run32 :=
  run_from_eq row11663Orientation.signs 32 6 0x81b991b8b19891b681b9b198619891b69183613232b093808130213061b890b8b198619880b69183b26360329041403132b09380813090b880b661b3b26360324381904132b0b230b1308130 box11663_12_gram36_run0_eq (box11663_12_gram36_run32_eq)

def box11663_12_gram36 : Tree 12 := .close 38 0x81b991b8b19891b681b9b198619891b69183613232b093808130213061b890b8b198619880b69183b26360329041403132b09380813090b880b661b3b26360324381904132b0b230b1308130
private theorem box11663_12_gram36_checked : box11663_12_gram36.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram36_run (by decide +kernel)

private def box11663_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram35_right.bind (run row11663Orientation.signs 32 0xb493b48193814381843181b991b8b498b198843181b991b6619891b6613232b0b198619891848130213084b980b6b263603232b0b4a0a0b3ba83a073b263403132b0a3b861b370b3b263438132b0b1308130))).map Grid.toRows)
private def box11663_12_gram37_run0 : Option (Grid 12) := box11663_12_gram37_run0Rows.map Grid.ofRows
private theorem box11663_12_gram37_run0_eq : (box11663_12_gram35_right.bind (run row11663Orientation.signs 32 0xb493b48193814381843181b991b8b498b198843181b991b6619891b6613232b0b198619891848130213084b980b6b263603232b0b4a0a0b3ba83a073b263403132b0a3b861b370b3b263438132b0b1308130)) = box11663_12_gram37_run0 := by decide +kernel

private def box11663_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram37_run0.bind (run row11663Orientation.signs 9 0xb493b48193814381843181b991b8b498b198))).map Grid.toRows)
private def box11663_12_gram37_run32 : Option (Grid 12) := box11663_12_gram37_run32Rows.map Grid.ofRows
private theorem box11663_12_gram37_run32_eq : (box11663_12_gram37_run0.bind (run row11663Orientation.signs 9 0xb493b48193814381843181b991b8b498b198)) = box11663_12_gram37_run32 := by decide +kernel

private theorem box11663_12_gram37_run : box11663_12_gram35_right.bind (run row11663Orientation.signs 41 0xb493b48193814381843181b991b8b498b198843181b991b6619891b6613232b0b198619891848130213084b980b6b263603232b0b4a0a0b3ba83a073b263403132b0a3b861b370b3b263438132b0b1308130) = box11663_12_gram37_run32 :=
  run_from_eq row11663Orientation.signs 32 9 0xb493b48193814381843181b991b8b498b198843181b991b6619891b6613232b0b198619891848130213084b980b6b263603232b0b4a0a0b3ba83a073b263403132b0a3b861b370b3b263438132b0b1308130 box11663_12_gram37_run0_eq (box11663_12_gram37_run32_eq)

def box11663_12_gram37 : Tree 12 := .close 41 0xb493b48193814381843181b991b8b498b198843181b991b6619891b6613232b0b198619891848130213084b980b6b263603232b0b4a0a0b3ba83a073b263403132b0a3b861b370b3b263438132b0b1308130
private theorem box11663_12_gram37_checked : box11663_12_gram37.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram37_run (by decide +kernel)

def box11663_12_gram35 : Tree 12 := .split 17 0x80b6603232b0b26332b0b26332b0b26332b090b6b26332b060b881b3b26332b0b130 3 11 (49338460039980) box11663_12_gram36 box11663_12_gram37
private theorem box11663_12_gram35_checked : box11663_12_gram35.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram35_run box11663_12_gram35_left_eq box11663_12_gram35_right_eq box11663_12_gram36_checked box11663_12_gram37_checked

private def box11663_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram34_right.bind (run row11663Orientation.signs 24 0x3182813282312130321082b62183b2302130321082b6218332b0b2308130213082b680b681b360b3b26332b0b230b130))).map Grid.toRows)
private def box11663_12_gram38_run0 : Option (Grid 12) := box11663_12_gram38_run0Rows.map Grid.ofRows
private theorem box11663_12_gram38_run0_eq : (box11663_12_gram34_right.bind (run row11663Orientation.signs 24 0x3182813282312130321082b62183b2302130321082b6218332b0b2308130213082b680b681b360b3b26332b0b230b130)) = box11663_12_gram38_run0 := by decide +kernel

private theorem box11663_12_gram38_run : box11663_12_gram34_right.bind (run row11663Orientation.signs 24 0x3182813282312130321082b62183b2302130321082b6218332b0b2308130213082b680b681b360b3b26332b0b230b130) = box11663_12_gram38_run0 :=
  box11663_12_gram38_run0_eq

def box11663_12_gram38 : Tree 12 := .close 24 0x3182813282312130321082b62183b2302130321082b6218332b0b2308130213082b680b681b360b3b26332b0b230b130
private theorem box11663_12_gram38_checked : box11663_12_gram38.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram38_run (by decide +kernel)

def box11663_12_gram34 : Tree 12 := .split 2 0x84b996b8 0 11 (103899361910063) box11663_12_gram35 box11663_12_gram38
private theorem box11663_12_gram34_checked : box11663_12_gram34.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram34_run box11663_12_gram34_left_eq box11663_12_gram34_right_eq box11663_12_gram35_checked box11663_12_gram38_checked

def box11663_12_gram32 : Tree 12 := .split 1 0x32b0 8 11 (-159407277986785) box11663_12_gram33 box11663_12_gram34
private theorem box11663_12_gram32_checked : box11663_12_gram32.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram32_run box11663_12_gram32_left_eq box11663_12_gram32_right_eq box11663_12_gram33_checked box11663_12_gram34_checked

private def box11663_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram31_right.bind (run row11663Orientation.signs 21 0x90a190baa07390a191baa1837083a07381b387a3ba73603232b0b13084b9a3b882b670b3b083b263b830))).map Grid.toRows)
private def box11663_12_gram39_run0 : Option (Grid 12) := box11663_12_gram39_run0Rows.map Grid.ofRows
private theorem box11663_12_gram39_run0_eq : (box11663_12_gram31_right.bind (run row11663Orientation.signs 21 0x90a190baa07390a191baa1837083a07381b387a3ba73603232b0b13084b9a3b882b670b3b083b263b830)) = box11663_12_gram39_run0 := by decide +kernel

private theorem box11663_12_gram39_run : box11663_12_gram31_right.bind (run row11663Orientation.signs 21 0x90a190baa07390a191baa1837083a07381b387a3ba73603232b0b13084b9a3b882b670b3b083b263b830) = box11663_12_gram39_run0 :=
  box11663_12_gram39_run0_eq

private def box11663_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram39_run0 0 0 8 11 (-144158204270972) false).map Grid.toRows)
private def box11663_12_gram39_left : Option (Grid 12) := box11663_12_gram39_leftRows.map Grid.ofRows
private theorem box11663_12_gram39_left_eq : splitChild? row11663Orientation.signs box11663_12_gram39_run0 0 0 8 11 (-144158204270972) false = box11663_12_gram39_left := by decide +kernel

private def box11663_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram39_run0 0 0 8 11 (-144158204270972) true).map Grid.toRows)
private def box11663_12_gram39_right : Option (Grid 12) := box11663_12_gram39_rightRows.map Grid.ofRows
private theorem box11663_12_gram39_right_eq : splitChild? row11663Orientation.signs box11663_12_gram39_run0 0 0 8 11 (-144158204270972) true = box11663_12_gram39_right := by decide +kernel

private def box11663_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram39_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_12_gram40_run0 : Option (Grid 12) := box11663_12_gram40_run0Rows.map Grid.ofRows
private theorem box11663_12_gram40_run0_eq : (box11663_12_gram39_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_12_gram40_run0 := by decide +kernel

private theorem box11663_12_gram40_run : box11663_12_gram39_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_12_gram40_run0 :=
  box11663_12_gram40_run0_eq

def box11663_12_gram40 : Tree 12 := .close 1 0xb083
private theorem box11663_12_gram40_checked : box11663_12_gram40.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram40_run (by decide +kernel)

private def box11663_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram39_right.bind (run row11663Orientation.signs 32 0x924191a0a9802130321090b892b680b6b28642a5a254a2934293a183a083926321639632603290a14381843192318231932132b091a0a490a980b3809380928081302130321084b990b863a86198b09892b680b6b2864093a183a08321636132603290a14381843182314031932132b091a0a6908490a980b3809380b260b4308130213090b863a86198b0986098409892b680b6a183a0832163603290a143818431403132b091a0a6908490a980b3806170b2608130632090b86198609880b676b370b3a1832183a083603290a14391403132b091a0a980b3809380b280b260813090b863a8609880b6a08390a14391a6909380a6b896b893b891b890b860b880b6))).map Grid.toRows)
private def box11663_12_gram41_run0 : Option (Grid 12) := box11663_12_gram41_run0Rows.map Grid.ofRows
private theorem box11663_12_gram41_run0_eq : (box11663_12_gram39_right.bind (run row11663Orientation.signs 32 0x924191a0a9802130321090b892b680b6b28642a5a254a2934293a183a083926321639632603290a14381843192318231932132b091a0a490a980b3809380928081302130321084b990b863a86198b09892b680b6b2864093a183a08321636132603290a14381843182314031932132b091a0a6908490a980b3809380b260b4308130213090b863a86198b0986098409892b680b6a183a0832163603290a143818431403132b091a0a6908490a980b3806170b2608130632090b86198609880b676b370b3a1832183a083603290a14391403132b091a0a980b3809380b280b260813090b863a8609880b6a08390a14391a6909380a6b896b893b891b890b860b880b6)) = box11663_12_gram41_run0 := by decide +kernel

private def box11663_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram41_run0.bind (run row11663Orientation.signs 32 0x924191a0a9802130321090b892b680b6b28642a5a254a2934293a183a083926321639632603290a14381843192318231932132b091a0a490a980b3809380928081302130321084b990b863a86198b09892b680b6b2864093a183a08321636132603290a14381843182314031932132b091a0a6908490a980b3809380b260b4308130213090b863a86198b0986098409892b680b6a183a0832163603290a143818431403132b091a0a6908490a980b3806170b2608130632090b86198609880b676b3))).map Grid.toRows)
private def box11663_12_gram41_run32 : Option (Grid 12) := box11663_12_gram41_run32Rows.map Grid.ofRows
private theorem box11663_12_gram41_run32_eq : (box11663_12_gram41_run0.bind (run row11663Orientation.signs 32 0x924191a0a9802130321090b892b680b6b28642a5a254a2934293a183a083926321639632603290a14381843192318231932132b091a0a490a980b3809380928081302130321084b990b863a86198b09892b680b6b2864093a183a08321636132603290a14381843182314031932132b091a0a6908490a980b3809380b260b4308130213090b863a86198b0986098409892b680b6a183a0832163603290a143818431403132b091a0a6908490a980b3806170b2608130632090b86198609880b676b3)) = box11663_12_gram41_run32 := by decide +kernel

private def box11663_12_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram41_run32.bind (run row11663Orientation.signs 32 0x924191a0a9802130321090b892b680b6b28642a5a254a2934293a183a083926321639632603290a14381843192318231932132b091a0a490a980b3809380928081302130321084b990b863a86198b09892b680b6b2864093a183a08321636132603290a14381843182314031932132b091a0a6908490a980b3809380b260b4308130))).map Grid.toRows)
private def box11663_12_gram41_run64 : Option (Grid 12) := box11663_12_gram41_run64Rows.map Grid.ofRows
private theorem box11663_12_gram41_run64_eq : (box11663_12_gram41_run32.bind (run row11663Orientation.signs 32 0x924191a0a9802130321090b892b680b6b28642a5a254a2934293a183a083926321639632603290a14381843192318231932132b091a0a490a980b3809380928081302130321084b990b863a86198b09892b680b6b2864093a183a08321636132603290a14381843182314031932132b091a0a6908490a980b3809380b260b4308130)) = box11663_12_gram41_run64 := by decide +kernel

private def box11663_12_gram41_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram41_run64.bind (run row11663Orientation.signs 32 0x924191a0a9802130321090b892b680b6b28642a5a254a2934293a183a083926321639632603290a14381843192318231932132b091a0a490a980b380938092808130))).map Grid.toRows)
private def box11663_12_gram41_run96 : Option (Grid 12) := box11663_12_gram41_run96Rows.map Grid.ofRows
private theorem box11663_12_gram41_run96_eq : (box11663_12_gram41_run64.bind (run row11663Orientation.signs 32 0x924191a0a9802130321090b892b680b6b28642a5a254a2934293a183a083926321639632603290a14381843192318231932132b091a0a490a980b380938092808130)) = box11663_12_gram41_run96 := by decide +kernel

private def box11663_12_gram41_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram41_run96.bind (run row11663Orientation.signs 1 0x9241))).map Grid.toRows)
private def box11663_12_gram41_run128 : Option (Grid 12) := box11663_12_gram41_run128Rows.map Grid.ofRows
private theorem box11663_12_gram41_run128_eq : (box11663_12_gram41_run96.bind (run row11663Orientation.signs 1 0x9241)) = box11663_12_gram41_run128 := by decide +kernel

private theorem box11663_12_gram41_run : box11663_12_gram39_right.bind (run row11663Orientation.signs 129 0x924191a0a9802130321090b892b680b6b28642a5a254a2934293a183a083926321639632603290a14381843192318231932132b091a0a490a980b3809380928081302130321084b990b863a86198b09892b680b6b2864093a183a08321636132603290a14381843182314031932132b091a0a6908490a980b3809380b260b4308130213090b863a86198b0986098409892b680b6a183a0832163603290a143818431403132b091a0a6908490a980b3806170b2608130632090b86198609880b676b370b3a1832183a083603290a14391403132b091a0a980b3809380b280b260813090b863a8609880b6a08390a14391a6909380a6b896b893b891b890b860b880b6) = box11663_12_gram41_run128 :=
  run_from_eq row11663Orientation.signs 32 97 0x924191a0a9802130321090b892b680b6b28642a5a254a2934293a183a083926321639632603290a14381843192318231932132b091a0a490a980b3809380928081302130321084b990b863a86198b09892b680b6b2864093a183a08321636132603290a14381843182314031932132b091a0a6908490a980b3809380b260b4308130213090b863a86198b0986098409892b680b6a183a0832163603290a143818431403132b091a0a6908490a980b3806170b2608130632090b86198609880b676b370b3a1832183a083603290a14391403132b091a0a980b3809380b280b260813090b863a8609880b6a08390a14391a6909380a6b896b893b891b890b860b880b6 box11663_12_gram41_run0_eq (run_from_eq row11663Orientation.signs 32 65 0x924191a0a9802130321090b892b680b6b28642a5a254a2934293a183a083926321639632603290a14381843192318231932132b091a0a490a980b3809380928081302130321084b990b863a86198b09892b680b6b2864093a183a08321636132603290a14381843182314031932132b091a0a6908490a980b3809380b260b4308130213090b863a86198b0986098409892b680b6a183a0832163603290a143818431403132b091a0a6908490a980b3806170b2608130632090b86198609880b676b3 box11663_12_gram41_run32_eq (run_from_eq row11663Orientation.signs 32 33 0x924191a0a9802130321090b892b680b6b28642a5a254a2934293a183a083926321639632603290a14381843192318231932132b091a0a490a980b3809380928081302130321084b990b863a86198b09892b680b6b2864093a183a08321636132603290a14381843182314031932132b091a0a6908490a980b3809380b260b4308130 box11663_12_gram41_run64_eq (run_from_eq row11663Orientation.signs 32 1 0x924191a0a9802130321090b892b680b6b28642a5a254a2934293a183a083926321639632603290a14381843192318231932132b091a0a490a980b380938092808130 box11663_12_gram41_run96_eq (box11663_12_gram41_run128_eq))))

def box11663_12_gram41 : Tree 12 := .close 129 0x924191a0a9802130321090b892b680b6b28642a5a254a2934293a183a083926321639632603290a14381843192318231932132b091a0a490a980b3809380928081302130321084b990b863a86198b09892b680b6b2864093a183a08321636132603290a14381843182314031932132b091a0a6908490a980b3809380b260b4308130213090b863a86198b0986098409892b680b6a183a0832163603290a143818431403132b091a0a6908490a980b3806170b2608130632090b86198609880b676b370b3a1832183a083603290a14391403132b091a0a980b3809380b280b260813090b863a8609880b6a08390a14391a6909380a6b896b893b891b890b860b880b6
private theorem box11663_12_gram41_checked : box11663_12_gram41.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram41_run (by decide +kernel)

def box11663_12_gram39 : Tree 12 := .split 21 0x90a190baa07390a191baa1837083a07381b387a3ba73603232b0b13084b9a3b882b670b3b083b263b830 8 11 (-144158204270972) box11663_12_gram40 box11663_12_gram41
private theorem box11663_12_gram39_checked : box11663_12_gram39.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram39_run box11663_12_gram39_left_eq box11663_12_gram39_right_eq box11663_12_gram40_checked box11663_12_gram41_checked

def box11663_12_gram31 : Tree 12 := .split 0 0x0 3 11 (72088758595503) box11663_12_gram32 box11663_12_gram39
private theorem box11663_12_gram31_checked : box11663_12_gram31.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram31_run box11663_12_gram31_left_eq box11663_12_gram31_right_eq box11663_12_gram32_checked box11663_12_gram39_checked

private def box11663_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram30_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_12_gram42_run0 : Option (Grid 12) := box11663_12_gram42_run0Rows.map Grid.ofRows
private theorem box11663_12_gram42_run0_eq : (box11663_12_gram30_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_12_gram42_run0 := by decide +kernel

private theorem box11663_12_gram42_run : box11663_12_gram30_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_12_gram42_run0 :=
  box11663_12_gram42_run0_eq

private def box11663_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram42_run0 0 0 3 11 (72088758595503) false).map Grid.toRows)
private def box11663_12_gram42_left : Option (Grid 12) := box11663_12_gram42_leftRows.map Grid.ofRows
private theorem box11663_12_gram42_left_eq : splitChild? row11663Orientation.signs box11663_12_gram42_run0 0 0 3 11 (72088758595503) false = box11663_12_gram42_left := by decide +kernel

private def box11663_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram42_run0 0 0 3 11 (72088758595503) true).map Grid.toRows)
private def box11663_12_gram42_right : Option (Grid 12) := box11663_12_gram42_rightRows.map Grid.ofRows
private theorem box11663_12_gram42_right_eq : splitChild? row11663Orientation.signs box11663_12_gram42_run0 0 0 3 11 (72088758595503) true = box11663_12_gram42_right := by decide +kernel

private def box11663_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram42_left.bind (run row11663Orientation.signs 3 0x87b370b3b230))).map Grid.toRows)
private def box11663_12_gram43_run0 : Option (Grid 12) := box11663_12_gram43_run0Rows.map Grid.ofRows
private theorem box11663_12_gram43_run0_eq : (box11663_12_gram42_left.bind (run row11663Orientation.signs 3 0x87b370b3b230)) = box11663_12_gram43_run0 := by decide +kernel

private theorem box11663_12_gram43_run : box11663_12_gram42_left.bind (run row11663Orientation.signs 3 0x87b370b3b230) = box11663_12_gram43_run0 :=
  box11663_12_gram43_run0_eq

private def box11663_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram43_run0 0 0 8 11 (-159407277986785) false).map Grid.toRows)
private def box11663_12_gram43_left : Option (Grid 12) := box11663_12_gram43_leftRows.map Grid.ofRows
private theorem box11663_12_gram43_left_eq : splitChild? row11663Orientation.signs box11663_12_gram43_run0 0 0 8 11 (-159407277986785) false = box11663_12_gram43_left := by decide +kernel

private def box11663_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram43_run0 0 0 8 11 (-159407277986785) true).map Grid.toRows)
private def box11663_12_gram43_right : Option (Grid 12) := box11663_12_gram43_rightRows.map Grid.ofRows
private theorem box11663_12_gram43_right_eq : splitChild? row11663Orientation.signs box11663_12_gram43_run0 0 0 8 11 (-159407277986785) true = box11663_12_gram43_right := by decide +kernel

private def box11663_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram43_left.bind (run row11663Orientation.signs 2 0xb3a8ba83))).map Grid.toRows)
private def box11663_12_gram44_run0 : Option (Grid 12) := box11663_12_gram44_run0Rows.map Grid.ofRows
private theorem box11663_12_gram44_run0_eq : (box11663_12_gram43_left.bind (run row11663Orientation.signs 2 0xb3a8ba83)) = box11663_12_gram44_run0 := by decide +kernel

private theorem box11663_12_gram44_run : box11663_12_gram43_left.bind (run row11663Orientation.signs 2 0xb3a8ba83) = box11663_12_gram44_run0 :=
  box11663_12_gram44_run0_eq

def box11663_12_gram44 : Tree 12 := .close 2 0xb3a8ba83
private theorem box11663_12_gram44_checked : box11663_12_gram44.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram44_run (by decide +kernel)

private theorem box11663_12_gram45_run : box11663_12_gram43_right.bind (run row11663Orientation.signs 0 0x0) = box11663_12_gram43_right :=
  run_from_zero row11663Orientation.signs 0 box11663_12_gram43_right

private def box11663_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram43_right 0 0 0 11 (173693487255781) false).map Grid.toRows)
private def box11663_12_gram45_left : Option (Grid 12) := box11663_12_gram45_leftRows.map Grid.ofRows
private theorem box11663_12_gram45_left_eq : splitChild? row11663Orientation.signs box11663_12_gram43_right 0 0 0 11 (173693487255781) false = box11663_12_gram45_left := by decide +kernel

private def box11663_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram43_right 0 0 0 11 (173693487255781) true).map Grid.toRows)
private def box11663_12_gram45_right : Option (Grid 12) := box11663_12_gram45_rightRows.map Grid.ofRows
private theorem box11663_12_gram45_right_eq : splitChild? row11663Orientation.signs box11663_12_gram43_right 0 0 0 11 (173693487255781) true = box11663_12_gram45_right := by decide +kernel

private def box11663_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram45_left.bind (run row11663Orientation.signs 17 0x321032b62183b2638172873272b032b0b23072302130b32082b632b6b263b23032b0))).map Grid.toRows)
private def box11663_12_gram46_run0 : Option (Grid 12) := box11663_12_gram46_run0Rows.map Grid.ofRows
private theorem box11663_12_gram46_run0_eq : (box11663_12_gram45_left.bind (run row11663Orientation.signs 17 0x321032b62183b2638172873272b032b0b23072302130b32082b632b6b263b23032b0)) = box11663_12_gram46_run0 := by decide +kernel

private theorem box11663_12_gram46_run : box11663_12_gram45_left.bind (run row11663Orientation.signs 17 0x321032b62183b2638172873272b032b0b23072302130b32082b632b6b263b23032b0) = box11663_12_gram46_run0 :=
  box11663_12_gram46_run0_eq

def box11663_12_gram46 : Tree 12 := .close 17 0x321032b62183b2638172873272b032b0b23072302130b32082b632b6b263b23032b0
private theorem box11663_12_gram46_checked : box11663_12_gram46.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram46_run (by decide +kernel)

private def box11663_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram45_right.bind (run row11663Orientation.signs 6 0x312032b621b3b230b130b320))).map Grid.toRows)
private def box11663_12_gram47_run0 : Option (Grid 12) := box11663_12_gram47_run0Rows.map Grid.ofRows
private theorem box11663_12_gram47_run0_eq : (box11663_12_gram45_right.bind (run row11663Orientation.signs 6 0x312032b621b3b230b130b320)) = box11663_12_gram47_run0 := by decide +kernel

private theorem box11663_12_gram47_run : box11663_12_gram45_right.bind (run row11663Orientation.signs 6 0x312032b621b3b230b130b320) = box11663_12_gram47_run0 :=
  box11663_12_gram47_run0_eq

def box11663_12_gram47 : Tree 12 := .close 6 0x312032b621b3b230b130b320
private theorem box11663_12_gram47_checked : box11663_12_gram47.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram47_run (by decide +kernel)

def box11663_12_gram45 : Tree 12 := .split 0 0x0 0 11 (173693487255781) box11663_12_gram46 box11663_12_gram47
private theorem box11663_12_gram45_checked : box11663_12_gram45.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram43_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram45_run box11663_12_gram45_left_eq box11663_12_gram45_right_eq box11663_12_gram46_checked box11663_12_gram47_checked

def box11663_12_gram43 : Tree 12 := .split 3 0x87b370b3b230 8 11 (-159407277986785) box11663_12_gram44 box11663_12_gram45
private theorem box11663_12_gram43_checked : box11663_12_gram43.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram42_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram43_run box11663_12_gram43_left_eq box11663_12_gram43_right_eq box11663_12_gram44_checked box11663_12_gram45_checked

private def box11663_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram42_right.bind (run row11663Orientation.signs 7 0xa183817387a3a3b882b6ba83b863))).map Grid.toRows)
private def box11663_12_gram48_run0 : Option (Grid 12) := box11663_12_gram48_run0Rows.map Grid.ofRows
private theorem box11663_12_gram48_run0_eq : (box11663_12_gram42_right.bind (run row11663Orientation.signs 7 0xa183817387a3a3b882b6ba83b863)) = box11663_12_gram48_run0 := by decide +kernel

private theorem box11663_12_gram48_run : box11663_12_gram42_right.bind (run row11663Orientation.signs 7 0xa183817387a3a3b882b6ba83b863) = box11663_12_gram48_run0 :=
  box11663_12_gram48_run0_eq

private def box11663_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram48_run0 0 0 8 11 (-150705271056402) false).map Grid.toRows)
private def box11663_12_gram48_left : Option (Grid 12) := box11663_12_gram48_leftRows.map Grid.ofRows
private theorem box11663_12_gram48_left_eq : splitChild? row11663Orientation.signs box11663_12_gram48_run0 0 0 8 11 (-150705271056402) false = box11663_12_gram48_left := by decide +kernel

private def box11663_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram48_run0 0 0 8 11 (-150705271056402) true).map Grid.toRows)
private def box11663_12_gram48_right : Option (Grid 12) := box11663_12_gram48_rightRows.map Grid.ofRows
private theorem box11663_12_gram48_right_eq : splitChild? row11663Orientation.signs box11663_12_gram48_run0 0 0 8 11 (-150705271056402) true = box11663_12_gram48_right := by decide +kernel

private def box11663_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram48_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_12_gram49_run0 : Option (Grid 12) := box11663_12_gram49_run0Rows.map Grid.ofRows
private theorem box11663_12_gram49_run0_eq : (box11663_12_gram48_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_12_gram49_run0 := by decide +kernel

private theorem box11663_12_gram49_run : box11663_12_gram48_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_12_gram49_run0 :=
  box11663_12_gram49_run0_eq

def box11663_12_gram49 : Tree 12 := .close 1 0xb083
private theorem box11663_12_gram49_checked : box11663_12_gram49.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram49_run (by decide +kernel)

private def box11663_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram48_right.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_12_gram50_run0 : Option (Grid 12) := box11663_12_gram50_run0Rows.map Grid.ofRows
private theorem box11663_12_gram50_run0_eq : (box11663_12_gram48_right.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_12_gram50_run0 := by decide +kernel

private theorem box11663_12_gram50_run : box11663_12_gram48_right.bind (run row11663Orientation.signs 1 0x96b8) = box11663_12_gram50_run0 :=
  box11663_12_gram50_run0_eq

private def box11663_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram50_run0 0 0 0 11 (173693487255781) false).map Grid.toRows)
private def box11663_12_gram50_left : Option (Grid 12) := box11663_12_gram50_leftRows.map Grid.ofRows
private theorem box11663_12_gram50_left_eq : splitChild? row11663Orientation.signs box11663_12_gram50_run0 0 0 0 11 (173693487255781) false = box11663_12_gram50_left := by decide +kernel

private def box11663_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram50_run0 0 0 0 11 (173693487255781) true).map Grid.toRows)
private def box11663_12_gram50_right : Option (Grid 12) := box11663_12_gram50_rightRows.map Grid.ofRows
private theorem box11663_12_gram50_right_eq : splitChild? row11663Orientation.signs box11663_12_gram50_run0 0 0 0 11 (173693487255781) true = box11663_12_gram50_right := by decide +kernel

private def box11663_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram50_left.bind (run row11663Orientation.signs 10 0x823121303210218332102183213081b332b0b130))).map Grid.toRows)
private def box11663_12_gram51_run0 : Option (Grid 12) := box11663_12_gram51_run0Rows.map Grid.ofRows
private theorem box11663_12_gram51_run0_eq : (box11663_12_gram50_left.bind (run row11663Orientation.signs 10 0x823121303210218332102183213081b332b0b130)) = box11663_12_gram51_run0 := by decide +kernel

private theorem box11663_12_gram51_run : box11663_12_gram50_left.bind (run row11663Orientation.signs 10 0x823121303210218332102183213081b332b0b130) = box11663_12_gram51_run0 :=
  box11663_12_gram51_run0_eq

def box11663_12_gram51 : Tree 12 := .close 10 0x823121303210218332102183213081b332b0b130
private theorem box11663_12_gram51_checked : box11663_12_gram51.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram51_run (by decide +kernel)

private def box11663_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram50_right.bind (run row11663Orientation.signs 14 0x312021a9a2b832a882b691a2b230213092baa2b892b682b632b0b230))).map Grid.toRows)
private def box11663_12_gram52_run0 : Option (Grid 12) := box11663_12_gram52_run0Rows.map Grid.ofRows
private theorem box11663_12_gram52_run0_eq : (box11663_12_gram50_right.bind (run row11663Orientation.signs 14 0x312021a9a2b832a882b691a2b230213092baa2b892b682b632b0b230)) = box11663_12_gram52_run0 := by decide +kernel

private theorem box11663_12_gram52_run : box11663_12_gram50_right.bind (run row11663Orientation.signs 14 0x312021a9a2b832a882b691a2b230213092baa2b892b682b632b0b230) = box11663_12_gram52_run0 :=
  box11663_12_gram52_run0_eq

def box11663_12_gram52 : Tree 12 := .close 14 0x312021a9a2b832a882b691a2b230213092baa2b892b682b632b0b230
private theorem box11663_12_gram52_checked : box11663_12_gram52.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram52_run (by decide +kernel)

def box11663_12_gram50 : Tree 12 := .split 1 0x96b8 0 11 (173693487255781) box11663_12_gram51 box11663_12_gram52
private theorem box11663_12_gram50_checked : box11663_12_gram50.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram48_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram50_run box11663_12_gram50_left_eq box11663_12_gram50_right_eq box11663_12_gram51_checked box11663_12_gram52_checked

def box11663_12_gram48 : Tree 12 := .split 7 0xa183817387a3a3b882b6ba83b863 8 11 (-150705271056402) box11663_12_gram49 box11663_12_gram50
private theorem box11663_12_gram48_checked : box11663_12_gram48.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram42_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram48_run box11663_12_gram48_left_eq box11663_12_gram48_right_eq box11663_12_gram49_checked box11663_12_gram50_checked

def box11663_12_gram42 : Tree 12 := .split 1 0xb230 3 11 (72088758595503) box11663_12_gram43 box11663_12_gram48
private theorem box11663_12_gram42_checked : box11663_12_gram42.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram42_run box11663_12_gram42_left_eq box11663_12_gram42_right_eq box11663_12_gram43_checked box11663_12_gram48_checked

def box11663_12_gram30 : Tree 12 := .split 1 0xb286 0 11 (138796424582922) box11663_12_gram31 box11663_12_gram42
theorem box11663_12_gram30_checked : box11663_12_gram30.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram30_run box11663_12_gram30_left_eq box11663_12_gram30_right_eq box11663_12_gram31_checked box11663_12_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
