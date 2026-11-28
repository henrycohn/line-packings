module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box07.Bounds

/-! # Gram checks for row 11663 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram31_left.bind (run row11663Orientation.signs 1 0xb286))).map Grid.toRows)
private def box11663_7_gram32_run0 : Option (Grid 12) := box11663_7_gram32_run0Rows.map Grid.ofRows
private theorem box11663_7_gram32_run0_eq : (box11663_7_gram31_left.bind (run row11663Orientation.signs 1 0xb286)) = box11663_7_gram32_run0 := by decide +kernel

private theorem box11663_7_gram32_run : box11663_7_gram31_left.bind (run row11663Orientation.signs 1 0xb286) = box11663_7_gram32_run0 :=
  box11663_7_gram32_run0_eq

private def box11663_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram32_run0 0 0 0 11 (132992895615604) false).map Grid.toRows)
private def box11663_7_gram32_left : Option (Grid 12) := box11663_7_gram32_leftRows.map Grid.ofRows
private theorem box11663_7_gram32_left_eq : splitChild? row11663Orientation.signs box11663_7_gram32_run0 0 0 0 11 (132992895615604) false = box11663_7_gram32_left := by decide +kernel

private def box11663_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram32_run0 0 0 0 11 (132992895615604) true).map Grid.toRows)
private def box11663_7_gram32_right : Option (Grid 12) := box11663_7_gram32_rightRows.map Grid.ofRows
private theorem box11663_7_gram32_right_eq : splitChild? row11663Orientation.signs box11663_7_gram32_run0 0 0 0 11 (132992895615604) true = box11663_7_gram32_right := by decide +kernel

private theorem box11663_7_gram33_run : box11663_7_gram32_left.bind (run row11663Orientation.signs 0 0x0) = box11663_7_gram32_left :=
  run_from_zero row11663Orientation.signs 0 box11663_7_gram32_left

private def box11663_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram32_left 0 0 3 11 (67545793703079) false).map Grid.toRows)
private def box11663_7_gram33_left : Option (Grid 12) := box11663_7_gram33_leftRows.map Grid.ofRows
private theorem box11663_7_gram33_left_eq : splitChild? row11663Orientation.signs box11663_7_gram32_left 0 0 3 11 (67545793703079) false = box11663_7_gram33_left := by decide +kernel

private def box11663_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram32_left 0 0 3 11 (67545793703079) true).map Grid.toRows)
private def box11663_7_gram33_right : Option (Grid 12) := box11663_7_gram33_rightRows.map Grid.ofRows
private theorem box11663_7_gram33_right_eq : splitChild? row11663Orientation.signs box11663_7_gram32_left 0 0 3 11 (67545793703079) true = box11663_7_gram33_right := by decide +kernel

private theorem box11663_7_gram34_run : box11663_7_gram33_left.bind (run row11663Orientation.signs 0 0x0) = box11663_7_gram33_left :=
  run_from_zero row11663Orientation.signs 0 box11663_7_gram33_left

private def box11663_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram33_left 0 0 8 11 (-160344178163677) false).map Grid.toRows)
private def box11663_7_gram34_left : Option (Grid 12) := box11663_7_gram34_leftRows.map Grid.ofRows
private theorem box11663_7_gram34_left_eq : splitChild? row11663Orientation.signs box11663_7_gram33_left 0 0 8 11 (-160344178163677) false = box11663_7_gram34_left := by decide +kernel

private def box11663_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram33_left 0 0 8 11 (-160344178163677) true).map Grid.toRows)
private def box11663_7_gram34_right : Option (Grid 12) := box11663_7_gram34_rightRows.map Grid.ofRows
private theorem box11663_7_gram34_right_eq : splitChild? row11663Orientation.signs box11663_7_gram33_left 0 0 8 11 (-160344178163677) true = box11663_7_gram34_right := by decide +kernel

private def box11663_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram34_left.bind (run row11663Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box11663_7_gram35_run0 : Option (Grid 12) := box11663_7_gram35_run0Rows.map Grid.ofRows
private theorem box11663_7_gram35_run0_eq : (box11663_7_gram34_left.bind (run row11663Orientation.signs 1 0xa3b8)) = box11663_7_gram35_run0 := by decide +kernel

private theorem box11663_7_gram35_run : box11663_7_gram34_left.bind (run row11663Orientation.signs 1 0xa3b8) = box11663_7_gram35_run0 :=
  box11663_7_gram35_run0_eq

def box11663_7_gram35 : Tree 12 := .close 1 0xa3b8
private theorem box11663_7_gram35_checked : box11663_7_gram35.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram35_run (by decide +kernel)

private def box11663_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram34_right.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_7_gram36_run0 : Option (Grid 12) := box11663_7_gram36_run0Rows.map Grid.ofRows
private theorem box11663_7_gram36_run0_eq : (box11663_7_gram34_right.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_7_gram36_run0 := by decide +kernel

private theorem box11663_7_gram36_run : box11663_7_gram34_right.bind (run row11663Orientation.signs 1 0x96b8) = box11663_7_gram36_run0 :=
  box11663_7_gram36_run0_eq

private def box11663_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram36_run0 0 0 0 11 (96117658226418) false).map Grid.toRows)
private def box11663_7_gram36_left : Option (Grid 12) := box11663_7_gram36_leftRows.map Grid.ofRows
private theorem box11663_7_gram36_left_eq : splitChild? row11663Orientation.signs box11663_7_gram36_run0 0 0 0 11 (96117658226418) false = box11663_7_gram36_left := by decide +kernel

private def box11663_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram36_run0 0 0 0 11 (96117658226418) true).map Grid.toRows)
private def box11663_7_gram36_right : Option (Grid 12) := box11663_7_gram36_rightRows.map Grid.ofRows
private theorem box11663_7_gram36_right_eq : splitChild? row11663Orientation.signs box11663_7_gram36_run0 0 0 0 11 (96117658226418) true = box11663_7_gram36_right := by decide +kernel

private def box11663_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram36_left.bind (run row11663Orientation.signs 32 0x81b991b8b19891839381938081b990b8b19880b6918360329381904132b09380813090b880b69183b263603232b09380813090b860b880b6b263603232b060b890b681b360b3b26332b0b130))).map Grid.toRows)
private def box11663_7_gram37_run0 : Option (Grid 12) := box11663_7_gram37_run0Rows.map Grid.ofRows
private theorem box11663_7_gram37_run0_eq : (box11663_7_gram36_left.bind (run row11663Orientation.signs 32 0x81b991b8b19891839381938081b990b8b19880b6918360329381904132b09380813090b880b69183b263603232b09380813090b860b880b6b263603232b060b890b681b360b3b26332b0b130)) = box11663_7_gram37_run0 := by decide +kernel

private def box11663_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram37_run0.bind (run row11663Orientation.signs 6 0x81b991b8b198918393819380))).map Grid.toRows)
private def box11663_7_gram37_run32 : Option (Grid 12) := box11663_7_gram37_run32Rows.map Grid.ofRows
private theorem box11663_7_gram37_run32_eq : (box11663_7_gram37_run0.bind (run row11663Orientation.signs 6 0x81b991b8b198918393819380)) = box11663_7_gram37_run32 := by decide +kernel

private theorem box11663_7_gram37_run : box11663_7_gram36_left.bind (run row11663Orientation.signs 38 0x81b991b8b19891839381938081b990b8b19880b6918360329381904132b09380813090b880b69183b263603232b09380813090b860b880b6b263603232b060b890b681b360b3b26332b0b130) = box11663_7_gram37_run32 :=
  run_from_eq row11663Orientation.signs 32 6 0x81b991b8b19891839381938081b990b8b19880b6918360329381904132b09380813090b880b69183b263603232b09380813090b860b880b6b263603232b060b890b681b360b3b26332b0b130 box11663_7_gram37_run0_eq (box11663_7_gram37_run32_eq)

def box11663_7_gram37 : Tree 12 := .close 38 0x81b991b8b19891839381938081b990b8b19880b6918360329381904132b09380813090b880b69183b263603232b09380813090b860b880b6b263603232b060b890b681b360b3b26332b0b130
private theorem box11663_7_gram37_checked : box11663_7_gram37.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram36_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram37_run (by decide +kernel)

private def box11663_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram36_right.bind (run row11663Orientation.signs 16 0x823121303210218332b0b2808130213082b680b681b3b263603232b0b230b130))).map Grid.toRows)
private def box11663_7_gram38_run0 : Option (Grid 12) := box11663_7_gram38_run0Rows.map Grid.ofRows
private theorem box11663_7_gram38_run0_eq : (box11663_7_gram36_right.bind (run row11663Orientation.signs 16 0x823121303210218332b0b2808130213082b680b681b3b263603232b0b230b130)) = box11663_7_gram38_run0 := by decide +kernel

private theorem box11663_7_gram38_run : box11663_7_gram36_right.bind (run row11663Orientation.signs 16 0x823121303210218332b0b2808130213082b680b681b3b263603232b0b230b130) = box11663_7_gram38_run0 :=
  box11663_7_gram38_run0_eq

def box11663_7_gram38 : Tree 12 := .close 16 0x823121303210218332b0b2808130213082b680b681b3b263603232b0b230b130
private theorem box11663_7_gram38_checked : box11663_7_gram38.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram38_run (by decide +kernel)

def box11663_7_gram36 : Tree 12 := .split 1 0x96b8 0 11 (96117658226418) box11663_7_gram37 box11663_7_gram38
private theorem box11663_7_gram36_checked : box11663_7_gram36.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram36_run box11663_7_gram36_left_eq box11663_7_gram36_right_eq box11663_7_gram37_checked box11663_7_gram38_checked

def box11663_7_gram34 : Tree 12 := .split 0 0x0 8 11 (-160344178163677) box11663_7_gram35 box11663_7_gram36
private theorem box11663_7_gram34_checked : box11663_7_gram34.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram34_run box11663_7_gram34_left_eq box11663_7_gram34_right_eq box11663_7_gram35_checked box11663_7_gram36_checked

private def box11663_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram33_right.bind (run row11663Orientation.signs 11 0xa0b3603232b0a3b8a0b781b370b3ba83b083b263b130))).map Grid.toRows)
private def box11663_7_gram39_run0 : Option (Grid 12) := box11663_7_gram39_run0Rows.map Grid.ofRows
private theorem box11663_7_gram39_run0_eq : (box11663_7_gram33_right.bind (run row11663Orientation.signs 11 0xa0b3603232b0a3b8a0b781b370b3ba83b083b263b130)) = box11663_7_gram39_run0 := by decide +kernel

private theorem box11663_7_gram39_run : box11663_7_gram33_right.bind (run row11663Orientation.signs 11 0xa0b3603232b0a3b8a0b781b370b3ba83b083b263b130) = box11663_7_gram39_run0 :=
  box11663_7_gram39_run0_eq

private def box11663_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram39_run0 0 0 8 11 (-146829227160850) false).map Grid.toRows)
private def box11663_7_gram39_left : Option (Grid 12) := box11663_7_gram39_leftRows.map Grid.ofRows
private theorem box11663_7_gram39_left_eq : splitChild? row11663Orientation.signs box11663_7_gram39_run0 0 0 8 11 (-146829227160850) false = box11663_7_gram39_left := by decide +kernel

private def box11663_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram39_run0 0 0 8 11 (-146829227160850) true).map Grid.toRows)
private def box11663_7_gram39_right : Option (Grid 12) := box11663_7_gram39_rightRows.map Grid.ofRows
private theorem box11663_7_gram39_right_eq : splitChild? row11663Orientation.signs box11663_7_gram39_run0 0 0 8 11 (-146829227160850) true = box11663_7_gram39_right := by decide +kernel

private def box11663_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram39_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_7_gram40_run0 : Option (Grid 12) := box11663_7_gram40_run0Rows.map Grid.ofRows
private theorem box11663_7_gram40_run0_eq : (box11663_7_gram39_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_7_gram40_run0 := by decide +kernel

private theorem box11663_7_gram40_run : box11663_7_gram39_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_7_gram40_run0 :=
  box11663_7_gram40_run0_eq

def box11663_7_gram40 : Tree 12 := .close 1 0xb083
private theorem box11663_7_gram40_checked : box11663_7_gram40.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram39_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram40_run (by decide +kernel)

private def box11663_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram39_right.bind (run row11663Orientation.signs 32 0x84318490813080b990b8b098409880b6603290418431403132b0b380b2608130431090b8b0986098409880b6603290a18431403132b0b260813090b8b098609880b6a183a083603290a1439132b091a09380b260813090b8609880b6a183a083603290a132b091a0b260813090b8609880b66032903132b091a09380b2606098a183a083903191a09380813090b890b680b6a1839183a0839083813096b893b860b880b6))).map Grid.toRows)
private def box11663_7_gram41_run0 : Option (Grid 12) := box11663_7_gram41_run0Rows.map Grid.ofRows
private theorem box11663_7_gram41_run0_eq : (box11663_7_gram39_right.bind (run row11663Orientation.signs 32 0x84318490813080b990b8b098409880b6603290418431403132b0b380b2608130431090b8b0986098409880b6603290a18431403132b0b260813090b8b098609880b6a183a083603290a1439132b091a09380b260813090b8609880b6a183a083603290a132b091a0b260813090b8609880b66032903132b091a09380b2606098a183a083903191a09380813090b890b680b6a1839183a0839083813096b893b860b880b6)) = box11663_7_gram41_run0 := by decide +kernel

private def box11663_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram41_run0.bind (run row11663Orientation.signs 32 0x84318490813080b990b8b098409880b6603290418431403132b0b380b2608130431090b8b0986098409880b6603290a18431403132b0b260813090b8b098609880b6a183a083603290a1439132b091a09380b260813090b8609880b6a183a083603290a1))).map Grid.toRows)
private def box11663_7_gram41_run32 : Option (Grid 12) := box11663_7_gram41_run32Rows.map Grid.ofRows
private theorem box11663_7_gram41_run32_eq : (box11663_7_gram41_run0.bind (run row11663Orientation.signs 32 0x84318490813080b990b8b098409880b6603290418431403132b0b380b2608130431090b8b0986098409880b6603290a18431403132b0b260813090b8b098609880b6a183a083603290a1439132b091a09380b260813090b8609880b6a183a083603290a1)) = box11663_7_gram41_run32 := by decide +kernel

private def box11663_7_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram41_run32.bind (run row11663Orientation.signs 18 0x84318490813080b990b8b098409880b6603290418431403132b0b380b2608130431090b8))).map Grid.toRows)
private def box11663_7_gram41_run64 : Option (Grid 12) := box11663_7_gram41_run64Rows.map Grid.ofRows
private theorem box11663_7_gram41_run64_eq : (box11663_7_gram41_run32.bind (run row11663Orientation.signs 18 0x84318490813080b990b8b098409880b6603290418431403132b0b380b2608130431090b8)) = box11663_7_gram41_run64 := by decide +kernel

private theorem box11663_7_gram41_run : box11663_7_gram39_right.bind (run row11663Orientation.signs 82 0x84318490813080b990b8b098409880b6603290418431403132b0b380b2608130431090b8b0986098409880b6603290a18431403132b0b260813090b8b098609880b6a183a083603290a1439132b091a09380b260813090b8609880b6a183a083603290a132b091a0b260813090b8609880b66032903132b091a09380b2606098a183a083903191a09380813090b890b680b6a1839183a0839083813096b893b860b880b6) = box11663_7_gram41_run64 :=
  run_from_eq row11663Orientation.signs 32 50 0x84318490813080b990b8b098409880b6603290418431403132b0b380b2608130431090b8b0986098409880b6603290a18431403132b0b260813090b8b098609880b6a183a083603290a1439132b091a09380b260813090b8609880b6a183a083603290a132b091a0b260813090b8609880b66032903132b091a09380b2606098a183a083903191a09380813090b890b680b6a1839183a0839083813096b893b860b880b6 box11663_7_gram41_run0_eq (run_from_eq row11663Orientation.signs 32 18 0x84318490813080b990b8b098409880b6603290418431403132b0b380b2608130431090b8b0986098409880b6603290a18431403132b0b260813090b8b098609880b6a183a083603290a1439132b091a09380b260813090b8609880b6a183a083603290a1 box11663_7_gram41_run32_eq (box11663_7_gram41_run64_eq))

def box11663_7_gram41 : Tree 12 := .close 82 0x84318490813080b990b8b098409880b6603290418431403132b0b380b2608130431090b8b0986098409880b6603290a18431403132b0b260813090b8b098609880b6a183a083603290a1439132b091a09380b260813090b8609880b6a183a083603290a132b091a0b260813090b8609880b66032903132b091a09380b2606098a183a083903191a09380813090b890b680b6a1839183a0839083813096b893b860b880b6
private theorem box11663_7_gram41_checked : box11663_7_gram41.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram39_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram41_run (by decide +kernel)

def box11663_7_gram39 : Tree 12 := .split 11 0xa0b3603232b0a3b8a0b781b370b3ba83b083b263b130 8 11 (-146829227160850) box11663_7_gram40 box11663_7_gram41
private theorem box11663_7_gram39_checked : box11663_7_gram39.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram39_run box11663_7_gram39_left_eq box11663_7_gram39_right_eq box11663_7_gram40_checked box11663_7_gram41_checked

def box11663_7_gram33 : Tree 12 := .split 0 0x0 3 11 (67545793703079) box11663_7_gram34 box11663_7_gram39
private theorem box11663_7_gram33_checked : box11663_7_gram33.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram33_run box11663_7_gram33_left_eq box11663_7_gram33_right_eq box11663_7_gram34_checked box11663_7_gram39_checked

private def box11663_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram32_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_7_gram42_run0 : Option (Grid 12) := box11663_7_gram42_run0Rows.map Grid.ofRows
private theorem box11663_7_gram42_run0_eq : (box11663_7_gram32_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_7_gram42_run0 := by decide +kernel

private theorem box11663_7_gram42_run : box11663_7_gram32_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_7_gram42_run0 :=
  box11663_7_gram42_run0_eq

private def box11663_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram42_run0 0 0 3 11 (67545793703079) false).map Grid.toRows)
private def box11663_7_gram42_left : Option (Grid 12) := box11663_7_gram42_leftRows.map Grid.ofRows
private theorem box11663_7_gram42_left_eq : splitChild? row11663Orientation.signs box11663_7_gram42_run0 0 0 3 11 (67545793703079) false = box11663_7_gram42_left := by decide +kernel

private def box11663_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram42_run0 0 0 3 11 (67545793703079) true).map Grid.toRows)
private def box11663_7_gram42_right : Option (Grid 12) := box11663_7_gram42_rightRows.map Grid.ofRows
private theorem box11663_7_gram42_right_eq : splitChild? row11663Orientation.signs box11663_7_gram42_run0 0 0 3 11 (67545793703079) true = box11663_7_gram42_right := by decide +kernel

private def box11663_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram42_left.bind (run row11663Orientation.signs 7 0x632032b660b3b230b32032b6b230))).map Grid.toRows)
private def box11663_7_gram43_run0 : Option (Grid 12) := box11663_7_gram43_run0Rows.map Grid.ofRows
private theorem box11663_7_gram43_run0_eq : (box11663_7_gram42_left.bind (run row11663Orientation.signs 7 0x632032b660b3b230b32032b6b230)) = box11663_7_gram43_run0 := by decide +kernel

private theorem box11663_7_gram43_run : box11663_7_gram42_left.bind (run row11663Orientation.signs 7 0x632032b660b3b230b32032b6b230) = box11663_7_gram43_run0 :=
  box11663_7_gram43_run0_eq

def box11663_7_gram43 : Tree 12 := .close 7 0x632032b660b3b230b32032b6b230
private theorem box11663_7_gram43_checked : box11663_7_gram43.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram43_run (by decide +kernel)

private def box11663_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram42_right.bind (run row11663Orientation.signs 2 0xa3b887b3))).map Grid.toRows)
private def box11663_7_gram44_run0 : Option (Grid 12) := box11663_7_gram44_run0Rows.map Grid.ofRows
private theorem box11663_7_gram44_run0_eq : (box11663_7_gram42_right.bind (run row11663Orientation.signs 2 0xa3b887b3)) = box11663_7_gram44_run0 := by decide +kernel

private theorem box11663_7_gram44_run : box11663_7_gram42_right.bind (run row11663Orientation.signs 2 0xa3b887b3) = box11663_7_gram44_run0 :=
  box11663_7_gram44_run0_eq

private def box11663_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram44_run0 0 0 8 11 (-152691409364285) false).map Grid.toRows)
private def box11663_7_gram44_left : Option (Grid 12) := box11663_7_gram44_leftRows.map Grid.ofRows
private theorem box11663_7_gram44_left_eq : splitChild? row11663Orientation.signs box11663_7_gram44_run0 0 0 8 11 (-152691409364285) false = box11663_7_gram44_left := by decide +kernel

private def box11663_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram44_run0 0 0 8 11 (-152691409364285) true).map Grid.toRows)
private def box11663_7_gram44_right : Option (Grid 12) := box11663_7_gram44_rightRows.map Grid.ofRows
private theorem box11663_7_gram44_right_eq : splitChild? row11663Orientation.signs box11663_7_gram44_run0 0 0 8 11 (-152691409364285) true = box11663_7_gram44_right := by decide +kernel

private def box11663_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram44_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_7_gram45_run0 : Option (Grid 12) := box11663_7_gram45_run0Rows.map Grid.ofRows
private theorem box11663_7_gram45_run0_eq : (box11663_7_gram44_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_7_gram45_run0 := by decide +kernel

private theorem box11663_7_gram45_run : box11663_7_gram44_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_7_gram45_run0 :=
  box11663_7_gram45_run0_eq

def box11663_7_gram45 : Tree 12 := .close 1 0xb083
private theorem box11663_7_gram45_checked : box11663_7_gram45.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram44_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram45_run (by decide +kernel)

private def box11663_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram44_right.bind (run row11663Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box11663_7_gram46_run0 : Option (Grid 12) := box11663_7_gram46_run0Rows.map Grid.ofRows
private theorem box11663_7_gram46_run0_eq : (box11663_7_gram44_right.bind (run row11663Orientation.signs 1 0x82b6)) = box11663_7_gram46_run0 := by decide +kernel

private theorem box11663_7_gram46_run : box11663_7_gram44_right.bind (run row11663Orientation.signs 1 0x82b6) = box11663_7_gram46_run0 :=
  box11663_7_gram46_run0_eq

private def box11663_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram46_run0 0 0 0 11 (169868133004790) false).map Grid.toRows)
private def box11663_7_gram46_left : Option (Grid 12) := box11663_7_gram46_leftRows.map Grid.ofRows
private theorem box11663_7_gram46_left_eq : splitChild? row11663Orientation.signs box11663_7_gram46_run0 0 0 0 11 (169868133004790) false = box11663_7_gram46_left := by decide +kernel

private def box11663_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram46_run0 0 0 0 11 (169868133004790) true).map Grid.toRows)
private def box11663_7_gram46_right : Option (Grid 12) := box11663_7_gram46_rightRows.map Grid.ofRows
private theorem box11663_7_gram46_right_eq : splitChild? row11663Orientation.signs box11663_7_gram46_run0 0 0 0 11 (169868133004790) true = box11663_7_gram46_right := by decide +kernel

private def box11663_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram46_left.bind (run row11663Orientation.signs 8 0x8231213032102183213081b332b0b130))).map Grid.toRows)
private def box11663_7_gram47_run0 : Option (Grid 12) := box11663_7_gram47_run0Rows.map Grid.ofRows
private theorem box11663_7_gram47_run0_eq : (box11663_7_gram46_left.bind (run row11663Orientation.signs 8 0x8231213032102183213081b332b0b130)) = box11663_7_gram47_run0 := by decide +kernel

private theorem box11663_7_gram47_run : box11663_7_gram46_left.bind (run row11663Orientation.signs 8 0x8231213032102183213081b332b0b130) = box11663_7_gram47_run0 :=
  box11663_7_gram47_run0_eq

def box11663_7_gram47 : Tree 12 := .close 8 0x8231213032102183213081b332b0b130
private theorem box11663_7_gram47_checked : box11663_7_gram47.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram46_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram47_run (by decide +kernel)

private def box11663_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram46_right.bind (run row11663Orientation.signs 12 0x321032a82183817272b02130a2b882b672b670b332b0b230))).map Grid.toRows)
private def box11663_7_gram48_run0 : Option (Grid 12) := box11663_7_gram48_run0Rows.map Grid.ofRows
private theorem box11663_7_gram48_run0_eq : (box11663_7_gram46_right.bind (run row11663Orientation.signs 12 0x321032a82183817272b02130a2b882b672b670b332b0b230)) = box11663_7_gram48_run0 := by decide +kernel

private theorem box11663_7_gram48_run : box11663_7_gram46_right.bind (run row11663Orientation.signs 12 0x321032a82183817272b02130a2b882b672b670b332b0b230) = box11663_7_gram48_run0 :=
  box11663_7_gram48_run0_eq

def box11663_7_gram48 : Tree 12 := .close 12 0x321032a82183817272b02130a2b882b672b670b332b0b230
private theorem box11663_7_gram48_checked : box11663_7_gram48.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram48_run (by decide +kernel)

def box11663_7_gram46 : Tree 12 := .split 1 0x82b6 0 11 (169868133004790) box11663_7_gram47 box11663_7_gram48
private theorem box11663_7_gram46_checked : box11663_7_gram46.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram46_run box11663_7_gram46_left_eq box11663_7_gram46_right_eq box11663_7_gram47_checked box11663_7_gram48_checked

def box11663_7_gram44 : Tree 12 := .split 2 0xa3b887b3 8 11 (-152691409364285) box11663_7_gram45 box11663_7_gram46
private theorem box11663_7_gram44_checked : box11663_7_gram44.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram42_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram44_run box11663_7_gram44_left_eq box11663_7_gram44_right_eq box11663_7_gram45_checked box11663_7_gram46_checked

def box11663_7_gram42 : Tree 12 := .split 1 0xb230 3 11 (67545793703079) box11663_7_gram43 box11663_7_gram44
private theorem box11663_7_gram42_checked : box11663_7_gram42.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram42_run box11663_7_gram42_left_eq box11663_7_gram42_right_eq box11663_7_gram43_checked box11663_7_gram44_checked

def box11663_7_gram32 : Tree 12 := .split 1 0xb286 0 11 (132992895615604) box11663_7_gram33 box11663_7_gram42
theorem box11663_7_gram32_checked : box11663_7_gram32.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram32_run box11663_7_gram32_left_eq box11663_7_gram32_right_eq box11663_7_gram33_checked box11663_7_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
