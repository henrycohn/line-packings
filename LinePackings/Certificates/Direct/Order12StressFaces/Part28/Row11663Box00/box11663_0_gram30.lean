module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box00.Bounds

/-! # Gram checks for row 11663 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram29_left.bind (run row11663Orientation.signs 1 0xb286))).map Grid.toRows)
private def box11663_0_gram30_run0 : Option (Grid 12) := box11663_0_gram30_run0Rows.map Grid.ofRows
private theorem box11663_0_gram30_run0_eq : (box11663_0_gram29_left.bind (run row11663Orientation.signs 1 0xb286)) = box11663_0_gram30_run0 := by decide +kernel

private theorem box11663_0_gram30_run : box11663_0_gram29_left.bind (run row11663Orientation.signs 1 0xb286) = box11663_0_gram30_run0 :=
  box11663_0_gram30_run0_eq

private def box11663_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram30_run0 0 0 0 11 (125473212053848) false).map Grid.toRows)
private def box11663_0_gram30_left : Option (Grid 12) := box11663_0_gram30_leftRows.map Grid.ofRows
private theorem box11663_0_gram30_left_eq : splitChild? row11663Orientation.signs box11663_0_gram30_run0 0 0 0 11 (125473212053848) false = box11663_0_gram30_left := by decide +kernel

private def box11663_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram30_run0 0 0 0 11 (125473212053848) true).map Grid.toRows)
private def box11663_0_gram30_right : Option (Grid 12) := box11663_0_gram30_rightRows.map Grid.ofRows
private theorem box11663_0_gram30_right_eq : splitChild? row11663Orientation.signs box11663_0_gram30_run0 0 0 0 11 (125473212053848) true = box11663_0_gram30_right := by decide +kernel

private theorem box11663_0_gram31_run : box11663_0_gram30_left.bind (run row11663Orientation.signs 0 0x0) = box11663_0_gram30_left :=
  run_from_zero row11663Orientation.signs 0 box11663_0_gram30_left

private def box11663_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram30_left 0 0 3 11 (61246738316794) false).map Grid.toRows)
private def box11663_0_gram31_left : Option (Grid 12) := box11663_0_gram31_leftRows.map Grid.ofRows
private theorem box11663_0_gram31_left_eq : splitChild? row11663Orientation.signs box11663_0_gram30_left 0 0 3 11 (61246738316794) false = box11663_0_gram31_left := by decide +kernel

private def box11663_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram30_left 0 0 3 11 (61246738316794) true).map Grid.toRows)
private def box11663_0_gram31_right : Option (Grid 12) := box11663_0_gram31_rightRows.map Grid.ofRows
private theorem box11663_0_gram31_right_eq : splitChild? row11663Orientation.signs box11663_0_gram30_left 0 0 3 11 (61246738316794) true = box11663_0_gram31_right := by decide +kernel

private def box11663_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram31_left.bind (run row11663Orientation.signs 1 0xb130))).map Grid.toRows)
private def box11663_0_gram32_run0 : Option (Grid 12) := box11663_0_gram32_run0Rows.map Grid.ofRows
private theorem box11663_0_gram32_run0_eq : (box11663_0_gram31_left.bind (run row11663Orientation.signs 1 0xb130)) = box11663_0_gram32_run0 := by decide +kernel

private theorem box11663_0_gram32_run : box11663_0_gram31_left.bind (run row11663Orientation.signs 1 0xb130) = box11663_0_gram32_run0 :=
  box11663_0_gram32_run0_eq

private def box11663_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram32_run0 0 0 8 11 (-156520458802562) false).map Grid.toRows)
private def box11663_0_gram32_left : Option (Grid 12) := box11663_0_gram32_leftRows.map Grid.ofRows
private theorem box11663_0_gram32_left_eq : splitChild? row11663Orientation.signs box11663_0_gram32_run0 0 0 8 11 (-156520458802562) false = box11663_0_gram32_left := by decide +kernel

private def box11663_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram32_run0 0 0 8 11 (-156520458802562) true).map Grid.toRows)
private def box11663_0_gram32_right : Option (Grid 12) := box11663_0_gram32_rightRows.map Grid.ofRows
private theorem box11663_0_gram32_right_eq : splitChild? row11663Orientation.signs box11663_0_gram32_run0 0 0 8 11 (-156520458802562) true = box11663_0_gram32_right := by decide +kernel

private def box11663_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram32_left.bind (run row11663Orientation.signs 27 0x30b1b031b130b310b1a9b198b098ba8690a191a0a69090baa07390a1903191baa0b3ba83a1839183708393ba96b8a3b887b381b3ba83))).map Grid.toRows)
private def box11663_0_gram33_run0 : Option (Grid 12) := box11663_0_gram33_run0Rows.map Grid.ofRows
private theorem box11663_0_gram33_run0_eq : (box11663_0_gram32_left.bind (run row11663Orientation.signs 27 0x30b1b031b130b310b1a9b198b098ba8690a191a0a69090baa07390a1903191baa0b3ba83a1839183708393ba96b8a3b887b381b3ba83)) = box11663_0_gram33_run0 := by decide +kernel

private theorem box11663_0_gram33_run : box11663_0_gram32_left.bind (run row11663Orientation.signs 27 0x30b1b031b130b310b1a9b198b098ba8690a191a0a69090baa07390a1903191baa0b3ba83a1839183708393ba96b8a3b887b381b3ba83) = box11663_0_gram33_run0 :=
  box11663_0_gram33_run0_eq

def box11663_0_gram33 : Tree 12 := .close 27 0x30b1b031b130b310b1a9b198b098ba8690a191a0a69090baa07390a1903191baa0b3ba83a1839183708393ba96b8a3b887b381b3ba83
private theorem box11663_0_gram33_checked : box11663_0_gram33.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram32_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram33_run (by decide +kernel)

private def box11663_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram32_right.bind (run row11663Orientation.signs 7 0xb26332b0b26332b096b8b26332b0))).map Grid.toRows)
private def box11663_0_gram34_run0 : Option (Grid 12) := box11663_0_gram34_run0Rows.map Grid.ofRows
private theorem box11663_0_gram34_run0_eq : (box11663_0_gram32_right.bind (run row11663Orientation.signs 7 0xb26332b0b26332b096b8b26332b0)) = box11663_0_gram34_run0 := by decide +kernel

private theorem box11663_0_gram34_run : box11663_0_gram32_right.bind (run row11663Orientation.signs 7 0xb26332b0b26332b096b8b26332b0) = box11663_0_gram34_run0 :=
  box11663_0_gram34_run0_eq

private def box11663_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram34_run0 0 0 0 11 (86131158558049) false).map Grid.toRows)
private def box11663_0_gram34_left : Option (Grid 12) := box11663_0_gram34_leftRows.map Grid.ofRows
private theorem box11663_0_gram34_left_eq : splitChild? row11663Orientation.signs box11663_0_gram34_run0 0 0 0 11 (86131158558049) false = box11663_0_gram34_left := by decide +kernel

private def box11663_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram34_run0 0 0 0 11 (86131158558049) true).map Grid.toRows)
private def box11663_0_gram34_right : Option (Grid 12) := box11663_0_gram34_rightRows.map Grid.ofRows
private theorem box11663_0_gram34_right_eq : splitChild? row11663Orientation.signs box11663_0_gram34_run0 0 0 0 11 (86131158558049) true = box11663_0_gram34_right := by decide +kernel

private def box11663_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram34_left.bind (run row11663Orientation.signs 12 0x81b991b8b19891839380813090b890b680b681b360b3b130))).map Grid.toRows)
private def box11663_0_gram35_run0 : Option (Grid 12) := box11663_0_gram35_run0Rows.map Grid.ofRows
private theorem box11663_0_gram35_run0_eq : (box11663_0_gram34_left.bind (run row11663Orientation.signs 12 0x81b991b8b19891839380813090b890b680b681b360b3b130)) = box11663_0_gram35_run0 := by decide +kernel

private theorem box11663_0_gram35_run : box11663_0_gram34_left.bind (run row11663Orientation.signs 12 0x81b991b8b19891839380813090b890b680b681b360b3b130) = box11663_0_gram35_run0 :=
  box11663_0_gram35_run0_eq

def box11663_0_gram35 : Tree 12 := .close 12 0x81b991b8b19891839380813090b890b680b681b360b3b130
private theorem box11663_0_gram35_checked : box11663_0_gram35.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram34_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram35_run (by decide +kernel)

private def box11663_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram34_right.bind (run row11663Orientation.signs 15 0x832132b0218081302130b32082b680b681b360b3b263603282b032b0b230))).map Grid.toRows)
private def box11663_0_gram36_run0 : Option (Grid 12) := box11663_0_gram36_run0Rows.map Grid.ofRows
private theorem box11663_0_gram36_run0_eq : (box11663_0_gram34_right.bind (run row11663Orientation.signs 15 0x832132b0218081302130b32082b680b681b360b3b263603282b032b0b230)) = box11663_0_gram36_run0 := by decide +kernel

private theorem box11663_0_gram36_run : box11663_0_gram34_right.bind (run row11663Orientation.signs 15 0x832132b0218081302130b32082b680b681b360b3b263603282b032b0b230) = box11663_0_gram36_run0 :=
  box11663_0_gram36_run0_eq

def box11663_0_gram36 : Tree 12 := .close 15 0x832132b0218081302130b32082b680b681b360b3b263603282b032b0b230
private theorem box11663_0_gram36_checked : box11663_0_gram36.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram34_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram36_run (by decide +kernel)

def box11663_0_gram34 : Tree 12 := .split 7 0xb26332b0b26332b096b8b26332b0 0 11 (86131158558049) box11663_0_gram35 box11663_0_gram36
private theorem box11663_0_gram34_checked : box11663_0_gram34.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram32_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram34_run box11663_0_gram34_left_eq box11663_0_gram34_right_eq box11663_0_gram35_checked box11663_0_gram36_checked

def box11663_0_gram32 : Tree 12 := .split 1 0xb130 8 11 (-156520458802562) box11663_0_gram33 box11663_0_gram34
private theorem box11663_0_gram32_checked : box11663_0_gram32.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram31_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram32_run box11663_0_gram32_left_eq box11663_0_gram32_right_eq box11663_0_gram33_checked box11663_0_gram34_checked

private def box11663_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram31_right.bind (run row11663Orientation.signs 3 0x81b3b083b130))).map Grid.toRows)
private def box11663_0_gram37_run0 : Option (Grid 12) := box11663_0_gram37_run0Rows.map Grid.ofRows
private theorem box11663_0_gram37_run0_eq : (box11663_0_gram31_right.bind (run row11663Orientation.signs 3 0x81b3b083b130)) = box11663_0_gram37_run0 := by decide +kernel

private theorem box11663_0_gram37_run : box11663_0_gram31_right.bind (run row11663Orientation.signs 3 0x81b3b083b130) = box11663_0_gram37_run0 :=
  box11663_0_gram37_run0_eq

private def box11663_0_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram37_run0 0 0 8 11 (-147848057383118) false).map Grid.toRows)
private def box11663_0_gram37_left : Option (Grid 12) := box11663_0_gram37_leftRows.map Grid.ofRows
private theorem box11663_0_gram37_left_eq : splitChild? row11663Orientation.signs box11663_0_gram37_run0 0 0 8 11 (-147848057383118) false = box11663_0_gram37_left := by decide +kernel

private def box11663_0_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram37_run0 0 0 8 11 (-147848057383118) true).map Grid.toRows)
private def box11663_0_gram37_right : Option (Grid 12) := box11663_0_gram37_rightRows.map Grid.ofRows
private theorem box11663_0_gram37_right_eq : splitChild? row11663Orientation.signs box11663_0_gram37_run0 0 0 8 11 (-147848057383118) true = box11663_0_gram37_right := by decide +kernel

private def box11663_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram37_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_0_gram38_run0 : Option (Grid 12) := box11663_0_gram38_run0Rows.map Grid.ofRows
private theorem box11663_0_gram38_run0_eq : (box11663_0_gram37_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_0_gram38_run0 := by decide +kernel

private theorem box11663_0_gram38_run : box11663_0_gram37_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_0_gram38_run0 :=
  box11663_0_gram38_run0_eq

def box11663_0_gram38 : Tree 12 := .close 1 0xb083
private theorem box11663_0_gram38_checked : box11663_0_gram38.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram37_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram38_run (by decide +kernel)

private def box11663_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram37_right.bind (run row11663Orientation.signs 32 0x91b890b8b198609880b691836032903132b09380b2609130813090b8609880b66032903132b09380b260913090b8609880b66032903193803260913090b8609880b66032903193803260913090b8609880b69183603290319380326090b8609880b69183603290319380326090b86098918390319380813080b691836032903193803260918390319380813090b860b880b69183603293803260813090b860b890b680b690836032326096b893b860b880b6))).map Grid.toRows)
private def box11663_0_gram39_run0 : Option (Grid 12) := box11663_0_gram39_run0Rows.map Grid.ofRows
private theorem box11663_0_gram39_run0_eq : (box11663_0_gram37_right.bind (run row11663Orientation.signs 32 0x91b890b8b198609880b691836032903132b09380b2609130813090b8609880b66032903132b09380b260913090b8609880b66032903193803260913090b8609880b66032903193803260913090b8609880b69183603290319380326090b8609880b69183603290319380326090b86098918390319380813080b691836032903193803260918390319380813090b860b880b69183603293803260813090b860b890b680b690836032326096b893b860b880b6)) = box11663_0_gram39_run0 := by decide +kernel

private def box11663_0_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram39_run0.bind (run row11663Orientation.signs 32 0x91b890b8b198609880b691836032903132b09380b2609130813090b8609880b66032903132b09380b260913090b8609880b66032903193803260913090b8609880b66032903193803260913090b8609880b69183603290319380326090b8609880b69183603290319380326090b860989183))).map Grid.toRows)
private def box11663_0_gram39_run32 : Option (Grid 12) := box11663_0_gram39_run32Rows.map Grid.ofRows
private theorem box11663_0_gram39_run32_eq : (box11663_0_gram39_run0.bind (run row11663Orientation.signs 32 0x91b890b8b198609880b691836032903132b09380b2609130813090b8609880b66032903132b09380b260913090b8609880b66032903193803260913090b8609880b66032903193803260913090b8609880b69183603290319380326090b8609880b69183603290319380326090b860989183)) = box11663_0_gram39_run32 := by decide +kernel

private def box11663_0_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram39_run32.bind (run row11663Orientation.signs 25 0x91b890b8b198609880b691836032903132b09380b2609130813090b8609880b66032903132b09380b260913090b8609880b6))).map Grid.toRows)
private def box11663_0_gram39_run64 : Option (Grid 12) := box11663_0_gram39_run64Rows.map Grid.ofRows
private theorem box11663_0_gram39_run64_eq : (box11663_0_gram39_run32.bind (run row11663Orientation.signs 25 0x91b890b8b198609880b691836032903132b09380b2609130813090b8609880b66032903132b09380b260913090b8609880b6)) = box11663_0_gram39_run64 := by decide +kernel

private theorem box11663_0_gram39_run : box11663_0_gram37_right.bind (run row11663Orientation.signs 89 0x91b890b8b198609880b691836032903132b09380b2609130813090b8609880b66032903132b09380b260913090b8609880b66032903193803260913090b8609880b66032903193803260913090b8609880b69183603290319380326090b8609880b69183603290319380326090b86098918390319380813080b691836032903193803260918390319380813090b860b880b69183603293803260813090b860b890b680b690836032326096b893b860b880b6) = box11663_0_gram39_run64 :=
  run_from_eq row11663Orientation.signs 32 57 0x91b890b8b198609880b691836032903132b09380b2609130813090b8609880b66032903132b09380b260913090b8609880b66032903193803260913090b8609880b66032903193803260913090b8609880b69183603290319380326090b8609880b69183603290319380326090b86098918390319380813080b691836032903193803260918390319380813090b860b880b69183603293803260813090b860b890b680b690836032326096b893b860b880b6 box11663_0_gram39_run0_eq (run_from_eq row11663Orientation.signs 32 25 0x91b890b8b198609880b691836032903132b09380b2609130813090b8609880b66032903132b09380b260913090b8609880b66032903193803260913090b8609880b66032903193803260913090b8609880b69183603290319380326090b8609880b69183603290319380326090b860989183 box11663_0_gram39_run32_eq (box11663_0_gram39_run64_eq))

private def box11663_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram39_run64 0 0 0 11 (91092168912115) false).map Grid.toRows)
private def box11663_0_gram39_left : Option (Grid 12) := box11663_0_gram39_leftRows.map Grid.ofRows
private theorem box11663_0_gram39_left_eq : splitChild? row11663Orientation.signs box11663_0_gram39_run64 0 0 0 11 (91092168912115) false = box11663_0_gram39_left := by decide +kernel

private def box11663_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram39_run64 0 0 0 11 (91092168912115) true).map Grid.toRows)
private def box11663_0_gram39_right : Option (Grid 12) := box11663_0_gram39_rightRows.map Grid.ofRows
private theorem box11663_0_gram39_right_eq : splitChild? row11663Orientation.signs box11663_0_gram39_run64 0 0 0 11 (91092168912115) true = box11663_0_gram39_right := by decide +kernel

private def box11663_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram39_left.bind (run row11663Orientation.signs 9 0x80b980b6b0866032903132b0b3809380b260))).map Grid.toRows)
private def box11663_0_gram40_run0 : Option (Grid 12) := box11663_0_gram40_run0Rows.map Grid.ofRows
private theorem box11663_0_gram40_run0_eq : (box11663_0_gram39_left.bind (run row11663Orientation.signs 9 0x80b980b6b0866032903132b0b3809380b260)) = box11663_0_gram40_run0 := by decide +kernel

private theorem box11663_0_gram40_run : box11663_0_gram39_left.bind (run row11663Orientation.signs 9 0x80b980b6b0866032903132b0b3809380b260) = box11663_0_gram40_run0 :=
  box11663_0_gram40_run0_eq

def box11663_0_gram40 : Tree 12 := .close 9 0x80b980b6b0866032903132b0b3809380b260
private theorem box11663_0_gram40_checked : box11663_0_gram40.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram39_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram40_run (by decide +kernel)

private def box11663_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram39_right.bind (run row11663Orientation.signs 9 0xb380b860609880b6b0866032903132b0b260))).map Grid.toRows)
private def box11663_0_gram41_run0 : Option (Grid 12) := box11663_0_gram41_run0Rows.map Grid.ofRows
private theorem box11663_0_gram41_run0_eq : (box11663_0_gram39_right.bind (run row11663Orientation.signs 9 0xb380b860609880b6b0866032903132b0b260)) = box11663_0_gram41_run0 := by decide +kernel

private theorem box11663_0_gram41_run : box11663_0_gram39_right.bind (run row11663Orientation.signs 9 0xb380b860609880b6b0866032903132b0b260) = box11663_0_gram41_run0 :=
  box11663_0_gram41_run0_eq

def box11663_0_gram41 : Tree 12 := .close 9 0xb380b860609880b6b0866032903132b0b260
private theorem box11663_0_gram41_checked : box11663_0_gram41.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram41_run (by decide +kernel)

def box11663_0_gram39 : Tree 12 := .split 89 0x91b890b8b198609880b691836032903132b09380b2609130813090b8609880b66032903132b09380b260913090b8609880b66032903193803260913090b8609880b66032903193803260913090b8609880b69183603290319380326090b8609880b69183603290319380326090b86098918390319380813080b691836032903193803260918390319380813090b860b880b69183603293803260813090b860b890b680b690836032326096b893b860b880b6 0 11 (91092168912115) box11663_0_gram40 box11663_0_gram41
private theorem box11663_0_gram39_checked : box11663_0_gram39.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram37_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram39_run box11663_0_gram39_left_eq box11663_0_gram39_right_eq box11663_0_gram40_checked box11663_0_gram41_checked

def box11663_0_gram37 : Tree 12 := .split 3 0x81b3b083b130 8 11 (-147848057383118) box11663_0_gram38 box11663_0_gram39
private theorem box11663_0_gram37_checked : box11663_0_gram37.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram31_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram37_run box11663_0_gram37_left_eq box11663_0_gram37_right_eq box11663_0_gram38_checked box11663_0_gram39_checked

def box11663_0_gram31 : Tree 12 := .split 0 0x0 3 11 (61246738316794) box11663_0_gram32 box11663_0_gram37
private theorem box11663_0_gram31_checked : box11663_0_gram31.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram30_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram31_run box11663_0_gram31_left_eq box11663_0_gram31_right_eq box11663_0_gram32_checked box11663_0_gram37_checked

private def box11663_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram30_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_0_gram42_run0 : Option (Grid 12) := box11663_0_gram42_run0Rows.map Grid.ofRows
private theorem box11663_0_gram42_run0_eq : (box11663_0_gram30_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_0_gram42_run0 := by decide +kernel

private theorem box11663_0_gram42_run : box11663_0_gram30_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_0_gram42_run0 :=
  box11663_0_gram42_run0_eq

private def box11663_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram42_run0 0 0 3 11 (61246738316794) false).map Grid.toRows)
private def box11663_0_gram42_left : Option (Grid 12) := box11663_0_gram42_leftRows.map Grid.ofRows
private theorem box11663_0_gram42_left_eq : splitChild? row11663Orientation.signs box11663_0_gram42_run0 0 0 3 11 (61246738316794) false = box11663_0_gram42_left := by decide +kernel

private def box11663_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram42_run0 0 0 3 11 (61246738316794) true).map Grid.toRows)
private def box11663_0_gram42_right : Option (Grid 12) := box11663_0_gram42_rightRows.map Grid.ofRows
private theorem box11663_0_gram42_right_eq : splitChild? row11663Orientation.signs box11663_0_gram42_run0 0 0 3 11 (61246738316794) true = box11663_0_gram42_right := by decide +kernel

private def box11663_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram42_left.bind (run row11663Orientation.signs 5 0x632032b660b3b063b230))).map Grid.toRows)
private def box11663_0_gram43_run0 : Option (Grid 12) := box11663_0_gram43_run0Rows.map Grid.ofRows
private theorem box11663_0_gram43_run0_eq : (box11663_0_gram42_left.bind (run row11663Orientation.signs 5 0x632032b660b3b063b230)) = box11663_0_gram43_run0 := by decide +kernel

private theorem box11663_0_gram43_run : box11663_0_gram42_left.bind (run row11663Orientation.signs 5 0x632032b660b3b063b230) = box11663_0_gram43_run0 :=
  box11663_0_gram43_run0_eq

def box11663_0_gram43 : Tree 12 := .close 5 0x632032b660b3b063b230
private theorem box11663_0_gram43_checked : box11663_0_gram43.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram42_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram43_run (by decide +kernel)

private theorem box11663_0_gram44_run : box11663_0_gram42_right.bind (run row11663Orientation.signs 0 0x0) = box11663_0_gram42_right :=
  run_from_zero row11663Orientation.signs 0 box11663_0_gram42_right

private def box11663_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram42_right 0 0 8 11 (-152404737349042) false).map Grid.toRows)
private def box11663_0_gram44_left : Option (Grid 12) := box11663_0_gram44_leftRows.map Grid.ofRows
private theorem box11663_0_gram44_left_eq : splitChild? row11663Orientation.signs box11663_0_gram42_right 0 0 8 11 (-152404737349042) false = box11663_0_gram44_left := by decide +kernel

private def box11663_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram42_right 0 0 8 11 (-152404737349042) true).map Grid.toRows)
private def box11663_0_gram44_right : Option (Grid 12) := box11663_0_gram44_rightRows.map Grid.ofRows
private theorem box11663_0_gram44_right_eq : splitChild? row11663Orientation.signs box11663_0_gram42_right 0 0 8 11 (-152404737349042) true = box11663_0_gram44_right := by decide +kernel

private def box11663_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram44_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_0_gram45_run0 : Option (Grid 12) := box11663_0_gram45_run0Rows.map Grid.ofRows
private theorem box11663_0_gram45_run0_eq : (box11663_0_gram44_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_0_gram45_run0 := by decide +kernel

private theorem box11663_0_gram45_run : box11663_0_gram44_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_0_gram45_run0 :=
  box11663_0_gram45_run0_eq

def box11663_0_gram45 : Tree 12 := .close 1 0xb083
private theorem box11663_0_gram45_checked : box11663_0_gram45.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram44_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram45_run (by decide +kernel)

private def box11663_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram44_right.bind (run row11663Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box11663_0_gram46_run0 : Option (Grid 12) := box11663_0_gram46_run0Rows.map Grid.ofRows
private theorem box11663_0_gram46_run0_eq : (box11663_0_gram44_right.bind (run row11663Orientation.signs 1 0x82b6)) = box11663_0_gram46_run0 := by decide +kernel

private theorem box11663_0_gram46_run : box11663_0_gram44_right.bind (run row11663Orientation.signs 1 0x82b6) = box11663_0_gram46_run0 :=
  box11663_0_gram46_run0_eq

private def box11663_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram46_run0 0 0 0 11 (164815265549647) false).map Grid.toRows)
private def box11663_0_gram46_left : Option (Grid 12) := box11663_0_gram46_leftRows.map Grid.ofRows
private theorem box11663_0_gram46_left_eq : splitChild? row11663Orientation.signs box11663_0_gram46_run0 0 0 0 11 (164815265549647) false = box11663_0_gram46_left := by decide +kernel

private def box11663_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram46_run0 0 0 0 11 (164815265549647) true).map Grid.toRows)
private def box11663_0_gram46_right : Option (Grid 12) := box11663_0_gram46_rightRows.map Grid.ofRows
private theorem box11663_0_gram46_right_eq : splitChild? row11663Orientation.signs box11663_0_gram46_run0 0 0 0 11 (164815265549647) true = box11663_0_gram46_right := by decide +kernel

private def box11663_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram46_left.bind (run row11663Orientation.signs 7 0x3120218332b081b3b26332b0b130))).map Grid.toRows)
private def box11663_0_gram47_run0 : Option (Grid 12) := box11663_0_gram47_run0Rows.map Grid.ofRows
private theorem box11663_0_gram47_run0_eq : (box11663_0_gram46_left.bind (run row11663Orientation.signs 7 0x3120218332b081b3b26332b0b130)) = box11663_0_gram47_run0 := by decide +kernel

private theorem box11663_0_gram47_run : box11663_0_gram46_left.bind (run row11663Orientation.signs 7 0x3120218332b081b3b26332b0b130) = box11663_0_gram47_run0 :=
  box11663_0_gram47_run0_eq

def box11663_0_gram47 : Tree 12 := .close 7 0x3120218332b081b3b26332b0b130
private theorem box11663_0_gram47_checked : box11663_0_gram47.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram46_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram47_run (by decide +kernel)

private def box11663_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram46_right.bind (run row11663Orientation.signs 5 0xb32032b6b26332b0b230))).map Grid.toRows)
private def box11663_0_gram48_run0 : Option (Grid 12) := box11663_0_gram48_run0Rows.map Grid.ofRows
private theorem box11663_0_gram48_run0_eq : (box11663_0_gram46_right.bind (run row11663Orientation.signs 5 0xb32032b6b26332b0b230)) = box11663_0_gram48_run0 := by decide +kernel

private theorem box11663_0_gram48_run : box11663_0_gram46_right.bind (run row11663Orientation.signs 5 0xb32032b6b26332b0b230) = box11663_0_gram48_run0 :=
  box11663_0_gram48_run0_eq

def box11663_0_gram48 : Tree 12 := .close 5 0xb32032b6b26332b0b230
private theorem box11663_0_gram48_checked : box11663_0_gram48.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram46_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram48_run (by decide +kernel)

def box11663_0_gram46 : Tree 12 := .split 1 0x82b6 0 11 (164815265549647) box11663_0_gram47 box11663_0_gram48
private theorem box11663_0_gram46_checked : box11663_0_gram46.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram44_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram46_run box11663_0_gram46_left_eq box11663_0_gram46_right_eq box11663_0_gram47_checked box11663_0_gram48_checked

def box11663_0_gram44 : Tree 12 := .split 0 0x0 8 11 (-152404737349042) box11663_0_gram45 box11663_0_gram46
private theorem box11663_0_gram44_checked : box11663_0_gram44.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram42_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram44_run box11663_0_gram44_left_eq box11663_0_gram44_right_eq box11663_0_gram45_checked box11663_0_gram46_checked

def box11663_0_gram42 : Tree 12 := .split 1 0xb230 3 11 (61246738316794) box11663_0_gram43 box11663_0_gram44
private theorem box11663_0_gram42_checked : box11663_0_gram42.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram30_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram42_run box11663_0_gram42_left_eq box11663_0_gram42_right_eq box11663_0_gram43_checked box11663_0_gram44_checked

def box11663_0_gram30 : Tree 12 := .split 1 0xb286 0 11 (125473212053848) box11663_0_gram31 box11663_0_gram42
theorem box11663_0_gram30_checked : box11663_0_gram30.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram29_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram30_run box11663_0_gram30_left_eq box11663_0_gram30_right_eq box11663_0_gram31_checked box11663_0_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
