module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box00.Bounds

/-! # Gram checks for row 30129 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_0_gram3_run : box30129_0_gram2_left.bind (run row30129Orientation.signs 0 0x0) = box30129_0_gram2_left :=
  run_from_zero row30129Orientation.signs 0 box30129_0_gram2_left

private def box30129_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram2_left 0 0 5 8 (-78516463634980) false).map Grid.toRows)
private def box30129_0_gram3_left : Option (Grid 12) := box30129_0_gram3_leftRows.map Grid.ofRows
private theorem box30129_0_gram3_left_eq : splitChild? row30129Orientation.signs box30129_0_gram2_left 0 0 5 8 (-78516463634980) false = box30129_0_gram3_left := by decide +kernel

private def box30129_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram2_left 0 0 5 8 (-78516463634980) true).map Grid.toRows)
private def box30129_0_gram3_right : Option (Grid 12) := box30129_0_gram3_rightRows.map Grid.ofRows
private theorem box30129_0_gram3_right_eq : splitChild? row30129Orientation.signs box30129_0_gram2_left 0 0 5 8 (-78516463634980) true = box30129_0_gram3_right := by decide +kernel

private def box30129_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram3_left.bind (run row30129Orientation.signs 4 0x85baba8585baba85))).map Grid.toRows)
private def box30129_0_gram4_run0 : Option (Grid 12) := box30129_0_gram4_run0Rows.map Grid.ofRows
private theorem box30129_0_gram4_run0_eq : (box30129_0_gram3_left.bind (run row30129Orientation.signs 4 0x85baba8585baba85)) = box30129_0_gram4_run0 := by decide +kernel

private theorem box30129_0_gram4_run : box30129_0_gram3_left.bind (run row30129Orientation.signs 4 0x85baba8585baba85) = box30129_0_gram4_run0 :=
  box30129_0_gram4_run0_eq

private def box30129_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram4_run0 0 0 4 5 (64902393225976) false).map Grid.toRows)
private def box30129_0_gram4_left : Option (Grid 12) := box30129_0_gram4_leftRows.map Grid.ofRows
private theorem box30129_0_gram4_left_eq : splitChild? row30129Orientation.signs box30129_0_gram4_run0 0 0 4 5 (64902393225976) false = box30129_0_gram4_left := by decide +kernel

private def box30129_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram4_run0 0 0 4 5 (64902393225976) true).map Grid.toRows)
private def box30129_0_gram4_right : Option (Grid 12) := box30129_0_gram4_rightRows.map Grid.ofRows
private theorem box30129_0_gram4_right_eq : splitChild? row30129Orientation.signs box30129_0_gram4_run0 0 0 4 5 (64902393225976) true = box30129_0_gram4_right := by decide +kernel

private def box30129_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram4_left.bind (run row30129Orientation.signs 14 0x719591545491b495759491545491b754915454919154549142959154))).map Grid.toRows)
private def box30129_0_gram5_run0 : Option (Grid 12) := box30129_0_gram5_run0Rows.map Grid.ofRows
private theorem box30129_0_gram5_run0_eq : (box30129_0_gram4_left.bind (run row30129Orientation.signs 14 0x719591545491b495759491545491b754915454919154549142959154)) = box30129_0_gram5_run0 := by decide +kernel

private theorem box30129_0_gram5_run : box30129_0_gram4_left.bind (run row30129Orientation.signs 14 0x719591545491b495759491545491b754915454919154549142959154) = box30129_0_gram5_run0 :=
  box30129_0_gram5_run0_eq

private def box30129_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram5_run0 0 0 2 8 (-164815265549648) false).map Grid.toRows)
private def box30129_0_gram5_left : Option (Grid 12) := box30129_0_gram5_leftRows.map Grid.ofRows
private theorem box30129_0_gram5_left_eq : splitChild? row30129Orientation.signs box30129_0_gram5_run0 0 0 2 8 (-164815265549648) false = box30129_0_gram5_left := by decide +kernel

private def box30129_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram5_run0 0 0 2 8 (-164815265549648) true).map Grid.toRows)
private def box30129_0_gram5_right : Option (Grid 12) := box30129_0_gram5_rightRows.map Grid.ofRows
private theorem box30129_0_gram5_right_eq : splitChild? row30129Orientation.signs box30129_0_gram5_run0 0 0 2 8 (-164815265549648) true = box30129_0_gram5_right := by decide +kernel

private def box30129_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram5_left.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_0_gram6_run0 : Option (Grid 12) := box30129_0_gram6_run0Rows.map Grid.ofRows
private theorem box30129_0_gram6_run0_eq : (box30129_0_gram5_left.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_0_gram6_run0 := by decide +kernel

private theorem box30129_0_gram6_run : box30129_0_gram5_left.bind (run row30129Orientation.signs 2 0x65828652) = box30129_0_gram6_run0 :=
  box30129_0_gram6_run0_eq

private def box30129_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram6_run0 0 0 5 8 (-108920503626352) false).map Grid.toRows)
private def box30129_0_gram6_left : Option (Grid 12) := box30129_0_gram6_leftRows.map Grid.ofRows
private theorem box30129_0_gram6_left_eq : splitChild? row30129Orientation.signs box30129_0_gram6_run0 0 0 5 8 (-108920503626352) false = box30129_0_gram6_left := by decide +kernel

private def box30129_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram6_run0 0 0 5 8 (-108920503626352) true).map Grid.toRows)
private def box30129_0_gram6_right : Option (Grid 12) := box30129_0_gram6_rightRows.map Grid.ofRows
private theorem box30129_0_gram6_right_eq : splitChild? row30129Orientation.signs box30129_0_gram6_run0 0 0 5 8 (-108920503626352) true = box30129_0_gram6_right := by decide +kernel

private def box30129_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram6_left.bind (run row30129Orientation.signs 32 0x645161baa6b8b1a6ba85a685658286526152614285ba21baa6b8a2b842b8b2a886b564b5ba85a285b2656582865285ba64b8a6b586b5ba85b194658285ba86b5b495ba856582b5a8))).map Grid.toRows)
private def box30129_0_gram7_run0 : Option (Grid 12) := box30129_0_gram7_run0Rows.map Grid.ofRows
private theorem box30129_0_gram7_run0_eq : (box30129_0_gram6_left.bind (run row30129Orientation.signs 32 0x645161baa6b8b1a6ba85a685658286526152614285ba21baa6b8a2b842b8b2a886b564b5ba85a285b2656582865285ba64b8a6b586b5ba85b194658285ba86b5b495ba856582b5a8)) = box30129_0_gram7_run0 := by decide +kernel

private def box30129_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram7_run0.bind (run row30129Orientation.signs 4 0x645161baa6b8b1a6))).map Grid.toRows)
private def box30129_0_gram7_run32 : Option (Grid 12) := box30129_0_gram7_run32Rows.map Grid.ofRows
private theorem box30129_0_gram7_run32_eq : (box30129_0_gram7_run0.bind (run row30129Orientation.signs 4 0x645161baa6b8b1a6)) = box30129_0_gram7_run32 := by decide +kernel

private theorem box30129_0_gram7_run : box30129_0_gram6_left.bind (run row30129Orientation.signs 36 0x645161baa6b8b1a6ba85a685658286526152614285ba21baa6b8a2b842b8b2a886b564b5ba85a285b2656582865285ba64b8a6b586b5ba85b194658285ba86b5b495ba856582b5a8) = box30129_0_gram7_run32 :=
  run_from_eq row30129Orientation.signs 32 4 0x645161baa6b8b1a6ba85a685658286526152614285ba21baa6b8a2b842b8b2a886b564b5ba85a285b2656582865285ba64b8a6b586b5ba85b194658285ba86b5b495ba856582b5a8 box30129_0_gram7_run0_eq (box30129_0_gram7_run32_eq)

private def box30129_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram7_run32 0 0 2 8 (-184486292297547) false).map Grid.toRows)
private def box30129_0_gram7_left : Option (Grid 12) := box30129_0_gram7_leftRows.map Grid.ofRows
private theorem box30129_0_gram7_left_eq : splitChild? row30129Orientation.signs box30129_0_gram7_run32 0 0 2 8 (-184486292297547) false = box30129_0_gram7_left := by decide +kernel

private def box30129_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram7_run32 0 0 2 8 (-184486292297547) true).map Grid.toRows)
private def box30129_0_gram7_right : Option (Grid 12) := box30129_0_gram7_rightRows.map Grid.ofRows
private theorem box30129_0_gram7_right_eq : splitChild? row30129Orientation.signs box30129_0_gram7_run32 0 0 2 8 (-184486292297547) true = box30129_0_gram7_right := by decide +kernel

private def box30129_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram7_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_0_gram8_run0 : Option (Grid 12) := box30129_0_gram8_run0Rows.map Grid.ofRows
private theorem box30129_0_gram8_run0_eq : (box30129_0_gram7_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_0_gram8_run0 := by decide +kernel

private theorem box30129_0_gram8_run : box30129_0_gram7_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_0_gram8_run0 :=
  box30129_0_gram8_run0_eq

def box30129_0_gram8 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_0_gram8_checked : box30129_0_gram8.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram8_run (by decide +kernel)

private def box30129_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram7_right.bind (run row30129Orientation.signs 19 0x6320321031a77195219475646073a361317042b8a6b564b5a1b561b57195b165756476546582))).map Grid.toRows)
private def box30129_0_gram9_run0 : Option (Grid 12) := box30129_0_gram9_run0Rows.map Grid.ofRows
private theorem box30129_0_gram9_run0_eq : (box30129_0_gram7_right.bind (run row30129Orientation.signs 19 0x6320321031a77195219475646073a361317042b8a6b564b5a1b561b57195b165756476546582)) = box30129_0_gram9_run0 := by decide +kernel

private theorem box30129_0_gram9_run : box30129_0_gram7_right.bind (run row30129Orientation.signs 19 0x6320321031a77195219475646073a361317042b8a6b564b5a1b561b57195b165756476546582) = box30129_0_gram9_run0 :=
  box30129_0_gram9_run0_eq

def box30129_0_gram9 : Tree 12 := .close 19 0x6320321031a77195219475646073a361317042b8a6b564b5a1b561b57195b165756476546582
private theorem box30129_0_gram9_checked : box30129_0_gram9.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram9_run (by decide +kernel)

def box30129_0_gram7 : Tree 12 := .split 36 0x645161baa6b8b1a6ba85a685658286526152614285ba21baa6b8a2b842b8b2a886b564b5ba85a285b2656582865285ba64b8a6b586b5ba85b194658285ba86b5b495ba856582b5a8 2 8 (-184486292297547) box30129_0_gram8 box30129_0_gram9
private theorem box30129_0_gram7_checked : box30129_0_gram7.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram7_run box30129_0_gram7_left_eq box30129_0_gram7_right_eq box30129_0_gram8_checked box30129_0_gram9_checked

private def box30129_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram6_right.bind (run row30129Orientation.signs 7 0x86b56582865265b886b565828652))).map Grid.toRows)
private def box30129_0_gram10_run0 : Option (Grid 12) := box30129_0_gram10_run0Rows.map Grid.ofRows
private theorem box30129_0_gram10_run0_eq : (box30129_0_gram6_right.bind (run row30129Orientation.signs 7 0x86b56582865265b886b565828652)) = box30129_0_gram10_run0 := by decide +kernel

private theorem box30129_0_gram10_run : box30129_0_gram6_right.bind (run row30129Orientation.signs 7 0x86b56582865265b886b565828652) = box30129_0_gram10_run0 :=
  box30129_0_gram10_run0_eq

def box30129_0_gram10 : Tree 12 := .close 7 0x86b56582865265b886b565828652
private theorem box30129_0_gram10_checked : box30129_0_gram10.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram10_run (by decide +kernel)

def box30129_0_gram6 : Tree 12 := .split 2 0x65828652 5 8 (-108920503626352) box30129_0_gram7 box30129_0_gram10
private theorem box30129_0_gram6_checked : box30129_0_gram6.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram6_run box30129_0_gram6_left_eq box30129_0_gram6_right_eq box30129_0_gram7_checked box30129_0_gram10_checked

private def box30129_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram5_right.bind (run row30129Orientation.signs 12 0x31203210b254215442b82194b25442b872a5b26565825491))).map Grid.toRows)
private def box30129_0_gram11_run0 : Option (Grid 12) := box30129_0_gram11_run0Rows.map Grid.ofRows
private theorem box30129_0_gram11_run0_eq : (box30129_0_gram5_right.bind (run row30129Orientation.signs 12 0x31203210b254215442b82194b25442b872a5b26565825491)) = box30129_0_gram11_run0 := by decide +kernel

private theorem box30129_0_gram11_run : box30129_0_gram5_right.bind (run row30129Orientation.signs 12 0x31203210b254215442b82194b25442b872a5b26565825491) = box30129_0_gram11_run0 :=
  box30129_0_gram11_run0_eq

private def box30129_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram11_run0 0 0 5 8 (-108920503626352) false).map Grid.toRows)
private def box30129_0_gram11_left : Option (Grid 12) := box30129_0_gram11_leftRows.map Grid.ofRows
private theorem box30129_0_gram11_left_eq : splitChild? row30129Orientation.signs box30129_0_gram11_run0 0 0 5 8 (-108920503626352) false = box30129_0_gram11_left := by decide +kernel

private def box30129_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram11_run0 0 0 5 8 (-108920503626352) true).map Grid.toRows)
private def box30129_0_gram11_right : Option (Grid 12) := box30129_0_gram11_rightRows.map Grid.ofRows
private theorem box30129_0_gram11_right_eq : splitChild? row30129Orientation.signs box30129_0_gram11_run0 0 0 5 8 (-108920503626352) true = box30129_0_gram11_right := by decide +kernel

private def box30129_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram11_left.bind (run row30129Orientation.signs 32 0x10b5b0655064b05460736582b0527642504250b1407170417230321042b886b564b5b26540657254605470636582b06276425042603250b140714051502172303120321042b886b564b5b185b2657254215470636582b062b0527642603250213120321085ba42b886b564b5ba85b265b194b25472542154658285ba42b886b5b495ba85b265658285ba64b8b5a886b5ba85))).map Grid.toRows)
private def box30129_0_gram12_run0 : Option (Grid 12) := box30129_0_gram12_run0Rows.map Grid.ofRows
private theorem box30129_0_gram12_run0_eq : (box30129_0_gram11_left.bind (run row30129Orientation.signs 32 0x10b5b0655064b05460736582b0527642504250b1407170417230321042b886b564b5b26540657254605470636582b06276425042603250b140714051502172303120321042b886b564b5b185b2657254215470636582b062b0527642603250213120321085ba42b886b564b5ba85b265b194b25472542154658285ba42b886b5b495ba85b265658285ba64b8b5a886b5ba85)) = box30129_0_gram12_run0 := by decide +kernel

private def box30129_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram12_run0.bind (run row30129Orientation.signs 32 0x10b5b0655064b05460736582b0527642504250b1407170417230321042b886b564b5b26540657254605470636582b06276425042603250b140714051502172303120321042b886b564b5b185b26572542154))).map Grid.toRows)
private def box30129_0_gram12_run32 : Option (Grid 12) := box30129_0_gram12_run32Rows.map Grid.ofRows
private theorem box30129_0_gram12_run32_eq : (box30129_0_gram12_run0.bind (run row30129Orientation.signs 32 0x10b5b0655064b05460736582b0527642504250b1407170417230321042b886b564b5b26540657254605470636582b06276425042603250b140714051502172303120321042b886b564b5b185b26572542154)) = box30129_0_gram12_run32 := by decide +kernel

private def box30129_0_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram12_run32.bind (run row30129Orientation.signs 9 0x10b5b0655064b05460736582b05276425042))).map Grid.toRows)
private def box30129_0_gram12_run64 : Option (Grid 12) := box30129_0_gram12_run64Rows.map Grid.ofRows
private theorem box30129_0_gram12_run64_eq : (box30129_0_gram12_run32.bind (run row30129Orientation.signs 9 0x10b5b0655064b05460736582b05276425042)) = box30129_0_gram12_run64 := by decide +kernel

private theorem box30129_0_gram12_run : box30129_0_gram11_left.bind (run row30129Orientation.signs 73 0x10b5b0655064b05460736582b0527642504250b1407170417230321042b886b564b5b26540657254605470636582b06276425042603250b140714051502172303120321042b886b564b5b185b2657254215470636582b062b0527642603250213120321085ba42b886b564b5ba85b265b194b25472542154658285ba42b886b5b495ba85b265658285ba64b8b5a886b5ba85) = box30129_0_gram12_run64 :=
  run_from_eq row30129Orientation.signs 32 41 0x10b5b0655064b05460736582b0527642504250b1407170417230321042b886b564b5b26540657254605470636582b06276425042603250b140714051502172303120321042b886b564b5b185b2657254215470636582b062b0527642603250213120321085ba42b886b564b5ba85b265b194b25472542154658285ba42b886b5b495ba85b265658285ba64b8b5a886b5ba85 box30129_0_gram12_run0_eq (run_from_eq row30129Orientation.signs 32 9 0x10b5b0655064b05460736582b0527642504250b1407170417230321042b886b564b5b26540657254605470636582b06276425042603250b140714051502172303120321042b886b564b5b185b26572542154 box30129_0_gram12_run32_eq (box30129_0_gram12_run64_eq))

def box30129_0_gram12 : Tree 12 := .close 73 0x10b5b0655064b05460736582b0527642504250b1407170417230321042b886b564b5b26540657254605470636582b06276425042603250b140714051502172303120321042b886b564b5b185b2657254215470636582b062b0527642603250213120321085ba42b886b564b5ba85b265b194b25472542154658285ba42b886b5b495ba85b265658285ba64b8b5a886b5ba85
private theorem box30129_0_gram12_checked : box30129_0_gram12.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram12_run (by decide +kernel)

private def box30129_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram11_right.bind (run row30129Orientation.signs 32 0x407140616451612064b561b540656054706365828652605276428542614250424051502142b872b686b564b57195b2657594b294b1942194b7547654925482547254658274b964b842b886b5b485b26565828652))).map Grid.toRows)
private def box30129_0_gram13_run0 : Option (Grid 12) := box30129_0_gram13_run0Rows.map Grid.ofRows
private theorem box30129_0_gram13_run0_eq : (box30129_0_gram11_right.bind (run row30129Orientation.signs 32 0x407140616451612064b561b540656054706365828652605276428542614250424051502142b872b686b564b57195b2657594b294b1942194b7547654925482547254658274b964b842b886b5b485b26565828652)) = box30129_0_gram13_run0 := by decide +kernel

private def box30129_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram13_run0.bind (run row30129Orientation.signs 10 0x407140616451612064b561b54065605470636582))).map Grid.toRows)
private def box30129_0_gram13_run32 : Option (Grid 12) := box30129_0_gram13_run32Rows.map Grid.ofRows
private theorem box30129_0_gram13_run32_eq : (box30129_0_gram13_run0.bind (run row30129Orientation.signs 10 0x407140616451612064b561b54065605470636582)) = box30129_0_gram13_run32 := by decide +kernel

private theorem box30129_0_gram13_run : box30129_0_gram11_right.bind (run row30129Orientation.signs 42 0x407140616451612064b561b540656054706365828652605276428542614250424051502142b872b686b564b57195b2657594b294b1942194b7547654925482547254658274b964b842b886b5b485b26565828652) = box30129_0_gram13_run32 :=
  run_from_eq row30129Orientation.signs 32 10 0x407140616451612064b561b540656054706365828652605276428542614250424051502142b872b686b564b57195b2657594b294b1942194b7547654925482547254658274b964b842b886b5b485b26565828652 box30129_0_gram13_run0_eq (box30129_0_gram13_run32_eq)

def box30129_0_gram13 : Tree 12 := .close 42 0x407140616451612064b561b540656054706365828652605276428542614250424051502142b872b686b564b57195b2657594b294b1942194b7547654925482547254658274b964b842b886b5b485b26565828652
private theorem box30129_0_gram13_checked : box30129_0_gram13.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram13_run (by decide +kernel)

def box30129_0_gram11 : Tree 12 := .split 12 0x31203210b254215442b82194b25442b872a5b26565825491 5 8 (-108920503626352) box30129_0_gram12 box30129_0_gram13
private theorem box30129_0_gram11_checked : box30129_0_gram11.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram11_run box30129_0_gram11_left_eq box30129_0_gram11_right_eq box30129_0_gram12_checked box30129_0_gram13_checked

def box30129_0_gram5 : Tree 12 := .split 14 0x719591545491b495759491545491b754915454919154549142959154 2 8 (-164815265549648) box30129_0_gram6 box30129_0_gram11
private theorem box30129_0_gram5_checked : box30129_0_gram5.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram5_run box30129_0_gram5_left_eq box30129_0_gram5_right_eq box30129_0_gram6_checked box30129_0_gram11_checked

private def box30129_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154))).map Grid.toRows)
private def box30129_0_gram14_run0 : Option (Grid 12) := box30129_0_gram14_run0Rows.map Grid.ofRows
private theorem box30129_0_gram14_run0_eq : (box30129_0_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154)) = box30129_0_gram14_run0 := by decide +kernel

private theorem box30129_0_gram14_run : box30129_0_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154) = box30129_0_gram14_run0 :=
  box30129_0_gram14_run0_eq

private def box30129_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram14_run0 0 0 2 8 (-164815265549648) false).map Grid.toRows)
private def box30129_0_gram14_left : Option (Grid 12) := box30129_0_gram14_leftRows.map Grid.ofRows
private theorem box30129_0_gram14_left_eq : splitChild? row30129Orientation.signs box30129_0_gram14_run0 0 0 2 8 (-164815265549648) false = box30129_0_gram14_left := by decide +kernel

private def box30129_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram14_run0 0 0 2 8 (-164815265549648) true).map Grid.toRows)
private def box30129_0_gram14_right : Option (Grid 12) := box30129_0_gram14_rightRows.map Grid.ofRows
private theorem box30129_0_gram14_right_eq : splitChild? row30129Orientation.signs box30129_0_gram14_run0 0 0 2 8 (-164815265549648) true = box30129_0_gram14_right := by decide +kernel

private def box30129_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram14_left.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_0_gram15_run0 : Option (Grid 12) := box30129_0_gram15_run0Rows.map Grid.ofRows
private theorem box30129_0_gram15_run0_eq : (box30129_0_gram14_left.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_0_gram15_run0 := by decide +kernel

private theorem box30129_0_gram15_run : box30129_0_gram14_left.bind (run row30129Orientation.signs 2 0x65828652) = box30129_0_gram15_run0 :=
  box30129_0_gram15_run0_eq

private def box30129_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram15_run0 0 0 5 8 (-108920503626352) false).map Grid.toRows)
private def box30129_0_gram15_left : Option (Grid 12) := box30129_0_gram15_leftRows.map Grid.ofRows
private theorem box30129_0_gram15_left_eq : splitChild? row30129Orientation.signs box30129_0_gram15_run0 0 0 5 8 (-108920503626352) false = box30129_0_gram15_left := by decide +kernel

private def box30129_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram15_run0 0 0 5 8 (-108920503626352) true).map Grid.toRows)
private def box30129_0_gram15_right : Option (Grid 12) := box30129_0_gram15_rightRows.map Grid.ofRows
private theorem box30129_0_gram15_right_eq : splitChild? row30129Orientation.signs box30129_0_gram15_run0 0 0 5 8 (-108920503626352) true = box30129_0_gram15_right := by decide +kernel

private def box30129_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram15_left.bind (run row30129Orientation.signs 32 0xa68564b886b5615221baa6b8a2b842b8a285b2656582865285ba86b581b5ba856582865285ba86b5b2a8a6b5ba85a285b185b1946582865285bab5a8ba85b485))).map Grid.toRows)
private def box30129_0_gram16_run0 : Option (Grid 12) := box30129_0_gram16_run0Rows.map Grid.ofRows
private theorem box30129_0_gram16_run0_eq : (box30129_0_gram15_left.bind (run row30129Orientation.signs 32 0xa68564b886b5615221baa6b8a2b842b8a285b2656582865285ba86b581b5ba856582865285ba86b5b2a8a6b5ba85a285b185b1946582865285bab5a8ba85b485)) = box30129_0_gram16_run0 := by decide +kernel

private theorem box30129_0_gram16_run : box30129_0_gram15_left.bind (run row30129Orientation.signs 32 0xa68564b886b5615221baa6b8a2b842b8a285b2656582865285ba86b581b5ba856582865285ba86b5b2a8a6b5ba85a285b185b1946582865285bab5a8ba85b485) = box30129_0_gram16_run0 :=
  box30129_0_gram16_run0_eq

private def box30129_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram16_run0 0 0 4 5 (88111547529221) false).map Grid.toRows)
private def box30129_0_gram16_left : Option (Grid 12) := box30129_0_gram16_leftRows.map Grid.ofRows
private theorem box30129_0_gram16_left_eq : splitChild? row30129Orientation.signs box30129_0_gram16_run0 0 0 4 5 (88111547529221) false = box30129_0_gram16_left := by decide +kernel

private def box30129_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram16_run0 0 0 4 5 (88111547529221) true).map Grid.toRows)
private def box30129_0_gram16_right : Option (Grid 12) := box30129_0_gram16_rightRows.map Grid.ofRows
private theorem box30129_0_gram16_right_eq : splitChild? row30129Orientation.signs box30129_0_gram16_run0 0 0 4 5 (88111547529221) true = box30129_0_gram16_right := by decide +kernel

private def box30129_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram16_left.bind (run row30129Orientation.signs 4 0x614264b564854251))).map Grid.toRows)
private def box30129_0_gram17_run0 : Option (Grid 12) := box30129_0_gram17_run0Rows.map Grid.ofRows
private theorem box30129_0_gram17_run0_eq : (box30129_0_gram16_left.bind (run row30129Orientation.signs 4 0x614264b564854251)) = box30129_0_gram17_run0 := by decide +kernel

private theorem box30129_0_gram17_run : box30129_0_gram16_left.bind (run row30129Orientation.signs 4 0x614264b564854251) = box30129_0_gram17_run0 :=
  box30129_0_gram17_run0_eq

private def box30129_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram17_run0 0 0 2 8 (-184486292297547) false).map Grid.toRows)
private def box30129_0_gram17_left : Option (Grid 12) := box30129_0_gram17_leftRows.map Grid.ofRows
private theorem box30129_0_gram17_left_eq : splitChild? row30129Orientation.signs box30129_0_gram17_run0 0 0 2 8 (-184486292297547) false = box30129_0_gram17_left := by decide +kernel

private def box30129_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram17_run0 0 0 2 8 (-184486292297547) true).map Grid.toRows)
private def box30129_0_gram17_right : Option (Grid 12) := box30129_0_gram17_rightRows.map Grid.ofRows
private theorem box30129_0_gram17_right_eq : splitChild? row30129Orientation.signs box30129_0_gram17_run0 0 0 2 8 (-184486292297547) true = box30129_0_gram17_right := by decide +kernel

private def box30129_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram17_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_0_gram18_run0 : Option (Grid 12) := box30129_0_gram18_run0Rows.map Grid.ofRows
private theorem box30129_0_gram18_run0_eq : (box30129_0_gram17_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_0_gram18_run0 := by decide +kernel

private theorem box30129_0_gram18_run : box30129_0_gram17_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_0_gram18_run0 :=
  box30129_0_gram18_run0_eq

def box30129_0_gram18 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_0_gram18_checked : box30129_0_gram18.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram18_run (by decide +kernel)

private def box30129_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram17_right.bind (run row30129Orientation.signs 29 0x10626052506161b881b686b521b5b265b165b194615460736582b46261527642645161ba42b8b2a8b1a6a6b586b564b572a5a285b26575646582))).map Grid.toRows)
private def box30129_0_gram19_run0 : Option (Grid 12) := box30129_0_gram19_run0Rows.map Grid.ofRows
private theorem box30129_0_gram19_run0_eq : (box30129_0_gram17_right.bind (run row30129Orientation.signs 29 0x10626052506161b881b686b521b5b265b165b194615460736582b46261527642645161ba42b8b2a8b1a6a6b586b564b572a5a285b26575646582)) = box30129_0_gram19_run0 := by decide +kernel

private theorem box30129_0_gram19_run : box30129_0_gram17_right.bind (run row30129Orientation.signs 29 0x10626052506161b881b686b521b5b265b165b194615460736582b46261527642645161ba42b8b2a8b1a6a6b586b564b572a5a285b26575646582) = box30129_0_gram19_run0 :=
  box30129_0_gram19_run0_eq

def box30129_0_gram19 : Tree 12 := .close 29 0x10626052506161b881b686b521b5b265b165b194615460736582b46261527642645161ba42b8b2a8b1a6a6b586b564b572a5a285b26575646582
private theorem box30129_0_gram19_checked : box30129_0_gram19.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram19_run (by decide +kernel)

def box30129_0_gram17 : Tree 12 := .split 4 0x614264b564854251 2 8 (-184486292297547) box30129_0_gram18 box30129_0_gram19
private theorem box30129_0_gram17_checked : box30129_0_gram17.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram17_run box30129_0_gram17_left_eq box30129_0_gram17_right_eq box30129_0_gram18_checked box30129_0_gram19_checked

private def box30129_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram16_right.bind (run row30129Orientation.signs 8 0x86b161b8b1a681b5b194915461424251))).map Grid.toRows)
private def box30129_0_gram20_run0 : Option (Grid 12) := box30129_0_gram20_run0Rows.map Grid.ofRows
private theorem box30129_0_gram20_run0_eq : (box30129_0_gram16_right.bind (run row30129Orientation.signs 8 0x86b161b8b1a681b5b194915461424251)) = box30129_0_gram20_run0 := by decide +kernel

private theorem box30129_0_gram20_run : box30129_0_gram16_right.bind (run row30129Orientation.signs 8 0x86b161b8b1a681b5b194915461424251) = box30129_0_gram20_run0 :=
  box30129_0_gram20_run0_eq

def box30129_0_gram20 : Tree 12 := .close 8 0x86b161b8b1a681b5b194915461424251
private theorem box30129_0_gram20_checked : box30129_0_gram20.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram20_run (by decide +kernel)

def box30129_0_gram16 : Tree 12 := .split 32 0xa68564b886b5615221baa6b8a2b842b8a285b2656582865285ba86b581b5ba856582865285ba86b5b2a8a6b5ba85a285b185b1946582865285bab5a8ba85b485 4 5 (88111547529221) box30129_0_gram17 box30129_0_gram20
private theorem box30129_0_gram16_checked : box30129_0_gram16.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram16_run box30129_0_gram16_left_eq box30129_0_gram16_right_eq box30129_0_gram17_checked box30129_0_gram20_checked

private def box30129_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram15_right.bind (run row30129Orientation.signs 7 0x86b56582865265b886b565828652))).map Grid.toRows)
private def box30129_0_gram21_run0 : Option (Grid 12) := box30129_0_gram21_run0Rows.map Grid.ofRows
private theorem box30129_0_gram21_run0_eq : (box30129_0_gram15_right.bind (run row30129Orientation.signs 7 0x86b56582865265b886b565828652)) = box30129_0_gram21_run0 := by decide +kernel

private theorem box30129_0_gram21_run : box30129_0_gram15_right.bind (run row30129Orientation.signs 7 0x86b56582865265b886b565828652) = box30129_0_gram21_run0 :=
  box30129_0_gram21_run0_eq

def box30129_0_gram21 : Tree 12 := .close 7 0x86b56582865265b886b565828652
private theorem box30129_0_gram21_checked : box30129_0_gram21.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram21_run (by decide +kernel)

def box30129_0_gram15 : Tree 12 := .split 2 0x65828652 5 8 (-108920503626352) box30129_0_gram16 box30129_0_gram21
private theorem box30129_0_gram15_checked : box30129_0_gram15.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram15_run box30129_0_gram15_left_eq box30129_0_gram15_right_eq box30129_0_gram16_checked box30129_0_gram21_checked

private def box30129_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram14_right.bind (run row30129Orientation.signs 2 0xb2656582))).map Grid.toRows)
private def box30129_0_gram22_run0 : Option (Grid 12) := box30129_0_gram22_run0Rows.map Grid.ofRows
private theorem box30129_0_gram22_run0_eq : (box30129_0_gram14_right.bind (run row30129Orientation.signs 2 0xb2656582)) = box30129_0_gram22_run0 := by decide +kernel

private theorem box30129_0_gram22_run : box30129_0_gram14_right.bind (run row30129Orientation.signs 2 0xb2656582) = box30129_0_gram22_run0 :=
  box30129_0_gram22_run0_eq

private def box30129_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram22_run0 0 0 5 8 (-108920503626352) false).map Grid.toRows)
private def box30129_0_gram22_left : Option (Grid 12) := box30129_0_gram22_leftRows.map Grid.ofRows
private theorem box30129_0_gram22_left_eq : splitChild? row30129Orientation.signs box30129_0_gram22_run0 0 0 5 8 (-108920503626352) false = box30129_0_gram22_left := by decide +kernel

private def box30129_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram22_run0 0 0 5 8 (-108920503626352) true).map Grid.toRows)
private def box30129_0_gram22_right : Option (Grid 12) := box30129_0_gram22_rightRows.map Grid.ofRows
private theorem box30129_0_gram22_right_eq : splitChild? row30129Orientation.signs box30129_0_gram22_run0 0 0 5 8 (-108920503626352) true = box30129_0_gram22_right := by decide +kernel

private def box30129_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram22_left.bind (run row30129Orientation.signs 32 0x50646073405276426542504250b154616451645076307230612061ba64b560b540b5b05470547063b1a2b06240525042a6b150b1612060b540b5a685b265b0657254b0546582b05260524052504250b186b54065b062b052605250b1502121947654b1a2b062b05260325021321085ba42b8a285b265b294219465823120321042b886b564b5ba85b265b2942194658285ba42b886b572a5ba85b265658286b5658286b56582425185ba64b8a6b586b5ba85b1942194658285ba42b8b5a8b2a87598ba85b485a285))).map Grid.toRows)
private def box30129_0_gram23_run0 : Option (Grid 12) := box30129_0_gram23_run0Rows.map Grid.ofRows
private theorem box30129_0_gram23_run0_eq : (box30129_0_gram22_left.bind (run row30129Orientation.signs 32 0x50646073405276426542504250b154616451645076307230612061ba64b560b540b5b05470547063b1a2b06240525042a6b150b1612060b540b5a685b265b0657254b0546582b05260524052504250b186b54065b062b052605250b1502121947654b1a2b062b05260325021321085ba42b8a285b265b294219465823120321042b886b564b5ba85b265b2942194658285ba42b886b572a5ba85b265658286b5658286b56582425185ba64b8a6b586b5ba85b1942194658285ba42b8b5a8b2a87598ba85b485a285)) = box30129_0_gram23_run0 := by decide +kernel

private def box30129_0_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram23_run0.bind (run row30129Orientation.signs 32 0x50646073405276426542504250b154616451645076307230612061ba64b560b540b5b05470547063b1a2b06240525042a6b150b1612060b540b5a685b265b0657254b0546582b05260524052504250b186b54065b062b052605250b1502121947654b1a2b062b05260325021321085ba42b8a285b265b294219465823120321042b886b564b5ba85))).map Grid.toRows)
private def box30129_0_gram23_run32 : Option (Grid 12) := box30129_0_gram23_run32Rows.map Grid.ofRows
private theorem box30129_0_gram23_run32_eq : (box30129_0_gram23_run0.bind (run row30129Orientation.signs 32 0x50646073405276426542504250b154616451645076307230612061ba64b560b540b5b05470547063b1a2b06240525042a6b150b1612060b540b5a685b265b0657254b0546582b05260524052504250b186b54065b062b052605250b1502121947654b1a2b062b05260325021321085ba42b8a285b265b294219465823120321042b886b564b5ba85)) = box30129_0_gram23_run32 := by decide +kernel

private def box30129_0_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram23_run32.bind (run row30129Orientation.signs 32 0x50646073405276426542504250b154616451645076307230612061ba64b560b540b5b05470547063b1a2b06240525042a6b150b1612060b540b5a685b265b0657254b0546582b052))).map Grid.toRows)
private def box30129_0_gram23_run64 : Option (Grid 12) := box30129_0_gram23_run64Rows.map Grid.ofRows
private theorem box30129_0_gram23_run64_eq : (box30129_0_gram23_run32.bind (run row30129Orientation.signs 32 0x50646073405276426542504250b154616451645076307230612061ba64b560b540b5b05470547063b1a2b06240525042a6b150b1612060b540b5a685b265b0657254b0546582b052)) = box30129_0_gram23_run64 := by decide +kernel

private def box30129_0_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram23_run64.bind (run row30129Orientation.signs 4 0x5064607340527642))).map Grid.toRows)
private def box30129_0_gram23_run96 : Option (Grid 12) := box30129_0_gram23_run96Rows.map Grid.ofRows
private theorem box30129_0_gram23_run96_eq : (box30129_0_gram23_run64.bind (run row30129Orientation.signs 4 0x5064607340527642)) = box30129_0_gram23_run96 := by decide +kernel

private theorem box30129_0_gram23_run : box30129_0_gram22_left.bind (run row30129Orientation.signs 100 0x50646073405276426542504250b154616451645076307230612061ba64b560b540b5b05470547063b1a2b06240525042a6b150b1612060b540b5a685b265b0657254b0546582b05260524052504250b186b54065b062b052605250b1502121947654b1a2b062b05260325021321085ba42b8a285b265b294219465823120321042b886b564b5ba85b265b2942194658285ba42b886b572a5ba85b265658286b5658286b56582425185ba64b8a6b586b5ba85b1942194658285ba42b8b5a8b2a87598ba85b485a285) = box30129_0_gram23_run96 :=
  run_from_eq row30129Orientation.signs 32 68 0x50646073405276426542504250b154616451645076307230612061ba64b560b540b5b05470547063b1a2b06240525042a6b150b1612060b540b5a685b265b0657254b0546582b05260524052504250b186b54065b062b052605250b1502121947654b1a2b062b05260325021321085ba42b8a285b265b294219465823120321042b886b564b5ba85b265b2942194658285ba42b886b572a5ba85b265658286b5658286b56582425185ba64b8a6b586b5ba85b1942194658285ba42b8b5a8b2a87598ba85b485a285 box30129_0_gram23_run0_eq (run_from_eq row30129Orientation.signs 32 36 0x50646073405276426542504250b154616451645076307230612061ba64b560b540b5b05470547063b1a2b06240525042a6b150b1612060b540b5a685b265b0657254b0546582b05260524052504250b186b54065b062b052605250b1502121947654b1a2b062b05260325021321085ba42b8a285b265b294219465823120321042b886b564b5ba85 box30129_0_gram23_run32_eq (run_from_eq row30129Orientation.signs 32 4 0x50646073405276426542504250b154616451645076307230612061ba64b560b540b5b05470547063b1a2b06240525042a6b150b1612060b540b5a685b265b0657254b0546582b052 box30129_0_gram23_run64_eq (box30129_0_gram23_run96_eq)))

def box30129_0_gram23 : Tree 12 := .close 100 0x50646073405276426542504250b154616451645076307230612061ba64b560b540b5b05470547063b1a2b06240525042a6b150b1612060b540b5a685b265b0657254b0546582b05260524052504250b186b54065b062b052605250b1502121947654b1a2b062b05260325021321085ba42b8a285b265b294219465823120321042b886b564b5ba85b265b2942194658285ba42b886b572a5ba85b265658286b5658286b56582425185ba64b8a6b586b5ba85b1942194658285ba42b8b5a8b2a87598ba85b485a285
private theorem box30129_0_gram23_checked : box30129_0_gram23.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram23_run (by decide +kernel)

private def box30129_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram22_right.bind (run row30129Orientation.signs 19 0xa685658286b5b2656582615286b521946582a6b864b842b8a6b586b5ba85b285b18565828652))).map Grid.toRows)
private def box30129_0_gram24_run0 : Option (Grid 12) := box30129_0_gram24_run0Rows.map Grid.ofRows
private theorem box30129_0_gram24_run0_eq : (box30129_0_gram22_right.bind (run row30129Orientation.signs 19 0xa685658286b5b2656582615286b521946582a6b864b842b8a6b586b5ba85b285b18565828652)) = box30129_0_gram24_run0 := by decide +kernel

private theorem box30129_0_gram24_run : box30129_0_gram22_right.bind (run row30129Orientation.signs 19 0xa685658286b5b2656582615286b521946582a6b864b842b8a6b586b5ba85b285b18565828652) = box30129_0_gram24_run0 :=
  box30129_0_gram24_run0_eq

private def box30129_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram24_run0 0 0 4 5 (88111547529221) false).map Grid.toRows)
private def box30129_0_gram24_left : Option (Grid 12) := box30129_0_gram24_leftRows.map Grid.ofRows
private theorem box30129_0_gram24_left_eq : splitChild? row30129Orientation.signs box30129_0_gram24_run0 0 0 4 5 (88111547529221) false = box30129_0_gram24_left := by decide +kernel

private def box30129_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram24_run0 0 0 4 5 (88111547529221) true).map Grid.toRows)
private def box30129_0_gram24_right : Option (Grid 12) := box30129_0_gram24_rightRows.map Grid.ofRows
private theorem box30129_0_gram24_right_eq : splitChild? row30129Orientation.signs box30129_0_gram24_run0 0 0 4 5 (88111547529221) true = box30129_0_gram24_right := by decide +kernel

private def box30129_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram24_left.bind (run row30129Orientation.signs 10 0x61425021215442b864b575947194985491544251))).map Grid.toRows)
private def box30129_0_gram25_run0 : Option (Grid 12) := box30129_0_gram25_run0Rows.map Grid.ofRows
private theorem box30129_0_gram25_run0_eq : (box30129_0_gram24_left.bind (run row30129Orientation.signs 10 0x61425021215442b864b575947194985491544251)) = box30129_0_gram25_run0 := by decide +kernel

private theorem box30129_0_gram25_run : box30129_0_gram24_left.bind (run row30129Orientation.signs 10 0x61425021215442b864b575947194985491544251) = box30129_0_gram25_run0 :=
  box30129_0_gram25_run0_eq

private def box30129_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram25_run0 0 0 2 8 (-145144238801749) false).map Grid.toRows)
private def box30129_0_gram25_left : Option (Grid 12) := box30129_0_gram25_leftRows.map Grid.ofRows
private theorem box30129_0_gram25_left_eq : splitChild? row30129Orientation.signs box30129_0_gram25_run0 0 0 2 8 (-145144238801749) false = box30129_0_gram25_left := by decide +kernel

private def box30129_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram25_run0 0 0 2 8 (-145144238801749) true).map Grid.toRows)
private def box30129_0_gram25_right : Option (Grid 12) := box30129_0_gram25_rightRows.map Grid.ofRows
private theorem box30129_0_gram25_right_eq : splitChild? row30129Orientation.signs box30129_0_gram25_run0 0 0 2 8 (-145144238801749) true = box30129_0_gram25_right := by decide +kernel

private def box30129_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram25_left.bind (run row30129Orientation.signs 29 0x721072a57195a2857564716476546154215470636582856261527642645161baa6b864b842b8b28686b572a56485a28560856582806286528052))).map Grid.toRows)
private def box30129_0_gram26_run0 : Option (Grid 12) := box30129_0_gram26_run0Rows.map Grid.ofRows
private theorem box30129_0_gram26_run0_eq : (box30129_0_gram25_left.bind (run row30129Orientation.signs 29 0x721072a57195a2857564716476546154215470636582856261527642645161baa6b864b842b8b28686b572a56485a28560856582806286528052)) = box30129_0_gram26_run0 := by decide +kernel

private theorem box30129_0_gram26_run : box30129_0_gram25_left.bind (run row30129Orientation.signs 29 0x721072a57195a2857564716476546154215470636582856261527642645161baa6b864b842b8b28686b572a56485a28560856582806286528052) = box30129_0_gram26_run0 :=
  box30129_0_gram26_run0_eq

def box30129_0_gram26 : Tree 12 := .close 29 0x721072a57195a2857564716476546154215470636582856261527642645161baa6b864b842b8b28686b572a56485a28560856582806286528052
private theorem box30129_0_gram26_checked : box30129_0_gram26.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram26_run (by decide +kernel)

private def box30129_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram25_right.bind (run row30129Orientation.signs 11 0x524142b882b62194b28442b8b498b285b26565829842))).map Grid.toRows)
private def box30129_0_gram27_run0 : Option (Grid 12) := box30129_0_gram27_run0Rows.map Grid.ofRows
private theorem box30129_0_gram27_run0_eq : (box30129_0_gram25_right.bind (run row30129Orientation.signs 11 0x524142b882b62194b28442b8b498b285b26565829842)) = box30129_0_gram27_run0 := by decide +kernel

private theorem box30129_0_gram27_run : box30129_0_gram25_right.bind (run row30129Orientation.signs 11 0x524142b882b62194b28442b8b498b285b26565829842) = box30129_0_gram27_run0 :=
  box30129_0_gram27_run0_eq

def box30129_0_gram27 : Tree 12 := .close 11 0x524142b882b62194b28442b8b498b285b26565829842
private theorem box30129_0_gram27_checked : box30129_0_gram27.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram27_run (by decide +kernel)

def box30129_0_gram25 : Tree 12 := .split 10 0x61425021215442b864b575947194985491544251 2 8 (-145144238801749) box30129_0_gram26 box30129_0_gram27
private theorem box30129_0_gram25_checked : box30129_0_gram25.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram25_run box30129_0_gram25_left_eq box30129_0_gram25_right_eq box30129_0_gram26_checked box30129_0_gram27_checked

private def box30129_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram24_right.bind (run row30129Orientation.signs 29 0x6541612061ba6054b1a240626142504240515021a265219460545042a6b14051502142b8b294b19421946142504242b864b5b485648591544251))).map Grid.toRows)
private def box30129_0_gram28_run0 : Option (Grid 12) := box30129_0_gram28_run0Rows.map Grid.ofRows
private theorem box30129_0_gram28_run0_eq : (box30129_0_gram24_right.bind (run row30129Orientation.signs 29 0x6541612061ba6054b1a240626142504240515021a265219460545042a6b14051502142b8b294b19421946142504242b864b5b485648591544251)) = box30129_0_gram28_run0 := by decide +kernel

private theorem box30129_0_gram28_run : box30129_0_gram24_right.bind (run row30129Orientation.signs 29 0x6541612061ba6054b1a240626142504240515021a265219460545042a6b14051502142b8b294b19421946142504242b864b5b485648591544251) = box30129_0_gram28_run0 :=
  box30129_0_gram28_run0_eq

def box30129_0_gram28 : Tree 12 := .close 29 0x6541612061ba6054b1a240626142504240515021a265219460545042a6b14051502142b8b294b19421946142504242b864b5b485648591544251
private theorem box30129_0_gram28_checked : box30129_0_gram28.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram28_run (by decide +kernel)

def box30129_0_gram24 : Tree 12 := .split 19 0xa685658286b5b2656582615286b521946582a6b864b842b8a6b586b5ba85b285b18565828652 4 5 (88111547529221) box30129_0_gram25 box30129_0_gram28
private theorem box30129_0_gram24_checked : box30129_0_gram24.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram24_run box30129_0_gram24_left_eq box30129_0_gram24_right_eq box30129_0_gram25_checked box30129_0_gram28_checked

def box30129_0_gram22 : Tree 12 := .split 2 0xb2656582 5 8 (-108920503626352) box30129_0_gram23 box30129_0_gram24
private theorem box30129_0_gram22_checked : box30129_0_gram22.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram22_run box30129_0_gram22_left_eq box30129_0_gram22_right_eq box30129_0_gram23_checked box30129_0_gram24_checked

def box30129_0_gram14 : Tree 12 := .split 3 0xb194b4859154 2 8 (-164815265549648) box30129_0_gram15 box30129_0_gram22
private theorem box30129_0_gram14_checked : box30129_0_gram14.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram14_run box30129_0_gram14_left_eq box30129_0_gram14_right_eq box30129_0_gram15_checked box30129_0_gram22_checked

def box30129_0_gram4 : Tree 12 := .split 4 0x85baba8585baba85 4 5 (64902393225976) box30129_0_gram5 box30129_0_gram14
private theorem box30129_0_gram4_checked : box30129_0_gram4.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram4_run box30129_0_gram4_left_eq box30129_0_gram4_right_eq box30129_0_gram5_checked box30129_0_gram14_checked

private def box30129_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram3_right.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_0_gram29_run0 : Option (Grid 12) := box30129_0_gram29_run0Rows.map Grid.ofRows
private theorem box30129_0_gram29_run0_eq : (box30129_0_gram3_right.bind (run row30129Orientation.signs 1 0x8652)) = box30129_0_gram29_run0 := by decide +kernel

private theorem box30129_0_gram29_run : box30129_0_gram3_right.bind (run row30129Orientation.signs 1 0x8652) = box30129_0_gram29_run0 :=
  box30129_0_gram29_run0_eq

private def box30129_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram29_run0 0 0 4 5 (64902393225976) false).map Grid.toRows)
private def box30129_0_gram29_left : Option (Grid 12) := box30129_0_gram29_leftRows.map Grid.ofRows
private theorem box30129_0_gram29_left_eq : splitChild? row30129Orientation.signs box30129_0_gram29_run0 0 0 4 5 (64902393225976) false = box30129_0_gram29_left := by decide +kernel

private def box30129_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram29_run0 0 0 4 5 (64902393225976) true).map Grid.toRows)
private def box30129_0_gram29_right : Option (Grid 12) := box30129_0_gram29_rightRows.map Grid.ofRows
private theorem box30129_0_gram29_right_eq : splitChild? row30129Orientation.signs box30129_0_gram29_run0 0 0 4 5 (64902393225976) true = box30129_0_gram29_right := by decide +kernel

private def box30129_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram29_left.bind (run row30129Orientation.signs 7 0xb874b754875454b9b495b4857594))).map Grid.toRows)
private def box30129_0_gram30_run0 : Option (Grid 12) := box30129_0_gram30_run0Rows.map Grid.ofRows
private theorem box30129_0_gram30_run0_eq : (box30129_0_gram29_left.bind (run row30129Orientation.signs 7 0xb874b754875454b9b495b4857594)) = box30129_0_gram30_run0 := by decide +kernel

private theorem box30129_0_gram30_run : box30129_0_gram29_left.bind (run row30129Orientation.signs 7 0xb874b754875454b9b495b4857594) = box30129_0_gram30_run0 :=
  box30129_0_gram30_run0_eq

def box30129_0_gram30 : Tree 12 := .close 7 0xb874b754875454b9b495b4857594
private theorem box30129_0_gram30_checked : box30129_0_gram30.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram29_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram30_run (by decide +kernel)

private theorem box30129_0_gram31_run : box30129_0_gram29_right.bind (run row30129Orientation.signs 0 0x0) = box30129_0_gram29_right :=
  run_from_zero row30129Orientation.signs 0 box30129_0_gram29_right

private def box30129_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram29_right 0 0 2 8 (-164815265549648) false).map Grid.toRows)
private def box30129_0_gram31_left : Option (Grid 12) := box30129_0_gram31_leftRows.map Grid.ofRows
private theorem box30129_0_gram31_left_eq : splitChild? row30129Orientation.signs box30129_0_gram29_right 0 0 2 8 (-164815265549648) false = box30129_0_gram31_left := by decide +kernel

private def box30129_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram29_right 0 0 2 8 (-164815265549648) true).map Grid.toRows)
private def box30129_0_gram31_right : Option (Grid 12) := box30129_0_gram31_rightRows.map Grid.ofRows
private theorem box30129_0_gram31_right_eq : splitChild? row30129Orientation.signs box30129_0_gram29_right 0 0 2 8 (-164815265549648) true = box30129_0_gram31_right := by decide +kernel

private def box30129_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram31_left.bind (run row30129Orientation.signs 3 0x856265b88652))).map Grid.toRows)
private def box30129_0_gram32_run0 : Option (Grid 12) := box30129_0_gram32_run0Rows.map Grid.ofRows
private theorem box30129_0_gram32_run0_eq : (box30129_0_gram31_left.bind (run row30129Orientation.signs 3 0x856265b88652)) = box30129_0_gram32_run0 := by decide +kernel

private theorem box30129_0_gram32_run : box30129_0_gram31_left.bind (run row30129Orientation.signs 3 0x856265b88652) = box30129_0_gram32_run0 :=
  box30129_0_gram32_run0_eq

def box30129_0_gram32 : Tree 12 := .close 3 0x856265b88652
private theorem box30129_0_gram32_checked : box30129_0_gram32.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram31_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram32_run (by decide +kernel)

private def box30129_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram31_right.bind (run row30129Orientation.signs 8 0x865265b886b565828562865286b56582))).map Grid.toRows)
private def box30129_0_gram33_run0 : Option (Grid 12) := box30129_0_gram33_run0Rows.map Grid.ofRows
private theorem box30129_0_gram33_run0_eq : (box30129_0_gram31_right.bind (run row30129Orientation.signs 8 0x865265b886b565828562865286b56582)) = box30129_0_gram33_run0 := by decide +kernel

private theorem box30129_0_gram33_run : box30129_0_gram31_right.bind (run row30129Orientation.signs 8 0x865265b886b565828562865286b56582) = box30129_0_gram33_run0 :=
  box30129_0_gram33_run0_eq

def box30129_0_gram33 : Tree 12 := .close 8 0x865265b886b565828562865286b56582
private theorem box30129_0_gram33_checked : box30129_0_gram33.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram31_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram33_run (by decide +kernel)

def box30129_0_gram31 : Tree 12 := .split 0 0x0 2 8 (-164815265549648) box30129_0_gram32 box30129_0_gram33
private theorem box30129_0_gram31_checked : box30129_0_gram31.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram29_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram31_run box30129_0_gram31_left_eq box30129_0_gram31_right_eq box30129_0_gram32_checked box30129_0_gram33_checked

def box30129_0_gram29 : Tree 12 := .split 1 0x8652 4 5 (64902393225976) box30129_0_gram30 box30129_0_gram31
private theorem box30129_0_gram29_checked : box30129_0_gram29.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram29_run box30129_0_gram29_left_eq box30129_0_gram29_right_eq box30129_0_gram30_checked box30129_0_gram31_checked

def box30129_0_gram3 : Tree 12 := .split 0 0x0 5 8 (-78516463634980) box30129_0_gram4 box30129_0_gram29
theorem box30129_0_gram3_checked : box30129_0_gram3.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram3_run box30129_0_gram3_left_eq box30129_0_gram3_right_eq box30129_0_gram4_checked box30129_0_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
