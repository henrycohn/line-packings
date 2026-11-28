module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box07.Bounds

/-! # Gram checks for row 27696 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27696_7_gram2_run : box27696_7_gram0_right.bind (run row27696Orientation.signs 0 0x0) = box27696_7_gram0_right :=
  run_from_zero row27696Orientation.signs 0 box27696_7_gram0_right

private def box27696_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram0_right 0 0 6 7 (99116330914925) false).map Grid.toRows)
private def box27696_7_gram2_left : Option (Grid 12) := box27696_7_gram2_leftRows.map Grid.ofRows
private theorem box27696_7_gram2_left_eq : splitChild? row27696Orientation.signs box27696_7_gram0_right 0 0 6 7 (99116330914925) false = box27696_7_gram2_left := by decide +kernel

private def box27696_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram0_right 0 0 6 7 (99116330914925) true).map Grid.toRows)
private def box27696_7_gram2_right : Option (Grid 12) := box27696_7_gram2_rightRows.map Grid.ofRows
private theorem box27696_7_gram2_right_eq : splitChild? row27696Orientation.signs box27696_7_gram0_right 0 0 6 7 (99116330914925) true = box27696_7_gram2_right := by decide +kernel

private def box27696_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram2_left.bind (run row27696Orientation.signs 1 0x7386))).map Grid.toRows)
private def box27696_7_gram3_run0 : Option (Grid 12) := box27696_7_gram3_run0Rows.map Grid.ofRows
private theorem box27696_7_gram3_run0_eq : (box27696_7_gram2_left.bind (run row27696Orientation.signs 1 0x7386)) = box27696_7_gram3_run0 := by decide +kernel

private theorem box27696_7_gram3_run : box27696_7_gram2_left.bind (run row27696Orientation.signs 1 0x7386) = box27696_7_gram3_run0 :=
  box27696_7_gram3_run0_eq

private def box27696_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram3_run0 0 0 7 11 (-67471567766036) false).map Grid.toRows)
private def box27696_7_gram3_left : Option (Grid 12) := box27696_7_gram3_leftRows.map Grid.ofRows
private theorem box27696_7_gram3_left_eq : splitChild? row27696Orientation.signs box27696_7_gram3_run0 0 0 7 11 (-67471567766036) false = box27696_7_gram3_left := by decide +kernel

private def box27696_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram3_run0 0 0 7 11 (-67471567766036) true).map Grid.toRows)
private def box27696_7_gram3_right : Option (Grid 12) := box27696_7_gram3_rightRows.map Grid.ofRows
private theorem box27696_7_gram3_right_eq : splitChild? row27696Orientation.signs box27696_7_gram3_run0 0 0 7 11 (-67471567766036) true = box27696_7_gram3_right := by decide +kernel

private def box27696_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram3_left.bind (run row27696Orientation.signs 1 0xa8b7))).map Grid.toRows)
private def box27696_7_gram4_run0 : Option (Grid 12) := box27696_7_gram4_run0Rows.map Grid.ofRows
private theorem box27696_7_gram4_run0_eq : (box27696_7_gram3_left.bind (run row27696Orientation.signs 1 0xa8b7)) = box27696_7_gram4_run0 := by decide +kernel

private theorem box27696_7_gram4_run : box27696_7_gram3_left.bind (run row27696Orientation.signs 1 0xa8b7) = box27696_7_gram4_run0 :=
  box27696_7_gram4_run0_eq

private def box27696_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram4_run0 0 0 6 7 (60673682656508) false).map Grid.toRows)
private def box27696_7_gram4_left : Option (Grid 12) := box27696_7_gram4_leftRows.map Grid.ofRows
private theorem box27696_7_gram4_left_eq : splitChild? row27696Orientation.signs box27696_7_gram4_run0 0 0 6 7 (60673682656508) false = box27696_7_gram4_left := by decide +kernel

private def box27696_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram4_run0 0 0 6 7 (60673682656508) true).map Grid.toRows)
private def box27696_7_gram4_right : Option (Grid 12) := box27696_7_gram4_rightRows.map Grid.ofRows
private theorem box27696_7_gram4_right_eq : splitChild? row27696Orientation.signs box27696_7_gram4_run0 0 0 6 7 (60673682656508) true = box27696_7_gram4_right := by decide +kernel

private def box27696_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram4_left.bind (run row27696Orientation.signs 12 0xa365a673a365a673a36575bab5937563a3b8a6877386b376))).map Grid.toRows)
private def box27696_7_gram5_run0 : Option (Grid 12) := box27696_7_gram5_run0Rows.map Grid.ofRows
private theorem box27696_7_gram5_run0_eq : (box27696_7_gram4_left.bind (run row27696Orientation.signs 12 0xa365a673a365a673a36575bab5937563a3b8a6877386b376)) = box27696_7_gram5_run0 := by decide +kernel

private theorem box27696_7_gram5_run : box27696_7_gram4_left.bind (run row27696Orientation.signs 12 0xa365a673a365a673a36575bab5937563a3b8a6877386b376) = box27696_7_gram5_run0 :=
  box27696_7_gram5_run0_eq

private def box27696_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram5_run0 0 0 7 11 (-90091834450008) false).map Grid.toRows)
private def box27696_7_gram5_left : Option (Grid 12) := box27696_7_gram5_leftRows.map Grid.ofRows
private theorem box27696_7_gram5_left_eq : splitChild? row27696Orientation.signs box27696_7_gram5_run0 0 0 7 11 (-90091834450008) false = box27696_7_gram5_left := by decide +kernel

private def box27696_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram5_run0 0 0 7 11 (-90091834450008) true).map Grid.toRows)
private def box27696_7_gram5_right : Option (Grid 12) := box27696_7_gram5_rightRows.map Grid.ofRows
private theorem box27696_7_gram5_right_eq : splitChild? row27696Orientation.signs box27696_7_gram5_run0 0 0 7 11 (-90091834450008) true = box27696_7_gram5_right := by decide +kernel

private def box27696_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram5_left.bind (run row27696Orientation.signs 31 0x917471639753915375ba53a973b8b3a7b587a9b695b6b5a6a3867386918661856375a865a365a67385639853a653865385ba75baa3b873b8a8b7b5a7b3a7))).map Grid.toRows)
private def box27696_7_gram6_run0 : Option (Grid 12) := box27696_7_gram6_run0Rows.map Grid.ofRows
private theorem box27696_7_gram6_run0_eq : (box27696_7_gram5_left.bind (run row27696Orientation.signs 31 0x917471639753915375ba53a973b8b3a7b587a9b695b6b5a6a3867386918661856375a865a365a67385639853a653865385ba75baa3b873b8a8b7b5a7b3a7)) = box27696_7_gram6_run0 := by decide +kernel

private theorem box27696_7_gram6_run : box27696_7_gram5_left.bind (run row27696Orientation.signs 31 0x917471639753915375ba53a973b8b3a7b587a9b695b6b5a6a3867386918661856375a865a365a67385639853a653865385ba75baa3b873b8a8b7b5a7b3a7) = box27696_7_gram6_run0 :=
  box27696_7_gram6_run0_eq

def box27696_7_gram6 : Tree 12 := .close 31 0x917471639753915375ba53a973b8b3a7b587a9b695b6b5a6a3867386918661856375a865a365a67385639853a653865385ba75baa3b873b8a8b7b5a7b3a7
private theorem box27696_7_gram6_checked : box27696_7_gram6.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box27696_7_gram6_run (by decide +kernel)

private def box27696_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram5_right.bind (run row27696Orientation.signs 32 0x91759765759471949574917475639153548185ba549797b695b67386538691867186b5766185975497a375a3b593856398538653548176ba85ba63a953a9a9b695b6b5a6b576a36575a3a653a3b8a8b7a6b7))).map Grid.toRows)
private def box27696_7_gram7_run0 : Option (Grid 12) := box27696_7_gram7_run0Rows.map Grid.ofRows
private theorem box27696_7_gram7_run0_eq : (box27696_7_gram5_right.bind (run row27696Orientation.signs 32 0x91759765759471949574917475639153548185ba549797b695b67386538691867186b5766185975497a375a3b593856398538653548176ba85ba63a953a9a9b695b6b5a6b576a36575a3a653a3b8a8b7a6b7)) = box27696_7_gram7_run0 := by decide +kernel

private def box27696_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram7_run0.bind (run row27696Orientation.signs 9 0x917597657594719495749174756391535481))).map Grid.toRows)
private def box27696_7_gram7_run32 : Option (Grid 12) := box27696_7_gram7_run32Rows.map Grid.ofRows
private theorem box27696_7_gram7_run32_eq : (box27696_7_gram7_run0.bind (run row27696Orientation.signs 9 0x917597657594719495749174756391535481)) = box27696_7_gram7_run32 := by decide +kernel

private theorem box27696_7_gram7_run : box27696_7_gram5_right.bind (run row27696Orientation.signs 41 0x91759765759471949574917475639153548185ba549797b695b67386538691867186b5766185975497a375a3b593856398538653548176ba85ba63a953a9a9b695b6b5a6b576a36575a3a653a3b8a8b7a6b7) = box27696_7_gram7_run32 :=
  run_from_eq row27696Orientation.signs 32 9 0x91759765759471949574917475639153548185ba549797b695b67386538691867186b5766185975497a375a3b593856398538653548176ba85ba63a953a9a9b695b6b5a6b576a36575a3a653a3b8a8b7a6b7 box27696_7_gram7_run0_eq (box27696_7_gram7_run32_eq)

def box27696_7_gram7 : Tree 12 := .close 41 0x91759765759471949574917475639153548185ba549797b695b67386538691867186b5766185975497a375a3b593856398538653548176ba85ba63a953a9a9b695b6b5a6b576a36575a3a653a3b8a8b7a6b7
private theorem box27696_7_gram7_checked : box27696_7_gram7.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box27696_7_gram7_run (by decide +kernel)

def box27696_7_gram5 : Tree 12 := .split 12 0xa365a673a365a673a36575bab5937563a3b8a6877386b376 7 11 (-90091834450008) box27696_7_gram6 box27696_7_gram7
private theorem box27696_7_gram5_checked : box27696_7_gram5.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box27696_7_gram5_run box27696_7_gram5_left_eq box27696_7_gram5_right_eq box27696_7_gram6_checked box27696_7_gram7_checked

private def box27696_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram4_right.bind (run row27696Orientation.signs 1 0xb576))).map Grid.toRows)
private def box27696_7_gram8_run0 : Option (Grid 12) := box27696_7_gram8_run0Rows.map Grid.ofRows
private theorem box27696_7_gram8_run0_eq : (box27696_7_gram4_right.bind (run row27696Orientation.signs 1 0xb576)) = box27696_7_gram8_run0 := by decide +kernel

private theorem box27696_7_gram8_run : box27696_7_gram4_right.bind (run row27696Orientation.signs 1 0xb576) = box27696_7_gram8_run0 :=
  box27696_7_gram8_run0_eq

private def box27696_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram8_run0 0 0 7 11 (-90091834450008) false).map Grid.toRows)
private def box27696_7_gram8_left : Option (Grid 12) := box27696_7_gram8_leftRows.map Grid.ofRows
private theorem box27696_7_gram8_left_eq : splitChild? row27696Orientation.signs box27696_7_gram8_run0 0 0 7 11 (-90091834450008) false = box27696_7_gram8_left := by decide +kernel

private def box27696_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram8_run0 0 0 7 11 (-90091834450008) true).map Grid.toRows)
private def box27696_7_gram8_right : Option (Grid 12) := box27696_7_gram8_rightRows.map Grid.ofRows
private theorem box27696_7_gram8_right_eq : splitChild? row27696Orientation.signs box27696_7_gram8_run0 0 0 7 11 (-90091834450008) true = box27696_7_gram8_right := by decide +kernel

private def box27696_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram8_left.bind (run row27696Orientation.signs 32 0x75ba73b8b3a7b58775ba73b8a4b7b3a7b587a4902130a07373b8a098b3a7a051507375ba73b8b3a7b587a186706275ba73b8b3a7b5873276a0956083a673a051805175ba73b8b3a7b587a1865073a6537062603175baa3b873b8b3a7b587a39573856185a3659853a65385ba75baa3b8a8b7a6b7b576b365))).map Grid.toRows)
private def box27696_7_gram9_run0 : Option (Grid 12) := box27696_7_gram9_run0Rows.map Grid.ofRows
private theorem box27696_7_gram9_run0_eq : (box27696_7_gram8_left.bind (run row27696Orientation.signs 32 0x75ba73b8b3a7b58775ba73b8a4b7b3a7b587a4902130a07373b8a098b3a7a051507375ba73b8b3a7b587a186706275ba73b8b3a7b5873276a0956083a673a051805175ba73b8b3a7b587a1865073a6537062603175baa3b873b8b3a7b587a39573856185a3659853a65385ba75baa3b8a8b7a6b7b576b365)) = box27696_7_gram9_run0 := by decide +kernel

private def box27696_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram9_run0.bind (run row27696Orientation.signs 28 0x75ba73b8b3a7b58775ba73b8a4b7b3a7b587a4902130a07373b8a098b3a7a051507375ba73b8b3a7b587a186706275ba73b8b3a7b5873276))).map Grid.toRows)
private def box27696_7_gram9_run32 : Option (Grid 12) := box27696_7_gram9_run32Rows.map Grid.ofRows
private theorem box27696_7_gram9_run32_eq : (box27696_7_gram9_run0.bind (run row27696Orientation.signs 28 0x75ba73b8b3a7b58775ba73b8a4b7b3a7b587a4902130a07373b8a098b3a7a051507375ba73b8b3a7b587a186706275ba73b8b3a7b5873276)) = box27696_7_gram9_run32 := by decide +kernel

private theorem box27696_7_gram9_run : box27696_7_gram8_left.bind (run row27696Orientation.signs 60 0x75ba73b8b3a7b58775ba73b8a4b7b3a7b587a4902130a07373b8a098b3a7a051507375ba73b8b3a7b587a186706275ba73b8b3a7b5873276a0956083a673a051805175ba73b8b3a7b587a1865073a6537062603175baa3b873b8b3a7b587a39573856185a3659853a65385ba75baa3b8a8b7a6b7b576b365) = box27696_7_gram9_run32 :=
  run_from_eq row27696Orientation.signs 32 28 0x75ba73b8b3a7b58775ba73b8a4b7b3a7b587a4902130a07373b8a098b3a7a051507375ba73b8b3a7b587a186706275ba73b8b3a7b5873276a0956083a673a051805175ba73b8b3a7b587a1865073a6537062603175baa3b873b8b3a7b587a39573856185a3659853a65385ba75baa3b8a8b7a6b7b576b365 box27696_7_gram9_run0_eq (box27696_7_gram9_run32_eq)

private def box27696_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram9_run32 0 0 6 7 (79895006785716) false).map Grid.toRows)
private def box27696_7_gram9_left : Option (Grid 12) := box27696_7_gram9_leftRows.map Grid.ofRows
private theorem box27696_7_gram9_left_eq : splitChild? row27696Orientation.signs box27696_7_gram9_run32 0 0 6 7 (79895006785716) false = box27696_7_gram9_left := by decide +kernel

private def box27696_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram9_run32 0 0 6 7 (79895006785716) true).map Grid.toRows)
private def box27696_7_gram9_right : Option (Grid 12) := box27696_7_gram9_rightRows.map Grid.ofRows
private theorem box27696_7_gram9_right_eq : splitChild? row27696Orientation.signs box27696_7_gram9_run32 0 0 6 7 (79895006785716) true = box27696_7_gram9_right := by decide +kernel

private def box27696_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram9_left.bind (run row27696Orientation.signs 21 0x765375ba63b973b8b5a7b587b387b3965376637573658563756385ba75ba73b8b5a7b587b39663757563))).map Grid.toRows)
private def box27696_7_gram10_run0 : Option (Grid 12) := box27696_7_gram10_run0Rows.map Grid.ofRows
private theorem box27696_7_gram10_run0_eq : (box27696_7_gram9_left.bind (run row27696Orientation.signs 21 0x765375ba63b973b8b5a7b587b387b3965376637573658563756385ba75ba73b8b5a7b587b39663757563)) = box27696_7_gram10_run0 := by decide +kernel

private theorem box27696_7_gram10_run : box27696_7_gram9_left.bind (run row27696Orientation.signs 21 0x765375ba63b973b8b5a7b587b387b3965376637573658563756385ba75ba73b8b5a7b587b39663757563) = box27696_7_gram10_run0 :=
  box27696_7_gram10_run0_eq

def box27696_7_gram10 : Tree 12 := .close 21 0x765375ba63b973b8b5a7b587b387b3965376637573658563756385ba75ba73b8b5a7b587b39663757563
private theorem box27696_7_gram10_checked : box27696_7_gram10.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box27696_7_gram10_run (by decide +kernel)

private def box27696_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram9_right.bind (run row27696Orientation.signs 32 0x905195319031503153212130321032a9a3b8927691a59174a1939753a9b2a1b27162b321532192a097402130321032a9a3b873b8b3a7a287b296927691a5a395a09561757194709492a39753a9b290314031b32197402130321073b882b7b3a7a287b29691a5a39543957094b184917492a381939753a9b2b19271627062439154719031403153212130321082b743a7a287b29632764395917492a36073975371627062547153212130321073b882b7b3a73276b176617571949753716253212130321073b8b3a7a28792768276527691a5a395a175709497537162826140312130321075ba73b8b3a743a797b695b6b5763276527321303210))).map Grid.toRows)
private def box27696_7_gram11_run0 : Option (Grid 12) := box27696_7_gram11_run0Rows.map Grid.ofRows
private theorem box27696_7_gram11_run0_eq : (box27696_7_gram9_right.bind (run row27696Orientation.signs 32 0x905195319031503153212130321032a9a3b8927691a59174a1939753a9b2a1b27162b321532192a097402130321032a9a3b873b8b3a7a287b296927691a5a395a09561757194709492a39753a9b290314031b32197402130321073b882b7b3a7a287b29691a5a39543957094b184917492a381939753a9b2b19271627062439154719031403153212130321082b743a7a287b29632764395917492a36073975371627062547153212130321073b882b7b3a73276b176617571949753716253212130321073b8b3a7a28792768276527691a5a395a175709497537162826140312130321075ba73b8b3a743a797b695b6b5763276527321303210)) = box27696_7_gram11_run0 := by decide +kernel

private def box27696_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram11_run0.bind (run row27696Orientation.signs 32 0x905195319031503153212130321032a9a3b8927691a59174a1939753a9b2a1b27162b321532192a097402130321032a9a3b873b8b3a7a287b296927691a5a395a09561757194709492a39753a9b290314031b32197402130321073b882b7b3a7a287b29691a5a39543957094b184917492a381939753a9b2b19271627062439154719031403153212130321082b743a7a287b29632764395917492a36073975371627062547153212130321073b882b7b3a73276b17661757194))).map Grid.toRows)
private def box27696_7_gram11_run32 : Option (Grid 12) := box27696_7_gram11_run32Rows.map Grid.ofRows
private theorem box27696_7_gram11_run32_eq : (box27696_7_gram11_run0.bind (run row27696Orientation.signs 32 0x905195319031503153212130321032a9a3b8927691a59174a1939753a9b2a1b27162b321532192a097402130321032a9a3b873b8b3a7a287b296927691a5a395a09561757194709492a39753a9b290314031b32197402130321073b882b7b3a7a287b29691a5a39543957094b184917492a381939753a9b2b19271627062439154719031403153212130321082b743a7a287b29632764395917492a36073975371627062547153212130321073b882b7b3a73276b17661757194)) = box27696_7_gram11_run32 := by decide +kernel

private def box27696_7_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram11_run32.bind (run row27696Orientation.signs 32 0x905195319031503153212130321032a9a3b8927691a59174a1939753a9b2a1b27162b321532192a097402130321032a9a3b873b8b3a7a287b296927691a5a395a09561757194709492a39753a9b290314031b32197402130321073b882b7b3a7a287b29691a5a39543957094b184917492a381939753a9b2b192))).map Grid.toRows)
private def box27696_7_gram11_run64 : Option (Grid 12) := box27696_7_gram11_run64Rows.map Grid.ofRows
private theorem box27696_7_gram11_run64_eq : (box27696_7_gram11_run32.bind (run row27696Orientation.signs 32 0x905195319031503153212130321032a9a3b8927691a59174a1939753a9b2a1b27162b321532192a097402130321032a9a3b873b8b3a7a287b296927691a5a395a09561757194709492a39753a9b290314031b32197402130321073b882b7b3a7a287b29691a5a39543957094b184917492a381939753a9b2b192)) = box27696_7_gram11_run64 := by decide +kernel

private def box27696_7_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram11_run64.bind (run row27696Orientation.signs 29 0x905195319031503153212130321032a9a3b8927691a59174a1939753a9b2a1b27162b321532192a097402130321032a9a3b873b8b3a7a287b296))).map Grid.toRows)
private def box27696_7_gram11_run96 : Option (Grid 12) := box27696_7_gram11_run96Rows.map Grid.ofRows
private theorem box27696_7_gram11_run96_eq : (box27696_7_gram11_run64.bind (run row27696Orientation.signs 29 0x905195319031503153212130321032a9a3b8927691a59174a1939753a9b2a1b27162b321532192a097402130321032a9a3b873b8b3a7a287b296)) = box27696_7_gram11_run96 := by decide +kernel

private theorem box27696_7_gram11_run : box27696_7_gram9_right.bind (run row27696Orientation.signs 125 0x905195319031503153212130321032a9a3b8927691a59174a1939753a9b2a1b27162b321532192a097402130321032a9a3b873b8b3a7a287b296927691a5a395a09561757194709492a39753a9b290314031b32197402130321073b882b7b3a7a287b29691a5a39543957094b184917492a381939753a9b2b19271627062439154719031403153212130321082b743a7a287b29632764395917492a36073975371627062547153212130321073b882b7b3a73276b176617571949753716253212130321073b8b3a7a28792768276527691a5a395a175709497537162826140312130321075ba73b8b3a743a797b695b6b5763276527321303210) = box27696_7_gram11_run96 :=
  run_from_eq row27696Orientation.signs 32 93 0x905195319031503153212130321032a9a3b8927691a59174a1939753a9b2a1b27162b321532192a097402130321032a9a3b873b8b3a7a287b296927691a5a395a09561757194709492a39753a9b290314031b32197402130321073b882b7b3a7a287b29691a5a39543957094b184917492a381939753a9b2b19271627062439154719031403153212130321082b743a7a287b29632764395917492a36073975371627062547153212130321073b882b7b3a73276b176617571949753716253212130321073b8b3a7a28792768276527691a5a395a175709497537162826140312130321075ba73b8b3a743a797b695b6b5763276527321303210 box27696_7_gram11_run0_eq (run_from_eq row27696Orientation.signs 32 61 0x905195319031503153212130321032a9a3b8927691a59174a1939753a9b2a1b27162b321532192a097402130321032a9a3b873b8b3a7a287b296927691a5a395a09561757194709492a39753a9b290314031b32197402130321073b882b7b3a7a287b29691a5a39543957094b184917492a381939753a9b2b19271627062439154719031403153212130321082b743a7a287b29632764395917492a36073975371627062547153212130321073b882b7b3a73276b17661757194 box27696_7_gram11_run32_eq (run_from_eq row27696Orientation.signs 32 29 0x905195319031503153212130321032a9a3b8927691a59174a1939753a9b2a1b27162b321532192a097402130321032a9a3b873b8b3a7a287b296927691a5a395a09561757194709492a39753a9b290314031b32197402130321073b882b7b3a7a287b29691a5a39543957094b184917492a381939753a9b2b192 box27696_7_gram11_run64_eq (box27696_7_gram11_run96_eq)))

def box27696_7_gram11 : Tree 12 := .close 125 0x905195319031503153212130321032a9a3b8927691a59174a1939753a9b2a1b27162b321532192a097402130321032a9a3b873b8b3a7a287b296927691a5a395a09561757194709492a39753a9b290314031b32197402130321073b882b7b3a7a287b29691a5a39543957094b184917492a381939753a9b2b19271627062439154719031403153212130321082b743a7a287b29632764395917492a36073975371627062547153212130321073b882b7b3a73276b176617571949753716253212130321073b8b3a7a28792768276527691a5a395a175709497537162826140312130321075ba73b8b3a743a797b695b6b5763276527321303210
private theorem box27696_7_gram11_checked : box27696_7_gram11.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box27696_7_gram11_run (by decide +kernel)

def box27696_7_gram9 : Tree 12 := .split 60 0x75ba73b8b3a7b58775ba73b8a4b7b3a7b587a4902130a07373b8a098b3a7a051507375ba73b8b3a7b587a186706275ba73b8b3a7b5873276a0956083a673a051805175ba73b8b3a7b587a1865073a6537062603175baa3b873b8b3a7b587a39573856185a3659853a65385ba75baa3b8a8b7a6b7b576b365 6 7 (79895006785716) box27696_7_gram10 box27696_7_gram11
private theorem box27696_7_gram9_checked : box27696_7_gram9.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box27696_7_gram9_run box27696_7_gram9_left_eq box27696_7_gram9_right_eq box27696_7_gram10_checked box27696_7_gram11_checked

private def box27696_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram8_right.bind (run row27696Orientation.signs 4 0xa395a3b8a8b7b365))).map Grid.toRows)
private def box27696_7_gram12_run0 : Option (Grid 12) := box27696_7_gram12_run0Rows.map Grid.ofRows
private theorem box27696_7_gram12_run0_eq : (box27696_7_gram8_right.bind (run row27696Orientation.signs 4 0xa395a3b8a8b7b365)) = box27696_7_gram12_run0 := by decide +kernel

private theorem box27696_7_gram12_run : box27696_7_gram8_right.bind (run row27696Orientation.signs 4 0xa395a3b8a8b7b365) = box27696_7_gram12_run0 :=
  box27696_7_gram12_run0_eq

private def box27696_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram12_run0 0 0 6 7 (79895006785716) false).map Grid.toRows)
private def box27696_7_gram12_left : Option (Grid 12) := box27696_7_gram12_leftRows.map Grid.ofRows
private theorem box27696_7_gram12_left_eq : splitChild? row27696Orientation.signs box27696_7_gram12_run0 0 0 6 7 (79895006785716) false = box27696_7_gram12_left := by decide +kernel

private def box27696_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram12_run0 0 0 6 7 (79895006785716) true).map Grid.toRows)
private def box27696_7_gram12_right : Option (Grid 12) := box27696_7_gram12_rightRows.map Grid.ofRows
private theorem box27696_7_gram12_right_eq : splitChild? row27696Orientation.signs box27696_7_gram12_run0 0 0 6 7 (79895006785716) true = box27696_7_gram12_right := by decide +kernel

private def box27696_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram12_left.bind (run row27696Orientation.signs 23 0x7062608363707386706260836370706260838072607282b773867094a4b282baa3b886b742b7a68797b6b376b276))).map Grid.toRows)
private def box27696_7_gram13_run0 : Option (Grid 12) := box27696_7_gram13_run0Rows.map Grid.ofRows
private theorem box27696_7_gram13_run0_eq : (box27696_7_gram12_left.bind (run row27696Orientation.signs 23 0x7062608363707386706260836370706260838072607282b773867094a4b282baa3b886b742b7a68797b6b376b276)) = box27696_7_gram13_run0 := by decide +kernel

private theorem box27696_7_gram13_run : box27696_7_gram12_left.bind (run row27696Orientation.signs 23 0x7062608363707386706260836370706260838072607282b773867094a4b282baa3b886b742b7a68797b6b376b276) = box27696_7_gram13_run0 :=
  box27696_7_gram13_run0_eq

private def box27696_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram13_run0 0 0 7 11 (-78781701108022) false).map Grid.toRows)
private def box27696_7_gram13_left : Option (Grid 12) := box27696_7_gram13_leftRows.map Grid.ofRows
private theorem box27696_7_gram13_left_eq : splitChild? row27696Orientation.signs box27696_7_gram13_run0 0 0 7 11 (-78781701108022) false = box27696_7_gram13_left := by decide +kernel

private def box27696_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram13_run0 0 0 7 11 (-78781701108022) true).map Grid.toRows)
private def box27696_7_gram13_right : Option (Grid 12) := box27696_7_gram13_rightRows.map Grid.ofRows
private theorem box27696_7_gram13_right_eq : splitChild? row27696Orientation.signs box27696_7_gram13_run0 0 0 7 11 (-78781701108022) true = box27696_7_gram13_right := by decide +kernel

private def box27696_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram13_left.bind (run row27696Orientation.signs 32 0x7195917575947194917497545493756354816370713085ba75ba53a984a743a7a9b695b6b5a6738691a5a365a17481939853a65370626370713085baa3b873b8a8b7a6b786b7a4b7b576b376917475a36083756363707130))).map Grid.toRows)
private def box27696_7_gram14_run0 : Option (Grid 12) := box27696_7_gram14_run0Rows.map Grid.ofRows
private theorem box27696_7_gram14_run0_eq : (box27696_7_gram13_left.bind (run row27696Orientation.signs 32 0x7195917575947194917497545493756354816370713085ba75ba53a984a743a7a9b695b6b5a6738691a5a365a17481939853a65370626370713085baa3b873b8a8b7a6b786b7a4b7b576b376917475a36083756363707130)) = box27696_7_gram14_run0 := by decide +kernel

private def box27696_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram14_run0.bind (run row27696Orientation.signs 12 0x7195917575947194917497545493756354816370713085ba))).map Grid.toRows)
private def box27696_7_gram14_run32 : Option (Grid 12) := box27696_7_gram14_run32Rows.map Grid.ofRows
private theorem box27696_7_gram14_run32_eq : (box27696_7_gram14_run0.bind (run row27696Orientation.signs 12 0x7195917575947194917497545493756354816370713085ba)) = box27696_7_gram14_run32 := by decide +kernel

private theorem box27696_7_gram14_run : box27696_7_gram13_left.bind (run row27696Orientation.signs 44 0x7195917575947194917497545493756354816370713085ba75ba53a984a743a7a9b695b6b5a6738691a5a365a17481939853a65370626370713085baa3b873b8a8b7a6b786b7a4b7b576b376917475a36083756363707130) = box27696_7_gram14_run32 :=
  run_from_eq row27696Orientation.signs 32 12 0x7195917575947194917497545493756354816370713085ba75ba53a984a743a7a9b695b6b5a6738691a5a365a17481939853a65370626370713085baa3b873b8a8b7a6b786b7a4b7b576b376917475a36083756363707130 box27696_7_gram14_run0_eq (box27696_7_gram14_run32_eq)

def box27696_7_gram14 : Tree 12 := .close 44 0x7195917575947194917497545493756354816370713085ba75ba53a984a743a7a9b695b6b5a6738691a5a365a17481939853a65370626370713085baa3b873b8a8b7a6b786b7a4b7b576b376917475a36083756363707130
private theorem box27696_7_gram14_checked : box27696_7_gram14.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box27696_7_gram14_run (by decide +kernel)

private def box27696_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram13_right.bind (run row27696Orientation.signs 17 0x7196917661a57194a174917461749173713073b8a6b7a4b7649797b6b37663709740))).map Grid.toRows)
private def box27696_7_gram15_run0 : Option (Grid 12) := box27696_7_gram15_run0Rows.map Grid.ofRows
private theorem box27696_7_gram15_run0_eq : (box27696_7_gram13_right.bind (run row27696Orientation.signs 17 0x7196917661a57194a174917461749173713073b8a6b7a4b7649797b6b37663709740)) = box27696_7_gram15_run0 := by decide +kernel

private theorem box27696_7_gram15_run : box27696_7_gram13_right.bind (run row27696Orientation.signs 17 0x7196917661a57194a174917461749173713073b8a6b7a4b7649797b6b37663709740) = box27696_7_gram15_run0 :=
  box27696_7_gram15_run0_eq

def box27696_7_gram15 : Tree 12 := .close 17 0x7196917661a57194a174917461749173713073b8a6b7a4b7649797b6b37663709740
private theorem box27696_7_gram15_checked : box27696_7_gram15.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box27696_7_gram15_run (by decide +kernel)

def box27696_7_gram13 : Tree 12 := .split 23 0x7062608363707386706260836370706260838072607282b773867094a4b282baa3b886b742b7a68797b6b376b276 7 11 (-78781701108022) box27696_7_gram14 box27696_7_gram15
private theorem box27696_7_gram13_checked : box27696_7_gram13.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box27696_7_gram13_run box27696_7_gram13_left_eq box27696_7_gram13_right_eq box27696_7_gram14_checked box27696_7_gram15_checked

private def box27696_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram12_right.bind (run row27696Orientation.signs 32 0x706243919031403143a791a5a17491748193608371624391809121303210a3b8a4b791a591748193a1b2b3a2b1927162a49021309276a073a072706297406083706280913210a3b891a5a09591746083a1b2b3a271628091a05150212130321091a5b1749174a1b271622130321052a9a2873276b17471622130321082b77386718692763276738561857094b18485639853213085ba75ba82ba86b797b6b576b2763276b176))).map Grid.toRows)
private def box27696_7_gram16_run0 : Option (Grid 12) := box27696_7_gram16_run0Rows.map Grid.ofRows
private theorem box27696_7_gram16_run0_eq : (box27696_7_gram12_right.bind (run row27696Orientation.signs 32 0x706243919031403143a791a5a17491748193608371624391809121303210a3b8a4b791a591748193a1b2b3a2b1927162a49021309276a073a072706297406083706280913210a3b891a5a09591746083a1b2b3a271628091a05150212130321091a5b1749174a1b271622130321052a9a2873276b17471622130321082b77386718692763276738561857094b18485639853213085ba75ba82ba86b797b6b576b2763276b176)) = box27696_7_gram16_run0 := by decide +kernel

private def box27696_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram16_run0.bind (run row27696Orientation.signs 32 0x706243919031403143a791a5a17491748193608371624391809121303210a3b8a4b791a591748193a1b2b3a2b1927162a49021309276a073a072706297406083706280913210a3b891a5a09591746083a1b2b3a271628091a05150212130321091a5b1749174))).map Grid.toRows)
private def box27696_7_gram16_run32 : Option (Grid 12) := box27696_7_gram16_run32Rows.map Grid.ofRows
private theorem box27696_7_gram16_run32_eq : (box27696_7_gram16_run0.bind (run row27696Orientation.signs 32 0x706243919031403143a791a5a17491748193608371624391809121303210a3b8a4b791a591748193a1b2b3a2b1927162a49021309276a073a072706297406083706280913210a3b891a5a09591746083a1b2b3a271628091a05150212130321091a5b1749174)) = box27696_7_gram16_run32 := by decide +kernel

private def box27696_7_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram16_run32.bind (run row27696Orientation.signs 19 0x706243919031403143a791a5a17491748193608371624391809121303210a3b8a4b791a59174))).map Grid.toRows)
private def box27696_7_gram16_run64 : Option (Grid 12) := box27696_7_gram16_run64Rows.map Grid.ofRows
private theorem box27696_7_gram16_run64_eq : (box27696_7_gram16_run32.bind (run row27696Orientation.signs 19 0x706243919031403143a791a5a17491748193608371624391809121303210a3b8a4b791a59174)) = box27696_7_gram16_run64 := by decide +kernel

private theorem box27696_7_gram16_run : box27696_7_gram12_right.bind (run row27696Orientation.signs 83 0x706243919031403143a791a5a17491748193608371624391809121303210a3b8a4b791a591748193a1b2b3a2b1927162a49021309276a073a072706297406083706280913210a3b891a5a09591746083a1b2b3a271628091a05150212130321091a5b1749174a1b271622130321052a9a2873276b17471622130321082b77386718692763276738561857094b18485639853213085ba75ba82ba86b797b6b576b2763276b176) = box27696_7_gram16_run64 :=
  run_from_eq row27696Orientation.signs 32 51 0x706243919031403143a791a5a17491748193608371624391809121303210a3b8a4b791a591748193a1b2b3a2b1927162a49021309276a073a072706297406083706280913210a3b891a5a09591746083a1b2b3a271628091a05150212130321091a5b1749174a1b271622130321052a9a2873276b17471622130321082b77386718692763276738561857094b18485639853213085ba75ba82ba86b797b6b576b2763276b176 box27696_7_gram16_run0_eq (run_from_eq row27696Orientation.signs 32 19 0x706243919031403143a791a5a17491748193608371624391809121303210a3b8a4b791a591748193a1b2b3a2b1927162a49021309276a073a072706297406083706280913210a3b891a5a09591746083a1b2b3a271628091a05150212130321091a5b1749174 box27696_7_gram16_run32_eq (box27696_7_gram16_run64_eq))

private def box27696_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram16_run64 0 0 7 11 (-78781701108022) false).map Grid.toRows)
private def box27696_7_gram16_left : Option (Grid 12) := box27696_7_gram16_leftRows.map Grid.ofRows
private theorem box27696_7_gram16_left_eq : splitChild? row27696Orientation.signs box27696_7_gram16_run64 0 0 7 11 (-78781701108022) false = box27696_7_gram16_left := by decide +kernel

private def box27696_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram16_run64 0 0 7 11 (-78781701108022) true).map Grid.toRows)
private def box27696_7_gram16_right : Option (Grid 12) := box27696_7_gram16_rightRows.map Grid.ofRows
private theorem box27696_7_gram16_right_eq : splitChild? row27696Orientation.signs box27696_7_gram16_run64 0 0 7 11 (-78781701108022) true = box27696_7_gram16_right := by decide +kernel

private def box27696_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram16_left.bind (run row27696Orientation.signs 32 0x321032a921b7b187b296b196927661a5a395a195719571949174a19381939853a9b27162957192a097402130321032a9927691a561a5a395a09571947094a1749174a193a653a9b2716270629031403192a09740213032a9a3b8a6b743a7a687a287927691a5a395a09561856083a9b2b3a270628051974085ba75ba50a9a3b8a8b786b7a4b7a2b782b7b576b276927670946083809140319740))).map Grid.toRows)
private def box27696_7_gram17_run0 : Option (Grid 12) := box27696_7_gram17_run0Rows.map Grid.ofRows
private theorem box27696_7_gram17_run0_eq : (box27696_7_gram16_left.bind (run row27696Orientation.signs 32 0x321032a921b7b187b296b196927661a5a395a195719571949174a19381939853a9b27162957192a097402130321032a9927691a561a5a395a09571947094a1749174a193a653a9b2716270629031403192a09740213032a9a3b8a6b743a7a687a287927691a5a395a09561856083a9b2b3a270628051974085ba75ba50a9a3b8a8b786b7a4b7a2b782b7b576b276927670946083809140319740)) = box27696_7_gram17_run0 := by decide +kernel

private def box27696_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram17_run0.bind (run row27696Orientation.signs 32 0x321032a921b7b187b296b196927661a5a395a195719571949174a19381939853a9b27162957192a097402130321032a9927691a561a5a395a09571947094a1749174a193a653a9b2716270629031403192a09740213032a9a3b8))).map Grid.toRows)
private def box27696_7_gram17_run32 : Option (Grid 12) := box27696_7_gram17_run32Rows.map Grid.ofRows
private theorem box27696_7_gram17_run32_eq : (box27696_7_gram17_run0.bind (run row27696Orientation.signs 32 0x321032a921b7b187b296b196927661a5a395a195719571949174a19381939853a9b27162957192a097402130321032a9927691a561a5a395a09571947094a1749174a193a653a9b2716270629031403192a09740213032a9a3b8)) = box27696_7_gram17_run32 := by decide +kernel

private def box27696_7_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram17_run32.bind (run row27696Orientation.signs 13 0x321032a921b7b187b296b196927661a5a395a195719571949174))).map Grid.toRows)
private def box27696_7_gram17_run64 : Option (Grid 12) := box27696_7_gram17_run64Rows.map Grid.ofRows
private theorem box27696_7_gram17_run64_eq : (box27696_7_gram17_run32.bind (run row27696Orientation.signs 13 0x321032a921b7b187b296b196927661a5a395a195719571949174)) = box27696_7_gram17_run64 := by decide +kernel

private theorem box27696_7_gram17_run : box27696_7_gram16_left.bind (run row27696Orientation.signs 77 0x321032a921b7b187b296b196927661a5a395a195719571949174a19381939853a9b27162957192a097402130321032a9927691a561a5a395a09571947094a1749174a193a653a9b2716270629031403192a09740213032a9a3b8a6b743a7a687a287927691a5a395a09561856083a9b2b3a270628051974085ba75ba50a9a3b8a8b786b7a4b7a2b782b7b576b276927670946083809140319740) = box27696_7_gram17_run64 :=
  run_from_eq row27696Orientation.signs 32 45 0x321032a921b7b187b296b196927661a5a395a195719571949174a19381939853a9b27162957192a097402130321032a9927691a561a5a395a09571947094a1749174a193a653a9b2716270629031403192a09740213032a9a3b8a6b743a7a687a287927691a5a395a09561856083a9b2b3a270628051974085ba75ba50a9a3b8a8b786b7a4b7a2b782b7b576b276927670946083809140319740 box27696_7_gram17_run0_eq (run_from_eq row27696Orientation.signs 32 13 0x321032a921b7b187b296b196927661a5a395a195719571949174a19381939853a9b27162957192a097402130321032a9927691a561a5a395a09571947094a1749174a193a653a9b2716270629031403192a09740213032a9a3b8 box27696_7_gram17_run32_eq (box27696_7_gram17_run64_eq))

def box27696_7_gram17 : Tree 12 := .close 77 0x321032a921b7b187b296b196927661a5a395a195719571949174a19381939853a9b27162957192a097402130321032a9927691a561a5a395a09571947094a1749174a193a653a9b2716270629031403192a09740213032a9a3b8a6b743a7a687a287927691a5a395a09561856083a9b2b3a270628051974085ba75ba50a9a3b8a8b786b7a4b7a2b782b7b576b276927670946083809140319740
private theorem box27696_7_gram17_checked : box27696_7_gram17.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box27696_7_gram17_run (by decide +kernel)

private def box27696_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram16_right.bind (run row27696Orientation.signs 8 0x71957194917475a39740a3b8a8b797b6))).map Grid.toRows)
private def box27696_7_gram18_run0 : Option (Grid 12) := box27696_7_gram18_run0Rows.map Grid.ofRows
private theorem box27696_7_gram18_run0_eq : (box27696_7_gram16_right.bind (run row27696Orientation.signs 8 0x71957194917475a39740a3b8a8b797b6)) = box27696_7_gram18_run0 := by decide +kernel

private theorem box27696_7_gram18_run : box27696_7_gram16_right.bind (run row27696Orientation.signs 8 0x71957194917475a39740a3b8a8b797b6) = box27696_7_gram18_run0 :=
  box27696_7_gram18_run0_eq

def box27696_7_gram18 : Tree 12 := .close 8 0x71957194917475a39740a3b8a8b797b6
private theorem box27696_7_gram18_checked : box27696_7_gram18.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box27696_7_gram18_run (by decide +kernel)

def box27696_7_gram16 : Tree 12 := .split 83 0x706243919031403143a791a5a17491748193608371624391809121303210a3b8a4b791a591748193a1b2b3a2b1927162a49021309276a073a072706297406083706280913210a3b891a5a09591746083a1b2b3a271628091a05150212130321091a5b1749174a1b271622130321052a9a2873276b17471622130321082b77386718692763276738561857094b18485639853213085ba75ba82ba86b797b6b576b2763276b176 7 11 (-78781701108022) box27696_7_gram17 box27696_7_gram18
private theorem box27696_7_gram16_checked : box27696_7_gram16.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box27696_7_gram16_run box27696_7_gram16_left_eq box27696_7_gram16_right_eq box27696_7_gram17_checked box27696_7_gram18_checked

def box27696_7_gram12 : Tree 12 := .split 4 0xa395a3b8a8b7b365 6 7 (79895006785716) box27696_7_gram13 box27696_7_gram16
private theorem box27696_7_gram12_checked : box27696_7_gram12.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box27696_7_gram12_run box27696_7_gram12_left_eq box27696_7_gram12_right_eq box27696_7_gram13_checked box27696_7_gram16_checked

def box27696_7_gram8 : Tree 12 := .split 1 0xb576 7 11 (-90091834450008) box27696_7_gram9 box27696_7_gram12
private theorem box27696_7_gram8_checked : box27696_7_gram8.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27696_7_gram8_run box27696_7_gram8_left_eq box27696_7_gram8_right_eq box27696_7_gram9_checked box27696_7_gram12_checked

def box27696_7_gram4 : Tree 12 := .split 1 0xa8b7 6 7 (60673682656508) box27696_7_gram5 box27696_7_gram8
private theorem box27696_7_gram4_checked : box27696_7_gram4.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box27696_7_gram4_run box27696_7_gram4_left_eq box27696_7_gram4_right_eq box27696_7_gram5_checked box27696_7_gram8_checked

private def box27696_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram3_right.bind (run row27696Orientation.signs 5 0xa8b7b7a8a8b7b7a8a8b7))).map Grid.toRows)
private def box27696_7_gram19_run0 : Option (Grid 12) := box27696_7_gram19_run0Rows.map Grid.ofRows
private theorem box27696_7_gram19_run0_eq : (box27696_7_gram3_right.bind (run row27696Orientation.signs 5 0xa8b7b7a8a8b7b7a8a8b7)) = box27696_7_gram19_run0 := by decide +kernel

private theorem box27696_7_gram19_run : box27696_7_gram3_right.bind (run row27696Orientation.signs 5 0xa8b7b7a8a8b7b7a8a8b7) = box27696_7_gram19_run0 :=
  box27696_7_gram19_run0_eq

def box27696_7_gram19 : Tree 12 := .close 5 0xa8b7b7a8a8b7b7a8a8b7
private theorem box27696_7_gram19_checked : box27696_7_gram19.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box27696_7_gram19_run (by decide +kernel)

def box27696_7_gram3 : Tree 12 := .split 1 0x7386 7 11 (-67471567766036) box27696_7_gram4 box27696_7_gram19
private theorem box27696_7_gram3_checked : box27696_7_gram3.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box27696_7_gram3_run box27696_7_gram3_left_eq box27696_7_gram3_right_eq box27696_7_gram4_checked box27696_7_gram19_checked

private def box27696_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram2_right.bind (run row27696Orientation.signs 8 0xb365b593b365b593b3657186b576a672))).map Grid.toRows)
private def box27696_7_gram20_run0 : Option (Grid 12) := box27696_7_gram20_run0Rows.map Grid.ofRows
private theorem box27696_7_gram20_run0_eq : (box27696_7_gram2_right.bind (run row27696Orientation.signs 8 0xb365b593b365b593b3657186b576a672)) = box27696_7_gram20_run0 := by decide +kernel

private theorem box27696_7_gram20_run : box27696_7_gram2_right.bind (run row27696Orientation.signs 8 0xb365b593b365b593b3657186b576a672) = box27696_7_gram20_run0 :=
  box27696_7_gram20_run0_eq

private def box27696_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram20_run0 0 0 7 11 (-67471567766036) false).map Grid.toRows)
private def box27696_7_gram20_left : Option (Grid 12) := box27696_7_gram20_leftRows.map Grid.ofRows
private theorem box27696_7_gram20_left_eq : splitChild? row27696Orientation.signs box27696_7_gram20_run0 0 0 7 11 (-67471567766036) false = box27696_7_gram20_left := by decide +kernel

private def box27696_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram20_run0 0 0 7 11 (-67471567766036) true).map Grid.toRows)
private def box27696_7_gram20_right : Option (Grid 12) := box27696_7_gram20_rightRows.map Grid.ofRows
private theorem box27696_7_gram20_right_eq : splitChild? row27696Orientation.signs box27696_7_gram20_run0 0 0 7 11 (-67471567766036) true = box27696_7_gram20_right := by decide +kernel

private def box27696_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram20_left.bind (run row27696Orientation.signs 10 0x73b86185b365a36585baa3b8a8b7b576b365b593))).map Grid.toRows)
private def box27696_7_gram21_run0 : Option (Grid 12) := box27696_7_gram21_run0Rows.map Grid.ofRows
private theorem box27696_7_gram21_run0_eq : (box27696_7_gram20_left.bind (run row27696Orientation.signs 10 0x73b86185b365a36585baa3b8a8b7b576b365b593)) = box27696_7_gram21_run0 := by decide +kernel

private theorem box27696_7_gram21_run : box27696_7_gram20_left.bind (run row27696Orientation.signs 10 0x73b86185b365a36585baa3b8a8b7b576b365b593) = box27696_7_gram21_run0 :=
  box27696_7_gram21_run0_eq

private def box27696_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram21_run0 0 0 6 7 (133016878627915) false).map Grid.toRows)
private def box27696_7_gram21_left : Option (Grid 12) := box27696_7_gram21_leftRows.map Grid.ofRows
private theorem box27696_7_gram21_left_eq : splitChild? row27696Orientation.signs box27696_7_gram21_run0 0 0 6 7 (133016878627915) false = box27696_7_gram21_left := by decide +kernel

private def box27696_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram21_run0 0 0 6 7 (133016878627915) true).map Grid.toRows)
private def box27696_7_gram21_right : Option (Grid 12) := box27696_7_gram21_rightRows.map Grid.ofRows
private theorem box27696_7_gram21_right_eq : splitChild? row27696Orientation.signs box27696_7_gram21_run0 0 0 6 7 (133016878627915) true = box27696_7_gram21_right := by decide +kernel

private def box27696_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram21_left.bind (run row27696Orientation.signs 16 0x3210716221303210b1762130321021303210a395213075ba97b695b6b5763276))).map Grid.toRows)
private def box27696_7_gram22_run0 : Option (Grid 12) := box27696_7_gram22_run0Rows.map Grid.ofRows
private theorem box27696_7_gram22_run0_eq : (box27696_7_gram21_left.bind (run row27696Orientation.signs 16 0x3210716221303210b1762130321021303210a395213075ba97b695b6b5763276)) = box27696_7_gram22_run0 := by decide +kernel

private theorem box27696_7_gram22_run : box27696_7_gram21_left.bind (run row27696Orientation.signs 16 0x3210716221303210b1762130321021303210a395213075ba97b695b6b5763276) = box27696_7_gram22_run0 :=
  box27696_7_gram22_run0_eq

private def box27696_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram22_run0 0 0 7 11 (-90091834450008) false).map Grid.toRows)
private def box27696_7_gram22_left : Option (Grid 12) := box27696_7_gram22_leftRows.map Grid.ofRows
private theorem box27696_7_gram22_left_eq : splitChild? row27696Orientation.signs box27696_7_gram22_run0 0 0 7 11 (-90091834450008) false = box27696_7_gram22_left := by decide +kernel

private def box27696_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram22_run0 0 0 7 11 (-90091834450008) true).map Grid.toRows)
private def box27696_7_gram22_right : Option (Grid 12) := box27696_7_gram22_rightRows.map Grid.ofRows
private theorem box27696_7_gram22_right_eq : splitChild? row27696Orientation.signs box27696_7_gram22_run0 0 0 7 11 (-90091834450008) true = box27696_7_gram22_right := by decide +kernel

private def box27696_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram22_left.bind (run row27696Orientation.signs 27 0x7195719491749173975371625321213032a973b8b3a7a38692765276a395739561859753735185ba75ba52baa8b7a6b797b695b6b576))).map Grid.toRows)
private def box27696_7_gram23_run0 : Option (Grid 12) := box27696_7_gram23_run0Rows.map Grid.ofRows
private theorem box27696_7_gram23_run0_eq : (box27696_7_gram22_left.bind (run row27696Orientation.signs 27 0x7195719491749173975371625321213032a973b8b3a7a38692765276a395739561859753735185ba75ba52baa8b7a6b797b695b6b576)) = box27696_7_gram23_run0 := by decide +kernel

private theorem box27696_7_gram23_run : box27696_7_gram22_left.bind (run row27696Orientation.signs 27 0x7195719491749173975371625321213032a973b8b3a7a38692765276a395739561859753735185ba75ba52baa8b7a6b797b695b6b576) = box27696_7_gram23_run0 :=
  box27696_7_gram23_run0_eq

def box27696_7_gram23 : Tree 12 := .close 27 0x7195719491749173975371625321213032a973b8b3a7a38692765276a395739561859753735185ba75ba52baa8b7a6b797b695b6b576
private theorem box27696_7_gram23_checked : box27696_7_gram23.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box27696_7_gram23_run (by decide +kernel)

private def box27696_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram22_right.bind (run row27696Orientation.signs 32 0x71957194917495739173976397536372716273517531762197402130321063b932b96187b2967186927692a3976271627062867160314031b32197402130321032b9a3b8b1876187b396b296718692764395b17492a3637297627162706286715471603197402130321032a9a3b861879276b36592a3637271627062435197402130321032a9a3b8a28792766185b365608385636372706254718051603197402130321082b7327661855073856363727162706282616031213032767385618585baa8b7))).map Grid.toRows)
private def box27696_7_gram24_run0 : Option (Grid 12) := box27696_7_gram24_run0Rows.map Grid.ofRows
private theorem box27696_7_gram24_run0_eq : (box27696_7_gram22_right.bind (run row27696Orientation.signs 32 0x71957194917495739173976397536372716273517531762197402130321063b932b96187b2967186927692a3976271627062867160314031b32197402130321032b9a3b8b1876187b396b296718692764395b17492a3637297627162706286715471603197402130321032a9a3b861879276b36592a3637271627062435197402130321032a9a3b8a28792766185b365608385636372706254718051603197402130321082b7327661855073856363727162706282616031213032767385618585baa8b7)) = box27696_7_gram24_run0 := by decide +kernel

private def box27696_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram24_run0.bind (run row27696Orientation.signs 32 0x71957194917495739173976397536372716273517531762197402130321063b932b96187b2967186927692a3976271627062867160314031b32197402130321032b9a3b8b1876187b396b296718692764395b17492a3637297627162706286715471603197402130321032a9a3b861879276b36592a36372716270624351974021303210))).map Grid.toRows)
private def box27696_7_gram24_run32 : Option (Grid 12) := box27696_7_gram24_run32Rows.map Grid.ofRows
private theorem box27696_7_gram24_run32_eq : (box27696_7_gram24_run0.bind (run row27696Orientation.signs 32 0x71957194917495739173976397536372716273517531762197402130321063b932b96187b2967186927692a3976271627062867160314031b32197402130321032b9a3b8b1876187b396b296718692764395b17492a3637297627162706286715471603197402130321032a9a3b861879276b36592a36372716270624351974021303210)) = box27696_7_gram24_run32 := by decide +kernel

private def box27696_7_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram24_run32.bind (run row27696Orientation.signs 32 0x71957194917495739173976397536372716273517531762197402130321063b932b96187b2967186927692a3976271627062867160314031b32197402130321032b9a3b8))).map Grid.toRows)
private def box27696_7_gram24_run64 : Option (Grid 12) := box27696_7_gram24_run64Rows.map Grid.ofRows
private theorem box27696_7_gram24_run64_eq : (box27696_7_gram24_run32.bind (run row27696Orientation.signs 32 0x71957194917495739173976397536372716273517531762197402130321063b932b96187b2967186927692a3976271627062867160314031b32197402130321032b9a3b8)) = box27696_7_gram24_run64 := by decide +kernel

private def box27696_7_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram24_run64.bind (run row27696Orientation.signs 2 0x71957194))).map Grid.toRows)
private def box27696_7_gram24_run96 : Option (Grid 12) := box27696_7_gram24_run96Rows.map Grid.ofRows
private theorem box27696_7_gram24_run96_eq : (box27696_7_gram24_run64.bind (run row27696Orientation.signs 2 0x71957194)) = box27696_7_gram24_run96 := by decide +kernel

private theorem box27696_7_gram24_run : box27696_7_gram22_right.bind (run row27696Orientation.signs 98 0x71957194917495739173976397536372716273517531762197402130321063b932b96187b2967186927692a3976271627062867160314031b32197402130321032b9a3b8b1876187b396b296718692764395b17492a3637297627162706286715471603197402130321032a9a3b861879276b36592a3637271627062435197402130321032a9a3b8a28792766185b365608385636372706254718051603197402130321082b7327661855073856363727162706282616031213032767385618585baa8b7) = box27696_7_gram24_run96 :=
  run_from_eq row27696Orientation.signs 32 66 0x71957194917495739173976397536372716273517531762197402130321063b932b96187b2967186927692a3976271627062867160314031b32197402130321032b9a3b8b1876187b396b296718692764395b17492a3637297627162706286715471603197402130321032a9a3b861879276b36592a3637271627062435197402130321032a9a3b8a28792766185b365608385636372706254718051603197402130321082b7327661855073856363727162706282616031213032767385618585baa8b7 box27696_7_gram24_run0_eq (run_from_eq row27696Orientation.signs 32 34 0x71957194917495739173976397536372716273517531762197402130321063b932b96187b2967186927692a3976271627062867160314031b32197402130321032b9a3b8b1876187b396b296718692764395b17492a3637297627162706286715471603197402130321032a9a3b861879276b36592a36372716270624351974021303210 box27696_7_gram24_run32_eq (run_from_eq row27696Orientation.signs 32 2 0x71957194917495739173976397536372716273517531762197402130321063b932b96187b2967186927692a3976271627062867160314031b32197402130321032b9a3b8 box27696_7_gram24_run64_eq (box27696_7_gram24_run96_eq)))

def box27696_7_gram24 : Tree 12 := .close 98 0x71957194917495739173976397536372716273517531762197402130321063b932b96187b2967186927692a3976271627062867160314031b32197402130321032b9a3b8b1876187b396b296718692764395b17492a3637297627162706286715471603197402130321032a9a3b861879276b36592a3637271627062435197402130321032a9a3b8a28792766185b365608385636372706254718051603197402130321082b7327661855073856363727162706282616031213032767385618585baa8b7
private theorem box27696_7_gram24_checked : box27696_7_gram24.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box27696_7_gram24_run (by decide +kernel)

def box27696_7_gram22 : Tree 12 := .split 16 0x3210716221303210b1762130321021303210a395213075ba97b695b6b5763276 7 11 (-90091834450008) box27696_7_gram23 box27696_7_gram24
private theorem box27696_7_gram22_checked : box27696_7_gram22.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box27696_7_gram22_run box27696_7_gram22_left_eq box27696_7_gram22_right_eq box27696_7_gram23_checked box27696_7_gram24_checked

private def box27696_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram21_right.bind (run row27696Orientation.signs 1 0xb576))).map Grid.toRows)
private def box27696_7_gram25_run0 : Option (Grid 12) := box27696_7_gram25_run0Rows.map Grid.ofRows
private theorem box27696_7_gram25_run0_eq : (box27696_7_gram21_right.bind (run row27696Orientation.signs 1 0xb576)) = box27696_7_gram25_run0 := by decide +kernel

private theorem box27696_7_gram25_run : box27696_7_gram21_right.bind (run row27696Orientation.signs 1 0xb576) = box27696_7_gram25_run0 :=
  box27696_7_gram25_run0_eq

def box27696_7_gram25 : Tree 12 := .close 1 0xb576
private theorem box27696_7_gram25_checked : box27696_7_gram25.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box27696_7_gram25_run (by decide +kernel)

def box27696_7_gram21 : Tree 12 := .split 10 0x73b86185b365a36585baa3b8a8b7b576b365b593 6 7 (133016878627915) box27696_7_gram22 box27696_7_gram25
private theorem box27696_7_gram21_checked : box27696_7_gram21.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box27696_7_gram21_run box27696_7_gram21_left_eq box27696_7_gram21_right_eq box27696_7_gram22_checked box27696_7_gram25_checked

private def box27696_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram20_right.bind (run row27696Orientation.signs 5 0xa8b7b7a8a8b7b7a8a8b7))).map Grid.toRows)
private def box27696_7_gram26_run0 : Option (Grid 12) := box27696_7_gram26_run0Rows.map Grid.ofRows
private theorem box27696_7_gram26_run0_eq : (box27696_7_gram20_right.bind (run row27696Orientation.signs 5 0xa8b7b7a8a8b7b7a8a8b7)) = box27696_7_gram26_run0 := by decide +kernel

private theorem box27696_7_gram26_run : box27696_7_gram20_right.bind (run row27696Orientation.signs 5 0xa8b7b7a8a8b7b7a8a8b7) = box27696_7_gram26_run0 :=
  box27696_7_gram26_run0_eq

def box27696_7_gram26 : Tree 12 := .close 5 0xa8b7b7a8a8b7b7a8a8b7
private theorem box27696_7_gram26_checked : box27696_7_gram26.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box27696_7_gram26_run (by decide +kernel)

def box27696_7_gram20 : Tree 12 := .split 8 0xb365b593b365b593b3657186b576a672 7 11 (-67471567766036) box27696_7_gram21 box27696_7_gram26
private theorem box27696_7_gram20_checked : box27696_7_gram20.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27696_7_gram20_run box27696_7_gram20_left_eq box27696_7_gram20_right_eq box27696_7_gram21_checked box27696_7_gram26_checked

def box27696_7_gram2 : Tree 12 := .split 0 0x0 6 7 (99116330914925) box27696_7_gram3 box27696_7_gram20
theorem box27696_7_gram2_checked : box27696_7_gram2.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27696_7_gram2_run box27696_7_gram2_left_eq box27696_7_gram2_right_eq box27696_7_gram3_checked box27696_7_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
