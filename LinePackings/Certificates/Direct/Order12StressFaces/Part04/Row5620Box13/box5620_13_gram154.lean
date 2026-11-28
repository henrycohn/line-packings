module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.Bounds

/-! # Gram checks for row 5620 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_13_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram106_right.bind (run row5620Orientation.signs 6 0x93767693a397937676939073))).map Grid.toRows)
private def box5620_13_gram154_run0 : Option (Grid 12) := box5620_13_gram154_run0Rows.map Grid.ofRows
private theorem box5620_13_gram154_run0_eq : (box5620_13_gram106_right.bind (run row5620Orientation.signs 6 0x93767693a397937676939073)) = box5620_13_gram154_run0 := by decide +kernel

private theorem box5620_13_gram154_run : box5620_13_gram106_right.bind (run row5620Orientation.signs 6 0x93767693a397937676939073) = box5620_13_gram154_run0 :=
  box5620_13_gram154_run0_eq

private def box5620_13_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram154_run0 0 0 1 9 (68294863281353) false).map Grid.toRows)
private def box5620_13_gram154_left : Option (Grid 12) := box5620_13_gram154_leftRows.map Grid.ofRows
private theorem box5620_13_gram154_left_eq : splitChild? row5620Orientation.signs box5620_13_gram154_run0 0 0 1 9 (68294863281353) false = box5620_13_gram154_left := by decide +kernel

private def box5620_13_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram154_run0 0 0 1 9 (68294863281353) true).map Grid.toRows)
private def box5620_13_gram154_right : Option (Grid 12) := box5620_13_gram154_rightRows.map Grid.ofRows
private theorem box5620_13_gram154_right_eq : splitChild? row5620Orientation.signs box5620_13_gram154_run0 0 0 1 9 (68294863281353) true = box5620_13_gram154_right := by decide +kernel

private def box5620_13_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram154_left.bind (run row5620Orientation.signs 2 0xa1737196))).map Grid.toRows)
private def box5620_13_gram155_run0 : Option (Grid 12) := box5620_13_gram155_run0Rows.map Grid.ofRows
private theorem box5620_13_gram155_run0_eq : (box5620_13_gram154_left.bind (run row5620Orientation.signs 2 0xa1737196)) = box5620_13_gram155_run0 := by decide +kernel

private theorem box5620_13_gram155_run : box5620_13_gram154_left.bind (run row5620Orientation.signs 2 0xa1737196) = box5620_13_gram155_run0 :=
  box5620_13_gram155_run0_eq

private def box5620_13_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram155_run0 0 0 3 9 (-162881097871215) false).map Grid.toRows)
private def box5620_13_gram155_left : Option (Grid 12) := box5620_13_gram155_leftRows.map Grid.ofRows
private theorem box5620_13_gram155_left_eq : splitChild? row5620Orientation.signs box5620_13_gram155_run0 0 0 3 9 (-162881097871215) false = box5620_13_gram155_left := by decide +kernel

private def box5620_13_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram155_run0 0 0 3 9 (-162881097871215) true).map Grid.toRows)
private def box5620_13_gram155_right : Option (Grid 12) := box5620_13_gram155_rightRows.map Grid.ofRows
private theorem box5620_13_gram155_right_eq : splitChild? row5620Orientation.signs box5620_13_gram155_run0 0 0 3 9 (-162881097871215) true = box5620_13_gram155_right := by decide +kernel

private def box5620_13_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram155_left.bind (run row5620Orientation.signs 8 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a097609790767693709397635062a091931065a7a6976097907676936093907397639063))).map Grid.toRows)
private def box5620_13_gram156_run0 : Option (Grid 12) := box5620_13_gram156_run0Rows.map Grid.ofRows
private theorem box5620_13_gram156_run0_eq : (box5620_13_gram155_left.bind (run row5620Orientation.signs 8 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a097609790767693709397635062a091931065a7a6976097907676936093907397639063)) = box5620_13_gram156_run0 := by decide +kernel

private def box5620_13_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram156_run0.bind (run row5620Orientation.signs 8 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a097609790767693709397635062a091931065a7))).map Grid.toRows)
private def box5620_13_gram156_run8 : Option (Grid 12) := box5620_13_gram156_run8Rows.map Grid.ofRows
private theorem box5620_13_gram156_run8_eq : (box5620_13_gram156_run0.bind (run row5620Orientation.signs 8 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a097609790767693709397635062a091931065a7)) = box5620_13_gram156_run8 := by decide +kernel

private def box5620_13_gram156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram156_run8.bind (run row5620Orientation.signs 8 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a0976097))).map Grid.toRows)
private def box5620_13_gram156_run16 : Option (Grid 12) := box5620_13_gram156_run16Rows.map Grid.ofRows
private theorem box5620_13_gram156_run16_eq : (box5620_13_gram156_run8.bind (run row5620Orientation.signs 8 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a0976097)) = box5620_13_gram156_run16 := by decide +kernel

private def box5620_13_gram156_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram156_run16.bind (run row5620Orientation.signs 8 0x975295a075a075907290a09750979076769370935092))).map Grid.toRows)
private def box5620_13_gram156_run24 : Option (Grid 12) := box5620_13_gram156_run24Rows.map Grid.ofRows
private theorem box5620_13_gram156_run24_eq : (box5620_13_gram156_run16.bind (run row5620Orientation.signs 8 0x975295a075a075907290a09750979076769370935092)) = box5620_13_gram156_run24 := by decide +kernel

private def box5620_13_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram156_run24.bind (run row5620Orientation.signs 3 0x975295a075a0))).map Grid.toRows)
private def box5620_13_gram156_run32 : Option (Grid 12) := box5620_13_gram156_run32Rows.map Grid.ofRows
private theorem box5620_13_gram156_run32_eq : (box5620_13_gram156_run24.bind (run row5620Orientation.signs 3 0x975295a075a0)) = box5620_13_gram156_run32 := by decide +kernel

private theorem box5620_13_gram156_run : box5620_13_gram155_left.bind (run row5620Orientation.signs 35 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a097609790767693709397635062a091931065a7a6976097907676936093907397639063) = box5620_13_gram156_run32 :=
  run_from_eq row5620Orientation.signs 8 27 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a097609790767693709397635062a091931065a7a6976097907676936093907397639063 box5620_13_gram156_run0_eq (run_from_eq row5620Orientation.signs 8 19 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a097609790767693709397635062a091931065a7 box5620_13_gram156_run8_eq (run_from_eq row5620Orientation.signs 8 11 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a0976097 box5620_13_gram156_run16_eq (run_from_eq row5620Orientation.signs 8 3 0x975295a075a075907290a09750979076769370935092 box5620_13_gram156_run24_eq (box5620_13_gram156_run32_eq))))

def box5620_13_gram156 : Tree 12 := .close 35 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a097609790767693709397635062a091931065a7a6976097907676936093907397639063
private theorem box5620_13_gram156_checked : box5620_13_gram156.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram155_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram156_run (by decide +kernel)

private def box5620_13_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram155_right.bind (run row5620Orientation.signs 1 0x7693))).map Grid.toRows)
private def box5620_13_gram157_run0 : Option (Grid 12) := box5620_13_gram157_run0Rows.map Grid.ofRows
private theorem box5620_13_gram157_run0_eq : (box5620_13_gram155_right.bind (run row5620Orientation.signs 1 0x7693)) = box5620_13_gram157_run0 := by decide +kernel

private theorem box5620_13_gram157_run : box5620_13_gram155_right.bind (run row5620Orientation.signs 1 0x7693) = box5620_13_gram157_run0 :=
  box5620_13_gram157_run0_eq

private def box5620_13_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram157_run0 0 0 7 9 (-50342003818984) false).map Grid.toRows)
private def box5620_13_gram157_left : Option (Grid 12) := box5620_13_gram157_leftRows.map Grid.ofRows
private theorem box5620_13_gram157_left_eq : splitChild? row5620Orientation.signs box5620_13_gram157_run0 0 0 7 9 (-50342003818984) false = box5620_13_gram157_left := by decide +kernel

private def box5620_13_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram157_run0 0 0 7 9 (-50342003818984) true).map Grid.toRows)
private def box5620_13_gram157_right : Option (Grid 12) := box5620_13_gram157_rightRows.map Grid.ofRows
private theorem box5620_13_gram157_right_eq : splitChild? row5620Orientation.signs box5620_13_gram157_run0 0 0 7 9 (-50342003818984) true = box5620_13_gram157_right := by decide +kernel

private def box5620_13_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram157_left.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_13_gram158_run0 : Option (Grid 12) := box5620_13_gram158_run0Rows.map Grid.ofRows
private theorem box5620_13_gram158_run0_eq : (box5620_13_gram157_left.bind (run row5620Orientation.signs 1 0xa397)) = box5620_13_gram158_run0 := by decide +kernel

private theorem box5620_13_gram158_run : box5620_13_gram157_left.bind (run row5620Orientation.signs 1 0xa397) = box5620_13_gram158_run0 :=
  box5620_13_gram158_run0_eq

private def box5620_13_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram158_run0 0 0 1 9 (47988577691840) false).map Grid.toRows)
private def box5620_13_gram158_left : Option (Grid 12) := box5620_13_gram158_leftRows.map Grid.ofRows
private theorem box5620_13_gram158_left_eq : splitChild? row5620Orientation.signs box5620_13_gram158_run0 0 0 1 9 (47988577691840) false = box5620_13_gram158_left := by decide +kernel

private def box5620_13_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram158_run0 0 0 1 9 (47988577691840) true).map Grid.toRows)
private def box5620_13_gram158_right : Option (Grid 12) := box5620_13_gram158_rightRows.map Grid.ofRows
private theorem box5620_13_gram158_right_eq : splitChild? row5620Orientation.signs box5620_13_gram158_run0 0 0 1 9 (47988577691840) true = box5620_13_gram158_right := by decide +kernel

private def box5620_13_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram158_left.bind (run row5620Orientation.signs 8 0xa29595a2a291429192612190a1976197b3877196a29595a25062a29192617031219065a7a697a1976197879671969076a17360737691))).map Grid.toRows)
private def box5620_13_gram159_run0 : Option (Grid 12) := box5620_13_gram159_run0Rows.map Grid.ofRows
private theorem box5620_13_gram159_run0_eq : (box5620_13_gram158_left.bind (run row5620Orientation.signs 8 0xa29595a2a291429192612190a1976197b3877196a29595a25062a29192617031219065a7a697a1976197879671969076a17360737691)) = box5620_13_gram159_run0 := by decide +kernel

private def box5620_13_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram159_run0.bind (run row5620Orientation.signs 8 0xa29595a2a291429192612190a1976197b3877196a29595a25062a29192617031219065a7a697))).map Grid.toRows)
private def box5620_13_gram159_run8 : Option (Grid 12) := box5620_13_gram159_run8Rows.map Grid.ofRows
private theorem box5620_13_gram159_run8_eq : (box5620_13_gram159_run0.bind (run row5620Orientation.signs 8 0xa29595a2a291429192612190a1976197b3877196a29595a25062a29192617031219065a7a697)) = box5620_13_gram159_run8 := by decide +kernel

private def box5620_13_gram159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram159_run8.bind (run row5620Orientation.signs 8 0xa29595a2a291429192612190a1976197b3877196a295))).map Grid.toRows)
private def box5620_13_gram159_run16 : Option (Grid 12) := box5620_13_gram159_run16Rows.map Grid.ofRows
private theorem box5620_13_gram159_run16_eq : (box5620_13_gram159_run8.bind (run row5620Orientation.signs 8 0xa29595a2a291429192612190a1976197b3877196a295)) = box5620_13_gram159_run16 := by decide +kernel

private def box5620_13_gram159_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram159_run16.bind (run row5620Orientation.signs 3 0xa29595a2a291))).map Grid.toRows)
private def box5620_13_gram159_run24 : Option (Grid 12) := box5620_13_gram159_run24Rows.map Grid.ofRows
private theorem box5620_13_gram159_run24_eq : (box5620_13_gram159_run16.bind (run row5620Orientation.signs 3 0xa29595a2a291)) = box5620_13_gram159_run24 := by decide +kernel

private theorem box5620_13_gram159_run : box5620_13_gram158_left.bind (run row5620Orientation.signs 27 0xa29595a2a291429192612190a1976197b3877196a29595a25062a29192617031219065a7a697a1976197879671969076a17360737691) = box5620_13_gram159_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0xa29595a2a291429192612190a1976197b3877196a29595a25062a29192617031219065a7a697a1976197879671969076a17360737691 box5620_13_gram159_run0_eq (run_from_eq row5620Orientation.signs 8 11 0xa29595a2a291429192612190a1976197b3877196a29595a25062a29192617031219065a7a697 box5620_13_gram159_run8_eq (run_from_eq row5620Orientation.signs 8 3 0xa29595a2a291429192612190a1976197b3877196a295 box5620_13_gram159_run16_eq (box5620_13_gram159_run24_eq)))

private def box5620_13_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram159_run24 0 0 3 9 (-146361499643500) false).map Grid.toRows)
private def box5620_13_gram159_left : Option (Grid 12) := box5620_13_gram159_leftRows.map Grid.ofRows
private theorem box5620_13_gram159_left_eq : splitChild? row5620Orientation.signs box5620_13_gram159_run24 0 0 3 9 (-146361499643500) false = box5620_13_gram159_left := by decide +kernel

private def box5620_13_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram159_run24 0 0 3 9 (-146361499643500) true).map Grid.toRows)
private def box5620_13_gram159_right : Option (Grid 12) := box5620_13_gram159_rightRows.map Grid.ofRows
private theorem box5620_13_gram159_right_eq : splitChild? row5620Orientation.signs box5620_13_gram159_run24 0 0 3 9 (-146361499643500) true = box5620_13_gram159_right := by decide +kernel

private def box5620_13_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram159_left.bind (run row5620Orientation.signs 8 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a29772a5a29595a2b97275b9a29772a5a295b24395a2b97275903210a297b38772a5a29587b3b4834283b973b24395a2a29175907290429021903210b3878276a29587b3b4834283826395a2a2919261326140317290219060978396907390634391))).map Grid.toRows)
private def box5620_13_gram160_run0 : Option (Grid 12) := box5620_13_gram160_run0Rows.map Grid.ofRows
private theorem box5620_13_gram160_run0_eq : (box5620_13_gram159_left.bind (run row5620Orientation.signs 8 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a29772a5a29595a2b97275b9a29772a5a295b24395a2b97275903210a297b38772a5a29587b3b4834283b973b24395a2a29175907290429021903210b3878276a29587b3b4834283826395a2a2919261326140317290219060978396907390634391)) = box5620_13_gram160_run0 := by decide +kernel

private def box5620_13_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram160_run0.bind (run row5620Orientation.signs 8 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a29772a5a29595a2b97275b9a29772a5a295b24395a2b97275903210a297b38772a5a29587b3b4834283b973b24395a2a29175907290429021903210b3878276a29587b3b4834283826395a2a29192613261))).map Grid.toRows)
private def box5620_13_gram160_run8 : Option (Grid 12) := box5620_13_gram160_run8Rows.map Grid.ofRows
private theorem box5620_13_gram160_run8_eq : (box5620_13_gram160_run0.bind (run row5620Orientation.signs 8 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a29772a5a29595a2b97275b9a29772a5a295b24395a2b97275903210a297b38772a5a29587b3b4834283b973b24395a2a29175907290429021903210b3878276a29587b3b4834283826395a2a29192613261)) = box5620_13_gram160_run8 := by decide +kernel

private def box5620_13_gram160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram160_run8.bind (run row5620Orientation.signs 8 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a29772a5a29595a2b97275b9a29772a5a295b24395a2b97275903210a297b38772a5a29587b3b4834283b973b24395a2a29175907290429021903210b3878276a295))).map Grid.toRows)
private def box5620_13_gram160_run16 : Option (Grid 12) := box5620_13_gram160_run16Rows.map Grid.ofRows
private theorem box5620_13_gram160_run16_eq : (box5620_13_gram160_run8.bind (run row5620Orientation.signs 8 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a29772a5a29595a2b97275b9a29772a5a295b24395a2b97275903210a297b38772a5a29587b3b4834283b973b24395a2a29175907290429021903210b3878276a295)) = box5620_13_gram160_run16 := by decide +kernel

private def box5620_13_gram160_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram160_run16.bind (run row5620Orientation.signs 8 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a29772a5a29595a2b97275b9a29772a5a295b24395a2b97275903210a297b38772a5a29587b3b4834283b973b24395a2a291))).map Grid.toRows)
private def box5620_13_gram160_run24 : Option (Grid 12) := box5620_13_gram160_run24Rows.map Grid.ofRows
private theorem box5620_13_gram160_run24_eq : (box5620_13_gram160_run16.bind (run row5620Orientation.signs 8 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a29772a5a29595a2b97275b9a29772a5a295b24395a2b97275903210a297b38772a5a29587b3b4834283b973b24395a2a291)) = box5620_13_gram160_run24 := by decide +kernel

private def box5620_13_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram160_run24.bind (run row5620Orientation.signs 8 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a29772a5a29595a2b97275b9a29772a5a295b24395a2b97275903210a297b38772a5))).map Grid.toRows)
private def box5620_13_gram160_run32 : Option (Grid 12) := box5620_13_gram160_run32Rows.map Grid.ofRows
private theorem box5620_13_gram160_run32_eq : (box5620_13_gram160_run24.bind (run row5620Orientation.signs 8 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a29772a5a29595a2b97275b9a29772a5a295b24395a2b97275903210a297b38772a5)) = box5620_13_gram160_run32 := by decide +kernel

private def box5620_13_gram160_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram160_run32.bind (run row5620Orientation.signs 8 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a29772a5a29595a2b97275b9a29772a5a295))).map Grid.toRows)
private def box5620_13_gram160_run40 : Option (Grid 12) := box5620_13_gram160_run40Rows.map Grid.ofRows
private theorem box5620_13_gram160_run40_eq : (box5620_13_gram160_run32.bind (run row5620Orientation.signs 8 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a29772a5a29595a2b97275b9a29772a5a295)) = box5620_13_gram160_run40 := by decide +kernel

private def box5620_13_gram160_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram160_run40.bind (run row5620Orientation.signs 8 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a297))).map Grid.toRows)
private def box5620_13_gram160_run48 : Option (Grid 12) := box5620_13_gram160_run48Rows.map Grid.ofRows
private theorem box5620_13_gram160_run48_eq : (box5620_13_gram160_run40.bind (run row5620Orientation.signs 8 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a297)) = box5620_13_gram160_run48 := by decide +kernel

private def box5620_13_gram160_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram160_run48.bind (run row5620Orientation.signs 8 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7))).map Grid.toRows)
private def box5620_13_gram160_run56 : Option (Grid 12) := box5620_13_gram160_run56Rows.map Grid.ofRows
private theorem box5620_13_gram160_run56_eq : (box5620_13_gram160_run48.bind (run row5620Orientation.signs 8 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7)) = box5620_13_gram160_run56 := by decide +kernel

private def box5620_13_gram160_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram160_run56.bind (run row5620Orientation.signs 8 0x972072a5a29595a270929572759072909270a29772a5a295))).map Grid.toRows)
private def box5620_13_gram160_run64 : Option (Grid 12) := box5620_13_gram160_run64Rows.map Grid.ofRows
private theorem box5620_13_gram160_run64_eq : (box5620_13_gram160_run56.bind (run row5620Orientation.signs 8 0x972072a5a29595a270929572759072909270a29772a5a295)) = box5620_13_gram160_run64 := by decide +kernel

private def box5620_13_gram160_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram160_run64.bind (run row5620Orientation.signs 4 0x972072a5a29595a2))).map Grid.toRows)
private def box5620_13_gram160_run72 : Option (Grid 12) := box5620_13_gram160_run72Rows.map Grid.ofRows
private theorem box5620_13_gram160_run72_eq : (box5620_13_gram160_run64.bind (run row5620Orientation.signs 4 0x972072a5a29595a2)) = box5620_13_gram160_run72 := by decide +kernel

private theorem box5620_13_gram160_run : box5620_13_gram159_left.bind (run row5620Orientation.signs 76 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a29772a5a29595a2b97275b9a29772a5a295b24395a2b97275903210a297b38772a5a29587b3b4834283b973b24395a2a29175907290429021903210b3878276a29587b3b4834283826395a2a2919261326140317290219060978396907390634391) = box5620_13_gram160_run72 :=
  run_from_eq row5620Orientation.signs 8 68 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a29772a5a29595a2b97275b9a29772a5a295b24395a2b97275903210a297b38772a5a29587b3b4834283b973b24395a2a29175907290429021903210b3878276a29587b3b4834283826395a2a2919261326140317290219060978396907390634391 box5620_13_gram160_run0_eq (run_from_eq row5620Orientation.signs 8 60 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a29772a5a29595a2b97275b9a29772a5a295b24395a2b97275903210a297b38772a5a29587b3b4834283b973b24395a2a29175907290429021903210b3878276a29587b3b4834283826395a2a29192613261 box5620_13_gram160_run8_eq (run_from_eq row5620Orientation.signs 8 52 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a29772a5a29595a2b97275b9a29772a5a295b24395a2b97275903210a297b38772a5a29587b3b4834283b973b24395a2a29175907290429021903210b3878276a295 box5620_13_gram160_run16_eq (run_from_eq row5620Orientation.signs 8 44 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a29772a5a29595a2b97275b9a29772a5a295b24395a2b97275903210a297b38772a5a29587b3b4834283b973b24395a2a291 box5620_13_gram160_run24_eq (run_from_eq row5620Orientation.signs 8 36 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a29772a5a29595a2b97275b9a29772a5a295b24395a2b97275903210a297b38772a5 box5620_13_gram160_run32_eq (run_from_eq row5620Orientation.signs 8 28 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a29772a5a29595a2b97275b9a29772a5a295 box5620_13_gram160_run40_eq (run_from_eq row5620Orientation.signs 8 20 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a297 box5620_13_gram160_run48_eq (run_from_eq row5620Orientation.signs 8 12 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7 box5620_13_gram160_run56_eq (run_from_eq row5620Orientation.signs 8 4 0x972072a5a29595a270929572759072909270a29772a5a295 box5620_13_gram160_run64_eq (box5620_13_gram160_run72_eq)))))))))

def box5620_13_gram160 : Tree 12 := .close 76 0x972072a5a29595a270929572759072909270a29772a5a29595a27092907250627290927075b965a7a29772a5a29595a27092b97275b9a29772a5a29595a2b97275b9a29772a5a295b24395a2b97275903210a297b38772a5a29587b3b4834283b973b24395a2a29175907290429021903210b3878276a29587b3b4834283826395a2a2919261326140317290219060978396907390634391
private theorem box5620_13_gram160_checked : box5620_13_gram160.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram159_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram160_run (by decide +kernel)

private def box5620_13_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram159_right.bind (run row5620Orientation.signs 4 0x7391973171939173))).map Grid.toRows)
private def box5620_13_gram161_run0 : Option (Grid 12) := box5620_13_gram161_run0Rows.map Grid.ofRows
private theorem box5620_13_gram161_run0_eq : (box5620_13_gram159_right.bind (run row5620Orientation.signs 4 0x7391973171939173)) = box5620_13_gram161_run0 := by decide +kernel

private theorem box5620_13_gram161_run : box5620_13_gram159_right.bind (run row5620Orientation.signs 4 0x7391973171939173) = box5620_13_gram161_run0 :=
  box5620_13_gram161_run0_eq

def box5620_13_gram161 : Tree 12 := .close 4 0x7391973171939173
private theorem box5620_13_gram161_checked : box5620_13_gram161.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram159_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram161_run (by decide +kernel)

def box5620_13_gram159 : Tree 12 := .split 27 0xa29595a2a291429192612190a1976197b3877196a29595a25062a29192617031219065a7a697a1976197879671969076a17360737691 3 9 (-146361499643500) box5620_13_gram160 box5620_13_gram161
private theorem box5620_13_gram159_checked : box5620_13_gram159.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram158_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram159_run box5620_13_gram159_left_eq box5620_13_gram159_right_eq box5620_13_gram160_checked box5620_13_gram161_checked

private theorem box5620_13_gram162_run : box5620_13_gram158_right.bind (run row5620Orientation.signs 0 0x0) = box5620_13_gram158_right :=
  run_from_zero row5620Orientation.signs 0 box5620_13_gram158_right

private def box5620_13_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram158_right 0 0 3 9 (-146361499643500) false).map Grid.toRows)
private def box5620_13_gram162_left : Option (Grid 12) := box5620_13_gram162_leftRows.map Grid.ofRows
private theorem box5620_13_gram162_left_eq : splitChild? row5620Orientation.signs box5620_13_gram158_right 0 0 3 9 (-146361499643500) false = box5620_13_gram162_left := by decide +kernel

private def box5620_13_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram158_right 0 0 3 9 (-146361499643500) true).map Grid.toRows)
private def box5620_13_gram162_right : Option (Grid 12) := box5620_13_gram162_rightRows.map Grid.ofRows
private theorem box5620_13_gram162_right_eq : splitChild? row5620Orientation.signs box5620_13_gram158_right 0 0 3 9 (-146361499643500) true = box5620_13_gram162_right := by decide +kernel

private def box5620_13_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram162_left.bind (run row5620Orientation.signs 8 0xb983b972b9819841b2907290b980813072b8b397b09787968396928682948194b98487b3b4834283b083b973b243b0438062829142919841b0314230813042103210b38787b3b483b183b173804380628291409121906097b387879683968194769371939073906398434391))).map Grid.toRows)
private def box5620_13_gram163_run0 : Option (Grid 12) := box5620_13_gram163_run0Rows.map Grid.ofRows
private theorem box5620_13_gram163_run0_eq : (box5620_13_gram162_left.bind (run row5620Orientation.signs 8 0xb983b972b9819841b2907290b980813072b8b397b09787968396928682948194b98487b3b4834283b083b973b243b0438062829142919841b0314230813042103210b38787b3b483b183b173804380628291409121906097b387879683968194769371939073906398434391)) = box5620_13_gram163_run0 := by decide +kernel

private def box5620_13_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram163_run0.bind (run row5620Orientation.signs 8 0xb983b972b9819841b2907290b980813072b8b397b09787968396928682948194b98487b3b4834283b083b973b243b0438062829142919841b0314230813042103210b38787b3b483b183b173804380628291409121906097b3878796))).map Grid.toRows)
private def box5620_13_gram163_run8 : Option (Grid 12) := box5620_13_gram163_run8Rows.map Grid.ofRows
private theorem box5620_13_gram163_run8_eq : (box5620_13_gram163_run0.bind (run row5620Orientation.signs 8 0xb983b972b9819841b2907290b980813072b8b397b09787968396928682948194b98487b3b4834283b083b973b243b0438062829142919841b0314230813042103210b38787b3b483b183b173804380628291409121906097b3878796)) = box5620_13_gram163_run8 := by decide +kernel

private def box5620_13_gram163_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram163_run8.bind (run row5620Orientation.signs 8 0xb983b972b9819841b2907290b980813072b8b397b09787968396928682948194b98487b3b4834283b083b973b243b0438062829142919841b0314230813042103210b38787b3b483b183b173))).map Grid.toRows)
private def box5620_13_gram163_run16 : Option (Grid 12) := box5620_13_gram163_run16Rows.map Grid.ofRows
private theorem box5620_13_gram163_run16_eq : (box5620_13_gram163_run8.bind (run row5620Orientation.signs 8 0xb983b972b9819841b2907290b980813072b8b397b09787968396928682948194b98487b3b4834283b083b973b243b0438062829142919841b0314230813042103210b38787b3b483b183b173)) = box5620_13_gram163_run16 := by decide +kernel

private def box5620_13_gram163_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram163_run16.bind (run row5620Orientation.signs 8 0xb983b972b9819841b2907290b980813072b8b397b09787968396928682948194b98487b3b4834283b083b973b243b0438062829142919841b0314230))).map Grid.toRows)
private def box5620_13_gram163_run24 : Option (Grid 12) := box5620_13_gram163_run24Rows.map Grid.ofRows
private theorem box5620_13_gram163_run24_eq : (box5620_13_gram163_run16.bind (run row5620Orientation.signs 8 0xb983b972b9819841b2907290b980813072b8b397b09787968396928682948194b98487b3b4834283b083b973b243b0438062829142919841b0314230)) = box5620_13_gram163_run24 := by decide +kernel

private def box5620_13_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram163_run24.bind (run row5620Orientation.signs 8 0xb983b972b9819841b2907290b980813072b8b397b09787968396928682948194b98487b3b4834283b083b973))).map Grid.toRows)
private def box5620_13_gram163_run32 : Option (Grid 12) := box5620_13_gram163_run32Rows.map Grid.ofRows
private theorem box5620_13_gram163_run32_eq : (box5620_13_gram163_run24.bind (run row5620Orientation.signs 8 0xb983b972b9819841b2907290b980813072b8b397b09787968396928682948194b98487b3b4834283b083b973)) = box5620_13_gram163_run32 := by decide +kernel

private def box5620_13_gram163_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram163_run32.bind (run row5620Orientation.signs 8 0xb983b972b9819841b2907290b980813072b8b397b097879683969286))).map Grid.toRows)
private def box5620_13_gram163_run40 : Option (Grid 12) := box5620_13_gram163_run40Rows.map Grid.ofRows
private theorem box5620_13_gram163_run40_eq : (box5620_13_gram163_run32.bind (run row5620Orientation.signs 8 0xb983b972b9819841b2907290b980813072b8b397b097879683969286)) = box5620_13_gram163_run40 := by decide +kernel

private def box5620_13_gram163_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram163_run40.bind (run row5620Orientation.signs 6 0xb983b972b9819841b2907290))).map Grid.toRows)
private def box5620_13_gram163_run48 : Option (Grid 12) := box5620_13_gram163_run48Rows.map Grid.ofRows
private theorem box5620_13_gram163_run48_eq : (box5620_13_gram163_run40.bind (run row5620Orientation.signs 6 0xb983b972b9819841b2907290)) = box5620_13_gram163_run48 := by decide +kernel

private theorem box5620_13_gram163_run : box5620_13_gram162_left.bind (run row5620Orientation.signs 54 0xb983b972b9819841b2907290b980813072b8b397b09787968396928682948194b98487b3b4834283b083b973b243b0438062829142919841b0314230813042103210b38787b3b483b183b173804380628291409121906097b387879683968194769371939073906398434391) = box5620_13_gram163_run48 :=
  run_from_eq row5620Orientation.signs 8 46 0xb983b972b9819841b2907290b980813072b8b397b09787968396928682948194b98487b3b4834283b083b973b243b0438062829142919841b0314230813042103210b38787b3b483b183b173804380628291409121906097b387879683968194769371939073906398434391 box5620_13_gram163_run0_eq (run_from_eq row5620Orientation.signs 8 38 0xb983b972b9819841b2907290b980813072b8b397b09787968396928682948194b98487b3b4834283b083b973b243b0438062829142919841b0314230813042103210b38787b3b483b183b173804380628291409121906097b3878796 box5620_13_gram163_run8_eq (run_from_eq row5620Orientation.signs 8 30 0xb983b972b9819841b2907290b980813072b8b397b09787968396928682948194b98487b3b4834283b083b973b243b0438062829142919841b0314230813042103210b38787b3b483b183b173 box5620_13_gram163_run16_eq (run_from_eq row5620Orientation.signs 8 22 0xb983b972b9819841b2907290b980813072b8b397b09787968396928682948194b98487b3b4834283b083b973b243b0438062829142919841b0314230 box5620_13_gram163_run24_eq (run_from_eq row5620Orientation.signs 8 14 0xb983b972b9819841b2907290b980813072b8b397b09787968396928682948194b98487b3b4834283b083b973 box5620_13_gram163_run32_eq (run_from_eq row5620Orientation.signs 8 6 0xb983b972b9819841b2907290b980813072b8b397b097879683969286 box5620_13_gram163_run40_eq (box5620_13_gram163_run48_eq))))))

def box5620_13_gram163 : Tree 12 := .close 54 0xb983b972b9819841b2907290b980813072b8b397b09787968396928682948194b98487b3b4834283b083b973b243b0438062829142919841b0314230813042103210b38787b3b483b183b173804380628291409121906097b387879683968194769371939073906398434391
private theorem box5620_13_gram163_checked : box5620_13_gram163.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram162_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram163_run (by decide +kernel)

private def box5620_13_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram162_right.bind (run row5620Orientation.signs 8 0xa06350627290213065a7a697a39760973296769370939063))).map Grid.toRows)
private def box5620_13_gram164_run0 : Option (Grid 12) := box5620_13_gram164_run0Rows.map Grid.ofRows
private theorem box5620_13_gram164_run0_eq : (box5620_13_gram162_right.bind (run row5620Orientation.signs 8 0xa06350627290213065a7a697a39760973296769370939063)) = box5620_13_gram164_run0 := by decide +kernel

private def box5620_13_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram164_run0.bind (run row5620Orientation.signs 4 0xa063506272902130))).map Grid.toRows)
private def box5620_13_gram164_run8 : Option (Grid 12) := box5620_13_gram164_run8Rows.map Grid.ofRows
private theorem box5620_13_gram164_run8_eq : (box5620_13_gram164_run0.bind (run row5620Orientation.signs 4 0xa063506272902130)) = box5620_13_gram164_run8 := by decide +kernel

private theorem box5620_13_gram164_run : box5620_13_gram162_right.bind (run row5620Orientation.signs 12 0xa06350627290213065a7a697a39760973296769370939063) = box5620_13_gram164_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0xa06350627290213065a7a697a39760973296769370939063 box5620_13_gram164_run0_eq (box5620_13_gram164_run8_eq)

private def box5620_13_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram164_run8 0 0 7 9 (-61671859677312) false).map Grid.toRows)
private def box5620_13_gram164_left : Option (Grid 12) := box5620_13_gram164_leftRows.map Grid.ofRows
private theorem box5620_13_gram164_left_eq : splitChild? row5620Orientation.signs box5620_13_gram164_run8 0 0 7 9 (-61671859677312) false = box5620_13_gram164_left := by decide +kernel

private def box5620_13_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram164_run8 0 0 7 9 (-61671859677312) true).map Grid.toRows)
private def box5620_13_gram164_right : Option (Grid 12) := box5620_13_gram164_rightRows.map Grid.ofRows
private theorem box5620_13_gram164_right_eq : splitChild? row5620Orientation.signs box5620_13_gram164_run8 0 0 7 9 (-61671859677312) true = box5620_13_gram164_right := by decide +kernel

private def box5620_13_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram164_left.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a29595a271929072759092702130a297329772a55062759065a7a29772a5a29595a07590a29772a5a295a063506295a065a7a697a397a09760977693))).map Grid.toRows)
private def box5620_13_gram165_run0 : Option (Grid 12) := box5620_13_gram165_run0Rows.map Grid.ofRows
private theorem box5620_13_gram165_run0_eq : (box5620_13_gram164_left.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a29595a271929072759092702130a297329772a55062759065a7a29772a5a29595a07590a29772a5a295a063506295a065a7a697a397a09760977693)) = box5620_13_gram165_run0 := by decide +kernel

private def box5620_13_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram165_run0.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a29595a271929072759092702130a297329772a55062759065a7a29772a5a29595a07590a29772a5a295a063))).map Grid.toRows)
private def box5620_13_gram165_run8 : Option (Grid 12) := box5620_13_gram165_run8Rows.map Grid.ofRows
private theorem box5620_13_gram165_run8_eq : (box5620_13_gram165_run0.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a29595a271929072759092702130a297329772a55062759065a7a29772a5a29595a07590a29772a5a295a063)) = box5620_13_gram165_run8 := by decide +kernel

private def box5620_13_gram165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram165_run8.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a29595a271929072759092702130a297329772a55062759065a7a297))).map Grid.toRows)
private def box5620_13_gram165_run16 : Option (Grid 12) := box5620_13_gram165_run16Rows.map Grid.ofRows
private theorem box5620_13_gram165_run16_eq : (box5620_13_gram165_run8.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a29595a271929072759092702130a297329772a55062759065a7a297)) = box5620_13_gram165_run16 := by decide +kernel

private def box5620_13_gram165_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram165_run16.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a29595a27192907275909270))).map Grid.toRows)
private def box5620_13_gram165_run24 : Option (Grid 12) := box5620_13_gram165_run24Rows.map Grid.ofRows
private theorem box5620_13_gram165_run24_eq : (box5620_13_gram165_run16.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a29595a27192907275909270)) = box5620_13_gram165_run24 := by decide +kernel

private def box5620_13_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram165_run24.bind (run row5620Orientation.signs 5 0x71327290213032103297))).map Grid.toRows)
private def box5620_13_gram165_run32 : Option (Grid 12) := box5620_13_gram165_run32Rows.map Grid.ofRows
private theorem box5620_13_gram165_run32_eq : (box5620_13_gram165_run24.bind (run row5620Orientation.signs 5 0x71327290213032103297)) = box5620_13_gram165_run32 := by decide +kernel

private theorem box5620_13_gram165_run : box5620_13_gram164_left.bind (run row5620Orientation.signs 37 0x71327290213032103297927672a5a29595a271929072759092702130a297329772a55062759065a7a29772a5a29595a07590a29772a5a295a063506295a065a7a697a397a09760977693) = box5620_13_gram165_run32 :=
  run_from_eq row5620Orientation.signs 8 29 0x71327290213032103297927672a5a29595a271929072759092702130a297329772a55062759065a7a29772a5a29595a07590a29772a5a295a063506295a065a7a697a397a09760977693 box5620_13_gram165_run0_eq (run_from_eq row5620Orientation.signs 8 21 0x71327290213032103297927672a5a29595a271929072759092702130a297329772a55062759065a7a29772a5a29595a07590a29772a5a295a063 box5620_13_gram165_run8_eq (run_from_eq row5620Orientation.signs 8 13 0x71327290213032103297927672a5a29595a271929072759092702130a297329772a55062759065a7a297 box5620_13_gram165_run16_eq (run_from_eq row5620Orientation.signs 8 5 0x71327290213032103297927672a5a29595a27192907275909270 box5620_13_gram165_run24_eq (box5620_13_gram165_run32_eq))))

def box5620_13_gram165 : Tree 12 := .close 37 0x71327290213032103297927672a5a29595a271929072759092702130a297329772a55062759065a7a29772a5a29595a07590a29772a5a295a063506295a065a7a697a397a09760977693
private theorem box5620_13_gram165_checked : box5620_13_gram165.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram164_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram165_run (by decide +kernel)

private def box5620_13_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram164_right.bind (run row5620Orientation.signs 8 0x72a5a29595a29270a29772a57590a29772a5a295a29195a07590a173a063506295a0729065a7a697a397a09760979073))).map Grid.toRows)
private def box5620_13_gram166_run0 : Option (Grid 12) := box5620_13_gram166_run0Rows.map Grid.ofRows
private theorem box5620_13_gram166_run0_eq : (box5620_13_gram164_right.bind (run row5620Orientation.signs 8 0x72a5a29595a29270a29772a57590a29772a5a295a29195a07590a173a063506295a0729065a7a697a397a09760979073)) = box5620_13_gram166_run0 := by decide +kernel

private def box5620_13_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram166_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a29270a29772a57590a29772a5a295a29195a07590a173a0635062))).map Grid.toRows)
private def box5620_13_gram166_run8 : Option (Grid 12) := box5620_13_gram166_run8Rows.map Grid.ofRows
private theorem box5620_13_gram166_run8_eq : (box5620_13_gram166_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a29270a29772a57590a29772a5a295a29195a07590a173a0635062)) = box5620_13_gram166_run8 := by decide +kernel

private def box5620_13_gram166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram166_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a29270a29772a57590a297))).map Grid.toRows)
private def box5620_13_gram166_run16 : Option (Grid 12) := box5620_13_gram166_run16Rows.map Grid.ofRows
private theorem box5620_13_gram166_run16_eq : (box5620_13_gram166_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a29270a29772a57590a297)) = box5620_13_gram166_run16 := by decide +kernel

private theorem box5620_13_gram166_run : box5620_13_gram164_right.bind (run row5620Orientation.signs 24 0x72a5a29595a29270a29772a57590a29772a5a295a29195a07590a173a063506295a0729065a7a697a397a09760979073) = box5620_13_gram166_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x72a5a29595a29270a29772a57590a29772a5a295a29195a07590a173a063506295a0729065a7a697a397a09760979073 box5620_13_gram166_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x72a5a29595a29270a29772a57590a29772a5a295a29195a07590a173a0635062 box5620_13_gram166_run8_eq (box5620_13_gram166_run16_eq))

def box5620_13_gram166 : Tree 12 := .close 24 0x72a5a29595a29270a29772a57590a29772a5a295a29195a07590a173a063506295a0729065a7a697a397a09760979073
private theorem box5620_13_gram166_checked : box5620_13_gram166.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram164_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram166_run (by decide +kernel)

def box5620_13_gram164 : Tree 12 := .split 12 0xa06350627290213065a7a697a39760973296769370939063 7 9 (-61671859677312) box5620_13_gram165 box5620_13_gram166
private theorem box5620_13_gram164_checked : box5620_13_gram164.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram162_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram164_run box5620_13_gram164_left_eq box5620_13_gram164_right_eq box5620_13_gram165_checked box5620_13_gram166_checked

def box5620_13_gram162 : Tree 12 := .split 0 0x0 3 9 (-146361499643500) box5620_13_gram163 box5620_13_gram164
private theorem box5620_13_gram162_checked : box5620_13_gram162.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram158_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram162_run box5620_13_gram162_left_eq box5620_13_gram162_right_eq box5620_13_gram163_checked box5620_13_gram164_checked

def box5620_13_gram158 : Tree 12 := .split 1 0xa397 1 9 (47988577691840) box5620_13_gram159 box5620_13_gram162
private theorem box5620_13_gram158_checked : box5620_13_gram158.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram157_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram158_run box5620_13_gram158_left_eq box5620_13_gram158_right_eq box5620_13_gram159_checked box5620_13_gram162_checked

private def box5620_13_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram157_right.bind (run row5620Orientation.signs 8 0xb387839687b39870b38787b3b387839687b39870b38787b3839672a58062a261703172907196827691769076a1738073a06350627290219065a7a697a39761976097b387879671969076907360737691))).map Grid.toRows)
private def box5620_13_gram167_run0 : Option (Grid 12) := box5620_13_gram167_run0Rows.map Grid.ofRows
private theorem box5620_13_gram167_run0_eq : (box5620_13_gram157_right.bind (run row5620Orientation.signs 8 0xb387839687b39870b38787b3b387839687b39870b38787b3839672a58062a261703172907196827691769076a1738073a06350627290219065a7a697a39761976097b387879671969076907360737691)) = box5620_13_gram167_run0 := by decide +kernel

private def box5620_13_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram167_run0.bind (run row5620Orientation.signs 8 0xb387839687b39870b38787b3b387839687b39870b38787b3839672a58062a261703172907196827691769076a1738073a06350627290219065a7a697a3976197))).map Grid.toRows)
private def box5620_13_gram167_run8 : Option (Grid 12) := box5620_13_gram167_run8Rows.map Grid.ofRows
private theorem box5620_13_gram167_run8_eq : (box5620_13_gram167_run0.bind (run row5620Orientation.signs 8 0xb387839687b39870b38787b3b387839687b39870b38787b3839672a58062a261703172907196827691769076a1738073a06350627290219065a7a697a3976197)) = box5620_13_gram167_run8 := by decide +kernel

private def box5620_13_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram167_run8.bind (run row5620Orientation.signs 8 0xb387839687b39870b38787b3b387839687b39870b38787b3839672a58062a261703172907196827691769076a1738073))).map Grid.toRows)
private def box5620_13_gram167_run16 : Option (Grid 12) := box5620_13_gram167_run16Rows.map Grid.ofRows
private theorem box5620_13_gram167_run16_eq : (box5620_13_gram167_run8.bind (run row5620Orientation.signs 8 0xb387839687b39870b38787b3b387839687b39870b38787b3839672a58062a261703172907196827691769076a1738073)) = box5620_13_gram167_run16 := by decide +kernel

private def box5620_13_gram167_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram167_run16.bind (run row5620Orientation.signs 8 0xb387839687b39870b38787b3b387839687b39870b38787b3839672a58062a261))).map Grid.toRows)
private def box5620_13_gram167_run24 : Option (Grid 12) := box5620_13_gram167_run24Rows.map Grid.ofRows
private theorem box5620_13_gram167_run24_eq : (box5620_13_gram167_run16.bind (run row5620Orientation.signs 8 0xb387839687b39870b38787b3b387839687b39870b38787b3839672a58062a261)) = box5620_13_gram167_run24 := by decide +kernel

private def box5620_13_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram167_run24.bind (run row5620Orientation.signs 8 0xb387839687b39870b38787b3b3878396))).map Grid.toRows)
private def box5620_13_gram167_run32 : Option (Grid 12) := box5620_13_gram167_run32Rows.map Grid.ofRows
private theorem box5620_13_gram167_run32_eq : (box5620_13_gram167_run24.bind (run row5620Orientation.signs 8 0xb387839687b39870b38787b3b3878396)) = box5620_13_gram167_run32 := by decide +kernel

private theorem box5620_13_gram167_run : box5620_13_gram157_right.bind (run row5620Orientation.signs 40 0xb387839687b39870b38787b3b387839687b39870b38787b3839672a58062a261703172907196827691769076a1738073a06350627290219065a7a697a39761976097b387879671969076907360737691) = box5620_13_gram167_run32 :=
  run_from_eq row5620Orientation.signs 8 32 0xb387839687b39870b38787b3b387839687b39870b38787b3839672a58062a261703172907196827691769076a1738073a06350627290219065a7a697a39761976097b387879671969076907360737691 box5620_13_gram167_run0_eq (run_from_eq row5620Orientation.signs 8 24 0xb387839687b39870b38787b3b387839687b39870b38787b3839672a58062a261703172907196827691769076a1738073a06350627290219065a7a697a3976197 box5620_13_gram167_run8_eq (run_from_eq row5620Orientation.signs 8 16 0xb387839687b39870b38787b3b387839687b39870b38787b3839672a58062a261703172907196827691769076a1738073 box5620_13_gram167_run16_eq (run_from_eq row5620Orientation.signs 8 8 0xb387839687b39870b38787b3b387839687b39870b38787b3839672a58062a261 box5620_13_gram167_run24_eq (box5620_13_gram167_run32_eq))))

private def box5620_13_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram167_run32 0 0 3 9 (-146361499643500) false).map Grid.toRows)
private def box5620_13_gram167_left : Option (Grid 12) := box5620_13_gram167_leftRows.map Grid.ofRows
private theorem box5620_13_gram167_left_eq : splitChild? row5620Orientation.signs box5620_13_gram167_run32 0 0 3 9 (-146361499643500) false = box5620_13_gram167_left := by decide +kernel

private def box5620_13_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram167_run32 0 0 3 9 (-146361499643500) true).map Grid.toRows)
private def box5620_13_gram167_right : Option (Grid 12) := box5620_13_gram167_rightRows.map Grid.ofRows
private theorem box5620_13_gram167_right_eq : splitChild? row5620Orientation.signs box5620_13_gram167_run32 0 0 3 9 (-146361499643500) true = box5620_13_gram167_right := by decide +kernel

private def box5620_13_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram167_left.bind (run row5620Orientation.signs 8 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3b0937093b4834283b0438043b97280624391b2914091a26132617590a290729042903290a19071902190913061309520a697a0976097b387879683969276827691769076b98487b37693a09370936093b4834083b973b173b073907397634391))).map Grid.toRows)
private def box5620_13_gram168_run0 : Option (Grid 12) := box5620_13_gram168_run0Rows.map Grid.ofRows
private theorem box5620_13_gram168_run0_eq : (box5620_13_gram167_left.bind (run row5620Orientation.signs 8 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3b0937093b4834283b0438043b97280624391b2914091a26132617590a290729042903290a19071902190913061309520a697a0976097b387879683969276827691769076b98487b37693a09370936093b4834083b973b173b073907397634391)) = box5620_13_gram168_run0 := by decide +kernel

private def box5620_13_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram168_run0.bind (run row5620Orientation.signs 8 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3b0937093b4834283b0438043b97280624391b2914091a26132617590a290729042903290a19071902190913061309520a697a0976097b387879683969276827691769076b98487b37693a09370936093))).map Grid.toRows)
private def box5620_13_gram168_run8 : Option (Grid 12) := box5620_13_gram168_run8Rows.map Grid.ofRows
private theorem box5620_13_gram168_run8_eq : (box5620_13_gram168_run0.bind (run row5620Orientation.signs 8 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3b0937093b4834283b0438043b97280624391b2914091a26132617590a290729042903290a19071902190913061309520a697a0976097b387879683969276827691769076b98487b37693a09370936093)) = box5620_13_gram168_run8 := by decide +kernel

private def box5620_13_gram168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram168_run8.bind (run row5620Orientation.signs 8 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3b0937093b4834283b0438043b97280624391b2914091a26132617590a290729042903290a19071902190913061309520a697a0976097b3878796839692768276))).map Grid.toRows)
private def box5620_13_gram168_run16 : Option (Grid 12) := box5620_13_gram168_run16Rows.map Grid.ofRows
private theorem box5620_13_gram168_run16_eq : (box5620_13_gram168_run8.bind (run row5620Orientation.signs 8 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3b0937093b4834283b0438043b97280624391b2914091a26132617590a290729042903290a19071902190913061309520a697a0976097b3878796839692768276)) = box5620_13_gram168_run16 := by decide +kernel

private def box5620_13_gram168_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram168_run16.bind (run row5620Orientation.signs 8 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3b0937093b4834283b0438043b97280624391b2914091a26132617590a290729042903290a19071902190913061309520))).map Grid.toRows)
private def box5620_13_gram168_run24 : Option (Grid 12) := box5620_13_gram168_run24Rows.map Grid.ofRows
private theorem box5620_13_gram168_run24_eq : (box5620_13_gram168_run16.bind (run row5620Orientation.signs 8 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3b0937093b4834283b0438043b97280624391b2914091a26132617590a290729042903290a19071902190913061309520)) = box5620_13_gram168_run24 := by decide +kernel

private def box5620_13_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram168_run24.bind (run row5620Orientation.signs 8 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3b0937093b4834283b0438043b97280624391b2914091a26132617590a2907290))).map Grid.toRows)
private def box5620_13_gram168_run32 : Option (Grid 12) := box5620_13_gram168_run32Rows.map Grid.ofRows
private theorem box5620_13_gram168_run32_eq : (box5620_13_gram168_run24.bind (run row5620Orientation.signs 8 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3b0937093b4834283b0438043b97280624391b2914091a26132617590a2907290)) = box5620_13_gram168_run32 := by decide +kernel

private def box5620_13_gram168_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram168_run32.bind (run row5620Orientation.signs 8 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3b0937093b4834283b0438043b9728062))).map Grid.toRows)
private def box5620_13_gram168_run40 : Option (Grid 12) := box5620_13_gram168_run40Rows.map Grid.ofRows
private theorem box5620_13_gram168_run40_eq : (box5620_13_gram168_run32.bind (run row5620Orientation.signs 8 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3b0937093b4834283b0438043b9728062)) = box5620_13_gram168_run40 := by decide +kernel

private def box5620_13_gram168_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram168_run40.bind (run row5620Orientation.signs 8 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3))).map Grid.toRows)
private def box5620_13_gram168_run48 : Option (Grid 12) := box5620_13_gram168_run48Rows.map Grid.ofRows
private theorem box5620_13_gram168_run48_eq : (box5620_13_gram168_run40.bind (run row5620Orientation.signs 8 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3)) = box5620_13_gram168_run48 := by decide +kernel

private def box5620_13_gram168_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram168_run48.bind (run row5620Orientation.signs 8 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b3878296))).map Grid.toRows)
private def box5620_13_gram168_run56 : Option (Grid 12) := box5620_13_gram168_run56Rows.map Grid.ofRows
private theorem box5620_13_gram168_run56_eq : (box5620_13_gram168_run48.bind (run row5620Orientation.signs 8 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b3878296)) = box5620_13_gram168_run56 := by decide +kernel

private def box5620_13_gram168_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram168_run56.bind (run row5620Orientation.signs 8 0xb184b174b48374b2b4927492b97281624291742143217490b2907290))).map Grid.toRows)
private def box5620_13_gram168_run64 : Option (Grid 12) := box5620_13_gram168_run64Rows.map Grid.ofRows
private theorem box5620_13_gram168_run64_eq : (box5620_13_gram168_run56.bind (run row5620Orientation.signs 8 0xb184b174b48374b2b4927492b97281624291742143217490b2907290)) = box5620_13_gram168_run64 := by decide +kernel

private def box5620_13_gram168_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram168_run64.bind (run row5620Orientation.signs 6 0xb184b174b48374b2b4927492))).map Grid.toRows)
private def box5620_13_gram168_run72 : Option (Grid 12) := box5620_13_gram168_run72Rows.map Grid.ofRows
private theorem box5620_13_gram168_run72_eq : (box5620_13_gram168_run64.bind (run row5620Orientation.signs 6 0xb184b174b48374b2b4927492)) = box5620_13_gram168_run72 := by decide +kernel

private theorem box5620_13_gram168_run : box5620_13_gram167_left.bind (run row5620Orientation.signs 78 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3b0937093b4834283b0438043b97280624391b2914091a26132617590a290729042903290a19071902190913061309520a697a0976097b387879683969276827691769076b98487b37693a09370936093b4834083b973b173b073907397634391) = box5620_13_gram168_run72 :=
  run_from_eq row5620Orientation.signs 8 70 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3b0937093b4834283b0438043b97280624391b2914091a26132617590a290729042903290a19071902190913061309520a697a0976097b387879683969276827691769076b98487b37693a09370936093b4834083b973b173b073907397634391 box5620_13_gram168_run0_eq (run_from_eq row5620Orientation.signs 8 62 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3b0937093b4834283b0438043b97280624391b2914091a26132617590a290729042903290a19071902190913061309520a697a0976097b387879683969276827691769076b98487b37693a09370936093 box5620_13_gram168_run8_eq (run_from_eq row5620Orientation.signs 8 54 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3b0937093b4834283b0438043b97280624391b2914091a26132617590a290729042903290a19071902190913061309520a697a0976097b3878796839692768276 box5620_13_gram168_run16_eq (run_from_eq row5620Orientation.signs 8 46 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3b0937093b4834283b0438043b97280624391b2914091a26132617590a290729042903290a19071902190913061309520 box5620_13_gram168_run24_eq (run_from_eq row5620Orientation.signs 8 38 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3b0937093b4834283b0438043b97280624391b2914091a26132617590a2907290 box5620_13_gram168_run32_eq (run_from_eq row5620Orientation.signs 8 30 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3b0937093b4834283b0438043b9728062 box5620_13_gram168_run40_eq (run_from_eq row5620Orientation.signs 8 22 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3 box5620_13_gram168_run48_eq (run_from_eq row5620Orientation.signs 8 14 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b3878296 box5620_13_gram168_run56_eq (run_from_eq row5620Orientation.signs 8 6 0xb184b174b48374b2b4927492b97281624291742143217490b2907290 box5620_13_gram168_run64_eq (box5620_13_gram168_run72_eq)))))))))

def box5620_13_gram168 : Tree 12 := .close 78 0xb184b174b48374b2b4927492b97281624291742143217490b290729042902190b98098709130b097b38782963296927682769176907672a5b98487b3b0937093b4834283b0438043b97280624391b2914091a26132617590a290729042903290a19071902190913061309520a697a0976097b387879683969276827691769076b98487b37693a09370936093b4834083b973b173b073907397634391
private theorem box5620_13_gram168_checked : box5620_13_gram168.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram167_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram168_run (by decide +kernel)

private def box5620_13_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram167_right.bind (run row5620Orientation.signs 8 0x8396819487b398703210b38787b381628062b38783968276917687b3219098706197b38787967196927687b3769380937093b9739063))).map Grid.toRows)
private def box5620_13_gram169_run0 : Option (Grid 12) := box5620_13_gram169_run0Rows.map Grid.ofRows
private theorem box5620_13_gram169_run0_eq : (box5620_13_gram167_right.bind (run row5620Orientation.signs 8 0x8396819487b398703210b38787b381628062b38783968276917687b3219098706197b38787967196927687b3769380937093b9739063)) = box5620_13_gram169_run0 := by decide +kernel

private def box5620_13_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram169_run0.bind (run row5620Orientation.signs 8 0x8396819487b398703210b38787b381628062b38783968276917687b3219098706197b3878796))).map Grid.toRows)
private def box5620_13_gram169_run8 : Option (Grid 12) := box5620_13_gram169_run8Rows.map Grid.ofRows
private theorem box5620_13_gram169_run8_eq : (box5620_13_gram169_run0.bind (run row5620Orientation.signs 8 0x8396819487b398703210b38787b381628062b38783968276917687b3219098706197b3878796)) = box5620_13_gram169_run8 := by decide +kernel

private def box5620_13_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram169_run8.bind (run row5620Orientation.signs 8 0x8396819487b398703210b38787b381628062b3878396))).map Grid.toRows)
private def box5620_13_gram169_run16 : Option (Grid 12) := box5620_13_gram169_run16Rows.map Grid.ofRows
private theorem box5620_13_gram169_run16_eq : (box5620_13_gram169_run8.bind (run row5620Orientation.signs 8 0x8396819487b398703210b38787b381628062b3878396)) = box5620_13_gram169_run16 := by decide +kernel

private def box5620_13_gram169_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram169_run16.bind (run row5620Orientation.signs 3 0x8396819487b3))).map Grid.toRows)
private def box5620_13_gram169_run24 : Option (Grid 12) := box5620_13_gram169_run24Rows.map Grid.ofRows
private theorem box5620_13_gram169_run24_eq : (box5620_13_gram169_run16.bind (run row5620Orientation.signs 3 0x8396819487b3)) = box5620_13_gram169_run24 := by decide +kernel

private theorem box5620_13_gram169_run : box5620_13_gram167_right.bind (run row5620Orientation.signs 27 0x8396819487b398703210b38787b381628062b38783968276917687b3219098706197b38787967196927687b3769380937093b9739063) = box5620_13_gram169_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x8396819487b398703210b38787b381628062b38783968276917687b3219098706197b38787967196927687b3769380937093b9739063 box5620_13_gram169_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x8396819487b398703210b38787b381628062b38783968276917687b3219098706197b3878796 box5620_13_gram169_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x8396819487b398703210b38787b381628062b3878396 box5620_13_gram169_run16_eq (box5620_13_gram169_run24_eq)))

private def box5620_13_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram169_run24 0 0 1 9 (53955779315099) false).map Grid.toRows)
private def box5620_13_gram169_left : Option (Grid 12) := box5620_13_gram169_leftRows.map Grid.ofRows
private theorem box5620_13_gram169_left_eq : splitChild? row5620Orientation.signs box5620_13_gram169_run24 0 0 1 9 (53955779315099) false = box5620_13_gram169_left := by decide +kernel

private def box5620_13_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram169_run24 0 0 1 9 (53955779315099) true).map Grid.toRows)
private def box5620_13_gram169_right : Option (Grid 12) := box5620_13_gram169_rightRows.map Grid.ofRows
private theorem box5620_13_gram169_right_eq : splitChild? row5620Orientation.signs box5620_13_gram169_run24 0 0 1 9 (53955779315099) true = box5620_13_gram169_right := by decide +kernel

private def box5620_13_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram169_left.bind (run row5620Orientation.signs 8 0xb287829672a592b4b294b98487b3b4838763b9727691b291a2914291a261926172619841432175907290429021908130321083b7a697a1976197b38787967196927691769076b98487b3b4834283b17360737163804395a2b97276914391a291429140919761a26192612190))).map Grid.toRows)
private def box5620_13_gram170_run0 : Option (Grid 12) := box5620_13_gram170_run0Rows.map Grid.ofRows
private theorem box5620_13_gram170_run0_eq : (box5620_13_gram169_left.bind (run row5620Orientation.signs 8 0xb287829672a592b4b294b98487b3b4838763b9727691b291a2914291a261926172619841432175907290429021908130321083b7a697a1976197b38787967196927691769076b98487b3b4834283b17360737163804395a2b97276914391a291429140919761a26192612190)) = box5620_13_gram170_run0 := by decide +kernel

private def box5620_13_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram170_run0.bind (run row5620Orientation.signs 8 0xb287829672a592b4b294b98487b3b4838763b9727691b291a2914291a261926172619841432175907290429021908130321083b7a697a1976197b38787967196927691769076b98487b3b4834283b17360737163804395a2b9727691))).map Grid.toRows)
private def box5620_13_gram170_run8 : Option (Grid 12) := box5620_13_gram170_run8Rows.map Grid.ofRows
private theorem box5620_13_gram170_run8_eq : (box5620_13_gram170_run0.bind (run row5620Orientation.signs 8 0xb287829672a592b4b294b98487b3b4838763b9727691b291a2914291a261926172619841432175907290429021908130321083b7a697a1976197b38787967196927691769076b98487b3b4834283b17360737163804395a2b9727691)) = box5620_13_gram170_run8 := by decide +kernel

private def box5620_13_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram170_run8.bind (run row5620Orientation.signs 8 0xb287829672a592b4b294b98487b3b4838763b9727691b291a2914291a261926172619841432175907290429021908130321083b7a697a1976197b38787967196927691769076b98487b3b483))).map Grid.toRows)
private def box5620_13_gram170_run16 : Option (Grid 12) := box5620_13_gram170_run16Rows.map Grid.ofRows
private theorem box5620_13_gram170_run16_eq : (box5620_13_gram170_run8.bind (run row5620Orientation.signs 8 0xb287829672a592b4b294b98487b3b4838763b9727691b291a2914291a261926172619841432175907290429021908130321083b7a697a1976197b38787967196927691769076b98487b3b483)) = box5620_13_gram170_run16 := by decide +kernel

private def box5620_13_gram170_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram170_run16.bind (run row5620Orientation.signs 8 0xb287829672a592b4b294b98487b3b4838763b9727691b291a2914291a261926172619841432175907290429021908130321083b7a697a1976197b387))).map Grid.toRows)
private def box5620_13_gram170_run24 : Option (Grid 12) := box5620_13_gram170_run24Rows.map Grid.ofRows
private theorem box5620_13_gram170_run24_eq : (box5620_13_gram170_run16.bind (run row5620Orientation.signs 8 0xb287829672a592b4b294b98487b3b4838763b9727691b291a2914291a261926172619841432175907290429021908130321083b7a697a1976197b387)) = box5620_13_gram170_run24 := by decide +kernel

private def box5620_13_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram170_run24.bind (run row5620Orientation.signs 8 0xb287829672a592b4b294b98487b3b4838763b9727691b291a2914291a2619261726198414321759072904290))).map Grid.toRows)
private def box5620_13_gram170_run32 : Option (Grid 12) := box5620_13_gram170_run32Rows.map Grid.ofRows
private theorem box5620_13_gram170_run32_eq : (box5620_13_gram170_run24.bind (run row5620Orientation.signs 8 0xb287829672a592b4b294b98487b3b4838763b9727691b291a2914291a2619261726198414321759072904290)) = box5620_13_gram170_run32 := by decide +kernel

private def box5620_13_gram170_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram170_run32.bind (run row5620Orientation.signs 8 0xb287829672a592b4b294b98487b3b4838763b9727691b291a2914291))).map Grid.toRows)
private def box5620_13_gram170_run40 : Option (Grid 12) := box5620_13_gram170_run40Rows.map Grid.ofRows
private theorem box5620_13_gram170_run40_eq : (box5620_13_gram170_run32.bind (run row5620Orientation.signs 8 0xb287829672a592b4b294b98487b3b4838763b9727691b291a2914291)) = box5620_13_gram170_run40 := by decide +kernel

private def box5620_13_gram170_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram170_run40.bind (run row5620Orientation.signs 6 0xb287829672a592b4b294b984))).map Grid.toRows)
private def box5620_13_gram170_run48 : Option (Grid 12) := box5620_13_gram170_run48Rows.map Grid.ofRows
private theorem box5620_13_gram170_run48_eq : (box5620_13_gram170_run40.bind (run row5620Orientation.signs 6 0xb287829672a592b4b294b984)) = box5620_13_gram170_run48 := by decide +kernel

private theorem box5620_13_gram170_run : box5620_13_gram169_left.bind (run row5620Orientation.signs 54 0xb287829672a592b4b294b98487b3b4838763b9727691b291a2914291a261926172619841432175907290429021908130321083b7a697a1976197b38787967196927691769076b98487b3b4834283b17360737163804395a2b97276914391a291429140919761a26192612190) = box5620_13_gram170_run48 :=
  run_from_eq row5620Orientation.signs 8 46 0xb287829672a592b4b294b98487b3b4838763b9727691b291a2914291a261926172619841432175907290429021908130321083b7a697a1976197b38787967196927691769076b98487b3b4834283b17360737163804395a2b97276914391a291429140919761a26192612190 box5620_13_gram170_run0_eq (run_from_eq row5620Orientation.signs 8 38 0xb287829672a592b4b294b98487b3b4838763b9727691b291a2914291a261926172619841432175907290429021908130321083b7a697a1976197b38787967196927691769076b98487b3b4834283b17360737163804395a2b9727691 box5620_13_gram170_run8_eq (run_from_eq row5620Orientation.signs 8 30 0xb287829672a592b4b294b98487b3b4838763b9727691b291a2914291a261926172619841432175907290429021908130321083b7a697a1976197b38787967196927691769076b98487b3b483 box5620_13_gram170_run16_eq (run_from_eq row5620Orientation.signs 8 22 0xb287829672a592b4b294b98487b3b4838763b9727691b291a2914291a261926172619841432175907290429021908130321083b7a697a1976197b387 box5620_13_gram170_run24_eq (run_from_eq row5620Orientation.signs 8 14 0xb287829672a592b4b294b98487b3b4838763b9727691b291a2914291a2619261726198414321759072904290 box5620_13_gram170_run32_eq (run_from_eq row5620Orientation.signs 8 6 0xb287829672a592b4b294b98487b3b4838763b9727691b291a2914291 box5620_13_gram170_run40_eq (box5620_13_gram170_run48_eq))))))

def box5620_13_gram170 : Tree 12 := .close 54 0xb287829672a592b4b294b98487b3b4838763b9727691b291a2914291a261926172619841432175907290429021908130321083b7a697a1976197b38787967196927691769076b98487b3b4834283b17360737163804395a2b97276914391a291429140919761a26192612190
private theorem box5620_13_gram170_checked : box5620_13_gram170.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram169_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram170_run (by decide +kernel)

private def box5620_13_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram169_right.bind (run row5620Orientation.signs 8 0x9362928132819841982182308130213083b7879632969286819480434391409198419870))).map Grid.toRows)
private def box5620_13_gram171_run0 : Option (Grid 12) := box5620_13_gram171_run0Rows.map Grid.ofRows
private theorem box5620_13_gram171_run0_eq : (box5620_13_gram169_right.bind (run row5620Orientation.signs 8 0x9362928132819841982182308130213083b7879632969286819480434391409198419870)) = box5620_13_gram171_run0 := by decide +kernel

private def box5620_13_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram171_run0.bind (run row5620Orientation.signs 8 0x9362928132819841982182308130213083b78796))).map Grid.toRows)
private def box5620_13_gram171_run8 : Option (Grid 12) := box5620_13_gram171_run8Rows.map Grid.ofRows
private theorem box5620_13_gram171_run8_eq : (box5620_13_gram171_run0.bind (run row5620Orientation.signs 8 0x9362928132819841982182308130213083b78796)) = box5620_13_gram171_run8 := by decide +kernel

private def box5620_13_gram171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram171_run8.bind (run row5620Orientation.signs 2 0x93629281))).map Grid.toRows)
private def box5620_13_gram171_run16 : Option (Grid 12) := box5620_13_gram171_run16Rows.map Grid.ofRows
private theorem box5620_13_gram171_run16_eq : (box5620_13_gram171_run8.bind (run row5620Orientation.signs 2 0x93629281)) = box5620_13_gram171_run16 := by decide +kernel

private theorem box5620_13_gram171_run : box5620_13_gram169_right.bind (run row5620Orientation.signs 18 0x9362928132819841982182308130213083b7879632969286819480434391409198419870) = box5620_13_gram171_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x9362928132819841982182308130213083b7879632969286819480434391409198419870 box5620_13_gram171_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x9362928132819841982182308130213083b78796 box5620_13_gram171_run8_eq (box5620_13_gram171_run16_eq))

def box5620_13_gram171 : Tree 12 := .close 18 0x9362928132819841982182308130213083b7879632969286819480434391409198419870
private theorem box5620_13_gram171_checked : box5620_13_gram171.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram169_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram171_run (by decide +kernel)

def box5620_13_gram169 : Tree 12 := .split 27 0x8396819487b398703210b38787b381628062b38783968276917687b3219098706197b38787967196927687b3769380937093b9739063 1 9 (53955779315099) box5620_13_gram170 box5620_13_gram171
private theorem box5620_13_gram169_checked : box5620_13_gram169.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram167_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram169_run box5620_13_gram169_left_eq box5620_13_gram169_right_eq box5620_13_gram170_checked box5620_13_gram171_checked

def box5620_13_gram167 : Tree 12 := .split 40 0xb387839687b39870b38787b3b387839687b39870b38787b3839672a58062a261703172907196827691769076a1738073a06350627290219065a7a697a39761976097b387879671969076907360737691 3 9 (-146361499643500) box5620_13_gram168 box5620_13_gram169
private theorem box5620_13_gram167_checked : box5620_13_gram167.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram157_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram167_run box5620_13_gram167_left_eq box5620_13_gram167_right_eq box5620_13_gram168_checked box5620_13_gram169_checked

def box5620_13_gram157 : Tree 12 := .split 1 0x7693 7 9 (-50342003818984) box5620_13_gram158 box5620_13_gram167
private theorem box5620_13_gram157_checked : box5620_13_gram157.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram155_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram157_run box5620_13_gram157_left_eq box5620_13_gram157_right_eq box5620_13_gram158_checked box5620_13_gram167_checked

def box5620_13_gram155 : Tree 12 := .split 2 0xa1737196 3 9 (-162881097871215) box5620_13_gram156 box5620_13_gram157
private theorem box5620_13_gram155_checked : box5620_13_gram155.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram154_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram155_run box5620_13_gram155_left_eq box5620_13_gram155_right_eq box5620_13_gram156_checked box5620_13_gram157_checked

private def box5620_13_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram154_right.bind (run row5620Orientation.signs 8 0x32103296928621868194984198219321813021303210839692862186819480628291984180318130806282918031839681949321))).map Grid.toRows)
private def box5620_13_gram172_run0 : Option (Grid 12) := box5620_13_gram172_run0Rows.map Grid.ofRows
private theorem box5620_13_gram172_run0_eq : (box5620_13_gram154_right.bind (run row5620Orientation.signs 8 0x32103296928621868194984198219321813021303210839692862186819480628291984180318130806282918031839681949321)) = box5620_13_gram172_run0 := by decide +kernel

private def box5620_13_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram172_run0.bind (run row5620Orientation.signs 8 0x321032969286218681949841982193218130213032108396928621868194806282919841))).map Grid.toRows)
private def box5620_13_gram172_run8 : Option (Grid 12) := box5620_13_gram172_run8Rows.map Grid.ofRows
private theorem box5620_13_gram172_run8_eq : (box5620_13_gram172_run0.bind (run row5620Orientation.signs 8 0x321032969286218681949841982193218130213032108396928621868194806282919841)) = box5620_13_gram172_run8 := by decide +kernel

private def box5620_13_gram172_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram172_run8.bind (run row5620Orientation.signs 8 0x3210329692862186819498419821932181302130))).map Grid.toRows)
private def box5620_13_gram172_run16 : Option (Grid 12) := box5620_13_gram172_run16Rows.map Grid.ofRows
private theorem box5620_13_gram172_run16_eq : (box5620_13_gram172_run8.bind (run row5620Orientation.signs 8 0x3210329692862186819498419821932181302130)) = box5620_13_gram172_run16 := by decide +kernel

private def box5620_13_gram172_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram172_run16.bind (run row5620Orientation.signs 2 0x32103296))).map Grid.toRows)
private def box5620_13_gram172_run24 : Option (Grid 12) := box5620_13_gram172_run24Rows.map Grid.ofRows
private theorem box5620_13_gram172_run24_eq : (box5620_13_gram172_run16.bind (run row5620Orientation.signs 2 0x32103296)) = box5620_13_gram172_run24 := by decide +kernel

private theorem box5620_13_gram172_run : box5620_13_gram154_right.bind (run row5620Orientation.signs 26 0x32103296928621868194984198219321813021303210839692862186819480628291984180318130806282918031839681949321) = box5620_13_gram172_run24 :=
  run_from_eq row5620Orientation.signs 8 18 0x32103296928621868194984198219321813021303210839692862186819480628291984180318130806282918031839681949321 box5620_13_gram172_run0_eq (run_from_eq row5620Orientation.signs 8 10 0x321032969286218681949841982193218130213032108396928621868194806282919841 box5620_13_gram172_run8_eq (run_from_eq row5620Orientation.signs 8 2 0x3210329692862186819498419821932181302130 box5620_13_gram172_run16_eq (box5620_13_gram172_run24_eq)))

def box5620_13_gram172 : Tree 12 := .close 26 0x32103296928621868194984198219321813021303210839692862186819480628291984180318130806282918031839681949321
private theorem box5620_13_gram172_checked : box5620_13_gram172.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram154_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram172_run (by decide +kernel)

def box5620_13_gram154 : Tree 12 := .split 6 0x93767693a397937676939073 1 9 (68294863281353) box5620_13_gram155 box5620_13_gram172
theorem box5620_13_gram154_checked : box5620_13_gram154.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram106_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram154_run box5620_13_gram154_left_eq box5620_13_gram154_right_eq box5620_13_gram155_checked box5620_13_gram172_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
