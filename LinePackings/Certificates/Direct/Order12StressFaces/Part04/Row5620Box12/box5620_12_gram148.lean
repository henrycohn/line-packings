module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.Bounds

/-! # Gram checks for row 5620 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_12_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram106_right.bind (run row5620Orientation.signs 4 0xa397937676939073))).map Grid.toRows)
private def box5620_12_gram148_run0 : Option (Grid 12) := box5620_12_gram148_run0Rows.map Grid.ofRows
private theorem box5620_12_gram148_run0_eq : (box5620_12_gram106_right.bind (run row5620Orientation.signs 4 0xa397937676939073)) = box5620_12_gram148_run0 := by decide +kernel

private theorem box5620_12_gram148_run : box5620_12_gram106_right.bind (run row5620Orientation.signs 4 0xa397937676939073) = box5620_12_gram148_run0 :=
  box5620_12_gram148_run0_eq

private def box5620_12_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram148_run0 0 0 1 9 (67567393683294) false).map Grid.toRows)
private def box5620_12_gram148_left : Option (Grid 12) := box5620_12_gram148_leftRows.map Grid.ofRows
private theorem box5620_12_gram148_left_eq : splitChild? row5620Orientation.signs box5620_12_gram148_run0 0 0 1 9 (67567393683294) false = box5620_12_gram148_left := by decide +kernel

private def box5620_12_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram148_run0 0 0 1 9 (67567393683294) true).map Grid.toRows)
private def box5620_12_gram148_right : Option (Grid 12) := box5620_12_gram148_rightRows.map Grid.ofRows
private theorem box5620_12_gram148_right_eq : splitChild? row5620Orientation.signs box5620_12_gram148_run0 0 0 1 9 (67567393683294) true = box5620_12_gram148_right := by decide +kernel

private def box5620_12_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram148_left.bind (run row5620Orientation.signs 2 0xa1737196))).map Grid.toRows)
private def box5620_12_gram149_run0 : Option (Grid 12) := box5620_12_gram149_run0Rows.map Grid.ofRows
private theorem box5620_12_gram149_run0_eq : (box5620_12_gram148_left.bind (run row5620Orientation.signs 2 0xa1737196)) = box5620_12_gram149_run0 := by decide +kernel

private theorem box5620_12_gram149_run : box5620_12_gram148_left.bind (run row5620Orientation.signs 2 0xa1737196) = box5620_12_gram149_run0 :=
  box5620_12_gram149_run0_eq

private def box5620_12_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram149_run0 0 0 3 9 (-162335912748310) false).map Grid.toRows)
private def box5620_12_gram149_left : Option (Grid 12) := box5620_12_gram149_leftRows.map Grid.ofRows
private theorem box5620_12_gram149_left_eq : splitChild? row5620Orientation.signs box5620_12_gram149_run0 0 0 3 9 (-162335912748310) false = box5620_12_gram149_left := by decide +kernel

private def box5620_12_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram149_run0 0 0 3 9 (-162335912748310) true).map Grid.toRows)
private def box5620_12_gram149_right : Option (Grid 12) := box5620_12_gram149_rightRows.map Grid.ofRows
private theorem box5620_12_gram149_right_eq : splitChild? row5620Orientation.signs box5620_12_gram149_run0 0 0 3 9 (-162335912748310) true = box5620_12_gram149_right := by decide +kernel

private def box5620_12_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram149_left.bind (run row5620Orientation.signs 8 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093976350627691a09121909130931065a7a6976097907676936093907397639063))).map Grid.toRows)
private def box5620_12_gram150_run0 : Option (Grid 12) := box5620_12_gram150_run0Rows.map Grid.ofRows
private theorem box5620_12_gram150_run0_eq : (box5620_12_gram149_left.bind (run row5620Orientation.signs 8 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093976350627691a09121909130931065a7a6976097907676936093907397639063)) = box5620_12_gram150_run0 := by decide +kernel

private def box5620_12_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram150_run0.bind (run row5620Orientation.signs 8 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093976350627691a09121909130931065a7))).map Grid.toRows)
private def box5620_12_gram150_run8 : Option (Grid 12) := box5620_12_gram150_run8Rows.map Grid.ofRows
private theorem box5620_12_gram150_run8_eq : (box5620_12_gram150_run0.bind (run row5620Orientation.signs 8 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093976350627691a09121909130931065a7)) = box5620_12_gram150_run8 := by decide +kernel

private def box5620_12_gram150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram150_run8.bind (run row5620Orientation.signs 8 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093))).map Grid.toRows)
private def box5620_12_gram150_run16 : Option (Grid 12) := box5620_12_gram150_run16Rows.map Grid.ofRows
private theorem box5620_12_gram150_run16_eq : (box5620_12_gram150_run8.bind (run row5620Orientation.signs 8 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093)) = box5620_12_gram150_run16 := by decide +kernel

private def box5620_12_gram150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram150_run16.bind (run row5620Orientation.signs 8 0x975295a075a075907290a0975097907672a5a2957093509276919261))).map Grid.toRows)
private def box5620_12_gram150_run24 : Option (Grid 12) := box5620_12_gram150_run24Rows.map Grid.ofRows
private theorem box5620_12_gram150_run24_eq : (box5620_12_gram150_run16.bind (run row5620Orientation.signs 8 0x975295a075a075907290a0975097907672a5a2957093509276919261)) = box5620_12_gram150_run24 := by decide +kernel

private def box5620_12_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram150_run24.bind (run row5620Orientation.signs 6 0x975295a075a075907290a097))).map Grid.toRows)
private def box5620_12_gram150_run32 : Option (Grid 12) := box5620_12_gram150_run32Rows.map Grid.ofRows
private theorem box5620_12_gram150_run32_eq : (box5620_12_gram150_run24.bind (run row5620Orientation.signs 6 0x975295a075a075907290a097)) = box5620_12_gram150_run32 := by decide +kernel

private theorem box5620_12_gram150_run : box5620_12_gram149_left.bind (run row5620Orientation.signs 38 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093976350627691a09121909130931065a7a6976097907676936093907397639063) = box5620_12_gram150_run32 :=
  run_from_eq row5620Orientation.signs 8 30 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093976350627691a09121909130931065a7a6976097907676936093907397639063 box5620_12_gram150_run0_eq (run_from_eq row5620Orientation.signs 8 22 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093976350627691a09121909130931065a7 box5620_12_gram150_run8_eq (run_from_eq row5620Orientation.signs 8 14 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093 box5620_12_gram150_run16_eq (run_from_eq row5620Orientation.signs 8 6 0x975295a075a075907290a0975097907672a5a2957093509276919261 box5620_12_gram150_run24_eq (box5620_12_gram150_run32_eq))))

def box5620_12_gram150 : Tree 12 := .close 38 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093976350627691a09121909130931065a7a6976097907676936093907397639063
private theorem box5620_12_gram150_checked : box5620_12_gram150.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram149_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram150_run (by decide +kernel)

private def box5620_12_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram149_right.bind (run row5620Orientation.signs 1 0x7693))).map Grid.toRows)
private def box5620_12_gram151_run0 : Option (Grid 12) := box5620_12_gram151_run0Rows.map Grid.ofRows
private theorem box5620_12_gram151_run0_eq : (box5620_12_gram149_right.bind (run row5620Orientation.signs 1 0x7693)) = box5620_12_gram151_run0 := by decide +kernel

private theorem box5620_12_gram151_run : box5620_12_gram149_right.bind (run row5620Orientation.signs 1 0x7693) = box5620_12_gram151_run0 :=
  box5620_12_gram151_run0_eq

private def box5620_12_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram151_run0 0 0 7 9 (-49338460039981) false).map Grid.toRows)
private def box5620_12_gram151_left : Option (Grid 12) := box5620_12_gram151_leftRows.map Grid.ofRows
private theorem box5620_12_gram151_left_eq : splitChild? row5620Orientation.signs box5620_12_gram151_run0 0 0 7 9 (-49338460039981) false = box5620_12_gram151_left := by decide +kernel

private def box5620_12_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram151_run0 0 0 7 9 (-49338460039981) true).map Grid.toRows)
private def box5620_12_gram151_right : Option (Grid 12) := box5620_12_gram151_rightRows.map Grid.ofRows
private theorem box5620_12_gram151_right_eq : splitChild? row5620Orientation.signs box5620_12_gram151_run0 0 0 7 9 (-49338460039981) true = box5620_12_gram151_right := by decide +kernel

private theorem box5620_12_gram152_run : box5620_12_gram151_left.bind (run row5620Orientation.signs 0 0x0) = box5620_12_gram151_left :=
  run_from_zero row5620Orientation.signs 0 box5620_12_gram151_left

private def box5620_12_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram151_left 0 0 1 9 (47077777583876) false).map Grid.toRows)
private def box5620_12_gram152_left : Option (Grid 12) := box5620_12_gram152_leftRows.map Grid.ofRows
private theorem box5620_12_gram152_left_eq : splitChild? row5620Orientation.signs box5620_12_gram151_left 0 0 1 9 (47077777583876) false = box5620_12_gram152_left := by decide +kernel

private def box5620_12_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram151_left 0 0 1 9 (47077777583876) true).map Grid.toRows)
private def box5620_12_gram152_right : Option (Grid 12) := box5620_12_gram152_rightRows.map Grid.ofRows
private theorem box5620_12_gram152_right_eq : splitChild? row5620Orientation.signs box5620_12_gram151_left 0 0 1 9 (47077777583876) true = box5620_12_gram152_right := by decide +kernel

private def box5620_12_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram152_left.bind (run row5620Orientation.signs 8 0x72a5a2959572a291759072902190907272a5a2957590729095a2a2912190a176a29595a25062a691a2919261219065a7a697a197619771969076a29560737691))).map Grid.toRows)
private def box5620_12_gram153_run0 : Option (Grid 12) := box5620_12_gram153_run0Rows.map Grid.ofRows
private theorem box5620_12_gram153_run0_eq : (box5620_12_gram152_left.bind (run row5620Orientation.signs 8 0x72a5a2959572a291759072902190907272a5a2957590729095a2a2912190a176a29595a25062a691a2919261219065a7a697a197619771969076a29560737691)) = box5620_12_gram153_run0 := by decide +kernel

private def box5620_12_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram153_run0.bind (run row5620Orientation.signs 8 0x72a5a2959572a291759072902190907272a5a2957590729095a2a2912190a176a29595a25062a691a2919261219065a7))).map Grid.toRows)
private def box5620_12_gram153_run8 : Option (Grid 12) := box5620_12_gram153_run8Rows.map Grid.ofRows
private theorem box5620_12_gram153_run8_eq : (box5620_12_gram153_run0.bind (run row5620Orientation.signs 8 0x72a5a2959572a291759072902190907272a5a2957590729095a2a2912190a176a29595a25062a691a2919261219065a7)) = box5620_12_gram153_run8 := by decide +kernel

private def box5620_12_gram153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram153_run8.bind (run row5620Orientation.signs 8 0x72a5a2959572a291759072902190907272a5a2957590729095a2a2912190a176))).map Grid.toRows)
private def box5620_12_gram153_run16 : Option (Grid 12) := box5620_12_gram153_run16Rows.map Grid.ofRows
private theorem box5620_12_gram153_run16_eq : (box5620_12_gram153_run8.bind (run row5620Orientation.signs 8 0x72a5a2959572a291759072902190907272a5a2957590729095a2a2912190a176)) = box5620_12_gram153_run16 := by decide +kernel

private def box5620_12_gram153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram153_run16.bind (run row5620Orientation.signs 8 0x72a5a2959572a2917590729021909072))).map Grid.toRows)
private def box5620_12_gram153_run24 : Option (Grid 12) := box5620_12_gram153_run24Rows.map Grid.ofRows
private theorem box5620_12_gram153_run24_eq : (box5620_12_gram153_run16.bind (run row5620Orientation.signs 8 0x72a5a2959572a2917590729021909072)) = box5620_12_gram153_run24 := by decide +kernel

private theorem box5620_12_gram153_run : box5620_12_gram152_left.bind (run row5620Orientation.signs 32 0x72a5a2959572a291759072902190907272a5a2957590729095a2a2912190a176a29595a25062a691a2919261219065a7a697a197619771969076a29560737691) = box5620_12_gram153_run24 :=
  run_from_eq row5620Orientation.signs 8 24 0x72a5a2959572a291759072902190907272a5a2957590729095a2a2912190a176a29595a25062a691a2919261219065a7a697a197619771969076a29560737691 box5620_12_gram153_run0_eq (run_from_eq row5620Orientation.signs 8 16 0x72a5a2959572a291759072902190907272a5a2957590729095a2a2912190a176a29595a25062a691a2919261219065a7 box5620_12_gram153_run8_eq (run_from_eq row5620Orientation.signs 8 8 0x72a5a2959572a291759072902190907272a5a2957590729095a2a2912190a176 box5620_12_gram153_run16_eq (box5620_12_gram153_run24_eq)))

def box5620_12_gram153 : Tree 12 := .close 32 0x72a5a2959572a291759072902190907272a5a2957590729095a2a2912190a176a29595a25062a691a2919261219065a7a697a197619771969076a29560737691
private theorem box5620_12_gram153_checked : box5620_12_gram153.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram152_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram153_run (by decide +kernel)

private theorem box5620_12_gram154_run : box5620_12_gram152_right.bind (run row5620Orientation.signs 0 0x0) = box5620_12_gram152_right :=
  run_from_zero row5620Orientation.signs 0 box5620_12_gram152_right

private def box5620_12_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram152_right 0 0 3 9 (-145938007559184) false).map Grid.toRows)
private def box5620_12_gram154_left : Option (Grid 12) := box5620_12_gram154_leftRows.map Grid.ofRows
private theorem box5620_12_gram154_left_eq : splitChild? row5620Orientation.signs box5620_12_gram152_right 0 0 3 9 (-145938007559184) false = box5620_12_gram154_left := by decide +kernel

private def box5620_12_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram152_right 0 0 3 9 (-145938007559184) true).map Grid.toRows)
private def box5620_12_gram154_right : Option (Grid 12) := box5620_12_gram154_rightRows.map Grid.ofRows
private theorem box5620_12_gram154_right_eq : splitChild? row5620Orientation.signs box5620_12_gram152_right 0 0 3 9 (-145938007559184) true = box5620_12_gram154_right := by decide +kernel

private def box5620_12_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram154_left.bind (run row5620Orientation.signs 8 0xb972b9424291b29072902190b980927072b8b087879692868294b98487b3b4834283b083b973b243b04380628291429198414230813042103210b38787b3b483b073804380628291409121906097b387879683968194769370939073906398434391))).map Grid.toRows)
private def box5620_12_gram155_run0 : Option (Grid 12) := box5620_12_gram155_run0Rows.map Grid.ofRows
private theorem box5620_12_gram155_run0_eq : (box5620_12_gram154_left.bind (run row5620Orientation.signs 8 0xb972b9424291b29072902190b980927072b8b087879692868294b98487b3b4834283b083b973b243b04380628291429198414230813042103210b38787b3b483b073804380628291409121906097b387879683968194769370939073906398434391)) = box5620_12_gram155_run0 := by decide +kernel

private def box5620_12_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram155_run0.bind (run row5620Orientation.signs 8 0xb972b9424291b29072902190b980927072b8b087879692868294b98487b3b4834283b083b973b243b04380628291429198414230813042103210b38787b3b483b073804380628291409121906097b3878796))).map Grid.toRows)
private def box5620_12_gram155_run8 : Option (Grid 12) := box5620_12_gram155_run8Rows.map Grid.ofRows
private theorem box5620_12_gram155_run8_eq : (box5620_12_gram155_run0.bind (run row5620Orientation.signs 8 0xb972b9424291b29072902190b980927072b8b087879692868294b98487b3b4834283b083b973b243b04380628291429198414230813042103210b38787b3b483b073804380628291409121906097b3878796)) = box5620_12_gram155_run8 := by decide +kernel

private def box5620_12_gram155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram155_run8.bind (run row5620Orientation.signs 8 0xb972b9424291b29072902190b980927072b8b087879692868294b98487b3b4834283b083b973b243b04380628291429198414230813042103210b38787b3b483b073))).map Grid.toRows)
private def box5620_12_gram155_run16 : Option (Grid 12) := box5620_12_gram155_run16Rows.map Grid.ofRows
private theorem box5620_12_gram155_run16_eq : (box5620_12_gram155_run8.bind (run row5620Orientation.signs 8 0xb972b9424291b29072902190b980927072b8b087879692868294b98487b3b4834283b083b973b243b04380628291429198414230813042103210b38787b3b483b073)) = box5620_12_gram155_run16 := by decide +kernel

private def box5620_12_gram155_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram155_run16.bind (run row5620Orientation.signs 8 0xb972b9424291b29072902190b980927072b8b087879692868294b98487b3b4834283b083b973b243b0438062829142919841))).map Grid.toRows)
private def box5620_12_gram155_run24 : Option (Grid 12) := box5620_12_gram155_run24Rows.map Grid.ofRows
private theorem box5620_12_gram155_run24_eq : (box5620_12_gram155_run16.bind (run row5620Orientation.signs 8 0xb972b9424291b29072902190b980927072b8b087879692868294b98487b3b4834283b083b973b243b0438062829142919841)) = box5620_12_gram155_run24 := by decide +kernel

private def box5620_12_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram155_run24.bind (run row5620Orientation.signs 8 0xb972b9424291b29072902190b980927072b8b087879692868294b98487b3b4834283))).map Grid.toRows)
private def box5620_12_gram155_run32 : Option (Grid 12) := box5620_12_gram155_run32Rows.map Grid.ofRows
private theorem box5620_12_gram155_run32_eq : (box5620_12_gram155_run24.bind (run row5620Orientation.signs 8 0xb972b9424291b29072902190b980927072b8b087879692868294b98487b3b4834283)) = box5620_12_gram155_run32 := by decide +kernel

private def box5620_12_gram155_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram155_run32.bind (run row5620Orientation.signs 8 0xb972b9424291b29072902190b980927072b8))).map Grid.toRows)
private def box5620_12_gram155_run40 : Option (Grid 12) := box5620_12_gram155_run40Rows.map Grid.ofRows
private theorem box5620_12_gram155_run40_eq : (box5620_12_gram155_run32.bind (run row5620Orientation.signs 8 0xb972b9424291b29072902190b980927072b8)) = box5620_12_gram155_run40 := by decide +kernel

private def box5620_12_gram155_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram155_run40.bind (run row5620Orientation.signs 1 0xb972))).map Grid.toRows)
private def box5620_12_gram155_run48 : Option (Grid 12) := box5620_12_gram155_run48Rows.map Grid.ofRows
private theorem box5620_12_gram155_run48_eq : (box5620_12_gram155_run40.bind (run row5620Orientation.signs 1 0xb972)) = box5620_12_gram155_run48 := by decide +kernel

private theorem box5620_12_gram155_run : box5620_12_gram154_left.bind (run row5620Orientation.signs 49 0xb972b9424291b29072902190b980927072b8b087879692868294b98487b3b4834283b083b973b243b04380628291429198414230813042103210b38787b3b483b073804380628291409121906097b387879683968194769370939073906398434391) = box5620_12_gram155_run48 :=
  run_from_eq row5620Orientation.signs 8 41 0xb972b9424291b29072902190b980927072b8b087879692868294b98487b3b4834283b083b973b243b04380628291429198414230813042103210b38787b3b483b073804380628291409121906097b387879683968194769370939073906398434391 box5620_12_gram155_run0_eq (run_from_eq row5620Orientation.signs 8 33 0xb972b9424291b29072902190b980927072b8b087879692868294b98487b3b4834283b083b973b243b04380628291429198414230813042103210b38787b3b483b073804380628291409121906097b3878796 box5620_12_gram155_run8_eq (run_from_eq row5620Orientation.signs 8 25 0xb972b9424291b29072902190b980927072b8b087879692868294b98487b3b4834283b083b973b243b04380628291429198414230813042103210b38787b3b483b073 box5620_12_gram155_run16_eq (run_from_eq row5620Orientation.signs 8 17 0xb972b9424291b29072902190b980927072b8b087879692868294b98487b3b4834283b083b973b243b0438062829142919841 box5620_12_gram155_run24_eq (run_from_eq row5620Orientation.signs 8 9 0xb972b9424291b29072902190b980927072b8b087879692868294b98487b3b4834283 box5620_12_gram155_run32_eq (run_from_eq row5620Orientation.signs 8 1 0xb972b9424291b29072902190b980927072b8 box5620_12_gram155_run40_eq (box5620_12_gram155_run48_eq))))))

def box5620_12_gram155 : Tree 12 := .close 49 0xb972b9424291b29072902190b980927072b8b087879692868294b98487b3b4834283b083b973b243b04380628291429198414230813042103210b38787b3b483b073804380628291409121906097b387879683968194769370939073906398434391
private theorem box5620_12_gram155_checked : box5620_12_gram155.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram154_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram155_run (by decide +kernel)

private def box5620_12_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram154_right.bind (run row5620Orientation.signs 8 0x21303210a06350627290213065a7a697a39760973296769370939063))).map Grid.toRows)
private def box5620_12_gram156_run0 : Option (Grid 12) := box5620_12_gram156_run0Rows.map Grid.ofRows
private theorem box5620_12_gram156_run0_eq : (box5620_12_gram154_right.bind (run row5620Orientation.signs 8 0x21303210a06350627290213065a7a697a39760973296769370939063)) = box5620_12_gram156_run0 := by decide +kernel

private def box5620_12_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram156_run0.bind (run row5620Orientation.signs 6 0x21303210a063506272902130))).map Grid.toRows)
private def box5620_12_gram156_run8 : Option (Grid 12) := box5620_12_gram156_run8Rows.map Grid.ofRows
private theorem box5620_12_gram156_run8_eq : (box5620_12_gram156_run0.bind (run row5620Orientation.signs 6 0x21303210a063506272902130)) = box5620_12_gram156_run8 := by decide +kernel

private theorem box5620_12_gram156_run : box5620_12_gram154_right.bind (run row5620Orientation.signs 14 0x21303210a06350627290213065a7a697a39760973296769370939063) = box5620_12_gram156_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x21303210a06350627290213065a7a697a39760973296769370939063 box5620_12_gram156_run0_eq (box5620_12_gram156_run8_eq)

private def box5620_12_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram156_run8 0 0 7 9 (-60713609317743) false).map Grid.toRows)
private def box5620_12_gram156_left : Option (Grid 12) := box5620_12_gram156_leftRows.map Grid.ofRows
private theorem box5620_12_gram156_left_eq : splitChild? row5620Orientation.signs box5620_12_gram156_run8 0 0 7 9 (-60713609317743) false = box5620_12_gram156_left := by decide +kernel

private def box5620_12_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram156_run8 0 0 7 9 (-60713609317743) true).map Grid.toRows)
private def box5620_12_gram156_right : Option (Grid 12) := box5620_12_gram156_rightRows.map Grid.ofRows
private theorem box5620_12_gram156_right_eq : splitChild? row5620Orientation.signs box5620_12_gram156_run8 0 0 7 9 (-60713609317743) true = box5620_12_gram156_right := by decide +kernel

private def box5620_12_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram156_left.bind (run row5620Orientation.signs 8 0x312032972197927672a57590a29772a5a295a29195a07590a173a063506295a065a7a697a397a0977693))).map Grid.toRows)
private def box5620_12_gram157_run0 : Option (Grid 12) := box5620_12_gram157_run0Rows.map Grid.ofRows
private theorem box5620_12_gram157_run0_eq : (box5620_12_gram156_left.bind (run row5620Orientation.signs 8 0x312032972197927672a57590a29772a5a295a29195a07590a173a063506295a065a7a697a397a0977693)) = box5620_12_gram157_run0 := by decide +kernel

private def box5620_12_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram157_run0.bind (run row5620Orientation.signs 8 0x312032972197927672a57590a29772a5a295a29195a07590a173))).map Grid.toRows)
private def box5620_12_gram157_run8 : Option (Grid 12) := box5620_12_gram157_run8Rows.map Grid.ofRows
private theorem box5620_12_gram157_run8_eq : (box5620_12_gram157_run0.bind (run row5620Orientation.signs 8 0x312032972197927672a57590a29772a5a295a29195a07590a173)) = box5620_12_gram157_run8 := by decide +kernel

private def box5620_12_gram157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram157_run8.bind (run row5620Orientation.signs 5 0x312032972197927672a5))).map Grid.toRows)
private def box5620_12_gram157_run16 : Option (Grid 12) := box5620_12_gram157_run16Rows.map Grid.ofRows
private theorem box5620_12_gram157_run16_eq : (box5620_12_gram157_run8.bind (run row5620Orientation.signs 5 0x312032972197927672a5)) = box5620_12_gram157_run16 := by decide +kernel

private theorem box5620_12_gram157_run : box5620_12_gram156_left.bind (run row5620Orientation.signs 21 0x312032972197927672a57590a29772a5a295a29195a07590a173a063506295a065a7a697a397a0977693) = box5620_12_gram157_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x312032972197927672a57590a29772a5a295a29195a07590a173a063506295a065a7a697a397a0977693 box5620_12_gram157_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x312032972197927672a57590a29772a5a295a29195a07590a173 box5620_12_gram157_run8_eq (box5620_12_gram157_run16_eq))

def box5620_12_gram157 : Tree 12 := .close 21 0x312032972197927672a57590a29772a5a295a29195a07590a173a063506295a065a7a697a397a0977693
private theorem box5620_12_gram157_checked : box5620_12_gram157.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram156_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram157_run (by decide +kernel)

private def box5620_12_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram156_right.bind (run row5620Orientation.signs 8 0x72a57590a29772a5a295a29195a07590a173a063506295a0729065a7a697a397a09760979073))).map Grid.toRows)
private def box5620_12_gram158_run0 : Option (Grid 12) := box5620_12_gram158_run0Rows.map Grid.ofRows
private theorem box5620_12_gram158_run0_eq : (box5620_12_gram156_right.bind (run row5620Orientation.signs 8 0x72a57590a29772a5a295a29195a07590a173a063506295a0729065a7a697a397a09760979073)) = box5620_12_gram158_run0 := by decide +kernel

private def box5620_12_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram158_run0.bind (run row5620Orientation.signs 8 0x72a57590a29772a5a295a29195a07590a173a0635062))).map Grid.toRows)
private def box5620_12_gram158_run8 : Option (Grid 12) := box5620_12_gram158_run8Rows.map Grid.ofRows
private theorem box5620_12_gram158_run8_eq : (box5620_12_gram158_run0.bind (run row5620Orientation.signs 8 0x72a57590a29772a5a295a29195a07590a173a0635062)) = box5620_12_gram158_run8 := by decide +kernel

private def box5620_12_gram158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram158_run8.bind (run row5620Orientation.signs 3 0x72a57590a297))).map Grid.toRows)
private def box5620_12_gram158_run16 : Option (Grid 12) := box5620_12_gram158_run16Rows.map Grid.ofRows
private theorem box5620_12_gram158_run16_eq : (box5620_12_gram158_run8.bind (run row5620Orientation.signs 3 0x72a57590a297)) = box5620_12_gram158_run16 := by decide +kernel

private theorem box5620_12_gram158_run : box5620_12_gram156_right.bind (run row5620Orientation.signs 19 0x72a57590a29772a5a295a29195a07590a173a063506295a0729065a7a697a397a09760979073) = box5620_12_gram158_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0x72a57590a29772a5a295a29195a07590a173a063506295a0729065a7a697a397a09760979073 box5620_12_gram158_run0_eq (run_from_eq row5620Orientation.signs 8 3 0x72a57590a29772a5a295a29195a07590a173a0635062 box5620_12_gram158_run8_eq (box5620_12_gram158_run16_eq))

def box5620_12_gram158 : Tree 12 := .close 19 0x72a57590a29772a5a295a29195a07590a173a063506295a0729065a7a697a397a09760979073
private theorem box5620_12_gram158_checked : box5620_12_gram158.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram156_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram158_run (by decide +kernel)

def box5620_12_gram156 : Tree 12 := .split 14 0x21303210a06350627290213065a7a697a39760973296769370939063 7 9 (-60713609317743) box5620_12_gram157 box5620_12_gram158
private theorem box5620_12_gram156_checked : box5620_12_gram156.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram154_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram156_run box5620_12_gram156_left_eq box5620_12_gram156_right_eq box5620_12_gram157_checked box5620_12_gram158_checked

def box5620_12_gram154 : Tree 12 := .split 0 0x0 3 9 (-145938007559184) box5620_12_gram155 box5620_12_gram156
private theorem box5620_12_gram154_checked : box5620_12_gram154.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram152_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram154_run box5620_12_gram154_left_eq box5620_12_gram154_right_eq box5620_12_gram155_checked box5620_12_gram156_checked

def box5620_12_gram152 : Tree 12 := .split 0 0x0 1 9 (47077777583876) box5620_12_gram153 box5620_12_gram154
private theorem box5620_12_gram152_checked : box5620_12_gram152.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram151_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram152_run box5620_12_gram152_left_eq box5620_12_gram152_right_eq box5620_12_gram153_checked box5620_12_gram154_checked

private def box5620_12_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram151_right.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b387879692869076819487b3984180318396819481628062219098706097b387927682769176907672a587b3b97380624391a2617031729061976097b387719682769176907687b3a173807370317290219083b7a697a39761976097b387879671969076907360737691))).map Grid.toRows)
private def box5620_12_gram159_run0 : Option (Grid 12) := box5620_12_gram159_run0Rows.map Grid.ofRows
private theorem box5620_12_gram159_run0_eq : (box5620_12_gram151_right.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b387879692869076819487b3984180318396819481628062219098706097b387927682769176907672a587b3b97380624391a2617031729061976097b387719682769176907687b3a173807370317290219083b7a697a39761976097b387879671969076907360737691)) = box5620_12_gram159_run0 := by decide +kernel

private def box5620_12_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram159_run0.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b387879692869076819487b3984180318396819481628062219098706097b387927682769176907672a587b3b97380624391a2617031729061976097b387719682769176907687b3a173807370317290219083b7a697a3976197))).map Grid.toRows)
private def box5620_12_gram159_run8 : Option (Grid 12) := box5620_12_gram159_run8Rows.map Grid.ofRows
private theorem box5620_12_gram159_run8_eq : (box5620_12_gram159_run0.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b387879692869076819487b3984180318396819481628062219098706097b387927682769176907672a587b3b97380624391a2617031729061976097b387719682769176907687b3a173807370317290219083b7a697a3976197)) = box5620_12_gram159_run8 := by decide +kernel

private def box5620_12_gram159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram159_run8.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b387879692869076819487b3984180318396819481628062219098706097b387927682769176907672a587b3b97380624391a2617031729061976097b387719682769176907687b3a173))).map Grid.toRows)
private def box5620_12_gram159_run16 : Option (Grid 12) := box5620_12_gram159_run16Rows.map Grid.ofRows
private theorem box5620_12_gram159_run16_eq : (box5620_12_gram159_run8.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b387879692869076819487b3984180318396819481628062219098706097b387927682769176907672a587b3b97380624391a2617031729061976097b387719682769176907687b3a173)) = box5620_12_gram159_run16 := by decide +kernel

private def box5620_12_gram159_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram159_run16.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b387879692869076819487b3984180318396819481628062219098706097b387927682769176907672a587b3b97380624391a261703172906197))).map Grid.toRows)
private def box5620_12_gram159_run24 : Option (Grid 12) := box5620_12_gram159_run24Rows.map Grid.ofRows
private theorem box5620_12_gram159_run24_eq : (box5620_12_gram159_run16.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b387879692869076819487b3984180318396819481628062219098706097b387927682769176907672a587b3b97380624391a261703172906197)) = box5620_12_gram159_run24 := by decide +kernel

private def box5620_12_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram159_run24.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b387879692869076819487b3984180318396819481628062219098706097b387927682769176907672a5))).map Grid.toRows)
private def box5620_12_gram159_run32 : Option (Grid 12) := box5620_12_gram159_run32Rows.map Grid.ofRows
private theorem box5620_12_gram159_run32_eq : (box5620_12_gram159_run24.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b387879692869076819487b3984180318396819481628062219098706097b387927682769176907672a5)) = box5620_12_gram159_run32 := by decide +kernel

private def box5620_12_gram159_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram159_run32.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b387879692869076819487b39841803183968194816280622190))).map Grid.toRows)
private def box5620_12_gram159_run40 : Option (Grid 12) := box5620_12_gram159_run40Rows.map Grid.ofRows
private theorem box5620_12_gram159_run40_eq : (box5620_12_gram159_run32.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b387879692869076819487b39841803183968194816280622190)) = box5620_12_gram159_run40 := by decide +kernel

private def box5620_12_gram159_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram159_run40.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b3878796928690768194))).map Grid.toRows)
private def box5620_12_gram159_run48 : Option (Grid 12) := box5620_12_gram159_run48Rows.map Grid.ofRows
private theorem box5620_12_gram159_run48_eq : (box5620_12_gram159_run40.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b3878796928690768194)) = box5620_12_gram159_run48 := by decide +kernel

private def box5620_12_gram159_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram159_run48.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a26198417290))).map Grid.toRows)
private def box5620_12_gram159_run56 : Option (Grid 12) := box5620_12_gram159_run56Rows.map Grid.ofRows
private theorem box5620_12_gram159_run56_eq : (box5620_12_gram159_run48.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a26198417290)) = box5620_12_gram159_run56 := by decide +kernel

private def box5620_12_gram159_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram159_run56.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b984))).map Grid.toRows)
private def box5620_12_gram159_run64 : Option (Grid 12) := box5620_12_gram159_run64Rows.map Grid.ofRows
private theorem box5620_12_gram159_run64_eq : (box5620_12_gram159_run56.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b984)) = box5620_12_gram159_run64 := by decide +kernel

private def box5620_12_gram159_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram159_run64.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7))).map Grid.toRows)
private def box5620_12_gram159_run72 : Option (Grid 12) := box5620_12_gram159_run72Rows.map Grid.ofRows
private theorem box5620_12_gram159_run72_eq : (box5620_12_gram159_run64.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7)) = box5620_12_gram159_run72 := by decide +kernel

private def box5620_12_gram159_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram159_run72.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b97281628062))).map Grid.toRows)
private def box5620_12_gram159_run80 : Option (Grid 12) := box5620_12_gram159_run80Rows.map Grid.ofRows
private theorem box5620_12_gram159_run80_eq : (box5620_12_gram159_run72.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b97281628062)) = box5620_12_gram159_run80 := by decide +kernel

private def box5620_12_gram159_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram159_run80.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194))).map Grid.toRows)
private def box5620_12_gram159_run88 : Option (Grid 12) := box5620_12_gram159_run88Rows.map Grid.ofRows
private theorem box5620_12_gram159_run88_eq : (box5620_12_gram159_run80.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194)) = box5620_12_gram159_run88 := by decide +kernel

private def box5620_12_gram159_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram159_run88.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190))).map Grid.toRows)
private def box5620_12_gram159_run96 : Option (Grid 12) := box5620_12_gram159_run96Rows.map Grid.ofRows
private theorem box5620_12_gram159_run96_eq : (box5620_12_gram159_run88.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190)) = box5620_12_gram159_run96 := by decide +kernel

private def box5620_12_gram159_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram159_run96.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b9728162))).map Grid.toRows)
private def box5620_12_gram159_run104 : Option (Grid 12) := box5620_12_gram159_run104Rows.map Grid.ofRows
private theorem box5620_12_gram159_run104_eq : (box5620_12_gram159_run96.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b9728162)) = box5620_12_gram159_run104 := by decide +kernel

private def box5620_12_gram159_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram159_run104.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b387879672969286))).map Grid.toRows)
private def box5620_12_gram159_run112 : Option (Grid 12) := box5620_12_gram159_run112Rows.map Grid.ofRows
private theorem box5620_12_gram159_run112_eq : (box5620_12_gram159_run104.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b387879672969286)) = box5620_12_gram159_run112 := by decide +kernel

private def box5620_12_gram159_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram159_run112.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b2907290))).map Grid.toRows)
private def box5620_12_gram159_run120 : Option (Grid 12) := box5620_12_gram159_run120Rows.map Grid.ofRows
private theorem box5620_12_gram159_run120_eq : (box5620_12_gram159_run112.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b2907290)) = box5620_12_gram159_run120 := by decide +kernel

private def box5620_12_gram159_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram159_run120.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483))).map Grid.toRows)
private def box5620_12_gram159_run128 : Option (Grid 12) := box5620_12_gram159_run128Rows.map Grid.ofRows
private theorem box5620_12_gram159_run128_eq : (box5620_12_gram159_run120.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483)) = box5620_12_gram159_run128 := by decide +kernel

private def box5620_12_gram159_run136Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram159_run128.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b087))).map Grid.toRows)
private def box5620_12_gram159_run136 : Option (Grid 12) := box5620_12_gram159_run136Rows.map Grid.ofRows
private theorem box5620_12_gram159_run136_eq : (box5620_12_gram159_run128.bind (run row5620Orientation.signs 8 0xb097b0929072b9819841b290b98072b882b781b7b297b087)) = box5620_12_gram159_run136 := by decide +kernel

private def box5620_12_gram159_run144Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram159_run136.bind (run row5620Orientation.signs 4 0xb097b0929072b981))).map Grid.toRows)
private def box5620_12_gram159_run144 : Option (Grid 12) := box5620_12_gram159_run144Rows.map Grid.ofRows
private theorem box5620_12_gram159_run144_eq : (box5620_12_gram159_run136.bind (run row5620Orientation.signs 4 0xb097b0929072b981)) = box5620_12_gram159_run144 := by decide +kernel

private theorem box5620_12_gram159_run : box5620_12_gram151_right.bind (run row5620Orientation.signs 148 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b387879692869076819487b3984180318396819481628062219098706097b387927682769176907672a587b3b97380624391a2617031729061976097b387719682769176907687b3a173807370317290219083b7a697a39761976097b387879671969076907360737691) = box5620_12_gram159_run144 :=
  run_from_eq row5620Orientation.signs 8 140 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b387879692869076819487b3984180318396819481628062219098706097b387927682769176907672a587b3b97380624391a2617031729061976097b387719682769176907687b3a173807370317290219083b7a697a39761976097b387879671969076907360737691 box5620_12_gram159_run0_eq (run_from_eq row5620Orientation.signs 8 132 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b387879692869076819487b3984180318396819481628062219098706097b387927682769176907672a587b3b97380624391a2617031729061976097b387719682769176907687b3a173807370317290219083b7a697a3976197 box5620_12_gram159_run8_eq (run_from_eq row5620Orientation.signs 8 124 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b387879692869076819487b3984180318396819481628062219098706097b387927682769176907672a587b3b97380624391a2617031729061976097b387719682769176907687b3a173 box5620_12_gram159_run16_eq (run_from_eq row5620Orientation.signs 8 116 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b387879692869076819487b3984180318396819481628062219098706097b387927682769176907672a587b3b97380624391a261703172906197 box5620_12_gram159_run24_eq (run_from_eq row5620Orientation.signs 8 108 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b387879692869076819487b3984180318396819481628062219098706097b387927682769176907672a5 box5620_12_gram159_run32_eq (run_from_eq row5620Orientation.signs 8 100 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b387879692869076819487b39841803183968194816280622190 box5620_12_gram159_run40_eq (run_from_eq row5620Orientation.signs 8 92 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b3878796928690768194 box5620_12_gram159_run48_eq (run_from_eq row5620Orientation.signs 8 84 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a26198417290 box5620_12_gram159_run56_eq (run_from_eq row5620Orientation.signs 8 76 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b984 box5620_12_gram159_run64_eq (run_from_eq row5620Orientation.signs 8 68 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7 box5620_12_gram159_run72_eq (run_from_eq row5620Orientation.signs 8 60 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b97281628062 box5620_12_gram159_run80_eq (run_from_eq row5620Orientation.signs 8 52 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194 box5620_12_gram159_run88_eq (run_from_eq row5620Orientation.signs 8 44 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190 box5620_12_gram159_run96_eq (run_from_eq row5620Orientation.signs 8 36 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b9728162 box5620_12_gram159_run104_eq (run_from_eq row5620Orientation.signs 8 28 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b387879672969286 box5620_12_gram159_run112_eq (run_from_eq row5620Orientation.signs 8 20 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b2907290 box5620_12_gram159_run120_eq (run_from_eq row5620Orientation.signs 8 12 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483 box5620_12_gram159_run128_eq (run_from_eq row5620Orientation.signs 8 4 0xb097b0929072b9819841b290b98072b882b781b7b297b087 box5620_12_gram159_run136_eq (box5620_12_gram159_run144_eq))))))))))))))))))

def box5620_12_gram159 : Tree 12 := .close 148 0xb097b0929072b9819841b290b98072b882b781b7b297b08787967296928692768194b98487b3b483b183b192b972438198418031b29072902190987083b7b097b38787967296928692768194b98487b3b483b043b97281628062b052b29143819841b03172902190987083b7b38787969286927682768194b98487b3b483b183b192b972816280625062b291984172902190987083b765a7b387879692869276827672a58194b98487b3b483b18381624091a261984172902190987083b7b387879692869076819487b3984180318396819481628062219098706097b387927682769176907672a587b3b97380624391a2617031729061976097b387719682769176907687b3a173807370317290219083b7a697a39761976097b387879671969076907360737691
private theorem box5620_12_gram159_checked : box5620_12_gram159.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram151_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram159_run (by decide +kernel)

def box5620_12_gram151 : Tree 12 := .split 1 0x7693 7 9 (-49338460039981) box5620_12_gram152 box5620_12_gram159
private theorem box5620_12_gram151_checked : box5620_12_gram151.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram149_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram151_run box5620_12_gram151_left_eq box5620_12_gram151_right_eq box5620_12_gram152_checked box5620_12_gram159_checked

def box5620_12_gram149 : Tree 12 := .split 2 0xa1737196 3 9 (-162335912748310) box5620_12_gram150 box5620_12_gram151
private theorem box5620_12_gram149_checked : box5620_12_gram149.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram148_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram149_run box5620_12_gram149_left_eq box5620_12_gram149_right_eq box5620_12_gram150_checked box5620_12_gram151_checked

private def box5620_12_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram148_right.bind (run row5620Orientation.signs 8 0x32103296928621868194984198219321813021303210839692862186819480628291984180318130806282918031839681949321))).map Grid.toRows)
private def box5620_12_gram160_run0 : Option (Grid 12) := box5620_12_gram160_run0Rows.map Grid.ofRows
private theorem box5620_12_gram160_run0_eq : (box5620_12_gram148_right.bind (run row5620Orientation.signs 8 0x32103296928621868194984198219321813021303210839692862186819480628291984180318130806282918031839681949321)) = box5620_12_gram160_run0 := by decide +kernel

private def box5620_12_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram160_run0.bind (run row5620Orientation.signs 8 0x321032969286218681949841982193218130213032108396928621868194806282919841))).map Grid.toRows)
private def box5620_12_gram160_run8 : Option (Grid 12) := box5620_12_gram160_run8Rows.map Grid.ofRows
private theorem box5620_12_gram160_run8_eq : (box5620_12_gram160_run0.bind (run row5620Orientation.signs 8 0x321032969286218681949841982193218130213032108396928621868194806282919841)) = box5620_12_gram160_run8 := by decide +kernel

private def box5620_12_gram160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram160_run8.bind (run row5620Orientation.signs 8 0x3210329692862186819498419821932181302130))).map Grid.toRows)
private def box5620_12_gram160_run16 : Option (Grid 12) := box5620_12_gram160_run16Rows.map Grid.ofRows
private theorem box5620_12_gram160_run16_eq : (box5620_12_gram160_run8.bind (run row5620Orientation.signs 8 0x3210329692862186819498419821932181302130)) = box5620_12_gram160_run16 := by decide +kernel

private def box5620_12_gram160_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram160_run16.bind (run row5620Orientation.signs 2 0x32103296))).map Grid.toRows)
private def box5620_12_gram160_run24 : Option (Grid 12) := box5620_12_gram160_run24Rows.map Grid.ofRows
private theorem box5620_12_gram160_run24_eq : (box5620_12_gram160_run16.bind (run row5620Orientation.signs 2 0x32103296)) = box5620_12_gram160_run24 := by decide +kernel

private theorem box5620_12_gram160_run : box5620_12_gram148_right.bind (run row5620Orientation.signs 26 0x32103296928621868194984198219321813021303210839692862186819480628291984180318130806282918031839681949321) = box5620_12_gram160_run24 :=
  run_from_eq row5620Orientation.signs 8 18 0x32103296928621868194984198219321813021303210839692862186819480628291984180318130806282918031839681949321 box5620_12_gram160_run0_eq (run_from_eq row5620Orientation.signs 8 10 0x321032969286218681949841982193218130213032108396928621868194806282919841 box5620_12_gram160_run8_eq (run_from_eq row5620Orientation.signs 8 2 0x3210329692862186819498419821932181302130 box5620_12_gram160_run16_eq (box5620_12_gram160_run24_eq)))

def box5620_12_gram160 : Tree 12 := .close 26 0x32103296928621868194984198219321813021303210839692862186819480628291984180318130806282918031839681949321
private theorem box5620_12_gram160_checked : box5620_12_gram160.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram148_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram160_run (by decide +kernel)

def box5620_12_gram148 : Tree 12 := .split 4 0xa397937676939073 1 9 (67567393683294) box5620_12_gram149 box5620_12_gram160
theorem box5620_12_gram148_checked : box5620_12_gram148.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram106_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram148_run box5620_12_gram148_left_eq box5620_12_gram148_right_eq box5620_12_gram149_checked box5620_12_gram160_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
