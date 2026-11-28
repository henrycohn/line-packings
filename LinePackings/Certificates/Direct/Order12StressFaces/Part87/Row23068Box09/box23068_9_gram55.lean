module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box09.Bounds

/-! # Gram checks for row 23068 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram43_right.bind (run row23068Orientation.signs 3 0x715371505310))).map Grid.toRows)
private def box23068_9_gram55_run0 : Option (Grid 12) := box23068_9_gram55_run0Rows.map Grid.ofRows
private theorem box23068_9_gram55_run0_eq : (box23068_9_gram43_right.bind (run row23068Orientation.signs 3 0x715371505310)) = box23068_9_gram55_run0 := by decide +kernel

private theorem box23068_9_gram55_run : box23068_9_gram43_right.bind (run row23068Orientation.signs 3 0x715371505310) = box23068_9_gram55_run0 :=
  box23068_9_gram55_run0_eq

private def box23068_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram55_run0 0 0 1 11 (96591384312919) false).map Grid.toRows)
private def box23068_9_gram55_left : Option (Grid 12) := box23068_9_gram55_leftRows.map Grid.ofRows
private theorem box23068_9_gram55_left_eq : splitChild? row23068Orientation.signs box23068_9_gram55_run0 0 0 1 11 (96591384312919) false = box23068_9_gram55_left := by decide +kernel

private def box23068_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram55_run0 0 0 1 11 (96591384312919) true).map Grid.toRows)
private def box23068_9_gram55_right : Option (Grid 12) := box23068_9_gram55_rightRows.map Grid.ofRows
private theorem box23068_9_gram55_right_eq : splitChild? row23068Orientation.signs box23068_9_gram55_run0 0 0 1 11 (96591384312919) true = box23068_9_gram55_right := by decide +kernel

private def box23068_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram55_left.bind (run row23068Orientation.signs 4 0xb796b96085b1b051))).map Grid.toRows)
private def box23068_9_gram56_run0 : Option (Grid 12) := box23068_9_gram56_run0Rows.map Grid.ofRows
private theorem box23068_9_gram56_run0_eq : (box23068_9_gram55_left.bind (run row23068Orientation.signs 4 0xb796b96085b1b051)) = box23068_9_gram56_run0 := by decide +kernel

private theorem box23068_9_gram56_run : box23068_9_gram55_left.bind (run row23068Orientation.signs 4 0xb796b96085b1b051) = box23068_9_gram56_run0 :=
  box23068_9_gram56_run0_eq

private def box23068_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram56_run0 0 0 0 5 (196735764425474) false).map Grid.toRows)
private def box23068_9_gram56_left : Option (Grid 12) := box23068_9_gram56_leftRows.map Grid.ofRows
private theorem box23068_9_gram56_left_eq : splitChild? row23068Orientation.signs box23068_9_gram56_run0 0 0 0 5 (196735764425474) false = box23068_9_gram56_left := by decide +kernel

private def box23068_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram56_run0 0 0 0 5 (196735764425474) true).map Grid.toRows)
private def box23068_9_gram56_right : Option (Grid 12) := box23068_9_gram56_rightRows.map Grid.ofRows
private theorem box23068_9_gram56_right_eq : splitChild? row23068Orientation.signs box23068_9_gram56_run0 0 0 0 5 (196735764425474) true = box23068_9_gram56_right := by decide +kernel

private def box23068_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram56_left.bind (run row23068Orientation.signs 32 0x7194a18474b1b75140518430719474b154b1b751b4904390b460719474b1b7514051b460719474b154b1b751405143b0b490b4604297719474b154b1b7514051b490b960b4607194605274b154b1b751b460651061b57194605275327132923165b091b061b074603210b7538753b73276327532b351b251b0513250215095305310))).map Grid.toRows)
private def box23068_9_gram57_run0 : Option (Grid 12) := box23068_9_gram57_run0Rows.map Grid.ofRows
private theorem box23068_9_gram57_run0_eq : (box23068_9_gram56_left.bind (run row23068Orientation.signs 32 0x7194a18474b1b75140518430719474b154b1b751b4904390b460719474b1b7514051b460719474b154b1b751405143b0b490b4604297719474b154b1b7514051b490b960b4607194605274b154b1b751b460651061b57194605275327132923165b091b061b074603210b7538753b73276327532b351b251b0513250215095305310)) = box23068_9_gram57_run0 := by decide +kernel

private def box23068_9_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram57_run0.bind (run row23068Orientation.signs 32 0x7194a18474b1b75140518430719474b154b1b751b4904390b460719474b1b7514051b460719474b154b1b751405143b0b490b4604297719474b154b1b7514051b490))).map Grid.toRows)
private def box23068_9_gram57_run32 : Option (Grid 12) := box23068_9_gram57_run32Rows.map Grid.ofRows
private theorem box23068_9_gram57_run32_eq : (box23068_9_gram57_run0.bind (run row23068Orientation.signs 32 0x7194a18474b1b75140518430719474b154b1b751b4904390b460719474b1b7514051b460719474b154b1b751405143b0b490b4604297719474b154b1b7514051b490)) = box23068_9_gram57_run32 := by decide +kernel

private def box23068_9_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram57_run32.bind (run row23068Orientation.signs 1 0x7194))).map Grid.toRows)
private def box23068_9_gram57_run64 : Option (Grid 12) := box23068_9_gram57_run64Rows.map Grid.ofRows
private theorem box23068_9_gram57_run64_eq : (box23068_9_gram57_run32.bind (run row23068Orientation.signs 1 0x7194)) = box23068_9_gram57_run64 := by decide +kernel

private theorem box23068_9_gram57_run : box23068_9_gram56_left.bind (run row23068Orientation.signs 65 0x7194a18474b1b75140518430719474b154b1b751b4904390b460719474b1b7514051b460719474b154b1b751405143b0b490b4604297719474b154b1b7514051b490b960b4607194605274b154b1b751b460651061b57194605275327132923165b091b061b074603210b7538753b73276327532b351b251b0513250215095305310) = box23068_9_gram57_run64 :=
  run_from_eq row23068Orientation.signs 32 33 0x7194a18474b1b75140518430719474b154b1b751b4904390b460719474b1b7514051b460719474b154b1b751405143b0b490b4604297719474b154b1b7514051b490b960b4607194605274b154b1b751b460651061b57194605275327132923165b091b061b074603210b7538753b73276327532b351b251b0513250215095305310 box23068_9_gram57_run0_eq (run_from_eq row23068Orientation.signs 32 1 0x7194a18474b1b75140518430719474b154b1b751b4904390b460719474b1b7514051b460719474b154b1b751405143b0b490b4604297719474b154b1b7514051b490 box23068_9_gram57_run32_eq (box23068_9_gram57_run64_eq))

private def box23068_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram57_run64 0 0 1 11 (89529699714514) false).map Grid.toRows)
private def box23068_9_gram57_left : Option (Grid 12) := box23068_9_gram57_leftRows.map Grid.ofRows
private theorem box23068_9_gram57_left_eq : splitChild? row23068Orientation.signs box23068_9_gram57_run64 0 0 1 11 (89529699714514) false = box23068_9_gram57_left := by decide +kernel

private def box23068_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram57_run64 0 0 1 11 (89529699714514) true).map Grid.toRows)
private def box23068_9_gram57_right : Option (Grid 12) := box23068_9_gram57_rightRows.map Grid.ofRows
private theorem box23068_9_gram57_right_eq : splitChild? row23068Orientation.signs box23068_9_gram57_run64 0 0 1 11 (89529699714514) true = box23068_9_gram57_right := by decide +kernel

private def box23068_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram57_left.bind (run row23068Orientation.signs 32 0x325442a35473a2734273745343a2753254b14371a27132717321b460a3b871a4a1944273a132ba71b75140514321a9b8a3b8a1947194a2734273a953a532a13274b154b1b781ba71b7514321b490b460a9b8a3b8a1b4719498b387a3a2734273b75374b1ba714261b751435140519531423191b061b0b490b960b460b310a3b87194a184b75384b174b154b1b781ba71b751b351b051b490b4608430))).map Grid.toRows)
private def box23068_9_gram58_run0 : Option (Grid 12) := box23068_9_gram58_run0Rows.map Grid.ofRows
private theorem box23068_9_gram58_run0_eq : (box23068_9_gram57_left.bind (run row23068Orientation.signs 32 0x325442a35473a2734273745343a2753254b14371a27132717321b460a3b871a4a1944273a132ba71b75140514321a9b8a3b8a1947194a2734273a953a532a13274b154b1b781ba71b7514321b490b460a9b8a3b8a1b4719498b387a3a2734273b75374b1ba714261b751435140519531423191b061b0b490b960b460b310a3b87194a184b75384b174b154b1b781ba71b751b351b051b490b4608430)) = box23068_9_gram58_run0 := by decide +kernel

private def box23068_9_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram58_run0.bind (run row23068Orientation.signs 32 0x325442a35473a2734273745343a2753254b14371a27132717321b460a3b871a4a1944273a132ba71b75140514321a9b8a3b8a1947194a2734273a953a532a13274b154b1b781ba71b7514321b490b460a9b8a3b8a1b4719498b387a3))).map Grid.toRows)
private def box23068_9_gram58_run32 : Option (Grid 12) := box23068_9_gram58_run32Rows.map Grid.ofRows
private theorem box23068_9_gram58_run32_eq : (box23068_9_gram58_run0.bind (run row23068Orientation.signs 32 0x325442a35473a2734273745343a2753254b14371a27132717321b460a3b871a4a1944273a132ba71b75140514321a9b8a3b8a1947194a2734273a953a532a13274b154b1b781ba71b7514321b490b460a9b8a3b8a1b4719498b387a3)) = box23068_9_gram58_run32 := by decide +kernel

private def box23068_9_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram58_run32.bind (run row23068Orientation.signs 14 0x325442a35473a2734273745343a2753254b14371a27132717321b460))).map Grid.toRows)
private def box23068_9_gram58_run64 : Option (Grid 12) := box23068_9_gram58_run64Rows.map Grid.ofRows
private theorem box23068_9_gram58_run64_eq : (box23068_9_gram58_run32.bind (run row23068Orientation.signs 14 0x325442a35473a2734273745343a2753254b14371a27132717321b460)) = box23068_9_gram58_run64 := by decide +kernel

private theorem box23068_9_gram58_run : box23068_9_gram57_left.bind (run row23068Orientation.signs 78 0x325442a35473a2734273745343a2753254b14371a27132717321b460a3b871a4a1944273a132ba71b75140514321a9b8a3b8a1947194a2734273a953a532a13274b154b1b781ba71b7514321b490b460a9b8a3b8a1b4719498b387a3a2734273b75374b1ba714261b751435140519531423191b061b0b490b960b460b310a3b87194a184b75384b174b154b1b781ba71b751b351b051b490b4608430) = box23068_9_gram58_run64 :=
  run_from_eq row23068Orientation.signs 32 46 0x325442a35473a2734273745343a2753254b14371a27132717321b460a3b871a4a1944273a132ba71b75140514321a9b8a3b8a1947194a2734273a953a532a13274b154b1b781ba71b7514321b490b460a9b8a3b8a1b4719498b387a3a2734273b75374b1ba714261b751435140519531423191b061b0b490b960b460b310a3b87194a184b75384b174b154b1b781ba71b751b351b051b490b4608430 box23068_9_gram58_run0_eq (run_from_eq row23068Orientation.signs 32 14 0x325442a35473a2734273745343a2753254b14371a27132717321b460a3b871a4a1944273a132ba71b75140514321a9b8a3b8a1947194a2734273a953a532a13274b154b1b781ba71b7514321b490b460a9b8a3b8a1b4719498b387a3 box23068_9_gram58_run32_eq (box23068_9_gram58_run64_eq))

def box23068_9_gram58 : Tree 12 := .close 78 0x325442a35473a2734273745343a2753254b14371a27132717321b460a3b871a4a1944273a132ba71b75140514321a9b8a3b8a1947194a2734273a953a532a13274b154b1b781ba71b7514321b490b460a9b8a3b8a1b4719498b387a3a2734273b75374b1ba714261b751435140519531423191b061b0b490b960b460b310a3b87194a184b75384b174b154b1b781ba71b751b351b051b490b4608430
private theorem box23068_9_gram58_checked : box23068_9_gram58.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram57_left = true :=
  Tree.checkToFrom_close_eq box23068_9_gram58_run (by decide +kernel)

private def box23068_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram57_right.bind (run row23068Orientation.signs 32 0x732171a4a174745343a27532a132713254b173214321b460a3b871a45473a2734273a132ba7173214321a3b8a1947194a2734273a13274b1ba71b751435140514321a9b8a3b8b7a8a1b4719498b387a3a273427374b154b1ba7143714261b751435191b061b0b490b960b460b310a3b8b7a87194875385b174b154b142b1ba71b751b351b051))).map Grid.toRows)
private def box23068_9_gram59_run0 : Option (Grid 12) := box23068_9_gram59_run0Rows.map Grid.ofRows
private theorem box23068_9_gram59_run0_eq : (box23068_9_gram57_right.bind (run row23068Orientation.signs 32 0x732171a4a174745343a27532a132713254b173214321b460a3b871a45473a2734273a132ba7173214321a3b8a1947194a2734273a13274b1ba71b751435140514321a9b8a3b8b7a8a1b4719498b387a3a273427374b154b1ba7143714261b751435191b061b0b490b960b460b310a3b8b7a87194875385b174b154b142b1ba71b751b351b051)) = box23068_9_gram59_run0 := by decide +kernel

private def box23068_9_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram59_run0.bind (run row23068Orientation.signs 32 0x732171a4a174745343a27532a132713254b173214321b460a3b871a45473a2734273a132ba7173214321a3b8a1947194a2734273a13274b1ba71b751435140514321a9b8a3b8))).map Grid.toRows)
private def box23068_9_gram59_run32 : Option (Grid 12) := box23068_9_gram59_run32Rows.map Grid.ofRows
private theorem box23068_9_gram59_run32_eq : (box23068_9_gram59_run0.bind (run row23068Orientation.signs 32 0x732171a4a174745343a27532a132713254b173214321b460a3b871a45473a2734273a132ba7173214321a3b8a1947194a2734273a13274b1ba71b751435140514321a9b8a3b8)) = box23068_9_gram59_run32 := by decide +kernel

private def box23068_9_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram59_run32.bind (run row23068Orientation.signs 3 0x732171a4a174))).map Grid.toRows)
private def box23068_9_gram59_run64 : Option (Grid 12) := box23068_9_gram59_run64Rows.map Grid.ofRows
private theorem box23068_9_gram59_run64_eq : (box23068_9_gram59_run32.bind (run row23068Orientation.signs 3 0x732171a4a174)) = box23068_9_gram59_run64 := by decide +kernel

private theorem box23068_9_gram59_run : box23068_9_gram57_right.bind (run row23068Orientation.signs 67 0x732171a4a174745343a27532a132713254b173214321b460a3b871a45473a2734273a132ba7173214321a3b8a1947194a2734273a13274b1ba71b751435140514321a9b8a3b8b7a8a1b4719498b387a3a273427374b154b1ba7143714261b751435191b061b0b490b960b460b310a3b8b7a87194875385b174b154b142b1ba71b751b351b051) = box23068_9_gram59_run64 :=
  run_from_eq row23068Orientation.signs 32 35 0x732171a4a174745343a27532a132713254b173214321b460a3b871a45473a2734273a132ba7173214321a3b8a1947194a2734273a13274b1ba71b751435140514321a9b8a3b8b7a8a1b4719498b387a3a273427374b154b1ba7143714261b751435191b061b0b490b960b460b310a3b8b7a87194875385b174b154b142b1ba71b751b351b051 box23068_9_gram59_run0_eq (run_from_eq row23068Orientation.signs 32 3 0x732171a4a174745343a27532a132713254b173214321b460a3b871a45473a2734273a132ba7173214321a3b8a1947194a2734273a13274b1ba71b751435140514321a9b8a3b8 box23068_9_gram59_run32_eq (box23068_9_gram59_run64_eq))

def box23068_9_gram59 : Tree 12 := .close 67 0x732171a4a174745343a27532a132713254b173214321b460a3b871a45473a2734273a132ba7173214321a3b8a1947194a2734273a13274b1ba71b751435140514321a9b8a3b8b7a8a1b4719498b387a3a273427374b154b1ba7143714261b751435191b061b0b490b960b460b310a3b8b7a87194875385b174b154b142b1ba71b751b351b051
private theorem box23068_9_gram59_checked : box23068_9_gram59.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram57_right = true :=
  Tree.checkToFrom_close_eq box23068_9_gram59_run (by decide +kernel)

def box23068_9_gram57 : Tree 12 := .split 65 0x7194a18474b1b75140518430719474b154b1b751b4904390b460719474b1b7514051b460719474b154b1b751405143b0b490b4604297719474b154b1b7514051b490b960b4607194605274b154b1b751b460651061b57194605275327132923165b091b061b074603210b7538753b73276327532b351b251b0513250215095305310 1 11 (89529699714514) box23068_9_gram58 box23068_9_gram59
private theorem box23068_9_gram57_checked : box23068_9_gram57.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram56_left = true :=
  Tree.checkToFrom_split_eq box23068_9_gram57_run box23068_9_gram57_left_eq box23068_9_gram57_right_eq box23068_9_gram58_checked box23068_9_gram59_checked

private def box23068_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram56_right.bind (run row23068Orientation.signs 32 0x735474a354737453a342753254b1732143214390b460a3b87194a27342737453753254b1ba71b75140514231732143214390b4607194a18454734273745375324051732143218430a3b8719454734273745375324321547342737453ba714371b7513210429771947453215375327132435192313210a184215354b143b091b0b4603210b7532153b351b051325021505310))).map Grid.toRows)
private def box23068_9_gram60_run0 : Option (Grid 12) := box23068_9_gram60_run0Rows.map Grid.ofRows
private theorem box23068_9_gram60_run0_eq : (box23068_9_gram56_right.bind (run row23068Orientation.signs 32 0x735474a354737453a342753254b1732143214390b460a3b87194a27342737453753254b1ba71b75140514231732143214390b4607194a18454734273745375324051732143218430a3b8719454734273745375324321547342737453ba714371b7513210429771947453215375327132435192313210a184215354b143b091b0b4603210b7532153b351b051325021505310)) = box23068_9_gram60_run0 := by decide +kernel

private def box23068_9_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram60_run0.bind (run row23068Orientation.signs 32 0x735474a354737453a342753254b1732143214390b460a3b87194a27342737453753254b1ba71b75140514231732143214390b4607194a18454734273745375324051732143218430a3b87194547342737453))).map Grid.toRows)
private def box23068_9_gram60_run32 : Option (Grid 12) := box23068_9_gram60_run32Rows.map Grid.ofRows
private theorem box23068_9_gram60_run32_eq : (box23068_9_gram60_run0.bind (run row23068Orientation.signs 32 0x735474a354737453a342753254b1732143214390b460a3b87194a27342737453753254b1ba71b75140514231732143214390b4607194a18454734273745375324051732143218430a3b87194547342737453)) = box23068_9_gram60_run32 := by decide +kernel

private def box23068_9_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram60_run32.bind (run row23068Orientation.signs 9 0x735474a354737453a342753254b173214321))).map Grid.toRows)
private def box23068_9_gram60_run64 : Option (Grid 12) := box23068_9_gram60_run64Rows.map Grid.ofRows
private theorem box23068_9_gram60_run64_eq : (box23068_9_gram60_run32.bind (run row23068Orientation.signs 9 0x735474a354737453a342753254b173214321)) = box23068_9_gram60_run64 := by decide +kernel

private theorem box23068_9_gram60_run : box23068_9_gram56_right.bind (run row23068Orientation.signs 73 0x735474a354737453a342753254b1732143214390b460a3b87194a27342737453753254b1ba71b75140514231732143214390b4607194a18454734273745375324051732143218430a3b8719454734273745375324321547342737453ba714371b7513210429771947453215375327132435192313210a184215354b143b091b0b4603210b7532153b351b051325021505310) = box23068_9_gram60_run64 :=
  run_from_eq row23068Orientation.signs 32 41 0x735474a354737453a342753254b1732143214390b460a3b87194a27342737453753254b1ba71b75140514231732143214390b4607194a18454734273745375324051732143218430a3b8719454734273745375324321547342737453ba714371b7513210429771947453215375327132435192313210a184215354b143b091b0b4603210b7532153b351b051325021505310 box23068_9_gram60_run0_eq (run_from_eq row23068Orientation.signs 32 9 0x735474a354737453a342753254b1732143214390b460a3b87194a27342737453753254b1ba71b75140514231732143214390b4607194a18454734273745375324051732143218430a3b87194547342737453 box23068_9_gram60_run32_eq (box23068_9_gram60_run64_eq))

def box23068_9_gram60 : Tree 12 := .close 73 0x735474a354737453a342753254b1732143214390b460a3b87194a27342737453753254b1ba71b75140514231732143214390b4607194a18454734273745375324051732143218430a3b8719454734273745375324321547342737453ba714371b7513210429771947453215375327132435192313210a184215354b143b091b0b4603210b7532153b351b051325021505310
private theorem box23068_9_gram60_checked : box23068_9_gram60.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram56_right = true :=
  Tree.checkToFrom_close_eq box23068_9_gram60_run (by decide +kernel)

def box23068_9_gram56 : Tree 12 := .split 4 0xb796b96085b1b051 0 5 (196735764425474) box23068_9_gram57 box23068_9_gram60
private theorem box23068_9_gram56_checked : box23068_9_gram56.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram55_left = true :=
  Tree.checkToFrom_split_eq box23068_9_gram56_run box23068_9_gram56_left_eq box23068_9_gram56_right_eq box23068_9_gram57_checked box23068_9_gram60_checked

private def box23068_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram55_right.bind (run row23068Orientation.signs 10 0xa18485b154b1b781b46082b581b5ba81b251b051))).map Grid.toRows)
private def box23068_9_gram61_run0 : Option (Grid 12) := box23068_9_gram61_run0Rows.map Grid.ofRows
private theorem box23068_9_gram61_run0_eq : (box23068_9_gram55_right.bind (run row23068Orientation.signs 10 0xa18485b154b1b781b46082b581b5ba81b251b051)) = box23068_9_gram61_run0 := by decide +kernel

private theorem box23068_9_gram61_run : box23068_9_gram55_right.bind (run row23068Orientation.signs 10 0xa18485b154b1b781b46082b581b5ba81b251b051) = box23068_9_gram61_run0 :=
  box23068_9_gram61_run0_eq

private def box23068_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram61_run0 0 0 0 5 (196735764425474) false).map Grid.toRows)
private def box23068_9_gram61_left : Option (Grid 12) := box23068_9_gram61_leftRows.map Grid.ofRows
private theorem box23068_9_gram61_left_eq : splitChild? row23068Orientation.signs box23068_9_gram61_run0 0 0 0 5 (196735764425474) false = box23068_9_gram61_left := by decide +kernel

private def box23068_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram61_run0 0 0 0 5 (196735764425474) true).map Grid.toRows)
private def box23068_9_gram61_right : Option (Grid 12) := box23068_9_gram61_rightRows.map Grid.ofRows
private theorem box23068_9_gram61_right_eq : splitChild? row23068Orientation.signs box23068_9_gram61_run0 0 0 0 5 (196735764425474) true = box23068_9_gram61_right := by decide +kernel

private def box23068_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram61_left.bind (run row23068Orientation.signs 32 0xb7a8719487a3a3b874b1ba71b751719474b1b751b7a8719474b1ba71b751b7a8719474b1ba71b7517194a18474b1b75184514351b460719474b154b14061b751923143b061b0b46071948753605275327132406191b061b0b9607460321061b5b75365b2b732b351b251b051325021505310))).map Grid.toRows)
private def box23068_9_gram62_run0 : Option (Grid 12) := box23068_9_gram62_run0Rows.map Grid.ofRows
private theorem box23068_9_gram62_run0_eq : (box23068_9_gram61_left.bind (run row23068Orientation.signs 32 0xb7a8719487a3a3b874b1ba71b751719474b1b751b7a8719474b1ba71b751b7a8719474b1ba71b7517194a18474b1b75184514351b460719474b154b14061b751923143b061b0b46071948753605275327132406191b061b0b9607460321061b5b75365b2b732b351b251b051325021505310)) = box23068_9_gram62_run0 := by decide +kernel

private def box23068_9_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram62_run0.bind (run row23068Orientation.signs 25 0xb7a8719487a3a3b874b1ba71b751719474b1b751b7a8719474b1ba71b751b7a8719474b1ba71b7517194a18474b1b7518451))).map Grid.toRows)
private def box23068_9_gram62_run32 : Option (Grid 12) := box23068_9_gram62_run32Rows.map Grid.ofRows
private theorem box23068_9_gram62_run32_eq : (box23068_9_gram62_run0.bind (run row23068Orientation.signs 25 0xb7a8719487a3a3b874b1ba71b751719474b1b751b7a8719474b1ba71b751b7a8719474b1ba71b7517194a18474b1b7518451)) = box23068_9_gram62_run32 := by decide +kernel

private theorem box23068_9_gram62_run : box23068_9_gram61_left.bind (run row23068Orientation.signs 57 0xb7a8719487a3a3b874b1ba71b751719474b1b751b7a8719474b1ba71b751b7a8719474b1ba71b7517194a18474b1b75184514351b460719474b154b14061b751923143b061b0b46071948753605275327132406191b061b0b9607460321061b5b75365b2b732b351b251b051325021505310) = box23068_9_gram62_run32 :=
  run_from_eq row23068Orientation.signs 32 25 0xb7a8719487a3a3b874b1ba71b751719474b1b751b7a8719474b1ba71b751b7a8719474b1ba71b7517194a18474b1b75184514351b460719474b154b14061b751923143b061b0b46071948753605275327132406191b061b0b9607460321061b5b75365b2b732b351b251b051325021505310 box23068_9_gram62_run0_eq (box23068_9_gram62_run32_eq)

private def box23068_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram62_run32 0 0 1 11 (103653068911323) false).map Grid.toRows)
private def box23068_9_gram62_left : Option (Grid 12) := box23068_9_gram62_leftRows.map Grid.ofRows
private theorem box23068_9_gram62_left_eq : splitChild? row23068Orientation.signs box23068_9_gram62_run32 0 0 1 11 (103653068911323) false = box23068_9_gram62_left := by decide +kernel

private def box23068_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram62_run32 0 0 1 11 (103653068911323) true).map Grid.toRows)
private def box23068_9_gram62_right : Option (Grid 12) := box23068_9_gram62_rightRows.map Grid.ofRows
private theorem box23068_9_gram62_right_eq : splitChild? row23068Orientation.signs box23068_9_gram62_run32 0 0 1 11 (103653068911323) true = box23068_9_gram62_right := by decide +kernel

private def box23068_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram62_left.bind (run row23068Orientation.signs 32 0x753275b1b7a1ba81ba71537132717321a1b571a4a174a5737532a132713274b1b751b7417321a3b8a1b47194a2737532713274b1ba71b471b7517321b460b310a3b8b7a87194875385b174b1ba71b751b351b051))).map Grid.toRows)
private def box23068_9_gram63_run0 : Option (Grid 12) := box23068_9_gram63_run0Rows.map Grid.ofRows
private theorem box23068_9_gram63_run0_eq : (box23068_9_gram62_left.bind (run row23068Orientation.signs 32 0x753275b1b7a1ba81ba71537132717321a1b571a4a174a5737532a132713274b1b751b7417321a3b8a1b47194a2737532713274b1ba71b471b7517321b460b310a3b8b7a87194875385b174b1ba71b751b351b051)) = box23068_9_gram63_run0 := by decide +kernel

private def box23068_9_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram63_run0.bind (run row23068Orientation.signs 10 0x753275b1b7a1ba81ba71537132717321a1b571a4))).map Grid.toRows)
private def box23068_9_gram63_run32 : Option (Grid 12) := box23068_9_gram63_run32Rows.map Grid.ofRows
private theorem box23068_9_gram63_run32_eq : (box23068_9_gram63_run0.bind (run row23068Orientation.signs 10 0x753275b1b7a1ba81ba71537132717321a1b571a4)) = box23068_9_gram63_run32 := by decide +kernel

private theorem box23068_9_gram63_run : box23068_9_gram62_left.bind (run row23068Orientation.signs 42 0x753275b1b7a1ba81ba71537132717321a1b571a4a174a5737532a132713274b1b751b7417321a3b8a1b47194a2737532713274b1ba71b471b7517321b460b310a3b8b7a87194875385b174b1ba71b751b351b051) = box23068_9_gram63_run32 :=
  run_from_eq row23068Orientation.signs 32 10 0x753275b1b7a1ba81ba71537132717321a1b571a4a174a5737532a132713274b1b751b7417321a3b8a1b47194a2737532713274b1ba71b471b7517321b460b310a3b8b7a87194875385b174b1ba71b751b351b051 box23068_9_gram63_run0_eq (box23068_9_gram63_run32_eq)

def box23068_9_gram63 : Tree 12 := .close 42 0x753275b1b7a1ba81ba71537132717321a1b571a4a174a5737532a132713274b1b751b7417321a3b8a1b47194a2737532713274b1ba71b471b7517321b460b310a3b8b7a87194875385b174b1ba71b751b351b051
private theorem box23068_9_gram63_checked : box23068_9_gram63.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram62_left = true :=
  Tree.checkToFrom_close_eq box23068_9_gram63_run (by decide +kernel)

private def box23068_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram62_right.bind (run row23068Orientation.signs 30 0x732171a8a17474537532713287b154b1b781b4714371b751435173214321b490b960b460b7a8429781b57194875385b174b154b14061b751b05161b0))).map Grid.toRows)
private def box23068_9_gram64_run0 : Option (Grid 12) := box23068_9_gram64_run0Rows.map Grid.ofRows
private theorem box23068_9_gram64_run0_eq : (box23068_9_gram62_right.bind (run row23068Orientation.signs 30 0x732171a8a17474537532713287b154b1b781b4714371b751435173214321b490b960b460b7a8429781b57194875385b174b154b14061b751b05161b0)) = box23068_9_gram64_run0 := by decide +kernel

private theorem box23068_9_gram64_run : box23068_9_gram62_right.bind (run row23068Orientation.signs 30 0x732171a8a17474537532713287b154b1b781b4714371b751435173214321b490b960b460b7a8429781b57194875385b174b154b14061b751b05161b0) = box23068_9_gram64_run0 :=
  box23068_9_gram64_run0_eq

def box23068_9_gram64 : Tree 12 := .close 30 0x732171a8a17474537532713287b154b1b781b4714371b751435173214321b490b960b460b7a8429781b57194875385b174b154b14061b751b05161b0
private theorem box23068_9_gram64_checked : box23068_9_gram64.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram62_right = true :=
  Tree.checkToFrom_close_eq box23068_9_gram64_run (by decide +kernel)

def box23068_9_gram62 : Tree 12 := .split 57 0xb7a8719487a3a3b874b1ba71b751719474b1b751b7a8719474b1ba71b751b7a8719474b1ba71b7517194a18474b1b75184514351b460719474b154b14061b751923143b061b0b46071948753605275327132406191b061b0b9607460321061b5b75365b2b732b351b251b051325021505310 1 11 (103653068911323) box23068_9_gram63 box23068_9_gram64
private theorem box23068_9_gram62_checked : box23068_9_gram62.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram61_left = true :=
  Tree.checkToFrom_split_eq box23068_9_gram62_run box23068_9_gram62_left_eq box23068_9_gram62_right_eq box23068_9_gram63_checked box23068_9_gram64_checked

private def box23068_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram61_right.bind (run row23068Orientation.signs 32 0x42a3a2734253a24343a2a34254b1a2815471a2713271425173214321b460a3b87194a1745473a27342732173745375327132ba71b7514051732143213210a3b871945473427374538253215375327132ba714371732143213210429771942153713274b1b7514351923132107194745321537532713254b1435143b091b0b960b4603210b7532153b732b351b251b051325021505310))).map Grid.toRows)
private def box23068_9_gram65_run0 : Option (Grid 12) := box23068_9_gram65_run0Rows.map Grid.ofRows
private theorem box23068_9_gram65_run0_eq : (box23068_9_gram61_right.bind (run row23068Orientation.signs 32 0x42a3a2734253a24343a2a34254b1a2815471a2713271425173214321b460a3b87194a1745473a27342732173745375327132ba71b7514051732143213210a3b871945473427374538253215375327132ba714371732143213210429771942153713274b1b7514351923132107194745321537532713254b1435143b091b0b960b4603210b7532153b732b351b251b051325021505310)) = box23068_9_gram65_run0 := by decide +kernel

private def box23068_9_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram65_run0.bind (run row23068Orientation.signs 32 0x42a3a2734253a24343a2a34254b1a2815471a2713271425173214321b460a3b87194a1745473a27342732173745375327132ba71b7514051732143213210a3b871945473427374538253215375327132ba7143717321))).map Grid.toRows)
private def box23068_9_gram65_run32 : Option (Grid 12) := box23068_9_gram65_run32Rows.map Grid.ofRows
private theorem box23068_9_gram65_run32_eq : (box23068_9_gram65_run0.bind (run row23068Orientation.signs 32 0x42a3a2734253a24343a2a34254b1a2815471a2713271425173214321b460a3b87194a1745473a27342732173745375327132ba71b7514051732143213210a3b871945473427374538253215375327132ba7143717321)) = box23068_9_gram65_run32 := by decide +kernel

private def box23068_9_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram65_run32.bind (run row23068Orientation.signs 11 0x42a3a2734253a24343a2a34254b1a2815471a2713271))).map Grid.toRows)
private def box23068_9_gram65_run64 : Option (Grid 12) := box23068_9_gram65_run64Rows.map Grid.ofRows
private theorem box23068_9_gram65_run64_eq : (box23068_9_gram65_run32.bind (run row23068Orientation.signs 11 0x42a3a2734253a24343a2a34254b1a2815471a2713271)) = box23068_9_gram65_run64 := by decide +kernel

private theorem box23068_9_gram65_run : box23068_9_gram61_right.bind (run row23068Orientation.signs 75 0x42a3a2734253a24343a2a34254b1a2815471a2713271425173214321b460a3b87194a1745473a27342732173745375327132ba71b7514051732143213210a3b871945473427374538253215375327132ba714371732143213210429771942153713274b1b7514351923132107194745321537532713254b1435143b091b0b960b4603210b7532153b732b351b251b051325021505310) = box23068_9_gram65_run64 :=
  run_from_eq row23068Orientation.signs 32 43 0x42a3a2734253a24343a2a34254b1a2815471a2713271425173214321b460a3b87194a1745473a27342732173745375327132ba71b7514051732143213210a3b871945473427374538253215375327132ba714371732143213210429771942153713274b1b7514351923132107194745321537532713254b1435143b091b0b960b4603210b7532153b732b351b251b051325021505310 box23068_9_gram65_run0_eq (run_from_eq row23068Orientation.signs 32 11 0x42a3a2734253a24343a2a34254b1a2815471a2713271425173214321b460a3b87194a1745473a27342732173745375327132ba71b7514051732143213210a3b871945473427374538253215375327132ba7143717321 box23068_9_gram65_run32_eq (box23068_9_gram65_run64_eq))

def box23068_9_gram65 : Tree 12 := .close 75 0x42a3a2734253a24343a2a34254b1a2815471a2713271425173214321b460a3b87194a1745473a27342732173745375327132ba71b7514051732143213210a3b871945473427374538253215375327132ba714371732143213210429771942153713274b1b7514351923132107194745321537532713254b1435143b091b0b960b4603210b7532153b732b351b251b051325021505310
private theorem box23068_9_gram65_checked : box23068_9_gram65.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram61_right = true :=
  Tree.checkToFrom_close_eq box23068_9_gram65_run (by decide +kernel)

def box23068_9_gram61 : Tree 12 := .split 10 0xa18485b154b1b781b46082b581b5ba81b251b051 0 5 (196735764425474) box23068_9_gram62 box23068_9_gram65
private theorem box23068_9_gram61_checked : box23068_9_gram61.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram55_right = true :=
  Tree.checkToFrom_split_eq box23068_9_gram61_run box23068_9_gram61_left_eq box23068_9_gram61_right_eq box23068_9_gram62_checked box23068_9_gram65_checked

def box23068_9_gram55 : Tree 12 := .split 3 0x715371505310 1 11 (96591384312919) box23068_9_gram56 box23068_9_gram61
theorem box23068_9_gram55_checked : box23068_9_gram55.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram43_right = true :=
  Tree.checkToFrom_split_eq box23068_9_gram55_run box23068_9_gram55_left_eq box23068_9_gram55_right_eq box23068_9_gram56_checked box23068_9_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
