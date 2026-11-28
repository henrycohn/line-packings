module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11.Bounds

/-! # Gram checks for row 23068 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram97_left.bind (run row23068Orientation.signs 5 0xb7968051b96085b1b051))).map Grid.toRows)
private def box23068_11_gram98_run0 : Option (Grid 12) := box23068_11_gram98_run0Rows.map Grid.ofRows
private theorem box23068_11_gram98_run0_eq : (box23068_11_gram97_left.bind (run row23068Orientation.signs 5 0xb7968051b96085b1b051)) = box23068_11_gram98_run0 := by decide +kernel

private theorem box23068_11_gram98_run : box23068_11_gram97_left.bind (run row23068Orientation.signs 5 0xb7968051b96085b1b051) = box23068_11_gram98_run0 :=
  box23068_11_gram98_run0_eq

private def box23068_11_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram98_run0 0 0 0 5 (197479361638893) false).map Grid.toRows)
private def box23068_11_gram98_left : Option (Grid 12) := box23068_11_gram98_leftRows.map Grid.ofRows
private theorem box23068_11_gram98_left_eq : splitChild? row23068Orientation.signs box23068_11_gram98_run0 0 0 0 5 (197479361638893) false = box23068_11_gram98_left := by decide +kernel

private def box23068_11_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram98_run0 0 0 0 5 (197479361638893) true).map Grid.toRows)
private def box23068_11_gram98_right : Option (Grid 12) := box23068_11_gram98_rightRows.map Grid.ofRows
private theorem box23068_11_gram98_right_eq : splitChild? row23068Orientation.signs box23068_11_gram98_run0 0 0 0 5 (197479361638893) true = box23068_11_gram98_right := by decide +kernel

private def box23068_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram98_left.bind (run row23068Orientation.signs 18 0x719460527460651061b56052b7327532713265b091b061b03210b351b251b05121505310))).map Grid.toRows)
private def box23068_11_gram99_run0 : Option (Grid 12) := box23068_11_gram99_run0Rows.map Grid.ofRows
private theorem box23068_11_gram99_run0_eq : (box23068_11_gram98_left.bind (run row23068Orientation.signs 18 0x719460527460651061b56052b7327532713265b091b061b03210b351b251b05121505310)) = box23068_11_gram99_run0 := by decide +kernel

private theorem box23068_11_gram99_run : box23068_11_gram98_left.bind (run row23068Orientation.signs 18 0x719460527460651061b56052b7327532713265b091b061b03210b351b251b05121505310) = box23068_11_gram99_run0 :=
  box23068_11_gram99_run0_eq

private def box23068_11_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram99_run0 0 0 1 11 (90196975012629) false).map Grid.toRows)
private def box23068_11_gram99_left : Option (Grid 12) := box23068_11_gram99_leftRows.map Grid.ofRows
private theorem box23068_11_gram99_left_eq : splitChild? row23068Orientation.signs box23068_11_gram99_run0 0 0 1 11 (90196975012629) false = box23068_11_gram99_left := by decide +kernel

private def box23068_11_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram99_run0 0 0 1 11 (90196975012629) true).map Grid.toRows)
private def box23068_11_gram99_right : Option (Grid 12) := box23068_11_gram99_rightRows.map Grid.ofRows
private theorem box23068_11_gram99_right_eq : splitChild? row23068Orientation.signs box23068_11_gram99_run0 0 0 1 11 (90196975012629) true = box23068_11_gram99_right := by decide +kernel

private def box23068_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram99_left.bind (run row23068Orientation.signs 30 0x7194a1844273745384b143514051439054b1b460843040514297b753745354b14351923143b091b0b490b960b460b31085b154b180b140b1b051b460))).map Grid.toRows)
private def box23068_11_gram100_run0 : Option (Grid 12) := box23068_11_gram100_run0Rows.map Grid.ofRows
private theorem box23068_11_gram100_run0_eq : (box23068_11_gram99_left.bind (run row23068Orientation.signs 30 0x7194a1844273745384b143514051439054b1b460843040514297b753745354b14351923143b091b0b490b960b460b31085b154b180b140b1b051b460)) = box23068_11_gram100_run0 := by decide +kernel

private theorem box23068_11_gram100_run : box23068_11_gram99_left.bind (run row23068Orientation.signs 30 0x7194a1844273745384b143514051439054b1b460843040514297b753745354b14351923143b091b0b490b960b460b31085b154b180b140b1b051b460) = box23068_11_gram100_run0 :=
  box23068_11_gram100_run0_eq

private def box23068_11_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram100_run0 0 0 0 5 (192108485447486) false).map Grid.toRows)
private def box23068_11_gram100_left : Option (Grid 12) := box23068_11_gram100_leftRows.map Grid.ofRows
private theorem box23068_11_gram100_left_eq : splitChild? row23068Orientation.signs box23068_11_gram100_run0 0 0 0 5 (192108485447486) false = box23068_11_gram100_left := by decide +kernel

private def box23068_11_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram100_run0 0 0 0 5 (192108485447486) true).map Grid.toRows)
private def box23068_11_gram100_right : Option (Grid 12) := box23068_11_gram100_rightRows.map Grid.ofRows
private theorem box23068_11_gram100_right_eq : splitChild? row23068Orientation.signs box23068_11_gram100_run0 0 0 0 5 (192108485447486) true = box23068_11_gram100_right := by decide +kernel

private def box23068_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram100_left.bind (run row23068Orientation.signs 32 0xa753a543a5b1ba81a581ba715471b75173214321a3b87194a1744273745375325432713254b1ba71b75173214321b4603210429771947453605275327132b351b05192314321325021505310))).map Grid.toRows)
private def box23068_11_gram101_run0 : Option (Grid 12) := box23068_11_gram101_run0Rows.map Grid.ofRows
private theorem box23068_11_gram101_run0_eq : (box23068_11_gram100_left.bind (run row23068Orientation.signs 32 0xa753a543a5b1ba81a581ba715471b75173214321a3b87194a1744273745375325432713254b1ba71b75173214321b4603210429771947453605275327132b351b05192314321325021505310)) = box23068_11_gram101_run0 := by decide +kernel

private def box23068_11_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram101_run0.bind (run row23068Orientation.signs 6 0xa753a543a5b1ba81a581ba71))).map Grid.toRows)
private def box23068_11_gram101_run32 : Option (Grid 12) := box23068_11_gram101_run32Rows.map Grid.ofRows
private theorem box23068_11_gram101_run32_eq : (box23068_11_gram101_run0.bind (run row23068Orientation.signs 6 0xa753a543a5b1ba81a581ba71)) = box23068_11_gram101_run32 := by decide +kernel

private theorem box23068_11_gram101_run : box23068_11_gram100_left.bind (run row23068Orientation.signs 38 0xa753a543a5b1ba81a581ba715471b75173214321a3b87194a1744273745375325432713254b1ba71b75173214321b4603210429771947453605275327132b351b05192314321325021505310) = box23068_11_gram101_run32 :=
  run_from_eq row23068Orientation.signs 32 6 0xa753a543a5b1ba81a581ba715471b75173214321a3b87194a1744273745375325432713254b1ba71b75173214321b4603210429771947453605275327132b351b05192314321325021505310 box23068_11_gram101_run0_eq (box23068_11_gram101_run32_eq)

def box23068_11_gram101 : Tree 12 := .close 38 0xa753a543a5b1ba81a581ba715471b75173214321a3b87194a1744273745375325432713254b1ba71b75173214321b4603210429771947453605275327132b351b05192314321325021505310
private theorem box23068_11_gram101_checked : box23068_11_gram101.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram100_left = true :=
  Tree.checkToFrom_close_eq box23068_11_gram101_run (by decide +kernel)

private def box23068_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram100_right.bind (run row23068Orientation.signs 32 0xa3424251a2314321a3b8a1745473a2734273745375327132ba715471b751b7415421732143213210a3b87194a1845473427374537532713284b154b142b1ba71b751b351b251732143214390b4603250215084305310))).map Grid.toRows)
private def box23068_11_gram102_run0 : Option (Grid 12) := box23068_11_gram102_run0Rows.map Grid.ofRows
private theorem box23068_11_gram102_run0_eq : (box23068_11_gram100_right.bind (run row23068Orientation.signs 32 0xa3424251a2314321a3b8a1745473a2734273745375327132ba715471b751b7415421732143213210a3b87194a1845473427374537532713284b154b142b1ba71b751b351b251732143214390b4603250215084305310)) = box23068_11_gram102_run0 := by decide +kernel

private def box23068_11_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram102_run0.bind (run row23068Orientation.signs 11 0xa3424251a2314321a3b8a1745473a273427374537532))).map Grid.toRows)
private def box23068_11_gram102_run32 : Option (Grid 12) := box23068_11_gram102_run32Rows.map Grid.ofRows
private theorem box23068_11_gram102_run32_eq : (box23068_11_gram102_run0.bind (run row23068Orientation.signs 11 0xa3424251a2314321a3b8a1745473a273427374537532)) = box23068_11_gram102_run32 := by decide +kernel

private theorem box23068_11_gram102_run : box23068_11_gram100_right.bind (run row23068Orientation.signs 43 0xa3424251a2314321a3b8a1745473a2734273745375327132ba715471b751b7415421732143213210a3b87194a1845473427374537532713284b154b142b1ba71b751b351b251732143214390b4603250215084305310) = box23068_11_gram102_run32 :=
  run_from_eq row23068Orientation.signs 32 11 0xa3424251a2314321a3b8a1745473a2734273745375327132ba715471b751b7415421732143213210a3b87194a1845473427374537532713284b154b142b1ba71b751b351b251732143214390b4603250215084305310 box23068_11_gram102_run0_eq (box23068_11_gram102_run32_eq)

def box23068_11_gram102 : Tree 12 := .close 43 0xa3424251a2314321a3b8a1745473a2734273745375327132ba715471b751b7415421732143213210a3b87194a1845473427374537532713284b154b142b1ba71b751b351b251732143214390b4603250215084305310
private theorem box23068_11_gram102_checked : box23068_11_gram102.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram100_right = true :=
  Tree.checkToFrom_close_eq box23068_11_gram102_run (by decide +kernel)

def box23068_11_gram100 : Tree 12 := .split 30 0x7194a1844273745384b143514051439054b1b460843040514297b753745354b14351923143b091b0b490b960b460b31085b154b180b140b1b051b460 0 5 (192108485447486) box23068_11_gram101 box23068_11_gram102
private theorem box23068_11_gram100_checked : box23068_11_gram100.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram99_left = true :=
  Tree.checkToFrom_split_eq box23068_11_gram100_run box23068_11_gram100_left_eq box23068_11_gram100_right_eq box23068_11_gram101_checked box23068_11_gram102_checked

private def box23068_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram99_right.bind (run row23068Orientation.signs 32 0xa3b8a273427374b1ba71b7514351a3b8719474b154b1ba71b751b490b4607194a18474b1b75184514051719474b154b1b751b490b460719474b1b7514051719474b154b1b751b490b460719474b1b7514051719474b154b1b751b490b46042977194b75374b1b7514051923191b0b960b460b3107194b75385b174b154b1b751b051b460))).map Grid.toRows)
private def box23068_11_gram103_run0 : Option (Grid 12) := box23068_11_gram103_run0Rows.map Grid.ofRows
private theorem box23068_11_gram103_run0_eq : (box23068_11_gram99_right.bind (run row23068Orientation.signs 32 0xa3b8a273427374b1ba71b7514351a3b8719474b154b1ba71b751b490b4607194a18474b1b75184514051719474b154b1b751b490b460719474b1b7514051719474b154b1b751b490b460719474b1b7514051719474b154b1b751b490b46042977194b75374b1b7514051923191b0b960b460b3107194b75385b174b154b1b751b051b460)) = box23068_11_gram103_run0 := by decide +kernel

private def box23068_11_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram103_run0.bind (run row23068Orientation.signs 32 0xa3b8a273427374b1ba71b7514351a3b8719474b154b1ba71b751b490b4607194a18474b1b75184514051719474b154b1b751b490b460719474b1b7514051719474b154b1))).map Grid.toRows)
private def box23068_11_gram103_run32 : Option (Grid 12) := box23068_11_gram103_run32Rows.map Grid.ofRows
private theorem box23068_11_gram103_run32_eq : (box23068_11_gram103_run0.bind (run row23068Orientation.signs 32 0xa3b8a273427374b1ba71b7514351a3b8719474b154b1ba71b751b490b4607194a18474b1b75184514051719474b154b1b751b490b460719474b1b7514051719474b154b1)) = box23068_11_gram103_run32 := by decide +kernel

private def box23068_11_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram103_run32.bind (run row23068Orientation.signs 2 0xa3b8a273))).map Grid.toRows)
private def box23068_11_gram103_run64 : Option (Grid 12) := box23068_11_gram103_run64Rows.map Grid.ofRows
private theorem box23068_11_gram103_run64_eq : (box23068_11_gram103_run32.bind (run row23068Orientation.signs 2 0xa3b8a273)) = box23068_11_gram103_run64 := by decide +kernel

private theorem box23068_11_gram103_run : box23068_11_gram99_right.bind (run row23068Orientation.signs 66 0xa3b8a273427374b1ba71b7514351a3b8719474b154b1ba71b751b490b4607194a18474b1b75184514051719474b154b1b751b490b460719474b1b7514051719474b154b1b751b490b460719474b1b7514051719474b154b1b751b490b46042977194b75374b1b7514051923191b0b960b460b3107194b75385b174b154b1b751b051b460) = box23068_11_gram103_run64 :=
  run_from_eq row23068Orientation.signs 32 34 0xa3b8a273427374b1ba71b7514351a3b8719474b154b1ba71b751b490b4607194a18474b1b75184514051719474b154b1b751b490b460719474b1b7514051719474b154b1b751b490b460719474b1b7514051719474b154b1b751b490b46042977194b75374b1b7514051923191b0b960b460b3107194b75385b174b154b1b751b051b460 box23068_11_gram103_run0_eq (run_from_eq row23068Orientation.signs 32 2 0xa3b8a273427374b1ba71b7514351a3b8719474b154b1ba71b751b490b4607194a18474b1b75184514051719474b154b1b751b490b460719474b1b7514051719474b154b1 box23068_11_gram103_run32_eq (box23068_11_gram103_run64_eq))

private def box23068_11_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram103_run64 0 0 0 5 (192108485447486) false).map Grid.toRows)
private def box23068_11_gram103_left : Option (Grid 12) := box23068_11_gram103_leftRows.map Grid.ofRows
private theorem box23068_11_gram103_left_eq : splitChild? row23068Orientation.signs box23068_11_gram103_run64 0 0 0 5 (192108485447486) false = box23068_11_gram103_left := by decide +kernel

private def box23068_11_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram103_run64 0 0 0 5 (192108485447486) true).map Grid.toRows)
private def box23068_11_gram103_right : Option (Grid 12) := box23068_11_gram103_rightRows.map Grid.ofRows
private theorem box23068_11_gram103_right_eq : splitChild? row23068Orientation.signs box23068_11_gram103_run64 0 0 0 5 (192108485447486) true = box23068_11_gram103_right := by decide +kernel

private def box23068_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram103_left.bind (run row23068Orientation.signs 32 0x824384a243a2a3428432a2b182a1ba81ba71b7514251b74154214321b460a3b87194a174a27342737453825375325432a132713254b142b1ba71b7514051b741543173214321b4603210a3b842977194a27374536052ba3275327132b3514351b251b051405192314321325021505310))).map Grid.toRows)
private def box23068_11_gram104_run0 : Option (Grid 12) := box23068_11_gram104_run0Rows.map Grid.ofRows
private theorem box23068_11_gram104_run0_eq : (box23068_11_gram103_left.bind (run row23068Orientation.signs 32 0x824384a243a2a3428432a2b182a1ba81ba71b7514251b74154214321b460a3b87194a174a27342737453825375325432a132713254b142b1ba71b7514051b741543173214321b4603210a3b842977194a27374536052ba3275327132b3514351b251b051405192314321325021505310)) = box23068_11_gram104_run0 := by decide +kernel

private def box23068_11_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram104_run0.bind (run row23068Orientation.signs 24 0x824384a243a2a3428432a2b182a1ba81ba71b7514251b74154214321b460a3b87194a174a27342737453825375325432))).map Grid.toRows)
private def box23068_11_gram104_run32 : Option (Grid 12) := box23068_11_gram104_run32Rows.map Grid.ofRows
private theorem box23068_11_gram104_run32_eq : (box23068_11_gram104_run0.bind (run row23068Orientation.signs 24 0x824384a243a2a3428432a2b182a1ba81ba71b7514251b74154214321b460a3b87194a174a27342737453825375325432)) = box23068_11_gram104_run32 := by decide +kernel

private theorem box23068_11_gram104_run : box23068_11_gram103_left.bind (run row23068Orientation.signs 56 0x824384a243a2a3428432a2b182a1ba81ba71b7514251b74154214321b460a3b87194a174a27342737453825375325432a132713254b142b1ba71b7514051b741543173214321b4603210a3b842977194a27374536052ba3275327132b3514351b251b051405192314321325021505310) = box23068_11_gram104_run32 :=
  run_from_eq row23068Orientation.signs 32 24 0x824384a243a2a3428432a2b182a1ba81ba71b7514251b74154214321b460a3b87194a174a27342737453825375325432a132713254b142b1ba71b7514051b741543173214321b4603210a3b842977194a27374536052ba3275327132b3514351b251b051405192314321325021505310 box23068_11_gram104_run0_eq (box23068_11_gram104_run32_eq)

def box23068_11_gram104 : Tree 12 := .close 56 0x824384a243a2a3428432a2b182a1ba81ba71b7514251b74154214321b460a3b87194a174a27342737453825375325432a132713254b142b1ba71b7514051b741543173214321b4603210a3b842977194a27374536052ba3275327132b3514351b251b051405192314321325021505310
private theorem box23068_11_gram104_checked : box23068_11_gram104.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram103_left = true :=
  Tree.checkToFrom_close_eq box23068_11_gram104_run (by decide +kernel)

private def box23068_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram103_right.bind (run row23068Orientation.signs 32 0xb185817587a485a471a4a174a5735473a173745384a275328432713242b1a581732143213210a3b87194a273427374538253ba327532b3514351b25173214321325021505310))).map Grid.toRows)
private def box23068_11_gram105_run0 : Option (Grid 12) := box23068_11_gram105_run0Rows.map Grid.ofRows
private theorem box23068_11_gram105_run0_eq : (box23068_11_gram103_right.bind (run row23068Orientation.signs 32 0xb185817587a485a471a4a174a5735473a173745384a275328432713242b1a581732143213210a3b87194a273427374538253ba327532b3514351b25173214321325021505310)) = box23068_11_gram105_run0 := by decide +kernel

private def box23068_11_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram105_run0.bind (run row23068Orientation.signs 3 0xb185817587a4))).map Grid.toRows)
private def box23068_11_gram105_run32 : Option (Grid 12) := box23068_11_gram105_run32Rows.map Grid.ofRows
private theorem box23068_11_gram105_run32_eq : (box23068_11_gram105_run0.bind (run row23068Orientation.signs 3 0xb185817587a4)) = box23068_11_gram105_run32 := by decide +kernel

private theorem box23068_11_gram105_run : box23068_11_gram103_right.bind (run row23068Orientation.signs 35 0xb185817587a485a471a4a174a5735473a173745384a275328432713242b1a581732143213210a3b87194a273427374538253ba327532b3514351b25173214321325021505310) = box23068_11_gram105_run32 :=
  run_from_eq row23068Orientation.signs 32 3 0xb185817587a485a471a4a174a5735473a173745384a275328432713242b1a581732143213210a3b87194a273427374538253ba327532b3514351b25173214321325021505310 box23068_11_gram105_run0_eq (box23068_11_gram105_run32_eq)

def box23068_11_gram105 : Tree 12 := .close 35 0xb185817587a485a471a4a174a5735473a173745384a275328432713242b1a581732143213210a3b87194a273427374538253ba327532b3514351b25173214321325021505310
private theorem box23068_11_gram105_checked : box23068_11_gram105.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram103_right = true :=
  Tree.checkToFrom_close_eq box23068_11_gram105_run (by decide +kernel)

def box23068_11_gram103 : Tree 12 := .split 66 0xa3b8a273427374b1ba71b7514351a3b8719474b154b1ba71b751b490b4607194a18474b1b75184514051719474b154b1b751b490b460719474b1b7514051719474b154b1b751b490b460719474b1b7514051719474b154b1b751b490b46042977194b75374b1b7514051923191b0b960b460b3107194b75385b174b154b1b751b051b460 0 5 (192108485447486) box23068_11_gram104 box23068_11_gram105
private theorem box23068_11_gram103_checked : box23068_11_gram103.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram99_right = true :=
  Tree.checkToFrom_split_eq box23068_11_gram103_run box23068_11_gram103_left_eq box23068_11_gram103_right_eq box23068_11_gram104_checked box23068_11_gram105_checked

def box23068_11_gram99 : Tree 12 := .split 18 0x719460527460651061b56052b7327532713265b091b061b03210b351b251b05121505310 1 11 (90196975012629) box23068_11_gram100 box23068_11_gram103
private theorem box23068_11_gram99_checked : box23068_11_gram99.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram98_left = true :=
  Tree.checkToFrom_split_eq box23068_11_gram99_run box23068_11_gram99_left_eq box23068_11_gram99_right_eq box23068_11_gram100_checked box23068_11_gram103_checked

private def box23068_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram98_right.bind (run row23068Orientation.signs 20 0x3210215375327132321021533210215343513210215354b143b0b460321061b5b351b05121505310))).map Grid.toRows)
private def box23068_11_gram106_run0 : Option (Grid 12) := box23068_11_gram106_run0Rows.map Grid.ofRows
private theorem box23068_11_gram106_run0_eq : (box23068_11_gram98_right.bind (run row23068Orientation.signs 20 0x3210215375327132321021533210215343513210215354b143b0b460321061b5b351b05121505310)) = box23068_11_gram106_run0 := by decide +kernel

private theorem box23068_11_gram106_run : box23068_11_gram98_right.bind (run row23068Orientation.signs 20 0x3210215375327132321021533210215343513210215354b143b0b460321061b5b351b05121505310) = box23068_11_gram106_run0 :=
  box23068_11_gram106_run0_eq

private def box23068_11_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram106_run0 0 0 1 11 (90196975012629) false).map Grid.toRows)
private def box23068_11_gram106_left : Option (Grid 12) := box23068_11_gram106_leftRows.map Grid.ofRows
private theorem box23068_11_gram106_left_eq : splitChild? row23068Orientation.signs box23068_11_gram106_run0 0 0 1 11 (90196975012629) false = box23068_11_gram106_left := by decide +kernel

private def box23068_11_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram106_run0 0 0 1 11 (90196975012629) true).map Grid.toRows)
private def box23068_11_gram106_right : Option (Grid 12) := box23068_11_gram106_rightRows.map Grid.ofRows
private theorem box23068_11_gram106_right_eq : splitChild? row23068Orientation.signs box23068_11_gram106_run0 0 0 1 11 (90196975012629) true = box23068_11_gram106_right := by decide +kernel

private def box23068_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram106_left.bind (run row23068Orientation.signs 32 0xa3b871944273745354b1ba71b75143214390b4607194a18442737453405143214273745354b143214390b460843042737453405143214273745343214273745354b143214390b46042737453405143214273745354b143214390b460427374534051432143904273745354b1435140514390b46065b154b140b165b061b0b4604297b7537453805385b140b1b351b051923191b0))).map Grid.toRows)
private def box23068_11_gram107_run0 : Option (Grid 12) := box23068_11_gram107_run0Rows.map Grid.ofRows
private theorem box23068_11_gram107_run0_eq : (box23068_11_gram106_left.bind (run row23068Orientation.signs 32 0xa3b871944273745354b1ba71b75143214390b4607194a18442737453405143214273745354b143214390b460843042737453405143214273745343214273745354b143214390b46042737453405143214273745354b143214390b460427374534051432143904273745354b1435140514390b46065b154b140b165b061b0b4604297b7537453805385b140b1b351b051923191b0)) = box23068_11_gram107_run0 := by decide +kernel

private def box23068_11_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram107_run0.bind (run row23068Orientation.signs 32 0xa3b871944273745354b1ba71b75143214390b4607194a18442737453405143214273745354b143214390b460843042737453405143214273745343214273745354b143214390b460427374534051432142737453))).map Grid.toRows)
private def box23068_11_gram107_run32 : Option (Grid 12) := box23068_11_gram107_run32Rows.map Grid.ofRows
private theorem box23068_11_gram107_run32_eq : (box23068_11_gram107_run0.bind (run row23068Orientation.signs 32 0xa3b871944273745354b1ba71b75143214390b4607194a18442737453405143214273745354b143214390b460843042737453405143214273745343214273745354b143214390b460427374534051432142737453)) = box23068_11_gram107_run32 := by decide +kernel

private def box23068_11_gram107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram107_run32.bind (run row23068Orientation.signs 10 0xa3b871944273745354b1ba71b75143214390b460))).map Grid.toRows)
private def box23068_11_gram107_run64 : Option (Grid 12) := box23068_11_gram107_run64Rows.map Grid.ofRows
private theorem box23068_11_gram107_run64_eq : (box23068_11_gram107_run32.bind (run row23068Orientation.signs 10 0xa3b871944273745354b1ba71b75143214390b460)) = box23068_11_gram107_run64 := by decide +kernel

private theorem box23068_11_gram107_run : box23068_11_gram106_left.bind (run row23068Orientation.signs 74 0xa3b871944273745354b1ba71b75143214390b4607194a18442737453405143214273745354b143214390b460843042737453405143214273745343214273745354b143214390b46042737453405143214273745354b143214390b460427374534051432143904273745354b1435140514390b46065b154b140b165b061b0b4604297b7537453805385b140b1b351b051923191b0) = box23068_11_gram107_run64 :=
  run_from_eq row23068Orientation.signs 32 42 0xa3b871944273745354b1ba71b75143214390b4607194a18442737453405143214273745354b143214390b460843042737453405143214273745343214273745354b143214390b46042737453405143214273745354b143214390b460427374534051432143904273745354b1435140514390b46065b154b140b165b061b0b4604297b7537453805385b140b1b351b051923191b0 box23068_11_gram107_run0_eq (run_from_eq row23068Orientation.signs 32 10 0xa3b871944273745354b1ba71b75143214390b4607194a18442737453405143214273745354b143214390b460843042737453405143214273745343214273745354b143214390b460427374534051432142737453 box23068_11_gram107_run32_eq (box23068_11_gram107_run64_eq))

private def box23068_11_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram107_run64 0 0 0 5 (202850237830300) false).map Grid.toRows)
private def box23068_11_gram107_left : Option (Grid 12) := box23068_11_gram107_leftRows.map Grid.ofRows
private theorem box23068_11_gram107_left_eq : splitChild? row23068Orientation.signs box23068_11_gram107_run64 0 0 0 5 (202850237830300) false = box23068_11_gram107_left := by decide +kernel

private def box23068_11_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram107_run64 0 0 0 5 (202850237830300) true).map Grid.toRows)
private def box23068_11_gram107_right : Option (Grid 12) := box23068_11_gram107_rightRows.map Grid.ofRows
private theorem box23068_11_gram107_right_eq : splitChild? row23068Orientation.signs box23068_11_gram107_run64 0 0 0 5 (202850237830300) true = box23068_11_gram107_right := by decide +kernel

private def box23068_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram107_left.bind (run row23068Orientation.signs 32 0x42a3a283a27382534253a34285b154b15471a2714231732143214390b4603210a3b87194a174ba73a2734273745381536052b732753254327132b751b351b251b05140515431423173214321325021505310))).map Grid.toRows)
private def box23068_11_gram108_run0 : Option (Grid 12) := box23068_11_gram108_run0Rows.map Grid.ofRows
private theorem box23068_11_gram108_run0_eq : (box23068_11_gram107_left.bind (run row23068Orientation.signs 32 0x42a3a283a27382534253a34285b154b15471a2714231732143214390b4603210a3b87194a174ba73a2734273745381536052b732753254327132b751b351b251b05140515431423173214321325021505310)) = box23068_11_gram108_run0 := by decide +kernel

private def box23068_11_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram108_run0.bind (run row23068Orientation.signs 9 0x42a3a283a27382534253a34285b154b15471))).map Grid.toRows)
private def box23068_11_gram108_run32 : Option (Grid 12) := box23068_11_gram108_run32Rows.map Grid.ofRows
private theorem box23068_11_gram108_run32_eq : (box23068_11_gram108_run0.bind (run row23068Orientation.signs 9 0x42a3a283a27382534253a34285b154b15471)) = box23068_11_gram108_run32 := by decide +kernel

private theorem box23068_11_gram108_run : box23068_11_gram107_left.bind (run row23068Orientation.signs 41 0x42a3a283a27382534253a34285b154b15471a2714231732143214390b4603210a3b87194a174ba73a2734273745381536052b732753254327132b751b351b251b05140515431423173214321325021505310) = box23068_11_gram108_run32 :=
  run_from_eq row23068Orientation.signs 32 9 0x42a3a283a27382534253a34285b154b15471a2714231732143214390b4603210a3b87194a174ba73a2734273745381536052b732753254327132b751b351b251b05140515431423173214321325021505310 box23068_11_gram108_run0_eq (box23068_11_gram108_run32_eq)

def box23068_11_gram108 : Tree 12 := .close 41 0x42a3a283a27382534253a34285b154b15471a2714231732143214390b4603210a3b87194a174ba73a2734273745381536052b732753254327132b751b351b251b05140515431423173214321325021505310
private theorem box23068_11_gram108_checked : box23068_11_gram108.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram107_left = true :=
  Tree.checkToFrom_close_eq box23068_11_gram108_run (by decide +kernel)

private def box23068_11_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram107_right.bind (run row23068Orientation.signs 24 0xa342a281a271327142314321a3b87194a174ba73a2734273a173b7537453825375327132b35173214321325021505310))).map Grid.toRows)
private def box23068_11_gram109_run0 : Option (Grid 12) := box23068_11_gram109_run0Rows.map Grid.ofRows
private theorem box23068_11_gram109_run0_eq : (box23068_11_gram107_right.bind (run row23068Orientation.signs 24 0xa342a281a271327142314321a3b87194a174ba73a2734273a173b7537453825375327132b35173214321325021505310)) = box23068_11_gram109_run0 := by decide +kernel

private theorem box23068_11_gram109_run : box23068_11_gram107_right.bind (run row23068Orientation.signs 24 0xa342a281a271327142314321a3b87194a174ba73a2734273a173b7537453825375327132b35173214321325021505310) = box23068_11_gram109_run0 :=
  box23068_11_gram109_run0_eq

def box23068_11_gram109 : Tree 12 := .close 24 0xa342a281a271327142314321a3b87194a174ba73a2734273a173b7537453825375327132b35173214321325021505310
private theorem box23068_11_gram109_checked : box23068_11_gram109.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram107_right = true :=
  Tree.checkToFrom_close_eq box23068_11_gram109_run (by decide +kernel)

def box23068_11_gram107 : Tree 12 := .split 74 0xa3b871944273745354b1ba71b75143214390b4607194a18442737453405143214273745354b143214390b460843042737453405143214273745343214273745354b143214390b46042737453405143214273745354b143214390b460427374534051432143904273745354b1435140514390b46065b154b140b165b061b0b4604297b7537453805385b140b1b351b051923191b0 0 5 (202850237830300) box23068_11_gram108 box23068_11_gram109
private theorem box23068_11_gram107_checked : box23068_11_gram107.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram106_left = true :=
  Tree.checkToFrom_split_eq box23068_11_gram107_run box23068_11_gram107_left_eq box23068_11_gram107_right_eq box23068_11_gram108_checked box23068_11_gram109_checked

private def box23068_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram106_right.bind (run row23068Orientation.signs 32 0xa3b871944273745354b1ba71b751405143214390b4607194a184547342737453405143214273745354b143214390b46084304273745354b1405143215473427343214390b4604273745343214273745354b140b14321b4604273745343214273435143904297745354b140b14351923191b0b460b753805385b154b140b1b351b051))).map Grid.toRows)
private def box23068_11_gram110_run0 : Option (Grid 12) := box23068_11_gram110_run0Rows.map Grid.ofRows
private theorem box23068_11_gram110_run0_eq : (box23068_11_gram106_right.bind (run row23068Orientation.signs 32 0xa3b871944273745354b1ba71b751405143214390b4607194a184547342737453405143214273745354b143214390b46084304273745354b1405143215473427343214390b4604273745343214273745354b140b14321b4604273745343214273435143904297745354b140b14351923191b0b460b753805385b154b140b1b351b051)) = box23068_11_gram110_run0 := by decide +kernel

private def box23068_11_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram110_run0.bind (run row23068Orientation.signs 32 0xa3b871944273745354b1ba71b751405143214390b4607194a184547342737453405143214273745354b143214390b46084304273745354b140514321547342734321))).map Grid.toRows)
private def box23068_11_gram110_run32 : Option (Grid 12) := box23068_11_gram110_run32Rows.map Grid.ofRows
private theorem box23068_11_gram110_run32_eq : (box23068_11_gram110_run0.bind (run row23068Orientation.signs 32 0xa3b871944273745354b1ba71b751405143214390b4607194a184547342737453405143214273745354b143214390b46084304273745354b140514321547342734321)) = box23068_11_gram110_run32 := by decide +kernel

private def box23068_11_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram110_run32.bind (run row23068Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box23068_11_gram110_run64 : Option (Grid 12) := box23068_11_gram110_run64Rows.map Grid.ofRows
private theorem box23068_11_gram110_run64_eq : (box23068_11_gram110_run32.bind (run row23068Orientation.signs 1 0xa3b8)) = box23068_11_gram110_run64 := by decide +kernel

private theorem box23068_11_gram110_run : box23068_11_gram106_right.bind (run row23068Orientation.signs 65 0xa3b871944273745354b1ba71b751405143214390b4607194a184547342737453405143214273745354b143214390b46084304273745354b1405143215473427343214390b4604273745343214273745354b140b14321b4604273745343214273435143904297745354b140b14351923191b0b460b753805385b154b140b1b351b051) = box23068_11_gram110_run64 :=
  run_from_eq row23068Orientation.signs 32 33 0xa3b871944273745354b1ba71b751405143214390b4607194a184547342737453405143214273745354b143214390b46084304273745354b1405143215473427343214390b4604273745343214273745354b140b14321b4604273745343214273435143904297745354b140b14351923191b0b460b753805385b154b140b1b351b051 box23068_11_gram110_run0_eq (run_from_eq row23068Orientation.signs 32 1 0xa3b871944273745354b1ba71b751405143214390b4607194a184547342737453405143214273745354b143214390b46084304273745354b140514321547342734321 box23068_11_gram110_run32_eq (box23068_11_gram110_run64_eq))

private def box23068_11_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram110_run64 0 0 0 5 (202850237830300) false).map Grid.toRows)
private def box23068_11_gram110_left : Option (Grid 12) := box23068_11_gram110_leftRows.map Grid.ofRows
private theorem box23068_11_gram110_left_eq : splitChild? row23068Orientation.signs box23068_11_gram110_run64 0 0 0 5 (202850237830300) false = box23068_11_gram110_left := by decide +kernel

private def box23068_11_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram110_run64 0 0 0 5 (202850237830300) true).map Grid.toRows)
private def box23068_11_gram110_right : Option (Grid 12) := box23068_11_gram110_rightRows.map Grid.ofRows
private theorem box23068_11_gram110_right_eq : splitChild? row23068Orientation.signs box23068_11_gram110_run64 0 0 0 5 (202850237830300) true = box23068_11_gram110_right := by decide +kernel

private def box23068_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram110_left.bind (run row23068Orientation.signs 18 0x732171a4a174a173745375325432713254b142b1b251732143214390b460325021505310))).map Grid.toRows)
private def box23068_11_gram111_run0 : Option (Grid 12) := box23068_11_gram111_run0Rows.map Grid.ofRows
private theorem box23068_11_gram111_run0_eq : (box23068_11_gram110_left.bind (run row23068Orientation.signs 18 0x732171a4a174a173745375325432713254b142b1b251732143214390b460325021505310)) = box23068_11_gram111_run0 := by decide +kernel

private theorem box23068_11_gram111_run : box23068_11_gram110_left.bind (run row23068Orientation.signs 18 0x732171a4a174a173745375325432713254b142b1b251732143214390b460325021505310) = box23068_11_gram111_run0 :=
  box23068_11_gram111_run0_eq

def box23068_11_gram111 : Tree 12 := .close 18 0x732171a4a174a173745375325432713254b142b1b251732143214390b460325021505310
private theorem box23068_11_gram111_checked : box23068_11_gram111.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram110_left = true :=
  Tree.checkToFrom_close_eq box23068_11_gram111_run (by decide +kernel)

private def box23068_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram110_right.bind (run row23068Orientation.signs 7 0x71a4a174a1737132327173212150))).map Grid.toRows)
private def box23068_11_gram112_run0 : Option (Grid 12) := box23068_11_gram112_run0Rows.map Grid.ofRows
private theorem box23068_11_gram112_run0_eq : (box23068_11_gram110_right.bind (run row23068Orientation.signs 7 0x71a4a174a1737132327173212150)) = box23068_11_gram112_run0 := by decide +kernel

private theorem box23068_11_gram112_run : box23068_11_gram110_right.bind (run row23068Orientation.signs 7 0x71a4a174a1737132327173212150) = box23068_11_gram112_run0 :=
  box23068_11_gram112_run0_eq

def box23068_11_gram112 : Tree 12 := .close 7 0x71a4a174a1737132327173212150
private theorem box23068_11_gram112_checked : box23068_11_gram112.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram110_right = true :=
  Tree.checkToFrom_close_eq box23068_11_gram112_run (by decide +kernel)

def box23068_11_gram110 : Tree 12 := .split 65 0xa3b871944273745354b1ba71b751405143214390b4607194a184547342737453405143214273745354b143214390b46084304273745354b1405143215473427343214390b4604273745343214273745354b140b14321b4604273745343214273435143904297745354b140b14351923191b0b460b753805385b154b140b1b351b051 0 5 (202850237830300) box23068_11_gram111 box23068_11_gram112
private theorem box23068_11_gram110_checked : box23068_11_gram110.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram106_right = true :=
  Tree.checkToFrom_split_eq box23068_11_gram110_run box23068_11_gram110_left_eq box23068_11_gram110_right_eq box23068_11_gram111_checked box23068_11_gram112_checked

def box23068_11_gram106 : Tree 12 := .split 20 0x3210215375327132321021533210215343513210215354b143b0b460321061b5b351b05121505310 1 11 (90196975012629) box23068_11_gram107 box23068_11_gram110
private theorem box23068_11_gram106_checked : box23068_11_gram106.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram98_right = true :=
  Tree.checkToFrom_split_eq box23068_11_gram106_run box23068_11_gram106_left_eq box23068_11_gram106_right_eq box23068_11_gram107_checked box23068_11_gram110_checked

def box23068_11_gram98 : Tree 12 := .split 5 0xb7968051b96085b1b051 0 5 (197479361638893) box23068_11_gram99 box23068_11_gram106
theorem box23068_11_gram98_checked : box23068_11_gram98.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram97_left = true :=
  Tree.checkToFrom_split_eq box23068_11_gram98_run box23068_11_gram98_left_eq box23068_11_gram98_right_eq box23068_11_gram99_checked box23068_11_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
