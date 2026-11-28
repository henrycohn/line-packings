module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.Bounds

/-! # Gram checks for row 23068 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23068_12_gram63_run : box23068_12_gram49_right.bind (run row23068Orientation.signs 0 0x0) = box23068_12_gram49_right :=
  run_from_zero row23068Orientation.signs 0 box23068_12_gram49_right

private def box23068_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram49_right 0 0 0 5 (197849766151602) false).map Grid.toRows)
private def box23068_12_gram63_left : Option (Grid 12) := box23068_12_gram63_leftRows.map Grid.ofRows
private theorem box23068_12_gram63_left_eq : splitChild? row23068Orientation.signs box23068_12_gram49_right 0 0 0 5 (197849766151602) false = box23068_12_gram63_left := by decide +kernel

private def box23068_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram49_right 0 0 0 5 (197849766151602) true).map Grid.toRows)
private def box23068_12_gram63_right : Option (Grid 12) := box23068_12_gram63_rightRows.map Grid.ofRows
private theorem box23068_12_gram63_right_eq : splitChild? row23068Orientation.signs box23068_12_gram49_right 0 0 0 5 (197849766151602) true = box23068_12_gram63_right := by decide +kernel

private def box23068_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram63_left.bind (run row23068Orientation.signs 10 0x54b1b4603210b7627532b251b051325021505310))).map Grid.toRows)
private def box23068_12_gram64_run0 : Option (Grid 12) := box23068_12_gram64_run0Rows.map Grid.ofRows
private theorem box23068_12_gram64_run0_eq : (box23068_12_gram63_left.bind (run row23068Orientation.signs 10 0x54b1b4603210b7627532b251b051325021505310)) = box23068_12_gram64_run0 := by decide +kernel

private theorem box23068_12_gram64_run : box23068_12_gram63_left.bind (run row23068Orientation.signs 10 0x54b1b4603210b7627532b251b051325021505310) = box23068_12_gram64_run0 :=
  box23068_12_gram64_run0_eq

private def box23068_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram64_run0 0 0 1 11 (76543430801225) false).map Grid.toRows)
private def box23068_12_gram64_left : Option (Grid 12) := box23068_12_gram64_leftRows.map Grid.ofRows
private theorem box23068_12_gram64_left_eq : splitChild? row23068Orientation.signs box23068_12_gram64_run0 0 0 1 11 (76543430801225) false = box23068_12_gram64_left := by decide +kernel

private def box23068_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram64_run0 0 0 1 11 (76543430801225) true).map Grid.toRows)
private def box23068_12_gram64_right : Option (Grid 12) := box23068_12_gram64_rightRows.map Grid.ofRows
private theorem box23068_12_gram64_right_eq : splitChild? row23068Orientation.signs box23068_12_gram64_run0 0 0 1 11 (76543430801225) true = box23068_12_gram64_right := by decide +kernel

private def box23068_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram64_left.bind (run row23068Orientation.signs 31 0x427374534351405154b14390b460405154b191b0b960b46042977453605265b14351a541923165b043b091b061b0b960b46085b154b180b1b351b0514051))).map Grid.toRows)
private def box23068_12_gram65_run0 : Option (Grid 12) := box23068_12_gram65_run0Rows.map Grid.ofRows
private theorem box23068_12_gram65_run0_eq : (box23068_12_gram64_left.bind (run row23068Orientation.signs 31 0x427374534351405154b14390b460405154b191b0b960b46042977453605265b14351a541923165b043b091b061b0b960b46085b154b180b1b351b0514051)) = box23068_12_gram65_run0 := by decide +kernel

private theorem box23068_12_gram65_run : box23068_12_gram64_left.bind (run row23068Orientation.signs 31 0x427374534351405154b14390b460405154b191b0b960b46042977453605265b14351a541923165b043b091b061b0b960b46085b154b180b1b351b0514051) = box23068_12_gram65_run0 :=
  box23068_12_gram65_run0_eq

private def box23068_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram65_run0 0 0 0 5 (192479374263083) false).map Grid.toRows)
private def box23068_12_gram65_left : Option (Grid 12) := box23068_12_gram65_leftRows.map Grid.ofRows
private theorem box23068_12_gram65_left_eq : splitChild? row23068Orientation.signs box23068_12_gram65_run0 0 0 0 5 (192479374263083) false = box23068_12_gram65_left := by decide +kernel

private def box23068_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram65_run0 0 0 0 5 (192479374263083) true).map Grid.toRows)
private def box23068_12_gram65_right : Option (Grid 12) := box23068_12_gram65_rightRows.map Grid.ofRows
private theorem box23068_12_gram65_right_eq : splitChild? row23068Orientation.signs box23068_12_gram65_run0 0 0 0 5 (192479374263083) true = box23068_12_gram65_right := by decide +kernel

private def box23068_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram65_left.bind (run row23068Orientation.signs 32 0xa342a271423143214390a3b871a4a19442a3a273a953a243a532a132ba71b7514051423143214390a9b8a3b8a1b4719498b3a2734273745354b1ba71b751405195314321b490b960b460a3b842977194a1847453605275328432713265b154b1ba71b751405192314231432191b061b0b4904390b960b4608430b310321042977194a184825380536052b73275327432713284b154b1b3514351b251b05140519541923142314390b4603250215084305310))).map Grid.toRows)
private def box23068_12_gram66_run0 : Option (Grid 12) := box23068_12_gram66_run0Rows.map Grid.ofRows
private theorem box23068_12_gram66_run0_eq : (box23068_12_gram65_left.bind (run row23068Orientation.signs 32 0xa342a271423143214390a3b871a4a19442a3a273a953a243a532a132ba71b7514051423143214390a9b8a3b8a1b4719498b3a2734273745354b1ba71b751405195314321b490b960b460a3b842977194a1847453605275328432713265b154b1ba71b751405192314231432191b061b0b4904390b960b4608430b310321042977194a184825380536052b73275327432713284b154b1b3514351b251b05140519541923142314390b4603250215084305310)) = box23068_12_gram66_run0 := by decide +kernel

private def box23068_12_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram66_run0.bind (run row23068Orientation.signs 32 0xa342a271423143214390a3b871a4a19442a3a273a953a243a532a132ba71b7514051423143214390a9b8a3b8a1b4719498b3a2734273745354b1ba71b751405195314321b490b960b460a3b842977194a1847453605275328432713265b154b1ba71b751405192314231432191b061b0b490))).map Grid.toRows)
private def box23068_12_gram66_run32 : Option (Grid 12) := box23068_12_gram66_run32Rows.map Grid.ofRows
private theorem box23068_12_gram66_run32_eq : (box23068_12_gram66_run0.bind (run row23068Orientation.signs 32 0xa342a271423143214390a3b871a4a19442a3a273a953a243a532a132ba71b7514051423143214390a9b8a3b8a1b4719498b3a2734273745354b1ba71b751405195314321b490b960b460a3b842977194a1847453605275328432713265b154b1ba71b751405192314231432191b061b0b490)) = box23068_12_gram66_run32 := by decide +kernel

private def box23068_12_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram66_run32.bind (run row23068Orientation.signs 25 0xa342a271423143214390a3b871a4a19442a3a273a953a243a532a132ba71b7514051423143214390a9b8a3b8a1b4719498b3))).map Grid.toRows)
private def box23068_12_gram66_run64 : Option (Grid 12) := box23068_12_gram66_run64Rows.map Grid.ofRows
private theorem box23068_12_gram66_run64_eq : (box23068_12_gram66_run32.bind (run row23068Orientation.signs 25 0xa342a271423143214390a3b871a4a19442a3a273a953a243a532a132ba71b7514051423143214390a9b8a3b8a1b4719498b3)) = box23068_12_gram66_run64 := by decide +kernel

private theorem box23068_12_gram66_run : box23068_12_gram65_left.bind (run row23068Orientation.signs 89 0xa342a271423143214390a3b871a4a19442a3a273a953a243a532a132ba71b7514051423143214390a9b8a3b8a1b4719498b3a2734273745354b1ba71b751405195314321b490b960b460a3b842977194a1847453605275328432713265b154b1ba71b751405192314231432191b061b0b4904390b960b4608430b310321042977194a184825380536052b73275327432713284b154b1b3514351b251b05140519541923142314390b4603250215084305310) = box23068_12_gram66_run64 :=
  run_from_eq row23068Orientation.signs 32 57 0xa342a271423143214390a3b871a4a19442a3a273a953a243a532a132ba71b7514051423143214390a9b8a3b8a1b4719498b3a2734273745354b1ba71b751405195314321b490b960b460a3b842977194a1847453605275328432713265b154b1ba71b751405192314231432191b061b0b4904390b960b4608430b310321042977194a184825380536052b73275327432713284b154b1b3514351b251b05140519541923142314390b4603250215084305310 box23068_12_gram66_run0_eq (run_from_eq row23068Orientation.signs 32 25 0xa342a271423143214390a3b871a4a19442a3a273a953a243a532a132ba71b7514051423143214390a9b8a3b8a1b4719498b3a2734273745354b1ba71b751405195314321b490b960b460a3b842977194a1847453605275328432713265b154b1ba71b751405192314231432191b061b0b490 box23068_12_gram66_run32_eq (box23068_12_gram66_run64_eq))

def box23068_12_gram66 : Tree 12 := .close 89 0xa342a271423143214390a3b871a4a19442a3a273a953a243a532a132ba71b7514051423143214390a9b8a3b8a1b4719498b3a2734273745354b1ba71b751405195314321b490b960b460a3b842977194a1847453605275328432713265b154b1ba71b751405192314231432191b061b0b4904390b960b4608430b310321042977194a184825380536052b73275327432713284b154b1b3514351b251b05140519541923142314390b4603250215084305310
private theorem box23068_12_gram66_checked : box23068_12_gram66.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram65_left = true :=
  Tree.checkToFrom_close_eq box23068_12_gram66_run (by decide +kernel)

private def box23068_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram65_right.bind (run row23068Orientation.signs 32 0xa342423143214390a3b842a3a273a243ba71b75140515431542173214321a3b87194a184a27342737532843274327132ba71b75142317321432143908430321042977194a18482538053b73275327432713284b1b3514351b25140515431923142314390b4603250215084305310))).map Grid.toRows)
private def box23068_12_gram67_run0 : Option (Grid 12) := box23068_12_gram67_run0Rows.map Grid.ofRows
private theorem box23068_12_gram67_run0_eq : (box23068_12_gram65_right.bind (run row23068Orientation.signs 32 0xa342423143214390a3b842a3a273a243ba71b75140515431542173214321a3b87194a184a27342737532843274327132ba71b75142317321432143908430321042977194a18482538053b73275327432713284b1b3514351b25140515431923142314390b4603250215084305310)) = box23068_12_gram67_run0 := by decide +kernel

private def box23068_12_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram67_run0.bind (run row23068Orientation.signs 23 0xa342423143214390a3b842a3a273a243ba71b75140515431542173214321a3b87194a184a2734273753284327432))).map Grid.toRows)
private def box23068_12_gram67_run32 : Option (Grid 12) := box23068_12_gram67_run32Rows.map Grid.ofRows
private theorem box23068_12_gram67_run32_eq : (box23068_12_gram67_run0.bind (run row23068Orientation.signs 23 0xa342423143214390a3b842a3a273a243ba71b75140515431542173214321a3b87194a184a2734273753284327432)) = box23068_12_gram67_run32 := by decide +kernel

private theorem box23068_12_gram67_run : box23068_12_gram65_right.bind (run row23068Orientation.signs 55 0xa342423143214390a3b842a3a273a243ba71b75140515431542173214321a3b87194a184a27342737532843274327132ba71b75142317321432143908430321042977194a18482538053b73275327432713284b1b3514351b25140515431923142314390b4603250215084305310) = box23068_12_gram67_run32 :=
  run_from_eq row23068Orientation.signs 32 23 0xa342423143214390a3b842a3a273a243ba71b75140515431542173214321a3b87194a184a27342737532843274327132ba71b75142317321432143908430321042977194a18482538053b73275327432713284b1b3514351b25140515431923142314390b4603250215084305310 box23068_12_gram67_run0_eq (box23068_12_gram67_run32_eq)

def box23068_12_gram67 : Tree 12 := .close 55 0xa342423143214390a3b842a3a273a243ba71b75140515431542173214321a3b87194a184a27342737532843274327132ba71b75142317321432143908430321042977194a18482538053b73275327432713284b1b3514351b25140515431923142314390b4603250215084305310
private theorem box23068_12_gram67_checked : box23068_12_gram67.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram65_right = true :=
  Tree.checkToFrom_close_eq box23068_12_gram67_run (by decide +kernel)

def box23068_12_gram65 : Tree 12 := .split 31 0x427374534351405154b14390b460405154b191b0b960b46042977453605265b14351a541923165b043b091b061b0b960b46085b154b180b1b351b0514051 0 5 (192479374263083) box23068_12_gram66 box23068_12_gram67
private theorem box23068_12_gram65_checked : box23068_12_gram65.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram64_left = true :=
  Tree.checkToFrom_split_eq box23068_12_gram65_run box23068_12_gram65_left_eq box23068_12_gram65_right_eq box23068_12_gram66_checked box23068_12_gram67_checked

private def box23068_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram64_right.bind (run row23068Orientation.signs 14 0x54b1405191b0b960b460605254b1405165b043b0b460b31054b1b051))).map Grid.toRows)
private def box23068_12_gram68_run0 : Option (Grid 12) := box23068_12_gram68_run0Rows.map Grid.ofRows
private theorem box23068_12_gram68_run0_eq : (box23068_12_gram64_right.bind (run row23068Orientation.signs 14 0x54b1405191b0b960b460605254b1405165b043b0b460b31054b1b051)) = box23068_12_gram68_run0 := by decide +kernel

private theorem box23068_12_gram68_run : box23068_12_gram64_right.bind (run row23068Orientation.signs 14 0x54b1405191b0b960b460605254b1405165b043b0b460b31054b1b051) = box23068_12_gram68_run0 :=
  box23068_12_gram68_run0_eq

private def box23068_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram68_run0 0 0 0 5 (192479374263083) false).map Grid.toRows)
private def box23068_12_gram68_left : Option (Grid 12) := box23068_12_gram68_leftRows.map Grid.ofRows
private theorem box23068_12_gram68_left_eq : splitChild? row23068Orientation.signs box23068_12_gram68_run0 0 0 0 5 (192479374263083) false = box23068_12_gram68_left := by decide +kernel

private def box23068_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram68_run0 0 0 0 5 (192479374263083) true).map Grid.toRows)
private def box23068_12_gram68_right : Option (Grid 12) := box23068_12_gram68_rightRows.map Grid.ofRows
private theorem box23068_12_gram68_right_eq : splitChild? row23068Orientation.signs box23068_12_gram68_run0 0 0 0 5 (192479374263083) true = box23068_12_gram68_right := by decide +kernel

private def box23068_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram68_left.bind (run row23068Orientation.signs 32 0x21a4a17442a3a2737453a243a1327132542173214321a3b87194a27342737453ba71b751542173214321a3b8a1b4719442737453b7327532713254b142b1ba71b7514321b4904390b960b460321042977194a18474536052b73275327132b3514351b251b051405192313250215084305310))).map Grid.toRows)
private def box23068_12_gram69_run0 : Option (Grid 12) := box23068_12_gram69_run0Rows.map Grid.ofRows
private theorem box23068_12_gram69_run0_eq : (box23068_12_gram68_left.bind (run row23068Orientation.signs 32 0x21a4a17442a3a2737453a243a1327132542173214321a3b87194a27342737453ba71b751542173214321a3b8a1b4719442737453b7327532713254b142b1ba71b7514321b4904390b960b460321042977194a18474536052b73275327132b3514351b251b051405192313250215084305310)) = box23068_12_gram69_run0 := by decide +kernel

private def box23068_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram69_run0.bind (run row23068Orientation.signs 25 0x21a4a17442a3a2737453a243a1327132542173214321a3b87194a27342737453ba71b751542173214321a3b8a1b471944273))).map Grid.toRows)
private def box23068_12_gram69_run32 : Option (Grid 12) := box23068_12_gram69_run32Rows.map Grid.ofRows
private theorem box23068_12_gram69_run32_eq : (box23068_12_gram69_run0.bind (run row23068Orientation.signs 25 0x21a4a17442a3a2737453a243a1327132542173214321a3b87194a27342737453ba71b751542173214321a3b8a1b471944273)) = box23068_12_gram69_run32 := by decide +kernel

private theorem box23068_12_gram69_run : box23068_12_gram68_left.bind (run row23068Orientation.signs 57 0x21a4a17442a3a2737453a243a1327132542173214321a3b87194a27342737453ba71b751542173214321a3b8a1b4719442737453b7327532713254b142b1ba71b7514321b4904390b960b460321042977194a18474536052b73275327132b3514351b251b051405192313250215084305310) = box23068_12_gram69_run32 :=
  run_from_eq row23068Orientation.signs 32 25 0x21a4a17442a3a2737453a243a1327132542173214321a3b87194a27342737453ba71b751542173214321a3b8a1b4719442737453b7327532713254b142b1ba71b7514321b4904390b960b460321042977194a18474536052b73275327132b3514351b251b051405192313250215084305310 box23068_12_gram69_run0_eq (box23068_12_gram69_run32_eq)

def box23068_12_gram69 : Tree 12 := .close 57 0x21a4a17442a3a2737453a243a1327132542173214321a3b87194a27342737453ba71b751542173214321a3b8a1b4719442737453b7327532713254b142b1ba71b7514321b4904390b960b460321042977194a18474536052b73275327132b3514351b251b051405192313250215084305310
private theorem box23068_12_gram69_checked : box23068_12_gram69.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram68_left = true :=
  Tree.checkToFrom_close_eq box23068_12_gram69_run (by decide +kernel)

private def box23068_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram68_right.bind (run row23068Orientation.signs 32 0xa432423143214390a3b842a3a273a243ba71b7514051542173214321a3b87194a18442737453753284325432713254b1ba71b7514231732143214390b460321042977194a184a27374538253b7327532713284b154b1b3514351b251405192314390b4603250215084305310))).map Grid.toRows)
private def box23068_12_gram70_run0 : Option (Grid 12) := box23068_12_gram70_run0Rows.map Grid.ofRows
private theorem box23068_12_gram70_run0_eq : (box23068_12_gram68_right.bind (run row23068Orientation.signs 32 0xa432423143214390a3b842a3a273a243ba71b7514051542173214321a3b87194a18442737453753284325432713254b1ba71b7514231732143214390b460321042977194a184a27374538253b7327532713284b154b1b3514351b251405192314390b4603250215084305310)) = box23068_12_gram70_run0 := by decide +kernel

private def box23068_12_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram70_run0.bind (run row23068Orientation.signs 22 0xa432423143214390a3b842a3a273a243ba71b7514051542173214321a3b87194a18442737453753284325432))).map Grid.toRows)
private def box23068_12_gram70_run32 : Option (Grid 12) := box23068_12_gram70_run32Rows.map Grid.ofRows
private theorem box23068_12_gram70_run32_eq : (box23068_12_gram70_run0.bind (run row23068Orientation.signs 22 0xa432423143214390a3b842a3a273a243ba71b7514051542173214321a3b87194a18442737453753284325432)) = box23068_12_gram70_run32 := by decide +kernel

private theorem box23068_12_gram70_run : box23068_12_gram68_right.bind (run row23068Orientation.signs 54 0xa432423143214390a3b842a3a273a243ba71b7514051542173214321a3b87194a18442737453753284325432713254b1ba71b7514231732143214390b460321042977194a184a27374538253b7327532713284b154b1b3514351b251405192314390b4603250215084305310) = box23068_12_gram70_run32 :=
  run_from_eq row23068Orientation.signs 32 22 0xa432423143214390a3b842a3a273a243ba71b7514051542173214321a3b87194a18442737453753284325432713254b1ba71b7514231732143214390b460321042977194a184a27374538253b7327532713284b154b1b3514351b251405192314390b4603250215084305310 box23068_12_gram70_run0_eq (box23068_12_gram70_run32_eq)

def box23068_12_gram70 : Tree 12 := .close 54 0xa432423143214390a3b842a3a273a243ba71b7514051542173214321a3b87194a18442737453753284325432713254b1ba71b7514231732143214390b460321042977194a184a27374538253b7327532713284b154b1b3514351b251405192314390b4603250215084305310
private theorem box23068_12_gram70_checked : box23068_12_gram70.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram68_right = true :=
  Tree.checkToFrom_close_eq box23068_12_gram70_run (by decide +kernel)

def box23068_12_gram68 : Tree 12 := .split 14 0x54b1405191b0b960b460605254b1405165b043b0b460b31054b1b051 0 5 (192479374263083) box23068_12_gram69 box23068_12_gram70
private theorem box23068_12_gram68_checked : box23068_12_gram68.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram64_right = true :=
  Tree.checkToFrom_split_eq box23068_12_gram68_run box23068_12_gram68_left_eq box23068_12_gram68_right_eq box23068_12_gram69_checked box23068_12_gram70_checked

def box23068_12_gram64 : Tree 12 := .split 10 0x54b1b4603210b7627532b251b051325021505310 1 11 (76543430801225) box23068_12_gram65 box23068_12_gram68
private theorem box23068_12_gram64_checked : box23068_12_gram64.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram63_left = true :=
  Tree.checkToFrom_split_eq box23068_12_gram64_run box23068_12_gram64_left_eq box23068_12_gram64_right_eq box23068_12_gram65_checked box23068_12_gram68_checked

private def box23068_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram63_right.bind (run row23068Orientation.signs 26 0xb76276327532321042972153635271324351b251923174603210215354b165b043b091b0b960b460b351b0513250215095305310))).map Grid.toRows)
private def box23068_12_gram71_run0 : Option (Grid 12) := box23068_12_gram71_run0Rows.map Grid.ofRows
private theorem box23068_12_gram71_run0_eq : (box23068_12_gram63_right.bind (run row23068Orientation.signs 26 0xb76276327532321042972153635271324351b251923174603210215354b165b043b091b0b960b460b351b0513250215095305310)) = box23068_12_gram71_run0 := by decide +kernel

private theorem box23068_12_gram71_run : box23068_12_gram63_right.bind (run row23068Orientation.signs 26 0xb76276327532321042972153635271324351b251923174603210215354b165b043b091b0b960b460b351b0513250215095305310) = box23068_12_gram71_run0 :=
  box23068_12_gram71_run0_eq

private def box23068_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram71_run0 0 0 1 11 (76543430801225) false).map Grid.toRows)
private def box23068_12_gram71_left : Option (Grid 12) := box23068_12_gram71_leftRows.map Grid.ofRows
private theorem box23068_12_gram71_left_eq : splitChild? row23068Orientation.signs box23068_12_gram71_run0 0 0 1 11 (76543430801225) false = box23068_12_gram71_left := by decide +kernel

private def box23068_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram71_run0 0 0 1 11 (76543430801225) true).map Grid.toRows)
private def box23068_12_gram71_right : Option (Grid 12) := box23068_12_gram71_rightRows.map Grid.ofRows
private theorem box23068_12_gram71_right_eq : splitChild? row23068Orientation.signs box23068_12_gram71_run0 0 0 1 11 (76543430801225) true = box23068_12_gram71_right := by decide +kernel

private def box23068_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram71_left.bind (run row23068Orientation.signs 32 0xa3b8719442737453ba714351405154314390b7957194a184745354b1435140519541b460843054b1405154314390b460405154b1b751b960b460b31071947453825385b180b1b05140519531543191b0))).map Grid.toRows)
private def box23068_12_gram72_run0 : Option (Grid 12) := box23068_12_gram72_run0Rows.map Grid.ofRows
private theorem box23068_12_gram72_run0_eq : (box23068_12_gram71_left.bind (run row23068Orientation.signs 32 0xa3b8719442737453ba714351405154314390b7957194a184745354b1435140519541b460843054b1405154314390b460405154b1b751b960b460b31071947453825385b180b1b05140519531543191b0)) = box23068_12_gram72_run0 := by decide +kernel

private def box23068_12_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram72_run0.bind (run row23068Orientation.signs 8 0xa3b8719442737453ba71435140515431))).map Grid.toRows)
private def box23068_12_gram72_run32 : Option (Grid 12) := box23068_12_gram72_run32Rows.map Grid.ofRows
private theorem box23068_12_gram72_run32_eq : (box23068_12_gram72_run0.bind (run row23068Orientation.signs 8 0xa3b8719442737453ba71435140515431)) = box23068_12_gram72_run32 := by decide +kernel

private theorem box23068_12_gram72_run : box23068_12_gram71_left.bind (run row23068Orientation.signs 40 0xa3b8719442737453ba714351405154314390b7957194a184745354b1435140519541b460843054b1405154314390b460405154b1b751b960b460b31071947453825385b180b1b05140519531543191b0) = box23068_12_gram72_run32 :=
  run_from_eq row23068Orientation.signs 32 8 0xa3b8719442737453ba714351405154314390b7957194a184745354b1435140519541b460843054b1405154314390b460405154b1b751b960b460b31071947453825385b180b1b05140519531543191b0 box23068_12_gram72_run0_eq (box23068_12_gram72_run32_eq)

private def box23068_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram72_run32 0 0 0 5 (203220158040121) false).map Grid.toRows)
private def box23068_12_gram72_left : Option (Grid 12) := box23068_12_gram72_leftRows.map Grid.ofRows
private theorem box23068_12_gram72_left_eq : splitChild? row23068Orientation.signs box23068_12_gram72_run32 0 0 0 5 (203220158040121) false = box23068_12_gram72_left := by decide +kernel

private def box23068_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram72_run32 0 0 0 5 (203220158040121) true).map Grid.toRows)
private def box23068_12_gram72_right : Option (Grid 12) := box23068_12_gram72_rightRows.map Grid.ofRows
private theorem box23068_12_gram72_right_eq : splitChild? row23068Orientation.signs box23068_12_gram72_run32 0 0 0 5 (203220158040121) true = box23068_12_gram72_right := by decide +kernel

private def box23068_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram72_left.bind (run row23068Orientation.signs 32 0xa24343a2a342a271423143214390a3b87194a174a2734273745375327132ba715471b75140515431542173214321439032107194a18442737453753284327132b351405154314231732143214390325021505310))).map Grid.toRows)
private def box23068_12_gram73_run0 : Option (Grid 12) := box23068_12_gram73_run0Rows.map Grid.ofRows
private theorem box23068_12_gram73_run0_eq : (box23068_12_gram72_left.bind (run row23068Orientation.signs 32 0xa24343a2a342a271423143214390a3b87194a174a2734273745375327132ba715471b75140515431542173214321439032107194a18442737453753284327132b351405154314231732143214390325021505310)) = box23068_12_gram73_run0 := by decide +kernel

private def box23068_12_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram73_run0.bind (run row23068Orientation.signs 10 0xa24343a2a342a271423143214390a3b87194a174))).map Grid.toRows)
private def box23068_12_gram73_run32 : Option (Grid 12) := box23068_12_gram73_run32Rows.map Grid.ofRows
private theorem box23068_12_gram73_run32_eq : (box23068_12_gram73_run0.bind (run row23068Orientation.signs 10 0xa24343a2a342a271423143214390a3b87194a174)) = box23068_12_gram73_run32 := by decide +kernel

private theorem box23068_12_gram73_run : box23068_12_gram72_left.bind (run row23068Orientation.signs 42 0xa24343a2a342a271423143214390a3b87194a174a2734273745375327132ba715471b75140515431542173214321439032107194a18442737453753284327132b351405154314231732143214390325021505310) = box23068_12_gram73_run32 :=
  run_from_eq row23068Orientation.signs 32 10 0xa24343a2a342a271423143214390a3b87194a174a2734273745375327132ba715471b75140515431542173214321439032107194a18442737453753284327132b351405154314231732143214390325021505310 box23068_12_gram73_run0_eq (box23068_12_gram73_run32_eq)

def box23068_12_gram73 : Tree 12 := .close 42 0xa24343a2a342a271423143214390a3b87194a174a2734273745375327132ba715471b75140515431542173214321439032107194a18442737453753284327132b351405154314231732143214390325021505310
private theorem box23068_12_gram73_checked : box23068_12_gram73.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram72_left = true :=
  Tree.checkToFrom_close_eq box23068_12_gram73_run (by decide +kernel)

private def box23068_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram72_right.bind (run row23068Orientation.signs 26 0xa283a2738253a382a34285b1a27132714231732143217194a174a273427374538253815375327132543173214321325021505310))).map Grid.toRows)
private def box23068_12_gram74_run0 : Option (Grid 12) := box23068_12_gram74_run0Rows.map Grid.ofRows
private theorem box23068_12_gram74_run0_eq : (box23068_12_gram72_right.bind (run row23068Orientation.signs 26 0xa283a2738253a382a34285b1a27132714231732143217194a174a273427374538253815375327132543173214321325021505310)) = box23068_12_gram74_run0 := by decide +kernel

private theorem box23068_12_gram74_run : box23068_12_gram72_right.bind (run row23068Orientation.signs 26 0xa283a2738253a382a34285b1a27132714231732143217194a174a273427374538253815375327132543173214321325021505310) = box23068_12_gram74_run0 :=
  box23068_12_gram74_run0_eq

def box23068_12_gram74 : Tree 12 := .close 26 0xa283a2738253a382a34285b1a27132714231732143217194a174a273427374538253815375327132543173214321325021505310
private theorem box23068_12_gram74_checked : box23068_12_gram74.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram72_right = true :=
  Tree.checkToFrom_close_eq box23068_12_gram74_run (by decide +kernel)

def box23068_12_gram72 : Tree 12 := .split 40 0xa3b8719442737453ba714351405154314390b7957194a184745354b1435140519541b460843054b1405154314390b460405154b1b751b960b460b31071947453825385b180b1b05140519531543191b0 0 5 (203220158040121) box23068_12_gram73 box23068_12_gram74
private theorem box23068_12_gram72_checked : box23068_12_gram72.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram71_left = true :=
  Tree.checkToFrom_split_eq box23068_12_gram72_run box23068_12_gram72_left_eq box23068_12_gram72_right_eq box23068_12_gram73_checked box23068_12_gram74_checked

private def box23068_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram71_right.bind (run row23068Orientation.signs 18 0x427374534351405154b1b46042977194a1847453825385b154b180b1ba81b05140515431))).map Grid.toRows)
private def box23068_12_gram75_run0 : Option (Grid 12) := box23068_12_gram75_run0Rows.map Grid.ofRows
private theorem box23068_12_gram75_run0_eq : (box23068_12_gram71_right.bind (run row23068Orientation.signs 18 0x427374534351405154b1b46042977194a1847453825385b154b180b1ba81b05140515431)) = box23068_12_gram75_run0 := by decide +kernel

private theorem box23068_12_gram75_run : box23068_12_gram71_right.bind (run row23068Orientation.signs 18 0x427374534351405154b1b46042977194a1847453825385b154b180b1ba81b05140515431) = box23068_12_gram75_run0 :=
  box23068_12_gram75_run0_eq

private def box23068_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram75_run0 0 0 0 5 (203220158040121) false).map Grid.toRows)
private def box23068_12_gram75_left : Option (Grid 12) := box23068_12_gram75_leftRows.map Grid.ofRows
private theorem box23068_12_gram75_left_eq : splitChild? row23068Orientation.signs box23068_12_gram75_run0 0 0 0 5 (203220158040121) false = box23068_12_gram75_left := by decide +kernel

private def box23068_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram75_run0 0 0 0 5 (203220158040121) true).map Grid.toRows)
private def box23068_12_gram75_right : Option (Grid 12) := box23068_12_gram75_rightRows.map Grid.ofRows
private theorem box23068_12_gram75_right_eq : splitChild? row23068Orientation.signs box23068_12_gram75_run0 0 0 0 5 (203220158040121) true = box23068_12_gram75_right := by decide +kernel

private def box23068_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram75_left.bind (run row23068Orientation.signs 32 0x42a3a273a243a342a27173214321a3b87194a174a27342737453753254327132ba71b751543142317321432143903210a3b842977194a184b7327532843274327132b351b2514051543192314231432143903250215084305310))).map Grid.toRows)
private def box23068_12_gram76_run0 : Option (Grid 12) := box23068_12_gram76_run0Rows.map Grid.ofRows
private theorem box23068_12_gram76_run0_eq : (box23068_12_gram75_left.bind (run row23068Orientation.signs 32 0x42a3a273a243a342a27173214321a3b87194a174a27342737453753254327132ba71b751543142317321432143903210a3b842977194a184b7327532843274327132b351b2514051543192314231432143903250215084305310)) = box23068_12_gram76_run0 := by decide +kernel

private def box23068_12_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram76_run0.bind (run row23068Orientation.signs 13 0x42a3a273a243a342a27173214321a3b87194a174a27342737453))).map Grid.toRows)
private def box23068_12_gram76_run32 : Option (Grid 12) := box23068_12_gram76_run32Rows.map Grid.ofRows
private theorem box23068_12_gram76_run32_eq : (box23068_12_gram76_run0.bind (run row23068Orientation.signs 13 0x42a3a273a243a342a27173214321a3b87194a174a27342737453)) = box23068_12_gram76_run32 := by decide +kernel

private theorem box23068_12_gram76_run : box23068_12_gram75_left.bind (run row23068Orientation.signs 45 0x42a3a273a243a342a27173214321a3b87194a174a27342737453753254327132ba71b751543142317321432143903210a3b842977194a184b7327532843274327132b351b2514051543192314231432143903250215084305310) = box23068_12_gram76_run32 :=
  run_from_eq row23068Orientation.signs 32 13 0x42a3a273a243a342a27173214321a3b87194a174a27342737453753254327132ba71b751543142317321432143903210a3b842977194a184b7327532843274327132b351b2514051543192314231432143903250215084305310 box23068_12_gram76_run0_eq (box23068_12_gram76_run32_eq)

def box23068_12_gram76 : Tree 12 := .close 45 0x42a3a273a243a342a27173214321a3b87194a174a27342737453753254327132ba71b751543142317321432143903210a3b842977194a184b7327532843274327132b351b2514051543192314231432143903250215084305310
private theorem box23068_12_gram76_checked : box23068_12_gram76.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram75_left = true :=
  Tree.checkToFrom_close_eq box23068_12_gram76_run (by decide +kernel)

private def box23068_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram75_right.bind (run row23068Orientation.signs 30 0x71a881a77194a1748753745381537532713285b154715431732143214390321071944273745381537532713240515431732143214390325021505310))).map Grid.toRows)
private def box23068_12_gram77_run0 : Option (Grid 12) := box23068_12_gram77_run0Rows.map Grid.ofRows
private theorem box23068_12_gram77_run0_eq : (box23068_12_gram75_right.bind (run row23068Orientation.signs 30 0x71a881a77194a1748753745381537532713285b154715431732143214390321071944273745381537532713240515431732143214390325021505310)) = box23068_12_gram77_run0 := by decide +kernel

private theorem box23068_12_gram77_run : box23068_12_gram75_right.bind (run row23068Orientation.signs 30 0x71a881a77194a1748753745381537532713285b154715431732143214390321071944273745381537532713240515431732143214390325021505310) = box23068_12_gram77_run0 :=
  box23068_12_gram77_run0_eq

def box23068_12_gram77 : Tree 12 := .close 30 0x71a881a77194a1748753745381537532713285b154715431732143214390321071944273745381537532713240515431732143214390325021505310
private theorem box23068_12_gram77_checked : box23068_12_gram77.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram75_right = true :=
  Tree.checkToFrom_close_eq box23068_12_gram77_run (by decide +kernel)

def box23068_12_gram75 : Tree 12 := .split 18 0x427374534351405154b1b46042977194a1847453825385b154b180b1ba81b05140515431 0 5 (203220158040121) box23068_12_gram76 box23068_12_gram77
private theorem box23068_12_gram75_checked : box23068_12_gram75.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram71_right = true :=
  Tree.checkToFrom_split_eq box23068_12_gram75_run box23068_12_gram75_left_eq box23068_12_gram75_right_eq box23068_12_gram76_checked box23068_12_gram77_checked

def box23068_12_gram71 : Tree 12 := .split 26 0xb76276327532321042972153635271324351b251923174603210215354b165b043b091b0b960b460b351b0513250215095305310 1 11 (76543430801225) box23068_12_gram72 box23068_12_gram75
private theorem box23068_12_gram71_checked : box23068_12_gram71.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram63_right = true :=
  Tree.checkToFrom_split_eq box23068_12_gram71_run box23068_12_gram71_left_eq box23068_12_gram71_right_eq box23068_12_gram72_checked box23068_12_gram75_checked

def box23068_12_gram63 : Tree 12 := .split 0 0x0 0 5 (197849766151602) box23068_12_gram64 box23068_12_gram71
theorem box23068_12_gram63_checked : box23068_12_gram63.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box23068_12_gram63_run box23068_12_gram63_left_eq box23068_12_gram63_right_eq box23068_12_gram64_checked box23068_12_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
