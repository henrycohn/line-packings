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
private def box23068_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram103_left.bind (run row23068Orientation.signs 5 0xb7968051b96085b1b051))).map Grid.toRows)
private def box23068_12_gram104_run0 : Option (Grid 12) := box23068_12_gram104_run0Rows.map Grid.ofRows
private theorem box23068_12_gram104_run0_eq : (box23068_12_gram103_left.bind (run row23068Orientation.signs 5 0xb7968051b96085b1b051)) = box23068_12_gram104_run0 := by decide +kernel

private theorem box23068_12_gram104_run : box23068_12_gram103_left.bind (run row23068Orientation.signs 5 0xb7968051b96085b1b051) = box23068_12_gram104_run0 :=
  box23068_12_gram104_run0_eq

private def box23068_12_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram104_run0 0 0 0 5 (197849766151602) false).map Grid.toRows)
private def box23068_12_gram104_left : Option (Grid 12) := box23068_12_gram104_leftRows.map Grid.ofRows
private theorem box23068_12_gram104_left_eq : splitChild? row23068Orientation.signs box23068_12_gram104_run0 0 0 0 5 (197849766151602) false = box23068_12_gram104_left := by decide +kernel

private def box23068_12_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram104_run0 0 0 0 5 (197849766151602) true).map Grid.toRows)
private def box23068_12_gram104_right : Option (Grid 12) := box23068_12_gram104_rightRows.map Grid.ofRows
private theorem box23068_12_gram104_right_eq : splitChild? row23068Orientation.signs box23068_12_gram104_run0 0 0 0 5 (197849766151602) true = box23068_12_gram104_right := by decide +kernel

private def box23068_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram104_left.bind (run row23068Orientation.signs 11 0x6052651061b56052753265b061b03210b05121505310))).map Grid.toRows)
private def box23068_12_gram105_run0 : Option (Grid 12) := box23068_12_gram105_run0Rows.map Grid.ofRows
private theorem box23068_12_gram105_run0_eq : (box23068_12_gram104_left.bind (run row23068Orientation.signs 11 0x6052651061b56052753265b061b03210b05121505310)) = box23068_12_gram105_run0 := by decide +kernel

private theorem box23068_12_gram105_run : box23068_12_gram104_left.bind (run row23068Orientation.signs 11 0x6052651061b56052753265b061b03210b05121505310) = box23068_12_gram105_run0 :=
  box23068_12_gram105_run0_eq

private def box23068_12_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram105_run0 0 0 1 11 (90507316515855) false).map Grid.toRows)
private def box23068_12_gram105_left : Option (Grid 12) := box23068_12_gram105_leftRows.map Grid.ofRows
private theorem box23068_12_gram105_left_eq : splitChild? row23068Orientation.signs box23068_12_gram105_run0 0 0 1 11 (90507316515855) false = box23068_12_gram105_left := by decide +kernel

private def box23068_12_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram105_run0 0 0 1 11 (90507316515855) true).map Grid.toRows)
private def box23068_12_gram105_right : Option (Grid 12) := box23068_12_gram105_rightRows.map Grid.ofRows
private theorem box23068_12_gram105_right_eq : splitChild? row23068Orientation.signs box23068_12_gram105_run0 0 0 1 11 (90507316515855) true = box23068_12_gram105_right := by decide +kernel

private def box23068_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram105_left.bind (run row23068Orientation.signs 27 0x4273745343514051439054b1b46040514297745354b1b4604351405154b1b4604051923143b091b0b96085b154b180b1b051b460b310))).map Grid.toRows)
private def box23068_12_gram106_run0 : Option (Grid 12) := box23068_12_gram106_run0Rows.map Grid.ofRows
private theorem box23068_12_gram106_run0_eq : (box23068_12_gram105_left.bind (run row23068Orientation.signs 27 0x4273745343514051439054b1b46040514297745354b1b4604351405154b1b4604051923143b091b0b96085b154b180b1b051b460b310)) = box23068_12_gram106_run0 := by decide +kernel

private theorem box23068_12_gram106_run : box23068_12_gram105_left.bind (run row23068Orientation.signs 27 0x4273745343514051439054b1b46040514297745354b1b4604351405154b1b4604051923143b091b0b96085b154b180b1b051b460b310) = box23068_12_gram106_run0 :=
  box23068_12_gram106_run0_eq

private def box23068_12_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram106_run0 0 0 0 5 (192479374263083) false).map Grid.toRows)
private def box23068_12_gram106_left : Option (Grid 12) := box23068_12_gram106_leftRows.map Grid.ofRows
private theorem box23068_12_gram106_left_eq : splitChild? row23068Orientation.signs box23068_12_gram106_run0 0 0 0 5 (192479374263083) false = box23068_12_gram106_left := by decide +kernel

private def box23068_12_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram106_run0 0 0 0 5 (192479374263083) true).map Grid.toRows)
private def box23068_12_gram106_right : Option (Grid 12) := box23068_12_gram106_rightRows.map Grid.ofRows
private theorem box23068_12_gram106_right_eq : splitChild? row23068Orientation.signs box23068_12_gram106_run0 0 0 0 5 (192479374263083) true = box23068_12_gram106_right := by decide +kernel

private def box23068_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram106_left.bind (run row23068Orientation.signs 32 0xa54343a2a342a532a5b1ba81a581ba714321a3b87194a1745473a2734273a1737453753254327132ba71b7514351b74173214321a3b871944273745375325432713254b142b1ba71b7514321b460321042977194a18474536052b73275327132b3514351b251b051405192313250215084305310))).map Grid.toRows)
private def box23068_12_gram107_run0 : Option (Grid 12) := box23068_12_gram107_run0Rows.map Grid.ofRows
private theorem box23068_12_gram107_run0_eq : (box23068_12_gram106_left.bind (run row23068Orientation.signs 32 0xa54343a2a342a532a5b1ba81a581ba714321a3b87194a1745473a2734273a1737453753254327132ba71b7514351b74173214321a3b871944273745375325432713254b142b1ba71b7514321b460321042977194a18474536052b73275327132b3514351b251b051405192313250215084305310)) = box23068_12_gram107_run0 := by decide +kernel

private def box23068_12_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram107_run0.bind (run row23068Orientation.signs 26 0xa54343a2a342a532a5b1ba81a581ba714321a3b87194a1745473a2734273a1737453753254327132ba71b7514351b74173214321))).map Grid.toRows)
private def box23068_12_gram107_run32 : Option (Grid 12) := box23068_12_gram107_run32Rows.map Grid.ofRows
private theorem box23068_12_gram107_run32_eq : (box23068_12_gram107_run0.bind (run row23068Orientation.signs 26 0xa54343a2a342a532a5b1ba81a581ba714321a3b87194a1745473a2734273a1737453753254327132ba71b7514351b74173214321)) = box23068_12_gram107_run32 := by decide +kernel

private theorem box23068_12_gram107_run : box23068_12_gram106_left.bind (run row23068Orientation.signs 58 0xa54343a2a342a532a5b1ba81a581ba714321a3b87194a1745473a2734273a1737453753254327132ba71b7514351b74173214321a3b871944273745375325432713254b142b1ba71b7514321b460321042977194a18474536052b73275327132b3514351b251b051405192313250215084305310) = box23068_12_gram107_run32 :=
  run_from_eq row23068Orientation.signs 32 26 0xa54343a2a342a532a5b1ba81a581ba714321a3b87194a1745473a2734273a1737453753254327132ba71b7514351b74173214321a3b871944273745375325432713254b142b1ba71b7514321b460321042977194a18474536052b73275327132b3514351b251b051405192313250215084305310 box23068_12_gram107_run0_eq (box23068_12_gram107_run32_eq)

def box23068_12_gram107 : Tree 12 := .close 58 0xa54343a2a342a532a5b1ba81a581ba714321a3b87194a1745473a2734273a1737453753254327132ba71b7514351b74173214321a3b871944273745375325432713254b142b1ba71b7514321b460321042977194a18474536052b73275327132b3514351b251b051405192313250215084305310
private theorem box23068_12_gram107_checked : box23068_12_gram107.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram106_left = true :=
  Tree.checkToFrom_close_eq box23068_12_gram107_run (by decide +kernel)

private def box23068_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram106_right.bind (run row23068Orientation.signs 32 0x42a3a273a24342515421732143214390a3b87194427374537532543242b1ba71b7514051543173214321321042977194a1847453b7327532713254b1b351b251923143214390b4603250215084305310))).map Grid.toRows)
private def box23068_12_gram108_run0 : Option (Grid 12) := box23068_12_gram108_run0Rows.map Grid.ofRows
private theorem box23068_12_gram108_run0_eq : (box23068_12_gram106_right.bind (run row23068Orientation.signs 32 0x42a3a273a24342515421732143214390a3b87194427374537532543242b1ba71b7514051543173214321321042977194a1847453b7327532713254b1b351b251923143214390b4603250215084305310)) = box23068_12_gram108_run0 := by decide +kernel

private def box23068_12_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram108_run0.bind (run row23068Orientation.signs 8 0x42a3a273a24342515421732143214390))).map Grid.toRows)
private def box23068_12_gram108_run32 : Option (Grid 12) := box23068_12_gram108_run32Rows.map Grid.ofRows
private theorem box23068_12_gram108_run32_eq : (box23068_12_gram108_run0.bind (run row23068Orientation.signs 8 0x42a3a273a24342515421732143214390)) = box23068_12_gram108_run32 := by decide +kernel

private theorem box23068_12_gram108_run : box23068_12_gram106_right.bind (run row23068Orientation.signs 40 0x42a3a273a24342515421732143214390a3b87194427374537532543242b1ba71b7514051543173214321321042977194a1847453b7327532713254b1b351b251923143214390b4603250215084305310) = box23068_12_gram108_run32 :=
  run_from_eq row23068Orientation.signs 32 8 0x42a3a273a24342515421732143214390a3b87194427374537532543242b1ba71b7514051543173214321321042977194a1847453b7327532713254b1b351b251923143214390b4603250215084305310 box23068_12_gram108_run0_eq (box23068_12_gram108_run32_eq)

def box23068_12_gram108 : Tree 12 := .close 40 0x42a3a273a24342515421732143214390a3b87194427374537532543242b1ba71b7514051543173214321321042977194a1847453b7327532713254b1b351b251923143214390b4603250215084305310
private theorem box23068_12_gram108_checked : box23068_12_gram108.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram106_right = true :=
  Tree.checkToFrom_close_eq box23068_12_gram108_run (by decide +kernel)

def box23068_12_gram106 : Tree 12 := .split 27 0x4273745343514051439054b1b46040514297745354b1b4604351405154b1b4604051923143b091b0b96085b154b180b1b051b460b310 0 5 (192479374263083) box23068_12_gram107 box23068_12_gram108
private theorem box23068_12_gram106_checked : box23068_12_gram106.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram105_left = true :=
  Tree.checkToFrom_split_eq box23068_12_gram106_run box23068_12_gram106_left_eq box23068_12_gram106_right_eq box23068_12_gram107_checked box23068_12_gram108_checked

private def box23068_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram105_right.bind (run row23068Orientation.signs 12 0x54b14051b46054b1405191b0b960b46085b154b1b051b460))).map Grid.toRows)
private def box23068_12_gram109_run0 : Option (Grid 12) := box23068_12_gram109_run0Rows.map Grid.ofRows
private theorem box23068_12_gram109_run0_eq : (box23068_12_gram105_right.bind (run row23068Orientation.signs 12 0x54b14051b46054b1405191b0b960b46085b154b1b051b460)) = box23068_12_gram109_run0 := by decide +kernel

private theorem box23068_12_gram109_run : box23068_12_gram105_right.bind (run row23068Orientation.signs 12 0x54b14051b46054b1405191b0b960b46085b154b1b051b460) = box23068_12_gram109_run0 :=
  box23068_12_gram109_run0_eq

private def box23068_12_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram109_run0 0 0 0 5 (192479374263083) false).map Grid.toRows)
private def box23068_12_gram109_left : Option (Grid 12) := box23068_12_gram109_leftRows.map Grid.ofRows
private theorem box23068_12_gram109_left_eq : splitChild? row23068Orientation.signs box23068_12_gram109_run0 0 0 0 5 (192479374263083) false = box23068_12_gram109_left := by decide +kernel

private def box23068_12_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram109_run0 0 0 0 5 (192479374263083) true).map Grid.toRows)
private def box23068_12_gram109_right : Option (Grid 12) := box23068_12_gram109_rightRows.map Grid.ofRows
private theorem box23068_12_gram109_right_eq : splitChild? row23068Orientation.signs box23068_12_gram109_run0 0 0 0 5 (192479374263083) true = box23068_12_gram109_right := by decide +kernel

private def box23068_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram109_left.bind (run row23068Orientation.signs 32 0x71a881b585a4a174a57354738753745375328432713254b1a5815471542173214321b460a3b8719442737453825375325432713254b142b1ba71b75143514051b74154314321b460321042977194a18474536052b7327532713254b18451b3514351b251b05140519231b460325021505310))).map Grid.toRows)
private def box23068_12_gram110_run0 : Option (Grid 12) := box23068_12_gram110_run0Rows.map Grid.ofRows
private theorem box23068_12_gram110_run0_eq : (box23068_12_gram109_left.bind (run row23068Orientation.signs 32 0x71a881b585a4a174a57354738753745375328432713254b1a5815471542173214321b460a3b8719442737453825375325432713254b142b1ba71b75143514051b74154314321b460321042977194a18474536052b7327532713254b18451b3514351b251b05140519231b460325021505310)) = box23068_12_gram110_run0 := by decide +kernel

private def box23068_12_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram110_run0.bind (run row23068Orientation.signs 25 0x71a881b585a4a174a57354738753745375328432713254b1a5815471542173214321b460a3b8719442737453825375325432))).map Grid.toRows)
private def box23068_12_gram110_run32 : Option (Grid 12) := box23068_12_gram110_run32Rows.map Grid.ofRows
private theorem box23068_12_gram110_run32_eq : (box23068_12_gram110_run0.bind (run row23068Orientation.signs 25 0x71a881b585a4a174a57354738753745375328432713254b1a5815471542173214321b460a3b8719442737453825375325432)) = box23068_12_gram110_run32 := by decide +kernel

private theorem box23068_12_gram110_run : box23068_12_gram109_left.bind (run row23068Orientation.signs 57 0x71a881b585a4a174a57354738753745375328432713254b1a5815471542173214321b460a3b8719442737453825375325432713254b142b1ba71b75143514051b74154314321b460321042977194a18474536052b7327532713254b18451b3514351b251b05140519231b460325021505310) = box23068_12_gram110_run32 :=
  run_from_eq row23068Orientation.signs 32 25 0x71a881b585a4a174a57354738753745375328432713254b1a5815471542173214321b460a3b8719442737453825375325432713254b142b1ba71b75143514051b74154314321b460321042977194a18474536052b7327532713254b18451b3514351b251b05140519231b460325021505310 box23068_12_gram110_run0_eq (box23068_12_gram110_run32_eq)

def box23068_12_gram110 : Tree 12 := .close 57 0x71a881b585a4a174a57354738753745375328432713254b1a5815471542173214321b460a3b8719442737453825375325432713254b142b1ba71b75143514051b74154314321b460321042977194a18474536052b7327532713254b18451b3514351b251b05140519231b460325021505310
private theorem box23068_12_gram110_checked : box23068_12_gram110.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram109_left = true :=
  Tree.checkToFrom_close_eq box23068_12_gram110_run (by decide +kernel)

private def box23068_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram109_right.bind (run row23068Orientation.signs 32 0xa753a5437532a5b1a581ba715471b75173214321a3b87194a17442737453753254327132ba71b75173214321321042977194a184b7537453753271328451b35143519231325021505310))).map Grid.toRows)
private def box23068_12_gram111_run0 : Option (Grid 12) := box23068_12_gram111_run0Rows.map Grid.ofRows
private theorem box23068_12_gram111_run0_eq : (box23068_12_gram109_right.bind (run row23068Orientation.signs 32 0xa753a5437532a5b1a581ba715471b75173214321a3b87194a17442737453753254327132ba71b75173214321321042977194a184b7537453753271328451b35143519231325021505310)) = box23068_12_gram111_run0 := by decide +kernel

private def box23068_12_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram111_run0.bind (run row23068Orientation.signs 5 0xa753a5437532a5b1a581))).map Grid.toRows)
private def box23068_12_gram111_run32 : Option (Grid 12) := box23068_12_gram111_run32Rows.map Grid.ofRows
private theorem box23068_12_gram111_run32_eq : (box23068_12_gram111_run0.bind (run row23068Orientation.signs 5 0xa753a5437532a5b1a581)) = box23068_12_gram111_run32 := by decide +kernel

private theorem box23068_12_gram111_run : box23068_12_gram109_right.bind (run row23068Orientation.signs 37 0xa753a5437532a5b1a581ba715471b75173214321a3b87194a17442737453753254327132ba71b75173214321321042977194a184b7537453753271328451b35143519231325021505310) = box23068_12_gram111_run32 :=
  run_from_eq row23068Orientation.signs 32 5 0xa753a5437532a5b1a581ba715471b75173214321a3b87194a17442737453753254327132ba71b75173214321321042977194a184b7537453753271328451b35143519231325021505310 box23068_12_gram111_run0_eq (box23068_12_gram111_run32_eq)

def box23068_12_gram111 : Tree 12 := .close 37 0xa753a5437532a5b1a581ba715471b75173214321a3b87194a17442737453753254327132ba71b75173214321321042977194a184b7537453753271328451b35143519231325021505310
private theorem box23068_12_gram111_checked : box23068_12_gram111.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram109_right = true :=
  Tree.checkToFrom_close_eq box23068_12_gram111_run (by decide +kernel)

def box23068_12_gram109 : Tree 12 := .split 12 0x54b14051b46054b1405191b0b960b46085b154b1b051b460 0 5 (192479374263083) box23068_12_gram110 box23068_12_gram111
private theorem box23068_12_gram109_checked : box23068_12_gram109.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram105_right = true :=
  Tree.checkToFrom_split_eq box23068_12_gram109_run box23068_12_gram109_left_eq box23068_12_gram109_right_eq box23068_12_gram110_checked box23068_12_gram111_checked

def box23068_12_gram105 : Tree 12 := .split 11 0x6052651061b56052753265b061b03210b05121505310 1 11 (90507316515855) box23068_12_gram106 box23068_12_gram109
private theorem box23068_12_gram105_checked : box23068_12_gram105.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram104_left = true :=
  Tree.checkToFrom_split_eq box23068_12_gram105_run box23068_12_gram105_left_eq box23068_12_gram105_right_eq box23068_12_gram106_checked box23068_12_gram109_checked

private def box23068_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram104_right.bind (run row23068Orientation.signs 13 0x753271323210215343b0b46032102153b351b051325021505310))).map Grid.toRows)
private def box23068_12_gram112_run0 : Option (Grid 12) := box23068_12_gram112_run0Rows.map Grid.ofRows
private theorem box23068_12_gram112_run0_eq : (box23068_12_gram104_right.bind (run row23068Orientation.signs 13 0x753271323210215343b0b46032102153b351b051325021505310)) = box23068_12_gram112_run0 := by decide +kernel

private theorem box23068_12_gram112_run : box23068_12_gram104_right.bind (run row23068Orientation.signs 13 0x753271323210215343b0b46032102153b351b051325021505310) = box23068_12_gram112_run0 :=
  box23068_12_gram112_run0_eq

private def box23068_12_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram112_run0 0 0 1 11 (90507316515855) false).map Grid.toRows)
private def box23068_12_gram112_left : Option (Grid 12) := box23068_12_gram112_leftRows.map Grid.ofRows
private theorem box23068_12_gram112_left_eq : splitChild? row23068Orientation.signs box23068_12_gram112_run0 0 0 1 11 (90507316515855) false = box23068_12_gram112_left := by decide +kernel

private def box23068_12_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram112_run0 0 0 1 11 (90507316515855) true).map Grid.toRows)
private def box23068_12_gram112_right : Option (Grid 12) := box23068_12_gram112_rightRows.map Grid.ofRows
private theorem box23068_12_gram112_right_eq : splitChild? row23068Orientation.signs box23068_12_gram112_run0 0 0 1 11 (90507316515855) true = box23068_12_gram112_right := by decide +kernel

private def box23068_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram112_left.bind (run row23068Orientation.signs 29 0xa3b8719442737453ba71b7514351405154b14390b46042977194a184745340b14351923191b0b4608430b73285b154b180b140b1b351b251b051))).map Grid.toRows)
private def box23068_12_gram113_run0 : Option (Grid 12) := box23068_12_gram113_run0Rows.map Grid.ofRows
private theorem box23068_12_gram113_run0_eq : (box23068_12_gram112_left.bind (run row23068Orientation.signs 29 0xa3b8719442737453ba71b7514351405154b14390b46042977194a184745340b14351923191b0b4608430b73285b154b180b140b1b351b251b051)) = box23068_12_gram113_run0 := by decide +kernel

private theorem box23068_12_gram113_run : box23068_12_gram112_left.bind (run row23068Orientation.signs 29 0xa3b8719442737453ba71b7514351405154b14390b46042977194a184745340b14351923191b0b4608430b73285b154b180b140b1b351b251b051) = box23068_12_gram113_run0 :=
  box23068_12_gram113_run0_eq

private def box23068_12_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram113_run0 0 0 0 5 (203220158040121) false).map Grid.toRows)
private def box23068_12_gram113_left : Option (Grid 12) := box23068_12_gram113_leftRows.map Grid.ofRows
private theorem box23068_12_gram113_left_eq : splitChild? row23068Orientation.signs box23068_12_gram113_run0 0 0 0 5 (203220158040121) false = box23068_12_gram113_left := by decide +kernel

private def box23068_12_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram113_run0 0 0 0 5 (203220158040121) true).map Grid.toRows)
private def box23068_12_gram113_right : Option (Grid 12) := box23068_12_gram113_rightRows.map Grid.ofRows
private theorem box23068_12_gram113_right_eq : splitChild? row23068Orientation.signs box23068_12_gram113_run0 0 0 0 5 (203220158040121) true = box23068_12_gram113_right := by decide +kernel

private def box23068_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram113_left.bind (run row23068Orientation.signs 32 0xa54343a2a342a53254b1a581a2815471a371a27132714231732143214390b460a3b87194a174a273427374538253815375325432713285b154b1ba71b7514051542173214321b460b310321071945473427374538153605275327132b051405142317321432165b04390325021505310))).map Grid.toRows)
private def box23068_12_gram114_run0 : Option (Grid 12) := box23068_12_gram114_run0Rows.map Grid.ofRows
private theorem box23068_12_gram114_run0_eq : (box23068_12_gram113_left.bind (run row23068Orientation.signs 32 0xa54343a2a342a53254b1a581a2815471a371a27132714231732143214390b460a3b87194a174a273427374538253815375325432713285b154b1ba71b7514051542173214321b460b310321071945473427374538153605275327132b051405142317321432165b04390325021505310)) = box23068_12_gram114_run0 := by decide +kernel

private def box23068_12_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram114_run0.bind (run row23068Orientation.signs 24 0xa54343a2a342a53254b1a581a2815471a371a27132714231732143214390b460a3b87194a174a2734273745382538153))).map Grid.toRows)
private def box23068_12_gram114_run32 : Option (Grid 12) := box23068_12_gram114_run32Rows.map Grid.ofRows
private theorem box23068_12_gram114_run32_eq : (box23068_12_gram114_run0.bind (run row23068Orientation.signs 24 0xa54343a2a342a53254b1a581a2815471a371a27132714231732143214390b460a3b87194a174a2734273745382538153)) = box23068_12_gram114_run32 := by decide +kernel

private theorem box23068_12_gram114_run : box23068_12_gram113_left.bind (run row23068Orientation.signs 56 0xa54343a2a342a53254b1a581a2815471a371a27132714231732143214390b460a3b87194a174a273427374538253815375325432713285b154b1ba71b7514051542173214321b460b310321071945473427374538153605275327132b051405142317321432165b04390325021505310) = box23068_12_gram114_run32 :=
  run_from_eq row23068Orientation.signs 32 24 0xa54343a2a342a53254b1a581a2815471a371a27132714231732143214390b460a3b87194a174a273427374538253815375325432713285b154b1ba71b7514051542173214321b460b310321071945473427374538153605275327132b051405142317321432165b04390325021505310 box23068_12_gram114_run0_eq (box23068_12_gram114_run32_eq)

def box23068_12_gram114 : Tree 12 := .close 56 0xa54343a2a342a53254b1a581a2815471a371a27132714231732143214390b460a3b87194a174a273427374538253815375325432713285b154b1ba71b7514051542173214321b460b310321071945473427374538153605275327132b051405142317321432165b04390325021505310
private theorem box23068_12_gram114_checked : box23068_12_gram114.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram113_left = true :=
  Tree.checkToFrom_close_eq box23068_12_gram114_run (by decide +kernel)

private def box23068_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram113_right.bind (run row23068Orientation.signs 32 0xb185817587a485a481a471a4a174a5735473a173745384a2a382a34275328432713285b154b1a5815471a2713271732143214390b4607194a1745473a27342737453825381537532713254b140b1b0514231732143214390b460325021505310))).map Grid.toRows)
private def box23068_12_gram115_run0 : Option (Grid 12) := box23068_12_gram115_run0Rows.map Grid.ofRows
private theorem box23068_12_gram115_run0_eq : (box23068_12_gram113_right.bind (run row23068Orientation.signs 32 0xb185817587a485a481a471a4a174a5735473a173745384a2a382a34275328432713285b154b1a5815471a2713271732143214390b4607194a1745473a27342737453825381537532713254b140b1b0514231732143214390b460325021505310)) = box23068_12_gram115_run0 := by decide +kernel

private def box23068_12_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram115_run0.bind (run row23068Orientation.signs 16 0xb185817587a485a481a471a4a174a5735473a173745384a2a382a34275328432))).map Grid.toRows)
private def box23068_12_gram115_run32 : Option (Grid 12) := box23068_12_gram115_run32Rows.map Grid.ofRows
private theorem box23068_12_gram115_run32_eq : (box23068_12_gram115_run0.bind (run row23068Orientation.signs 16 0xb185817587a485a481a471a4a174a5735473a173745384a2a382a34275328432)) = box23068_12_gram115_run32 := by decide +kernel

private theorem box23068_12_gram115_run : box23068_12_gram113_right.bind (run row23068Orientation.signs 48 0xb185817587a485a481a471a4a174a5735473a173745384a2a382a34275328432713285b154b1a5815471a2713271732143214390b4607194a1745473a27342737453825381537532713254b140b1b0514231732143214390b460325021505310) = box23068_12_gram115_run32 :=
  run_from_eq row23068Orientation.signs 32 16 0xb185817587a485a481a471a4a174a5735473a173745384a2a382a34275328432713285b154b1a5815471a2713271732143214390b4607194a1745473a27342737453825381537532713254b140b1b0514231732143214390b460325021505310 box23068_12_gram115_run0_eq (box23068_12_gram115_run32_eq)

def box23068_12_gram115 : Tree 12 := .close 48 0xb185817587a485a481a471a4a174a5735473a173745384a2a382a34275328432713285b154b1a5815471a2713271732143214390b4607194a1745473a27342737453825381537532713254b140b1b0514231732143214390b460325021505310
private theorem box23068_12_gram115_checked : box23068_12_gram115.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram113_right = true :=
  Tree.checkToFrom_close_eq box23068_12_gram115_run (by decide +kernel)

def box23068_12_gram113 : Tree 12 := .split 29 0xa3b8719442737453ba71b7514351405154b14390b46042977194a184745340b14351923191b0b4608430b73285b154b180b140b1b351b251b051 0 5 (203220158040121) box23068_12_gram114 box23068_12_gram115
private theorem box23068_12_gram113_checked : box23068_12_gram113.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram112_left = true :=
  Tree.checkToFrom_split_eq box23068_12_gram113_run box23068_12_gram113_left_eq box23068_12_gram113_right_eq box23068_12_gram114_checked box23068_12_gram115_checked

private def box23068_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram112_right.bind (run row23068Orientation.signs 23 0x427374534351a3b842977194a184745354b143514390b46054b140b1923191b0b960b460843085b140b1ba81b051))).map Grid.toRows)
private def box23068_12_gram116_run0 : Option (Grid 12) := box23068_12_gram116_run0Rows.map Grid.ofRows
private theorem box23068_12_gram116_run0_eq : (box23068_12_gram112_right.bind (run row23068Orientation.signs 23 0x427374534351a3b842977194a184745354b143514390b46054b140b1923191b0b960b460843085b140b1ba81b051)) = box23068_12_gram116_run0 := by decide +kernel

private theorem box23068_12_gram116_run : box23068_12_gram112_right.bind (run row23068Orientation.signs 23 0x427374534351a3b842977194a184745354b143514390b46054b140b1923191b0b960b460843085b140b1ba81b051) = box23068_12_gram116_run0 :=
  box23068_12_gram116_run0_eq

private def box23068_12_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram116_run0 0 0 0 5 (203220158040121) false).map Grid.toRows)
private def box23068_12_gram116_left : Option (Grid 12) := box23068_12_gram116_leftRows.map Grid.ofRows
private theorem box23068_12_gram116_left_eq : splitChild? row23068Orientation.signs box23068_12_gram116_run0 0 0 0 5 (203220158040121) false = box23068_12_gram116_left := by decide +kernel

private def box23068_12_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram116_run0 0 0 0 5 (203220158040121) true).map Grid.toRows)
private def box23068_12_gram116_right : Option (Grid 12) := box23068_12_gram116_rightRows.map Grid.ofRows
private theorem box23068_12_gram116_right_eq : splitChild? row23068Orientation.signs box23068_12_gram116_run0 0 0 0 5 (203220158040121) true = box23068_12_gram116_right := by decide +kernel

private def box23068_12_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram116_left.bind (run row23068Orientation.signs 32 0xa342a27132714251a2314321a3b87194a1745473a273427374537532713254b1ba715471b751b741542173214321b4603210719454734273b75374537532713242b1b351b251b051405173214321325021505310))).map Grid.toRows)
private def box23068_12_gram117_run0 : Option (Grid 12) := box23068_12_gram117_run0Rows.map Grid.ofRows
private theorem box23068_12_gram117_run0_eq : (box23068_12_gram116_left.bind (run row23068Orientation.signs 32 0xa342a27132714251a2314321a3b87194a1745473a273427374537532713254b1ba715471b751b741542173214321b4603210719454734273b75374537532713242b1b351b251b051405173214321325021505310)) = box23068_12_gram117_run0 := by decide +kernel

private def box23068_12_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram117_run0.bind (run row23068Orientation.signs 10 0xa342a27132714251a2314321a3b87194a1745473))).map Grid.toRows)
private def box23068_12_gram117_run32 : Option (Grid 12) := box23068_12_gram117_run32Rows.map Grid.ofRows
private theorem box23068_12_gram117_run32_eq : (box23068_12_gram117_run0.bind (run row23068Orientation.signs 10 0xa342a27132714251a2314321a3b87194a1745473)) = box23068_12_gram117_run32 := by decide +kernel

private theorem box23068_12_gram117_run : box23068_12_gram116_left.bind (run row23068Orientation.signs 42 0xa342a27132714251a2314321a3b87194a1745473a273427374537532713254b1ba715471b751b741542173214321b4603210719454734273b75374537532713242b1b351b251b051405173214321325021505310) = box23068_12_gram117_run32 :=
  run_from_eq row23068Orientation.signs 32 10 0xa342a27132714251a2314321a3b87194a1745473a273427374537532713254b1ba715471b751b741542173214321b4603210719454734273b75374537532713242b1b351b251b051405173214321325021505310 box23068_12_gram117_run0_eq (box23068_12_gram117_run32_eq)

def box23068_12_gram117 : Tree 12 := .close 42 0xa342a27132714251a2314321a3b87194a1745473a273427374537532713254b1ba715471b751b741542173214321b4603210719454734273b75374537532713242b1b351b251b051405173214321325021505310
private theorem box23068_12_gram117_checked : box23068_12_gram117.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram116_left = true :=
  Tree.checkToFrom_close_eq box23068_12_gram117_run (by decide +kernel)

private def box23068_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram116_right.bind (run row23068Orientation.signs 29 0xa583a573a382a3427532a5b185b1a271327142317321432143907194a174a27342737453825381537532713240b1b05173214321325021505310))).map Grid.toRows)
private def box23068_12_gram118_run0 : Option (Grid 12) := box23068_12_gram118_run0Rows.map Grid.ofRows
private theorem box23068_12_gram118_run0_eq : (box23068_12_gram116_right.bind (run row23068Orientation.signs 29 0xa583a573a382a3427532a5b185b1a271327142317321432143907194a174a27342737453825381537532713240b1b05173214321325021505310)) = box23068_12_gram118_run0 := by decide +kernel

private theorem box23068_12_gram118_run : box23068_12_gram116_right.bind (run row23068Orientation.signs 29 0xa583a573a382a3427532a5b185b1a271327142317321432143907194a174a27342737453825381537532713240b1b05173214321325021505310) = box23068_12_gram118_run0 :=
  box23068_12_gram118_run0_eq

def box23068_12_gram118 : Tree 12 := .close 29 0xa583a573a382a3427532a5b185b1a271327142317321432143907194a174a27342737453825381537532713240b1b05173214321325021505310
private theorem box23068_12_gram118_checked : box23068_12_gram118.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram116_right = true :=
  Tree.checkToFrom_close_eq box23068_12_gram118_run (by decide +kernel)

def box23068_12_gram116 : Tree 12 := .split 23 0x427374534351a3b842977194a184745354b143514390b46054b140b1923191b0b960b460843085b140b1ba81b051 0 5 (203220158040121) box23068_12_gram117 box23068_12_gram118
private theorem box23068_12_gram116_checked : box23068_12_gram116.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram112_right = true :=
  Tree.checkToFrom_split_eq box23068_12_gram116_run box23068_12_gram116_left_eq box23068_12_gram116_right_eq box23068_12_gram117_checked box23068_12_gram118_checked

def box23068_12_gram112 : Tree 12 := .split 13 0x753271323210215343b0b46032102153b351b051325021505310 1 11 (90507316515855) box23068_12_gram113 box23068_12_gram116
private theorem box23068_12_gram112_checked : box23068_12_gram112.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram104_right = true :=
  Tree.checkToFrom_split_eq box23068_12_gram112_run box23068_12_gram112_left_eq box23068_12_gram112_right_eq box23068_12_gram113_checked box23068_12_gram116_checked

def box23068_12_gram104 : Tree 12 := .split 5 0xb7968051b96085b1b051 0 5 (197849766151602) box23068_12_gram105 box23068_12_gram112
theorem box23068_12_gram104_checked : box23068_12_gram104.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram103_left = true :=
  Tree.checkToFrom_split_eq box23068_12_gram104_run box23068_12_gram104_left_eq box23068_12_gram104_right_eq box23068_12_gram105_checked box23068_12_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
