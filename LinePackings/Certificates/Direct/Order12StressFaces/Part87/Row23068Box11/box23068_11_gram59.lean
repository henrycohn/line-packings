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
private def box23068_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram47_right.bind (run row23068Orientation.signs 1 0x8051))).map Grid.toRows)
private def box23068_11_gram59_run0 : Option (Grid 12) := box23068_11_gram59_run0Rows.map Grid.ofRows
private theorem box23068_11_gram59_run0_eq : (box23068_11_gram47_right.bind (run row23068Orientation.signs 1 0x8051)) = box23068_11_gram59_run0 := by decide +kernel

private theorem box23068_11_gram59_run : box23068_11_gram47_right.bind (run row23068Orientation.signs 1 0x8051) = box23068_11_gram59_run0 :=
  box23068_11_gram59_run0_eq

private def box23068_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram59_run0 0 0 0 5 (197479361638893) false).map Grid.toRows)
private def box23068_11_gram59_left : Option (Grid 12) := box23068_11_gram59_leftRows.map Grid.ofRows
private theorem box23068_11_gram59_left_eq : splitChild? row23068Orientation.signs box23068_11_gram59_run0 0 0 0 5 (197479361638893) false = box23068_11_gram59_left := by decide +kernel

private def box23068_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram59_run0 0 0 0 5 (197479361638893) true).map Grid.toRows)
private def box23068_11_gram59_right : Option (Grid 12) := box23068_11_gram59_rightRows.map Grid.ofRows
private theorem box23068_11_gram59_right_eq : splitChild? row23068Orientation.signs box23068_11_gram59_run0 0 0 0 5 (197479361638893) true = box23068_11_gram59_right := by decide +kernel

private def box23068_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram59_left.bind (run row23068Orientation.signs 9 0xb7627632753271323210b251b05121505310))).map Grid.toRows)
private def box23068_11_gram60_run0 : Option (Grid 12) := box23068_11_gram60_run0Rows.map Grid.ofRows
private theorem box23068_11_gram60_run0_eq : (box23068_11_gram59_left.bind (run row23068Orientation.signs 9 0xb7627632753271323210b251b05121505310)) = box23068_11_gram60_run0 := by decide +kernel

private theorem box23068_11_gram60_run : box23068_11_gram59_left.bind (run row23068Orientation.signs 9 0xb7627632753271323210b251b05121505310) = box23068_11_gram60_run0 :=
  box23068_11_gram60_run0_eq

private def box23068_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram60_run0 0 0 1 11 (76067607855847) false).map Grid.toRows)
private def box23068_11_gram60_left : Option (Grid 12) := box23068_11_gram60_leftRows.map Grid.ofRows
private theorem box23068_11_gram60_left_eq : splitChild? row23068Orientation.signs box23068_11_gram60_run0 0 0 1 11 (76067607855847) false = box23068_11_gram60_left := by decide +kernel

private def box23068_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram60_run0 0 0 1 11 (76067607855847) true).map Grid.toRows)
private def box23068_11_gram60_right : Option (Grid 12) := box23068_11_gram60_rightRows.map Grid.ofRows
private theorem box23068_11_gram60_right_eq : splitChild? row23068Orientation.signs box23068_11_gram60_run0 0 0 1 11 (76067607855847) true = box23068_11_gram60_right := by decide +kernel

private def box23068_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram60_left.bind (run row23068Orientation.signs 21 0x40514273745354b14351b46042977453605254b14351923165b043b091b0b960b460b31054b1b051b460))).map Grid.toRows)
private def box23068_11_gram61_run0 : Option (Grid 12) := box23068_11_gram61_run0Rows.map Grid.ofRows
private theorem box23068_11_gram61_run0_eq : (box23068_11_gram60_left.bind (run row23068Orientation.signs 21 0x40514273745354b14351b46042977453605254b14351923165b043b091b0b960b460b31054b1b051b460)) = box23068_11_gram61_run0 := by decide +kernel

private theorem box23068_11_gram61_run : box23068_11_gram60_left.bind (run row23068Orientation.signs 21 0x40514273745354b14351b46042977453605254b14351923165b043b091b0b960b460b31054b1b051b460) = box23068_11_gram61_run0 :=
  box23068_11_gram61_run0_eq

private def box23068_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram61_run0 0 0 0 5 (192108485447486) false).map Grid.toRows)
private def box23068_11_gram61_left : Option (Grid 12) := box23068_11_gram61_leftRows.map Grid.ofRows
private theorem box23068_11_gram61_left_eq : splitChild? row23068Orientation.signs box23068_11_gram61_run0 0 0 0 5 (192108485447486) false = box23068_11_gram61_left := by decide +kernel

private def box23068_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram61_run0 0 0 0 5 (192108485447486) true).map Grid.toRows)
private def box23068_11_gram61_right : Option (Grid 12) := box23068_11_gram61_rightRows.map Grid.ofRows
private theorem box23068_11_gram61_right_eq : splitChild? row23068Orientation.signs box23068_11_gram61_run0 0 0 0 5 (192108485447486) true = box23068_11_gram61_right := by decide +kernel

private def box23068_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram61_left.bind (run row23068Orientation.signs 32 0xa432423143214390a3b842a3a273a243ba71b7514051542173214321a3b87194a2734273753274327132ba71b7514321321042977194a184b73275327432713284b1b351b2519231423143214390b4603250215084305310))).map Grid.toRows)
private def box23068_11_gram62_run0 : Option (Grid 12) := box23068_11_gram62_run0Rows.map Grid.ofRows
private theorem box23068_11_gram62_run0_eq : (box23068_11_gram61_left.bind (run row23068Orientation.signs 32 0xa432423143214390a3b842a3a273a243ba71b7514051542173214321a3b87194a2734273753274327132ba71b7514321321042977194a184b73275327432713284b1b351b2519231423143214390b4603250215084305310)) = box23068_11_gram62_run0 := by decide +kernel

private def box23068_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram62_run0.bind (run row23068Orientation.signs 12 0xa432423143214390a3b842a3a273a243ba71b75140515421))).map Grid.toRows)
private def box23068_11_gram62_run32 : Option (Grid 12) := box23068_11_gram62_run32Rows.map Grid.ofRows
private theorem box23068_11_gram62_run32_eq : (box23068_11_gram62_run0.bind (run row23068Orientation.signs 12 0xa432423143214390a3b842a3a273a243ba71b75140515421)) = box23068_11_gram62_run32 := by decide +kernel

private theorem box23068_11_gram62_run : box23068_11_gram61_left.bind (run row23068Orientation.signs 44 0xa432423143214390a3b842a3a273a243ba71b7514051542173214321a3b87194a2734273753274327132ba71b7514321321042977194a184b73275327432713284b1b351b2519231423143214390b4603250215084305310) = box23068_11_gram62_run32 :=
  run_from_eq row23068Orientation.signs 32 12 0xa432423143214390a3b842a3a273a243ba71b7514051542173214321a3b87194a2734273753274327132ba71b7514321321042977194a184b73275327432713284b1b351b2519231423143214390b4603250215084305310 box23068_11_gram62_run0_eq (box23068_11_gram62_run32_eq)

def box23068_11_gram62 : Tree 12 := .close 44 0xa432423143214390a3b842a3a273a243ba71b7514051542173214321a3b87194a2734273753274327132ba71b7514321321042977194a184b73275327432713284b1b351b2519231423143214390b4603250215084305310
private theorem box23068_11_gram62_checked : box23068_11_gram62.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box23068_11_gram62_run (by decide +kernel)

private def box23068_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram61_right.bind (run row23068Orientation.signs 32 0xa273a2434231732143214390a3b8719442737432ba71b751405173214321321042977194a18475327432713284b154b1b3519231423143214390b4603250215084305310))).map Grid.toRows)
private def box23068_11_gram63_run0 : Option (Grid 12) := box23068_11_gram63_run0Rows.map Grid.ofRows
private theorem box23068_11_gram63_run0_eq : (box23068_11_gram61_right.bind (run row23068Orientation.signs 32 0xa273a2434231732143214390a3b8719442737432ba71b751405173214321321042977194a18475327432713284b154b1b3519231423143214390b4603250215084305310)) = box23068_11_gram63_run0 := by decide +kernel

private def box23068_11_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram63_run0.bind (run row23068Orientation.signs 2 0xa273a243))).map Grid.toRows)
private def box23068_11_gram63_run32 : Option (Grid 12) := box23068_11_gram63_run32Rows.map Grid.ofRows
private theorem box23068_11_gram63_run32_eq : (box23068_11_gram63_run0.bind (run row23068Orientation.signs 2 0xa273a243)) = box23068_11_gram63_run32 := by decide +kernel

private theorem box23068_11_gram63_run : box23068_11_gram61_right.bind (run row23068Orientation.signs 34 0xa273a2434231732143214390a3b8719442737432ba71b751405173214321321042977194a18475327432713284b154b1b3519231423143214390b4603250215084305310) = box23068_11_gram63_run32 :=
  run_from_eq row23068Orientation.signs 32 2 0xa273a2434231732143214390a3b8719442737432ba71b751405173214321321042977194a18475327432713284b154b1b3519231423143214390b4603250215084305310 box23068_11_gram63_run0_eq (box23068_11_gram63_run32_eq)

def box23068_11_gram63 : Tree 12 := .close 34 0xa273a2434231732143214390a3b8719442737432ba71b751405173214321321042977194a18475327432713284b154b1b3519231423143214390b4603250215084305310
private theorem box23068_11_gram63_checked : box23068_11_gram63.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box23068_11_gram63_run (by decide +kernel)

def box23068_11_gram61 : Tree 12 := .split 21 0x40514273745354b14351b46042977453605254b14351923165b043b091b0b960b460b31054b1b051b460 0 5 (192108485447486) box23068_11_gram62 box23068_11_gram63
private theorem box23068_11_gram61_checked : box23068_11_gram61.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box23068_11_gram61_run box23068_11_gram61_left_eq box23068_11_gram61_right_eq box23068_11_gram62_checked box23068_11_gram63_checked

private def box23068_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram60_right.bind (run row23068Orientation.signs 32 0x7194a1844273745384b1435154b14390b4604051843054b14390b460405154b1b460429774536052b73243514051923165b043b091b0b960b460b31054b180b1b251b051b460))).map Grid.toRows)
private def box23068_11_gram64_run0 : Option (Grid 12) := box23068_11_gram64_run0Rows.map Grid.ofRows
private theorem box23068_11_gram64_run0_eq : (box23068_11_gram60_right.bind (run row23068Orientation.signs 32 0x7194a1844273745384b1435154b14390b4604051843054b14390b460405154b1b460429774536052b73243514051923165b043b091b0b960b460b31054b180b1b251b051b460)) = box23068_11_gram64_run0 := by decide +kernel

private def box23068_11_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram64_run0.bind (run row23068Orientation.signs 3 0x7194a1844273))).map Grid.toRows)
private def box23068_11_gram64_run32 : Option (Grid 12) := box23068_11_gram64_run32Rows.map Grid.ofRows
private theorem box23068_11_gram64_run32_eq : (box23068_11_gram64_run0.bind (run row23068Orientation.signs 3 0x7194a1844273)) = box23068_11_gram64_run32 := by decide +kernel

private theorem box23068_11_gram64_run : box23068_11_gram60_right.bind (run row23068Orientation.signs 35 0x7194a1844273745384b1435154b14390b4604051843054b14390b460405154b1b460429774536052b73243514051923165b043b091b0b960b460b31054b180b1b251b051b460) = box23068_11_gram64_run32 :=
  run_from_eq row23068Orientation.signs 32 3 0x7194a1844273745384b1435154b14390b4604051843054b14390b460405154b1b460429774536052b73243514051923165b043b091b0b960b460b31054b180b1b251b051b460 box23068_11_gram64_run0_eq (box23068_11_gram64_run32_eq)

private def box23068_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram64_run32 0 0 0 5 (192108485447486) false).map Grid.toRows)
private def box23068_11_gram64_left : Option (Grid 12) := box23068_11_gram64_leftRows.map Grid.ofRows
private theorem box23068_11_gram64_left_eq : splitChild? row23068Orientation.signs box23068_11_gram64_run32 0 0 0 5 (192108485447486) false = box23068_11_gram64_left := by decide +kernel

private def box23068_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram64_run32 0 0 0 5 (192108485447486) true).map Grid.toRows)
private def box23068_11_gram64_right : Option (Grid 12) := box23068_11_gram64_rightRows.map Grid.ofRows
private theorem box23068_11_gram64_right_eq : splitChild? row23068Orientation.signs box23068_11_gram64_run32 0 0 0 5 (192108485447486) true = box23068_11_gram64_right := by decide +kernel

private def box23068_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram64_left.bind (run row23068Orientation.signs 32 0x325442a35473a2737453732143214390a3b8719442737453753254b1ba71b75173214321b46032104297719474536052b73275327132b351b251b051405192314321325021505310))).map Grid.toRows)
private def box23068_11_gram65_run0 : Option (Grid 12) := box23068_11_gram65_run0Rows.map Grid.ofRows
private theorem box23068_11_gram65_run0_eq : (box23068_11_gram64_left.bind (run row23068Orientation.signs 32 0x325442a35473a2737453732143214390a3b8719442737453753254b1ba71b75173214321b46032104297719474536052b73275327132b351b251b051405192314321325021505310)) = box23068_11_gram65_run0 := by decide +kernel

private def box23068_11_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram65_run0.bind (run row23068Orientation.signs 4 0x325442a35473a273))).map Grid.toRows)
private def box23068_11_gram65_run32 : Option (Grid 12) := box23068_11_gram65_run32Rows.map Grid.ofRows
private theorem box23068_11_gram65_run32_eq : (box23068_11_gram65_run0.bind (run row23068Orientation.signs 4 0x325442a35473a273)) = box23068_11_gram65_run32 := by decide +kernel

private theorem box23068_11_gram65_run : box23068_11_gram64_left.bind (run row23068Orientation.signs 36 0x325442a35473a2737453732143214390a3b8719442737453753254b1ba71b75173214321b46032104297719474536052b73275327132b351b251b051405192314321325021505310) = box23068_11_gram65_run32 :=
  run_from_eq row23068Orientation.signs 32 4 0x325442a35473a2737453732143214390a3b8719442737453753254b1ba71b75173214321b46032104297719474536052b73275327132b351b251b051405192314321325021505310 box23068_11_gram65_run0_eq (box23068_11_gram65_run32_eq)

def box23068_11_gram65 : Tree 12 := .close 36 0x325442a35473a2737453732143214390a3b8719442737453753254b1ba71b75173214321b46032104297719474536052b73275327132b351b251b051405192314321325021505310
private theorem box23068_11_gram65_checked : box23068_11_gram65.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box23068_11_gram65_run (by decide +kernel)

private def box23068_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram64_right.bind (run row23068Orientation.signs 32 0xa54343a2a342a53254b1a581a5715471423143214390b460a3b87194a174a2734273745375327132ba71b75140515421732143213210a3b8719442737453b73275327132ba71b751b351b251423173214321325021505310))).map Grid.toRows)
private def box23068_11_gram66_run0 : Option (Grid 12) := box23068_11_gram66_run0Rows.map Grid.ofRows
private theorem box23068_11_gram66_run0_eq : (box23068_11_gram64_right.bind (run row23068Orientation.signs 32 0xa54343a2a342a53254b1a581a5715471423143214390b460a3b87194a174a2734273745375327132ba71b75140515421732143213210a3b8719442737453b73275327132ba71b751b351b251423173214321325021505310)) = box23068_11_gram66_run0 := by decide +kernel

private def box23068_11_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram66_run0.bind (run row23068Orientation.signs 12 0xa54343a2a342a53254b1a581a5715471423143214390b460))).map Grid.toRows)
private def box23068_11_gram66_run32 : Option (Grid 12) := box23068_11_gram66_run32Rows.map Grid.ofRows
private theorem box23068_11_gram66_run32_eq : (box23068_11_gram66_run0.bind (run row23068Orientation.signs 12 0xa54343a2a342a53254b1a581a5715471423143214390b460)) = box23068_11_gram66_run32 := by decide +kernel

private theorem box23068_11_gram66_run : box23068_11_gram64_right.bind (run row23068Orientation.signs 44 0xa54343a2a342a53254b1a581a5715471423143214390b460a3b87194a174a2734273745375327132ba71b75140515421732143213210a3b8719442737453b73275327132ba71b751b351b251423173214321325021505310) = box23068_11_gram66_run32 :=
  run_from_eq row23068Orientation.signs 32 12 0xa54343a2a342a53254b1a581a5715471423143214390b460a3b87194a174a2734273745375327132ba71b75140515421732143213210a3b8719442737453b73275327132ba71b751b351b251423173214321325021505310 box23068_11_gram66_run0_eq (box23068_11_gram66_run32_eq)

def box23068_11_gram66 : Tree 12 := .close 44 0xa54343a2a342a53254b1a581a5715471423143214390b460a3b87194a174a2734273745375327132ba71b75140515421732143213210a3b8719442737453b73275327132ba71b751b351b251423173214321325021505310
private theorem box23068_11_gram66_checked : box23068_11_gram66.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box23068_11_gram66_run (by decide +kernel)

def box23068_11_gram64 : Tree 12 := .split 35 0x7194a1844273745384b1435154b14390b4604051843054b14390b460405154b1b460429774536052b73243514051923165b043b091b0b960b460b31054b180b1b251b051b460 0 5 (192108485447486) box23068_11_gram65 box23068_11_gram66
private theorem box23068_11_gram64_checked : box23068_11_gram64.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram60_right = true :=
  Tree.checkToFrom_split_eq box23068_11_gram64_run box23068_11_gram64_left_eq box23068_11_gram64_right_eq box23068_11_gram65_checked box23068_11_gram66_checked

def box23068_11_gram60 : Tree 12 := .split 9 0xb7627632753271323210b251b05121505310 1 11 (76067607855847) box23068_11_gram61 box23068_11_gram64
private theorem box23068_11_gram60_checked : box23068_11_gram60.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram59_left = true :=
  Tree.checkToFrom_split_eq box23068_11_gram60_run box23068_11_gram60_left_eq box23068_11_gram60_right_eq box23068_11_gram61_checked box23068_11_gram64_checked

private def box23068_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram59_right.bind (run row23068Orientation.signs 28 0x75327132321021534351321042972153b762763254b1923143b091b0b960b46074603210215376327032b351b251b0513250215095305310))).map Grid.toRows)
private def box23068_11_gram67_run0 : Option (Grid 12) := box23068_11_gram67_run0Rows.map Grid.ofRows
private theorem box23068_11_gram67_run0_eq : (box23068_11_gram59_right.bind (run row23068Orientation.signs 28 0x75327132321021534351321042972153b762763254b1923143b091b0b960b46074603210215376327032b351b251b0513250215095305310)) = box23068_11_gram67_run0 := by decide +kernel

private theorem box23068_11_gram67_run : box23068_11_gram59_right.bind (run row23068Orientation.signs 28 0x75327132321021534351321042972153b762763254b1923143b091b0b960b46074603210215376327032b351b251b0513250215095305310) = box23068_11_gram67_run0 :=
  box23068_11_gram67_run0_eq

private def box23068_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram67_run0 0 0 1 11 (76067607855847) false).map Grid.toRows)
private def box23068_11_gram67_left : Option (Grid 12) := box23068_11_gram67_leftRows.map Grid.ofRows
private theorem box23068_11_gram67_left_eq : splitChild? row23068Orientation.signs box23068_11_gram67_run0 0 0 1 11 (76067607855847) false = box23068_11_gram67_left := by decide +kernel

private def box23068_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram67_run0 0 0 1 11 (76067607855847) true).map Grid.toRows)
private def box23068_11_gram67_right : Option (Grid 12) := box23068_11_gram67_rightRows.map Grid.ofRows
private theorem box23068_11_gram67_right_eq : splitChild? row23068Orientation.signs box23068_11_gram67_run0 0 0 1 11 (76067607855847) true = box23068_11_gram67_right := by decide +kernel

private def box23068_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram67_left.bind (run row23068Orientation.signs 32 0x4051b7957194a1844273745384b14351954154314390b460843054b1405154314390b46054b1405154314390b460a3b854b1ba71b7514051953191b0b960b460b3107194a1847453b73285b154b180b1b781b251b05140515431))).map Grid.toRows)
private def box23068_11_gram68_run0 : Option (Grid 12) := box23068_11_gram68_run0Rows.map Grid.ofRows
private theorem box23068_11_gram68_run0_eq : (box23068_11_gram67_left.bind (run row23068Orientation.signs 32 0x4051b7957194a1844273745384b14351954154314390b460843054b1405154314390b46054b1405154314390b460a3b854b1ba71b7514051953191b0b960b460b3107194a1847453b73285b154b180b1b781b251b05140515431)) = box23068_11_gram68_run0 := by decide +kernel

private def box23068_11_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram68_run0.bind (run row23068Orientation.signs 13 0x4051b7957194a1844273745384b14351954154314390b4608430))).map Grid.toRows)
private def box23068_11_gram68_run32 : Option (Grid 12) := box23068_11_gram68_run32Rows.map Grid.ofRows
private theorem box23068_11_gram68_run32_eq : (box23068_11_gram68_run0.bind (run row23068Orientation.signs 13 0x4051b7957194a1844273745384b14351954154314390b4608430)) = box23068_11_gram68_run32 := by decide +kernel

private theorem box23068_11_gram68_run : box23068_11_gram67_left.bind (run row23068Orientation.signs 45 0x4051b7957194a1844273745384b14351954154314390b460843054b1405154314390b46054b1405154314390b460a3b854b1ba71b7514051953191b0b960b460b3107194a1847453b73285b154b180b1b781b251b05140515431) = box23068_11_gram68_run32 :=
  run_from_eq row23068Orientation.signs 32 13 0x4051b7957194a1844273745384b14351954154314390b460843054b1405154314390b46054b1405154314390b460a3b854b1ba71b7514051953191b0b960b460b3107194a1847453b73285b154b180b1b781b251b05140515431 box23068_11_gram68_run0_eq (box23068_11_gram68_run32_eq)

private def box23068_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram68_run32 0 0 0 5 (202850237830300) false).map Grid.toRows)
private def box23068_11_gram68_left : Option (Grid 12) := box23068_11_gram68_leftRows.map Grid.ofRows
private theorem box23068_11_gram68_left_eq : splitChild? row23068Orientation.signs box23068_11_gram68_run32 0 0 0 5 (202850237830300) false = box23068_11_gram68_left := by decide +kernel

private def box23068_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram68_run32 0 0 0 5 (202850237830300) true).map Grid.toRows)
private def box23068_11_gram68_right : Option (Grid 12) := box23068_11_gram68_rightRows.map Grid.ofRows
private theorem box23068_11_gram68_right_eq : splitChild? row23068Orientation.signs box23068_11_gram68_run32 0 0 0 5 (202850237830300) true = box23068_11_gram68_right := by decide +kernel

private def box23068_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram68_left.bind (run row23068Orientation.signs 32 0x827487a374a382a342a3a283a27387537453825384a2a3427532843285b15471a271543142317321432143903210a3b87194a174a27342737453825381537532713254b1ba71b35140515431732143214390325021505310))).map Grid.toRows)
private def box23068_11_gram69_run0 : Option (Grid 12) := box23068_11_gram69_run0Rows.map Grid.ofRows
private theorem box23068_11_gram69_run0_eq : (box23068_11_gram68_left.bind (run row23068Orientation.signs 32 0x827487a374a382a342a3a283a27387537453825384a2a3427532843285b15471a271543142317321432143903210a3b87194a174a27342737453825381537532713254b1ba71b35140515431732143214390325021505310)) = box23068_11_gram69_run0 := by decide +kernel

private def box23068_11_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram69_run0.bind (run row23068Orientation.signs 12 0x827487a374a382a342a3a283a27387537453825384a2a342))).map Grid.toRows)
private def box23068_11_gram69_run32 : Option (Grid 12) := box23068_11_gram69_run32Rows.map Grid.ofRows
private theorem box23068_11_gram69_run32_eq : (box23068_11_gram69_run0.bind (run row23068Orientation.signs 12 0x827487a374a382a342a3a283a27387537453825384a2a342)) = box23068_11_gram69_run32 := by decide +kernel

private theorem box23068_11_gram69_run : box23068_11_gram68_left.bind (run row23068Orientation.signs 44 0x827487a374a382a342a3a283a27387537453825384a2a3427532843285b15471a271543142317321432143903210a3b87194a174a27342737453825381537532713254b1ba71b35140515431732143214390325021505310) = box23068_11_gram69_run32 :=
  run_from_eq row23068Orientation.signs 32 12 0x827487a374a382a342a3a283a27387537453825384a2a3427532843285b15471a271543142317321432143903210a3b87194a174a27342737453825381537532713254b1ba71b35140515431732143214390325021505310 box23068_11_gram69_run0_eq (box23068_11_gram69_run32_eq)

def box23068_11_gram69 : Tree 12 := .close 44 0x827487a374a382a342a3a283a27387537453825384a2a3427532843285b15471a271543142317321432143903210a3b87194a174a27342737453825381537532713254b1ba71b35140515431732143214390325021505310
private theorem box23068_11_gram69_checked : box23068_11_gram69.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram68_left = true :=
  Tree.checkToFrom_close_eq box23068_11_gram69_run (by decide +kernel)

private def box23068_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram68_right.bind (run row23068Orientation.signs 12 0x753232717531732171947453753254317321432121505310))).map Grid.toRows)
private def box23068_11_gram70_run0 : Option (Grid 12) := box23068_11_gram70_run0Rows.map Grid.ofRows
private theorem box23068_11_gram70_run0_eq : (box23068_11_gram68_right.bind (run row23068Orientation.signs 12 0x753232717531732171947453753254317321432121505310)) = box23068_11_gram70_run0 := by decide +kernel

private theorem box23068_11_gram70_run : box23068_11_gram68_right.bind (run row23068Orientation.signs 12 0x753232717531732171947453753254317321432121505310) = box23068_11_gram70_run0 :=
  box23068_11_gram70_run0_eq

def box23068_11_gram70 : Tree 12 := .close 12 0x753232717531732171947453753254317321432121505310
private theorem box23068_11_gram70_checked : box23068_11_gram70.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram68_right = true :=
  Tree.checkToFrom_close_eq box23068_11_gram70_run (by decide +kernel)

def box23068_11_gram68 : Tree 12 := .split 45 0x4051b7957194a1844273745384b14351954154314390b460843054b1405154314390b46054b1405154314390b460a3b854b1ba71b7514051953191b0b960b460b3107194a1847453b73285b154b180b1b781b251b05140515431 0 5 (202850237830300) box23068_11_gram69 box23068_11_gram70
private theorem box23068_11_gram68_checked : box23068_11_gram68.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram67_left = true :=
  Tree.checkToFrom_split_eq box23068_11_gram68_run box23068_11_gram68_left_eq box23068_11_gram68_right_eq box23068_11_gram69_checked box23068_11_gram70_checked

private def box23068_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram67_right.bind (run row23068Orientation.signs 32 0xa3b87194a1844273745384b154b1ba71b7514351405154314390b460843054b1405154314390b46054b1405154314390b4607194a184745354b1405154314390b460843054b14351405154314390b46054b1405154314390b46054b1405154314390b460b7538053b73285b154b180b1b351b251b05140515431))).map Grid.toRows)
private def box23068_11_gram71_run0 : Option (Grid 12) := box23068_11_gram71_run0Rows.map Grid.ofRows
private theorem box23068_11_gram71_run0_eq : (box23068_11_gram67_right.bind (run row23068Orientation.signs 32 0xa3b87194a1844273745384b154b1ba71b7514351405154314390b460843054b1405154314390b46054b1405154314390b4607194a184745354b1405154314390b460843054b14351405154314390b46054b1405154314390b46054b1405154314390b460b7538053b73285b154b180b1b351b251b05140515431)) = box23068_11_gram71_run0 := by decide +kernel

private def box23068_11_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram71_run0.bind (run row23068Orientation.signs 29 0xa3b87194a1844273745384b154b1ba71b7514351405154314390b460843054b1405154314390b46054b1405154314390b4607194a184745354b1))).map Grid.toRows)
private def box23068_11_gram71_run32 : Option (Grid 12) := box23068_11_gram71_run32Rows.map Grid.ofRows
private theorem box23068_11_gram71_run32_eq : (box23068_11_gram71_run0.bind (run row23068Orientation.signs 29 0xa3b87194a1844273745384b154b1ba71b7514351405154314390b460843054b1405154314390b46054b1405154314390b4607194a184745354b1)) = box23068_11_gram71_run32 := by decide +kernel

private theorem box23068_11_gram71_run : box23068_11_gram67_right.bind (run row23068Orientation.signs 61 0xa3b87194a1844273745384b154b1ba71b7514351405154314390b460843054b1405154314390b46054b1405154314390b4607194a184745354b1405154314390b460843054b14351405154314390b46054b1405154314390b46054b1405154314390b460b7538053b73285b154b180b1b351b251b05140515431) = box23068_11_gram71_run32 :=
  run_from_eq row23068Orientation.signs 32 29 0xa3b87194a1844273745384b154b1ba71b7514351405154314390b460843054b1405154314390b46054b1405154314390b4607194a184745354b1405154314390b460843054b14351405154314390b46054b1405154314390b46054b1405154314390b460b7538053b73285b154b180b1b351b251b05140515431 box23068_11_gram71_run0_eq (box23068_11_gram71_run32_eq)

private def box23068_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram71_run32 0 0 0 5 (202850237830300) false).map Grid.toRows)
private def box23068_11_gram71_left : Option (Grid 12) := box23068_11_gram71_leftRows.map Grid.ofRows
private theorem box23068_11_gram71_left_eq : splitChild? row23068Orientation.signs box23068_11_gram71_run32 0 0 0 5 (202850237830300) false = box23068_11_gram71_left := by decide +kernel

private def box23068_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram71_run32 0 0 0 5 (202850237830300) true).map Grid.toRows)
private def box23068_11_gram71_right : Option (Grid 12) := box23068_11_gram71_rightRows.map Grid.ofRows
private theorem box23068_11_gram71_right_eq : splitChild? row23068Orientation.signs box23068_11_gram71_run32 0 0 0 5 (202850237830300) true = box23068_11_gram71_right := by decide +kernel

private def box23068_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram71_left.bind (run row23068Orientation.signs 32 0x9431432142a884a787a482a4917442a3a2734273875374538253a34275328432713285b154715431423173214321439084303210a3b87194a2734273745382538153805375327132ba71b751b35140515431732143214390325021505310))).map Grid.toRows)
private def box23068_11_gram72_run0 : Option (Grid 12) := box23068_11_gram72_run0Rows.map Grid.ofRows
private theorem box23068_11_gram72_run0_eq : (box23068_11_gram71_left.bind (run row23068Orientation.signs 32 0x9431432142a884a787a482a4917442a3a2734273875374538253a34275328432713285b154715431423173214321439084303210a3b87194a2734273745382538153805375327132ba71b751b35140515431732143214390325021505310)) = box23068_11_gram72_run0 := by decide +kernel

private def box23068_11_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram72_run0.bind (run row23068Orientation.signs 15 0x9431432142a884a787a482a4917442a3a2734273875374538253a3427532))).map Grid.toRows)
private def box23068_11_gram72_run32 : Option (Grid 12) := box23068_11_gram72_run32Rows.map Grid.ofRows
private theorem box23068_11_gram72_run32_eq : (box23068_11_gram72_run0.bind (run row23068Orientation.signs 15 0x9431432142a884a787a482a4917442a3a2734273875374538253a3427532)) = box23068_11_gram72_run32 := by decide +kernel

private theorem box23068_11_gram72_run : box23068_11_gram71_left.bind (run row23068Orientation.signs 47 0x9431432142a884a787a482a4917442a3a2734273875374538253a34275328432713285b154715431423173214321439084303210a3b87194a2734273745382538153805375327132ba71b751b35140515431732143214390325021505310) = box23068_11_gram72_run32 :=
  run_from_eq row23068Orientation.signs 32 15 0x9431432142a884a787a482a4917442a3a2734273875374538253a34275328432713285b154715431423173214321439084303210a3b87194a2734273745382538153805375327132ba71b751b35140515431732143214390325021505310 box23068_11_gram72_run0_eq (box23068_11_gram72_run32_eq)

def box23068_11_gram72 : Tree 12 := .close 47 0x9431432142a884a787a482a4917442a3a2734273875374538253a34275328432713285b154715431423173214321439084303210a3b87194a2734273745382538153805375327132ba71b751b35140515431732143214390325021505310
private theorem box23068_11_gram72_checked : box23068_11_gram72.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram71_left = true :=
  Tree.checkToFrom_close_eq box23068_11_gram72_run (by decide +kernel)

private def box23068_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram71_right.bind (run row23068Orientation.signs 13 0x7352753232717531732171947453753254317321432121505310))).map Grid.toRows)
private def box23068_11_gram73_run0 : Option (Grid 12) := box23068_11_gram73_run0Rows.map Grid.ofRows
private theorem box23068_11_gram73_run0_eq : (box23068_11_gram71_right.bind (run row23068Orientation.signs 13 0x7352753232717531732171947453753254317321432121505310)) = box23068_11_gram73_run0 := by decide +kernel

private theorem box23068_11_gram73_run : box23068_11_gram71_right.bind (run row23068Orientation.signs 13 0x7352753232717531732171947453753254317321432121505310) = box23068_11_gram73_run0 :=
  box23068_11_gram73_run0_eq

def box23068_11_gram73 : Tree 12 := .close 13 0x7352753232717531732171947453753254317321432121505310
private theorem box23068_11_gram73_checked : box23068_11_gram73.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram71_right = true :=
  Tree.checkToFrom_close_eq box23068_11_gram73_run (by decide +kernel)

def box23068_11_gram71 : Tree 12 := .split 61 0xa3b87194a1844273745384b154b1ba71b7514351405154314390b460843054b1405154314390b46054b1405154314390b4607194a184745354b1405154314390b460843054b14351405154314390b46054b1405154314390b46054b1405154314390b460b7538053b73285b154b180b1b351b251b05140515431 0 5 (202850237830300) box23068_11_gram72 box23068_11_gram73
private theorem box23068_11_gram71_checked : box23068_11_gram71.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram67_right = true :=
  Tree.checkToFrom_split_eq box23068_11_gram71_run box23068_11_gram71_left_eq box23068_11_gram71_right_eq box23068_11_gram72_checked box23068_11_gram73_checked

def box23068_11_gram67 : Tree 12 := .split 28 0x75327132321021534351321042972153b762763254b1923143b091b0b960b46074603210215376327032b351b251b0513250215095305310 1 11 (76067607855847) box23068_11_gram68 box23068_11_gram71
private theorem box23068_11_gram67_checked : box23068_11_gram67.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram59_right = true :=
  Tree.checkToFrom_split_eq box23068_11_gram67_run box23068_11_gram67_left_eq box23068_11_gram67_right_eq box23068_11_gram68_checked box23068_11_gram71_checked

def box23068_11_gram59 : Tree 12 := .split 1 0x8051 0 5 (197479361638893) box23068_11_gram60 box23068_11_gram67
theorem box23068_11_gram59_checked : box23068_11_gram59.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram47_right = true :=
  Tree.checkToFrom_split_eq box23068_11_gram59_run box23068_11_gram59_left_eq box23068_11_gram59_right_eq box23068_11_gram60_checked box23068_11_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
