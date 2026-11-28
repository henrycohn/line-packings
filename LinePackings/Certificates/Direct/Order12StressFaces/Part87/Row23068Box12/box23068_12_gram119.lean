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
private def box23068_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram103_right.bind (run row23068Orientation.signs 6 0x54b1b7814381b46081b5b051))).map Grid.toRows)
private def box23068_12_gram119_run0 : Option (Grid 12) := box23068_12_gram119_run0Rows.map Grid.ofRows
private theorem box23068_12_gram119_run0_eq : (box23068_12_gram103_right.bind (run row23068Orientation.signs 6 0x54b1b7814381b46081b5b051)) = box23068_12_gram119_run0 := by decide +kernel

private theorem box23068_12_gram119_run : box23068_12_gram103_right.bind (run row23068Orientation.signs 6 0x54b1b7814381b46081b5b051) = box23068_12_gram119_run0 :=
  box23068_12_gram119_run0_eq

private def box23068_12_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram119_run0 0 0 0 5 (197849766151602) false).map Grid.toRows)
private def box23068_12_gram119_left : Option (Grid 12) := box23068_12_gram119_leftRows.map Grid.ofRows
private theorem box23068_12_gram119_left_eq : splitChild? row23068Orientation.signs box23068_12_gram119_run0 0 0 0 5 (197849766151602) false = box23068_12_gram119_left := by decide +kernel

private def box23068_12_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram119_run0 0 0 0 5 (197849766151602) true).map Grid.toRows)
private def box23068_12_gram119_right : Option (Grid 12) := box23068_12_gram119_rightRows.map Grid.ofRows
private theorem box23068_12_gram119_right_eq : splitChild? row23068Orientation.signs box23068_12_gram119_run0 0 0 0 5 (197849766151602) true = box23068_12_gram119_right := by decide +kernel

private def box23068_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram119_left.bind (run row23068Orientation.signs 9 0x6052753271327460321065b2b25121505310))).map Grid.toRows)
private def box23068_12_gram120_run0 : Option (Grid 12) := box23068_12_gram120_run0Rows.map Grid.ofRows
private theorem box23068_12_gram120_run0_eq : (box23068_12_gram119_left.bind (run row23068Orientation.signs 9 0x6052753271327460321065b2b25121505310)) = box23068_12_gram120_run0 := by decide +kernel

private theorem box23068_12_gram120_run : box23068_12_gram119_left.bind (run row23068Orientation.signs 9 0x6052753271327460321065b2b25121505310) = box23068_12_gram120_run0 :=
  box23068_12_gram120_run0_eq

private def box23068_12_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram120_run0 0 0 1 11 (104162153854611) false).map Grid.toRows)
private def box23068_12_gram120_left : Option (Grid 12) := box23068_12_gram120_leftRows.map Grid.ofRows
private theorem box23068_12_gram120_left_eq : splitChild? row23068Orientation.signs box23068_12_gram120_run0 0 0 1 11 (104162153854611) false = box23068_12_gram120_left := by decide +kernel

private def box23068_12_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram120_run0 0 0 1 11 (104162153854611) true).map Grid.toRows)
private def box23068_12_gram120_right : Option (Grid 12) := box23068_12_gram120_rightRows.map Grid.ofRows
private theorem box23068_12_gram120_right_eq : splitChild? row23068Orientation.signs box23068_12_gram120_run0 0 0 1 11 (104162153854611) true = box23068_12_gram120_right := by decide +kernel

private def box23068_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram120_left.bind (run row23068Orientation.signs 32 0x4297719474b1b751719474b1b751719474b1b751719474b1b751719474b1b751719474b1b751719474b154b1b4607194a184b75374b1406191b061b0b960b460b31061b5b73285b1b351b051))).map Grid.toRows)
private def box23068_12_gram121_run0 : Option (Grid 12) := box23068_12_gram121_run0Rows.map Grid.ofRows
private theorem box23068_12_gram121_run0_eq : (box23068_12_gram120_left.bind (run row23068Orientation.signs 32 0x4297719474b1b751719474b1b751719474b1b751719474b1b751719474b1b751719474b1b751719474b154b1b4607194a184b75374b1406191b061b0b960b460b31061b5b73285b1b351b051)) = box23068_12_gram121_run0 := by decide +kernel

private def box23068_12_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram121_run0.bind (run row23068Orientation.signs 6 0x4297719474b1b751719474b1))).map Grid.toRows)
private def box23068_12_gram121_run32 : Option (Grid 12) := box23068_12_gram121_run32Rows.map Grid.ofRows
private theorem box23068_12_gram121_run32_eq : (box23068_12_gram121_run0.bind (run row23068Orientation.signs 6 0x4297719474b1b751719474b1)) = box23068_12_gram121_run32 := by decide +kernel

private theorem box23068_12_gram121_run : box23068_12_gram120_left.bind (run row23068Orientation.signs 38 0x4297719474b1b751719474b1b751719474b1b751719474b1b751719474b1b751719474b1b751719474b154b1b4607194a184b75374b1406191b061b0b960b460b31061b5b73285b1b351b051) = box23068_12_gram121_run32 :=
  run_from_eq row23068Orientation.signs 32 6 0x4297719474b1b751719474b1b751719474b1b751719474b1b751719474b1b751719474b1b751719474b154b1b4607194a184b75374b1406191b061b0b960b460b31061b5b73285b1b351b051 box23068_12_gram121_run0_eq (box23068_12_gram121_run32_eq)

private def box23068_12_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram121_run32 0 0 0 5 (192479374263083) false).map Grid.toRows)
private def box23068_12_gram121_left : Option (Grid 12) := box23068_12_gram121_leftRows.map Grid.ofRows
private theorem box23068_12_gram121_left_eq : splitChild? row23068Orientation.signs box23068_12_gram121_run32 0 0 0 5 (192479374263083) false = box23068_12_gram121_left := by decide +kernel

private def box23068_12_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram121_run32 0 0 0 5 (192479374263083) true).map Grid.toRows)
private def box23068_12_gram121_right : Option (Grid 12) := box23068_12_gram121_rightRows.map Grid.ofRows
private theorem box23068_12_gram121_right_eq : splitChild? row23068Orientation.signs box23068_12_gram121_run32 0 0 0 5 (192479374263083) true = box23068_12_gram121_right := by decide +kernel

private def box23068_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram121_left.bind (run row23068Orientation.signs 32 0xb18585a4a573547375328432a5b173214321a3b87194427374538253753254b142b1ba71b751b7414321b460321042976052b73275327132b3514351b251b0519231325021505310))).map Grid.toRows)
private def box23068_12_gram122_run0 : Option (Grid 12) := box23068_12_gram122_run0Rows.map Grid.ofRows
private theorem box23068_12_gram122_run0_eq : (box23068_12_gram121_left.bind (run row23068Orientation.signs 32 0xb18585a4a573547375328432a5b173214321a3b87194427374538253753254b142b1ba71b751b7414321b460321042976052b73275327132b3514351b251b0519231325021505310)) = box23068_12_gram122_run0 := by decide +kernel

private def box23068_12_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram122_run0.bind (run row23068Orientation.signs 4 0xb18585a4a5735473))).map Grid.toRows)
private def box23068_12_gram122_run32 : Option (Grid 12) := box23068_12_gram122_run32Rows.map Grid.ofRows
private theorem box23068_12_gram122_run32_eq : (box23068_12_gram122_run0.bind (run row23068Orientation.signs 4 0xb18585a4a5735473)) = box23068_12_gram122_run32 := by decide +kernel

private theorem box23068_12_gram122_run : box23068_12_gram121_left.bind (run row23068Orientation.signs 36 0xb18585a4a573547375328432a5b173214321a3b87194427374538253753254b142b1ba71b751b7414321b460321042976052b73275327132b3514351b251b0519231325021505310) = box23068_12_gram122_run32 :=
  run_from_eq row23068Orientation.signs 32 4 0xb18585a4a573547375328432a5b173214321a3b87194427374538253753254b142b1ba71b751b7414321b460321042976052b73275327132b3514351b251b0519231325021505310 box23068_12_gram122_run0_eq (box23068_12_gram122_run32_eq)

def box23068_12_gram122 : Tree 12 := .close 36 0xb18585a4a573547375328432a5b173214321a3b87194427374538253753254b142b1ba71b751b7414321b460321042976052b73275327132b3514351b251b0519231325021505310
private theorem box23068_12_gram122_checked : box23068_12_gram122.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram121_left = true :=
  Tree.checkToFrom_close_eq box23068_12_gram122_run (by decide +kernel)

private def box23068_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram121_right.bind (run row23068Orientation.signs 26 0x327171a881a77194a174875374537532543271324371732132104297719474537532713242b14351b25192317321325021505310))).map Grid.toRows)
private def box23068_12_gram123_run0 : Option (Grid 12) := box23068_12_gram123_run0Rows.map Grid.ofRows
private theorem box23068_12_gram123_run0_eq : (box23068_12_gram121_right.bind (run row23068Orientation.signs 26 0x327171a881a77194a174875374537532543271324371732132104297719474537532713242b14351b25192317321325021505310)) = box23068_12_gram123_run0 := by decide +kernel

private theorem box23068_12_gram123_run : box23068_12_gram121_right.bind (run row23068Orientation.signs 26 0x327171a881a77194a174875374537532543271324371732132104297719474537532713242b14351b25192317321325021505310) = box23068_12_gram123_run0 :=
  box23068_12_gram123_run0_eq

def box23068_12_gram123 : Tree 12 := .close 26 0x327171a881a77194a174875374537532543271324371732132104297719474537532713242b14351b25192317321325021505310
private theorem box23068_12_gram123_checked : box23068_12_gram123.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram121_right = true :=
  Tree.checkToFrom_close_eq box23068_12_gram123_run (by decide +kernel)

def box23068_12_gram121 : Tree 12 := .split 38 0x4297719474b1b751719474b1b751719474b1b751719474b1b751719474b1b751719474b1b751719474b154b1b4607194a184b75374b1406191b061b0b960b460b31061b5b73285b1b351b051 0 5 (192479374263083) box23068_12_gram122 box23068_12_gram123
private theorem box23068_12_gram121_checked : box23068_12_gram121.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram120_left = true :=
  Tree.checkToFrom_split_eq box23068_12_gram121_run box23068_12_gram121_left_eq box23068_12_gram121_right_eq box23068_12_gram122_checked box23068_12_gram123_checked

private def box23068_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram120_right.bind (run row23068Orientation.signs 32 0x4297719465b174b1b781b751719474b154b1b781b7514351b460719474b154b1b7814061b75161b0b4607194a184605265b174b1b781b75161b0b4607194605265b174b1b751719474b1719474b1b781b4607194875385b14061923191b061b0b96081b561b5b753b351b051))).map Grid.toRows)
private def box23068_12_gram124_run0 : Option (Grid 12) := box23068_12_gram124_run0Rows.map Grid.ofRows
private theorem box23068_12_gram124_run0_eq : (box23068_12_gram120_right.bind (run row23068Orientation.signs 32 0x4297719465b174b1b781b751719474b154b1b781b7514351b460719474b154b1b7814061b75161b0b4607194a184605265b174b1b781b75161b0b4607194605265b174b1b751719474b1719474b1b781b4607194875385b14061923191b061b0b96081b561b5b753b351b051)) = box23068_12_gram124_run0 := by decide +kernel

private def box23068_12_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram124_run0.bind (run row23068Orientation.signs 22 0x4297719465b174b1b781b751719474b154b1b781b7514351b460719474b154b1b7814061b75161b0b4607194))).map Grid.toRows)
private def box23068_12_gram124_run32 : Option (Grid 12) := box23068_12_gram124_run32Rows.map Grid.ofRows
private theorem box23068_12_gram124_run32_eq : (box23068_12_gram124_run0.bind (run row23068Orientation.signs 22 0x4297719465b174b1b781b751719474b154b1b781b7514351b460719474b154b1b7814061b75161b0b4607194)) = box23068_12_gram124_run32 := by decide +kernel

private theorem box23068_12_gram124_run : box23068_12_gram120_right.bind (run row23068Orientation.signs 54 0x4297719465b174b1b781b751719474b154b1b781b7514351b460719474b154b1b7814061b75161b0b4607194a184605265b174b1b781b75161b0b4607194605265b174b1b751719474b1719474b1b781b4607194875385b14061923191b061b0b96081b561b5b753b351b051) = box23068_12_gram124_run32 :=
  run_from_eq row23068Orientation.signs 32 22 0x4297719465b174b1b781b751719474b154b1b781b7514351b460719474b154b1b7814061b75161b0b4607194a184605265b174b1b781b75161b0b4607194605265b174b1b751719474b1719474b1b781b4607194875385b14061923191b061b0b96081b561b5b753b351b051 box23068_12_gram124_run0_eq (box23068_12_gram124_run32_eq)

private def box23068_12_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram124_run32 0 0 0 5 (192479374263083) false).map Grid.toRows)
private def box23068_12_gram124_left : Option (Grid 12) := box23068_12_gram124_leftRows.map Grid.ofRows
private theorem box23068_12_gram124_left_eq : splitChild? row23068Orientation.signs box23068_12_gram124_run32 0 0 0 5 (192479374263083) false = box23068_12_gram124_left := by decide +kernel

private def box23068_12_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram124_run32 0 0 0 5 (192479374263083) true).map Grid.toRows)
private def box23068_12_gram124_right : Option (Grid 12) := box23068_12_gram124_rightRows.map Grid.ofRows
private theorem box23068_12_gram124_right_eq : splitChild? row23068Orientation.signs box23068_12_gram124_run32 0 0 0 5 (192479374263083) true = box23068_12_gram124_right := by decide +kernel

private def box23068_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram124_left.bind (run row23068Orientation.signs 32 0x327473545473427374534372753274b154b14371b751b7414231b42173214321b460321042974375719460527532713274b1b781b751b251b05192317321325021505310))).map Grid.toRows)
private def box23068_12_gram125_run0 : Option (Grid 12) := box23068_12_gram125_run0Rows.map Grid.ofRows
private theorem box23068_12_gram125_run0_eq : (box23068_12_gram124_left.bind (run row23068Orientation.signs 32 0x327473545473427374534372753274b154b14371b751b7414231b42173214321b460321042974375719460527532713274b1b781b751b251b05192317321325021505310)) = box23068_12_gram125_run0 := by decide +kernel

private def box23068_12_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram125_run0.bind (run row23068Orientation.signs 2 0x32747354))).map Grid.toRows)
private def box23068_12_gram125_run32 : Option (Grid 12) := box23068_12_gram125_run32Rows.map Grid.ofRows
private theorem box23068_12_gram125_run32_eq : (box23068_12_gram125_run0.bind (run row23068Orientation.signs 2 0x32747354)) = box23068_12_gram125_run32 := by decide +kernel

private theorem box23068_12_gram125_run : box23068_12_gram124_left.bind (run row23068Orientation.signs 34 0x327473545473427374534372753274b154b14371b751b7414231b42173214321b460321042974375719460527532713274b1b781b751b251b05192317321325021505310) = box23068_12_gram125_run32 :=
  run_from_eq row23068Orientation.signs 32 2 0x327473545473427374534372753274b154b14371b751b7414231b42173214321b460321042974375719460527532713274b1b781b751b251b05192317321325021505310 box23068_12_gram125_run0_eq (box23068_12_gram125_run32_eq)

def box23068_12_gram125 : Tree 12 := .close 34 0x327473545473427374534372753274b154b14371b751b7414231b42173214321b460321042974375719460527532713274b1b781b751b251b05192317321325021505310
private theorem box23068_12_gram125_checked : box23068_12_gram125.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram124_left = true :=
  Tree.checkToFrom_close_eq box23068_12_gram125_run (by decide +kernel)

private def box23068_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram124_right.bind (run row23068Orientation.signs 14 0x7341732171a84375a174875374537532713273214321325021505310))).map Grid.toRows)
private def box23068_12_gram126_run0 : Option (Grid 12) := box23068_12_gram126_run0Rows.map Grid.ofRows
private theorem box23068_12_gram126_run0_eq : (box23068_12_gram124_right.bind (run row23068Orientation.signs 14 0x7341732171a84375a174875374537532713273214321325021505310)) = box23068_12_gram126_run0 := by decide +kernel

private theorem box23068_12_gram126_run : box23068_12_gram124_right.bind (run row23068Orientation.signs 14 0x7341732171a84375a174875374537532713273214321325021505310) = box23068_12_gram126_run0 :=
  box23068_12_gram126_run0_eq

def box23068_12_gram126 : Tree 12 := .close 14 0x7341732171a84375a174875374537532713273214321325021505310
private theorem box23068_12_gram126_checked : box23068_12_gram126.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram124_right = true :=
  Tree.checkToFrom_close_eq box23068_12_gram126_run (by decide +kernel)

def box23068_12_gram124 : Tree 12 := .split 54 0x4297719465b174b1b781b751719474b154b1b781b7514351b460719474b154b1b7814061b75161b0b4607194a184605265b174b1b781b75161b0b4607194605265b174b1b751719474b1719474b1b781b4607194875385b14061923191b061b0b96081b561b5b753b351b051 0 5 (192479374263083) box23068_12_gram125 box23068_12_gram126
private theorem box23068_12_gram124_checked : box23068_12_gram124.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram120_right = true :=
  Tree.checkToFrom_split_eq box23068_12_gram124_run box23068_12_gram124_left_eq box23068_12_gram124_right_eq box23068_12_gram125_checked box23068_12_gram126_checked

def box23068_12_gram120 : Tree 12 := .split 9 0x6052753271327460321065b2b25121505310 1 11 (104162153854611) box23068_12_gram121 box23068_12_gram124
private theorem box23068_12_gram120_checked : box23068_12_gram120.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram119_left = true :=
  Tree.checkToFrom_split_eq box23068_12_gram120_run box23068_12_gram120_left_eq box23068_12_gram120_right_eq box23068_12_gram121_checked box23068_12_gram124_checked

private def box23068_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram119_right.bind (run row23068Orientation.signs 22 0x75327132321021533210215332102153651032107453215361b0b960321061b5b732b3514351b25121505310))).map Grid.toRows)
private def box23068_12_gram127_run0 : Option (Grid 12) := box23068_12_gram127_run0Rows.map Grid.ofRows
private theorem box23068_12_gram127_run0_eq : (box23068_12_gram119_right.bind (run row23068Orientation.signs 22 0x75327132321021533210215332102153651032107453215361b0b960321061b5b732b3514351b25121505310)) = box23068_12_gram127_run0 := by decide +kernel

private theorem box23068_12_gram127_run : box23068_12_gram119_right.bind (run row23068Orientation.signs 22 0x75327132321021533210215332102153651032107453215361b0b960321061b5b732b3514351b25121505310) = box23068_12_gram127_run0 :=
  box23068_12_gram127_run0_eq

private def box23068_12_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram127_run0 0 0 1 11 (104162153854611) false).map Grid.toRows)
private def box23068_12_gram127_left : Option (Grid 12) := box23068_12_gram127_leftRows.map Grid.ofRows
private theorem box23068_12_gram127_left_eq : splitChild? row23068Orientation.signs box23068_12_gram127_run0 0 0 1 11 (104162153854611) false = box23068_12_gram127_left := by decide +kernel

private def box23068_12_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram127_run0 0 0 1 11 (104162153854611) true).map Grid.toRows)
private def box23068_12_gram127_right : Option (Grid 12) := box23068_12_gram127_rightRows.map Grid.ofRows
private theorem box23068_12_gram127_right_eq : splitChild? row23068Orientation.signs box23068_12_gram127_run0 0 0 1 11 (104162153854611) true = box23068_12_gram127_right := by decide +kernel

private def box23068_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram127_left.bind (run row23068Orientation.signs 32 0xa3b84297719474b1ba71b751719474b1b751719474b1b751719474b1b751b4607194a18474b154b140b1b7518451b460719474b140b1b751b460719474b140b1b751719474b1b751b460719474b140b1b751b460719474b140b1b460719465b174b140b1b751923191b061b0b9607194b75385b1b351b05191b0))).map Grid.toRows)
private def box23068_12_gram128_run0 : Option (Grid 12) := box23068_12_gram128_run0Rows.map Grid.ofRows
private theorem box23068_12_gram128_run0_eq : (box23068_12_gram127_left.bind (run row23068Orientation.signs 32 0xa3b84297719474b1ba71b751719474b1b751719474b1b751719474b1b751b4607194a18474b154b140b1b7518451b460719474b140b1b751b460719474b140b1b751719474b1b751b460719474b140b1b751b460719474b140b1b460719465b174b140b1b751923191b061b0b9607194b75385b1b351b05191b0)) = box23068_12_gram128_run0 := by decide +kernel

private def box23068_12_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram128_run0.bind (run row23068Orientation.signs 29 0xa3b84297719474b1ba71b751719474b1b751719474b1b751719474b1b751b4607194a18474b154b140b1b7518451b460719474b140b1b751b460))).map Grid.toRows)
private def box23068_12_gram128_run32 : Option (Grid 12) := box23068_12_gram128_run32Rows.map Grid.ofRows
private theorem box23068_12_gram128_run32_eq : (box23068_12_gram128_run0.bind (run row23068Orientation.signs 29 0xa3b84297719474b1ba71b751719474b1b751719474b1b751719474b1b751b4607194a18474b154b140b1b7518451b460719474b140b1b751b460)) = box23068_12_gram128_run32 := by decide +kernel

private theorem box23068_12_gram128_run : box23068_12_gram127_left.bind (run row23068Orientation.signs 61 0xa3b84297719474b1ba71b751719474b1b751719474b1b751719474b1b751b4607194a18474b154b140b1b7518451b460719474b140b1b751b460719474b140b1b751719474b1b751b460719474b140b1b751b460719474b140b1b460719465b174b140b1b751923191b061b0b9607194b75385b1b351b05191b0) = box23068_12_gram128_run32 :=
  run_from_eq row23068Orientation.signs 32 29 0xa3b84297719474b1ba71b751719474b1b751719474b1b751719474b1b751b4607194a18474b154b140b1b7518451b460719474b140b1b751b460719474b140b1b751719474b1b751b460719474b140b1b751b460719474b140b1b460719465b174b140b1b751923191b061b0b9607194b75385b1b351b05191b0 box23068_12_gram128_run0_eq (box23068_12_gram128_run32_eq)

private def box23068_12_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram128_run32 0 0 0 5 (203220158040121) false).map Grid.toRows)
private def box23068_12_gram128_left : Option (Grid 12) := box23068_12_gram128_leftRows.map Grid.ofRows
private theorem box23068_12_gram128_left_eq : splitChild? row23068Orientation.signs box23068_12_gram128_run32 0 0 0 5 (203220158040121) false = box23068_12_gram128_left := by decide +kernel

private def box23068_12_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram128_run32 0 0 0 5 (203220158040121) true).map Grid.toRows)
private def box23068_12_gram128_right : Option (Grid 12) := box23068_12_gram128_rightRows.map Grid.ofRows
private theorem box23068_12_gram128_right_eq : splitChild? row23068Orientation.signs box23068_12_gram128_run32 0 0 0 5 (203220158040121) true = box23068_12_gram128_right := by decide +kernel

private def box23068_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram128_left.bind (run row23068Orientation.signs 32 0x81b5817587a485a47194a57354738453745384a2a3827532a5b154b142b154714371a2717451543173214321b460321042977194a174a2737453825360527532713240b143714351b251b05192317321325021505310))).map Grid.toRows)
private def box23068_12_gram129_run0 : Option (Grid 12) := box23068_12_gram129_run0Rows.map Grid.ofRows
private theorem box23068_12_gram129_run0_eq : (box23068_12_gram128_left.bind (run row23068Orientation.signs 32 0x81b5817587a485a47194a57354738453745384a2a3827532a5b154b142b154714371a2717451543173214321b460321042977194a174a2737453825360527532713240b143714351b251b05192317321325021505310)) = box23068_12_gram129_run0 := by decide +kernel

private def box23068_12_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram129_run0.bind (run row23068Orientation.signs 11 0x81b5817587a485a47194a57354738453745384a2a382))).map Grid.toRows)
private def box23068_12_gram129_run32 : Option (Grid 12) := box23068_12_gram129_run32Rows.map Grid.ofRows
private theorem box23068_12_gram129_run32_eq : (box23068_12_gram129_run0.bind (run row23068Orientation.signs 11 0x81b5817587a485a47194a57354738453745384a2a382)) = box23068_12_gram129_run32 := by decide +kernel

private theorem box23068_12_gram129_run : box23068_12_gram128_left.bind (run row23068Orientation.signs 43 0x81b5817587a485a47194a57354738453745384a2a3827532a5b154b142b154714371a2717451543173214321b460321042977194a174a2737453825360527532713240b143714351b251b05192317321325021505310) = box23068_12_gram129_run32 :=
  run_from_eq row23068Orientation.signs 32 11 0x81b5817587a485a47194a57354738453745384a2a3827532a5b154b142b154714371a2717451543173214321b460321042977194a174a2737453825360527532713240b143714351b251b05192317321325021505310 box23068_12_gram129_run0_eq (box23068_12_gram129_run32_eq)

def box23068_12_gram129 : Tree 12 := .close 43 0x81b5817587a485a47194a57354738453745384a2a3827532a5b154b142b154714371a2717451543173214321b460321042977194a174a2737453825360527532713240b143714351b251b05192317321325021505310
private theorem box23068_12_gram129_checked : box23068_12_gram129.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram128_left = true :=
  Tree.checkToFrom_close_eq box23068_12_gram129_run (by decide +kernel)

private def box23068_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram128_right.bind (run row23068Orientation.signs 29 0xa24343a2a382a34282a1a2814371a271327174514251542173217194a1745473a2734273745382537532713242b1435173214321325021505310))).map Grid.toRows)
private def box23068_12_gram130_run0 : Option (Grid 12) := box23068_12_gram130_run0Rows.map Grid.ofRows
private theorem box23068_12_gram130_run0_eq : (box23068_12_gram128_right.bind (run row23068Orientation.signs 29 0xa24343a2a382a34282a1a2814371a271327174514251542173217194a1745473a2734273745382537532713242b1435173214321325021505310)) = box23068_12_gram130_run0 := by decide +kernel

private theorem box23068_12_gram130_run : box23068_12_gram128_right.bind (run row23068Orientation.signs 29 0xa24343a2a382a34282a1a2814371a271327174514251542173217194a1745473a2734273745382537532713242b1435173214321325021505310) = box23068_12_gram130_run0 :=
  box23068_12_gram130_run0_eq

def box23068_12_gram130 : Tree 12 := .close 29 0xa24343a2a382a34282a1a2814371a271327174514251542173217194a1745473a2734273745382537532713242b1435173214321325021505310
private theorem box23068_12_gram130_checked : box23068_12_gram130.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram128_right = true :=
  Tree.checkToFrom_close_eq box23068_12_gram130_run (by decide +kernel)

def box23068_12_gram128 : Tree 12 := .split 61 0xa3b84297719474b1ba71b751719474b1b751719474b1b751719474b1b751b4607194a18474b154b140b1b7518451b460719474b140b1b751b460719474b140b1b751719474b1b751b460719474b140b1b751b460719474b140b1b460719465b174b140b1b751923191b061b0b9607194b75385b1b351b05191b0 0 5 (203220158040121) box23068_12_gram129 box23068_12_gram130
private theorem box23068_12_gram128_checked : box23068_12_gram128.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram127_left = true :=
  Tree.checkToFrom_split_eq box23068_12_gram128_run box23068_12_gram128_left_eq box23068_12_gram128_right_eq box23068_12_gram129_checked box23068_12_gram130_checked

private def box23068_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram127_right.bind (run row23068Orientation.signs 32 0x4297719474b1b781b751719474b1b781b751719474b1b781b751719474b154b1b751b460719474b1b7517194a184875385b14061923191b061b081b5b753b051))).map Grid.toRows)
private def box23068_12_gram131_run0 : Option (Grid 12) := box23068_12_gram131_run0Rows.map Grid.ofRows
private theorem box23068_12_gram131_run0_eq : (box23068_12_gram127_right.bind (run row23068Orientation.signs 32 0x4297719474b1b781b751719474b1b781b751719474b1b781b751719474b154b1b751b460719474b1b7517194a184875385b14061923191b061b081b5b753b051)) = box23068_12_gram131_run0 := by decide +kernel

private theorem box23068_12_gram131_run : box23068_12_gram127_right.bind (run row23068Orientation.signs 32 0x4297719474b1b781b751719474b1b781b751719474b1b781b751719474b154b1b751b460719474b1b7517194a184875385b14061923191b061b081b5b753b051) = box23068_12_gram131_run0 :=
  box23068_12_gram131_run0_eq

private def box23068_12_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram131_run0 0 0 0 5 (203220158040121) false).map Grid.toRows)
private def box23068_12_gram131_left : Option (Grid 12) := box23068_12_gram131_leftRows.map Grid.ofRows
private theorem box23068_12_gram131_left_eq : splitChild? row23068Orientation.signs box23068_12_gram131_run0 0 0 0 5 (203220158040121) false = box23068_12_gram131_left := by decide +kernel

private def box23068_12_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram131_run0 0 0 0 5 (203220158040121) true).map Grid.toRows)
private def box23068_12_gram131_right : Option (Grid 12) := box23068_12_gram131_rightRows.map Grid.ofRows
private theorem box23068_12_gram131_right_eq : splitChild? row23068Orientation.signs box23068_12_gram131_run0 0 0 0 5 (203220158040121) true = box23068_12_gram131_right := by decide +kernel

private def box23068_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram131_left.bind (run row23068Orientation.signs 15 0x71a881a77194a17487537453753271324371435173214321325021505310))).map Grid.toRows)
private def box23068_12_gram132_run0 : Option (Grid 12) := box23068_12_gram132_run0Rows.map Grid.ofRows
private theorem box23068_12_gram132_run0_eq : (box23068_12_gram131_left.bind (run row23068Orientation.signs 15 0x71a881a77194a17487537453753271324371435173214321325021505310)) = box23068_12_gram132_run0 := by decide +kernel

private theorem box23068_12_gram132_run : box23068_12_gram131_left.bind (run row23068Orientation.signs 15 0x71a881a77194a17487537453753271324371435173214321325021505310) = box23068_12_gram132_run0 :=
  box23068_12_gram132_run0_eq

def box23068_12_gram132 : Tree 12 := .close 15 0x71a881a77194a17487537453753271324371435173214321325021505310
private theorem box23068_12_gram132_checked : box23068_12_gram132.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram131_left = true :=
  Tree.checkToFrom_close_eq box23068_12_gram132_run (by decide +kernel)

private def box23068_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram131_right.bind (run row23068Orientation.signs 13 0x81a77194a1748753745375327132437173214321325021505310))).map Grid.toRows)
private def box23068_12_gram133_run0 : Option (Grid 12) := box23068_12_gram133_run0Rows.map Grid.ofRows
private theorem box23068_12_gram133_run0_eq : (box23068_12_gram131_right.bind (run row23068Orientation.signs 13 0x81a77194a1748753745375327132437173214321325021505310)) = box23068_12_gram133_run0 := by decide +kernel

private theorem box23068_12_gram133_run : box23068_12_gram131_right.bind (run row23068Orientation.signs 13 0x81a77194a1748753745375327132437173214321325021505310) = box23068_12_gram133_run0 :=
  box23068_12_gram133_run0_eq

def box23068_12_gram133 : Tree 12 := .close 13 0x81a77194a1748753745375327132437173214321325021505310
private theorem box23068_12_gram133_checked : box23068_12_gram133.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram131_right = true :=
  Tree.checkToFrom_close_eq box23068_12_gram133_run (by decide +kernel)

def box23068_12_gram131 : Tree 12 := .split 32 0x4297719474b1b781b751719474b1b781b751719474b1b781b751719474b154b1b751b460719474b1b7517194a184875385b14061923191b061b081b5b753b051 0 5 (203220158040121) box23068_12_gram132 box23068_12_gram133
private theorem box23068_12_gram131_checked : box23068_12_gram131.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram127_right = true :=
  Tree.checkToFrom_split_eq box23068_12_gram131_run box23068_12_gram131_left_eq box23068_12_gram131_right_eq box23068_12_gram132_checked box23068_12_gram133_checked

def box23068_12_gram127 : Tree 12 := .split 22 0x75327132321021533210215332102153651032107453215361b0b960321061b5b732b3514351b25121505310 1 11 (104162153854611) box23068_12_gram128 box23068_12_gram131
private theorem box23068_12_gram127_checked : box23068_12_gram127.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram119_right = true :=
  Tree.checkToFrom_split_eq box23068_12_gram127_run box23068_12_gram127_left_eq box23068_12_gram127_right_eq box23068_12_gram128_checked box23068_12_gram131_checked

def box23068_12_gram119 : Tree 12 := .split 6 0x54b1b7814381b46081b5b051 0 5 (197849766151602) box23068_12_gram120 box23068_12_gram127
theorem box23068_12_gram119_checked : box23068_12_gram119.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram103_right = true :=
  Tree.checkToFrom_split_eq box23068_12_gram119_run box23068_12_gram119_left_eq box23068_12_gram119_right_eq box23068_12_gram120_checked box23068_12_gram127_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
