module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box16.Bounds

/-! # Gram checks for row 23860 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_16_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram5_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_16_gram33_run0 : Option (Grid 12) := box23860_16_gram33_run0Rows.map Grid.ofRows
private theorem box23860_16_gram33_run0_eq : (box23860_16_gram5_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_16_gram33_run0 := by decide +kernel

private theorem box23860_16_gram33_run : box23860_16_gram5_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_16_gram33_run0 :=
  box23860_16_gram33_run0_eq

private def box23860_16_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram33_run0 0 0 0 5 (186397842861899) false).map Grid.toRows)
private def box23860_16_gram33_left : Option (Grid 12) := box23860_16_gram33_leftRows.map Grid.ofRows
private theorem box23860_16_gram33_left_eq : splitChild? row23860Orientation.signs box23860_16_gram33_run0 0 0 0 5 (186397842861899) false = box23860_16_gram33_left := by decide +kernel

private def box23860_16_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram33_run0 0 0 0 5 (186397842861899) true).map Grid.toRows)
private def box23860_16_gram33_right : Option (Grid 12) := box23860_16_gram33_rightRows.map Grid.ofRows
private theorem box23860_16_gram33_right_eq : splitChild? row23860Orientation.signs box23860_16_gram33_run0 0 0 0 5 (186397842861899) true = box23860_16_gram33_right := by decide +kernel

private def box23860_16_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram33_left.bind (run row23860Orientation.signs 10 0x2130321021532130321060527032215065405310))).map Grid.toRows)
private def box23860_16_gram34_run0 : Option (Grid 12) := box23860_16_gram34_run0Rows.map Grid.ofRows
private theorem box23860_16_gram34_run0_eq : (box23860_16_gram33_left.bind (run row23860Orientation.signs 10 0x2130321021532130321060527032215065405310)) = box23860_16_gram34_run0 := by decide +kernel

private theorem box23860_16_gram34_run : box23860_16_gram33_left.bind (run row23860Orientation.signs 10 0x2130321021532130321060527032215065405310) = box23860_16_gram34_run0 :=
  box23860_16_gram34_run0_eq

private def box23860_16_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram34_run0 0 0 1 11 (102860330666751) false).map Grid.toRows)
private def box23860_16_gram34_left : Option (Grid 12) := box23860_16_gram34_leftRows.map Grid.ofRows
private theorem box23860_16_gram34_left_eq : splitChild? row23860Orientation.signs box23860_16_gram34_run0 0 0 1 11 (102860330666751) false = box23860_16_gram34_left := by decide +kernel

private def box23860_16_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram34_run0 0 0 1 11 (102860330666751) true).map Grid.toRows)
private def box23860_16_gram34_right : Option (Grid 12) := box23860_16_gram34_rightRows.map Grid.ofRows
private theorem box23860_16_gram34_right_eq : splitChild? row23860Orientation.signs box23860_16_gram34_run0 0 0 1 11 (102860330666751) true = box23860_16_gram34_right := by decide +kernel

private def box23860_16_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram34_left.bind (run row23860Orientation.signs 2 0x61b554b1))).map Grid.toRows)
private def box23860_16_gram35_run0 : Option (Grid 12) := box23860_16_gram35_run0Rows.map Grid.ofRows
private theorem box23860_16_gram35_run0_eq : (box23860_16_gram34_left.bind (run row23860Orientation.signs 2 0x61b554b1)) = box23860_16_gram35_run0 := by decide +kernel

private theorem box23860_16_gram35_run : box23860_16_gram34_left.bind (run row23860Orientation.signs 2 0x61b554b1) = box23860_16_gram35_run0 :=
  box23860_16_gram35_run0_eq

private def box23860_16_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram35_run0 0 0 0 5 (176132720119127) false).map Grid.toRows)
private def box23860_16_gram35_left : Option (Grid 12) := box23860_16_gram35_leftRows.map Grid.ofRows
private theorem box23860_16_gram35_left_eq : splitChild? row23860Orientation.signs box23860_16_gram35_run0 0 0 0 5 (176132720119127) false = box23860_16_gram35_left := by decide +kernel

private def box23860_16_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram35_run0 0 0 0 5 (176132720119127) true).map Grid.toRows)
private def box23860_16_gram35_right : Option (Grid 12) := box23860_16_gram35_rightRows.map Grid.ofRows
private theorem box23860_16_gram35_right_eq : splitChild? row23860Orientation.signs box23860_16_gram35_run0 0 0 0 5 (176132720119127) true = box23860_16_gram35_right := by decide +kernel

private def box23860_16_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram35_left.bind (run row23860Orientation.signs 32 0x94a797a497537532954074a994a795b6738597a497537532b960946095407420321095b67385425370536052753285b14251654194b064b061b0b960213032107385815360524351b051405121505310))).map Grid.toRows)
private def box23860_16_gram36_run0 : Option (Grid 12) := box23860_16_gram36_run0Rows.map Grid.ofRows
private theorem box23860_16_gram36_run0_eq : (box23860_16_gram35_left.bind (run row23860Orientation.signs 32 0x94a797a497537532954074a994a795b6738597a497537532b960946095407420321095b67385425370536052753285b14251654194b064b061b0b960213032107385815360524351b051405121505310)) = box23860_16_gram36_run0 := by decide +kernel

private def box23860_16_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram36_run0.bind (run row23860Orientation.signs 8 0x94a797a497537532954074a994a795b6))).map Grid.toRows)
private def box23860_16_gram36_run32 : Option (Grid 12) := box23860_16_gram36_run32Rows.map Grid.ofRows
private theorem box23860_16_gram36_run32_eq : (box23860_16_gram36_run0.bind (run row23860Orientation.signs 8 0x94a797a497537532954074a994a795b6)) = box23860_16_gram36_run32 := by decide +kernel

private theorem box23860_16_gram36_run : box23860_16_gram35_left.bind (run row23860Orientation.signs 40 0x94a797a497537532954074a994a795b6738597a497537532b960946095407420321095b67385425370536052753285b14251654194b064b061b0b960213032107385815360524351b051405121505310) = box23860_16_gram36_run32 :=
  run_from_eq row23860Orientation.signs 32 8 0x94a797a497537532954074a994a795b6738597a497537532b960946095407420321095b67385425370536052753285b14251654194b064b061b0b960213032107385815360524351b051405121505310 box23860_16_gram36_run0_eq (box23860_16_gram36_run32_eq)

def box23860_16_gram36 : Tree 12 := .close 40 0x94a797a497537532954074a994a795b6738597a497537532b960946095407420321095b67385425370536052753285b14251654194b064b061b0b960213032107385815360524351b051405121505310
private theorem box23860_16_gram36_checked : box23860_16_gram36.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram35_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram36_run (by decide +kernel)

private def box23860_16_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram35_right.bind (run row23860Orientation.signs 28 0x73857532738575328430738580b475328430738580b475328430a5b480b4a39494b061b0b96084303210738580b44351b051405121505310))).map Grid.toRows)
private def box23860_16_gram37_run0 : Option (Grid 12) := box23860_16_gram37_run0Rows.map Grid.ofRows
private theorem box23860_16_gram37_run0_eq : (box23860_16_gram35_right.bind (run row23860Orientation.signs 28 0x73857532738575328430738580b475328430738580b475328430a5b480b4a39494b061b0b96084303210738580b44351b051405121505310)) = box23860_16_gram37_run0 := by decide +kernel

private theorem box23860_16_gram37_run : box23860_16_gram35_right.bind (run row23860Orientation.signs 28 0x73857532738575328430738580b475328430738580b475328430a5b480b4a39494b061b0b96084303210738580b44351b051405121505310) = box23860_16_gram37_run0 :=
  box23860_16_gram37_run0_eq

private def box23860_16_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram37_run0 0 0 1 11 (97101095218989) false).map Grid.toRows)
private def box23860_16_gram37_left : Option (Grid 12) := box23860_16_gram37_leftRows.map Grid.ofRows
private theorem box23860_16_gram37_left_eq : splitChild? row23860Orientation.signs box23860_16_gram37_run0 0 0 1 11 (97101095218989) false = box23860_16_gram37_left := by decide +kernel

private def box23860_16_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram37_run0 0 0 1 11 (97101095218989) true).map Grid.toRows)
private def box23860_16_gram37_right : Option (Grid 12) := box23860_16_gram37_rightRows.map Grid.ofRows
private theorem box23860_16_gram37_right_eq : splitChild? row23860Orientation.signs box23860_16_gram37_run0 0 0 1 11 (97101095218989) true = box23860_16_gram37_right := by decide +kernel

private def box23860_16_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram37_left.bind (run row23860Orientation.signs 28 0x403143a9a375a543753294b032407385a375a3944253a543753285b14351405194b0b9608130738580b46052753285b165b184b154b1b051))).map Grid.toRows)
private def box23860_16_gram38_run0 : Option (Grid 12) := box23860_16_gram38_run0Rows.map Grid.ofRows
private theorem box23860_16_gram38_run0_eq : (box23860_16_gram37_left.bind (run row23860Orientation.signs 28 0x403143a9a375a543753294b032407385a375a3944253a543753285b14351405194b0b9608130738580b46052753285b165b184b154b1b051)) = box23860_16_gram38_run0 := by decide +kernel

private theorem box23860_16_gram38_run : box23860_16_gram37_left.bind (run row23860Orientation.signs 28 0x403143a9a375a543753294b032407385a375a3944253a543753285b14351405194b0b9608130738580b46052753285b165b184b154b1b051) = box23860_16_gram38_run0 :=
  box23860_16_gram38_run0_eq

def box23860_16_gram38 : Tree 12 := .close 28 0x403143a9a375a543753294b032407385a375a3944253a543753285b14351405194b0b9608130738580b46052753285b165b184b154b1b051
private theorem box23860_16_gram38_checked : box23860_16_gram38.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram37_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram38_run (by decide +kernel)

private def box23860_16_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram37_right.bind (run row23860Orientation.signs 22 0x43a9a375a543753294b032407385a394425375324351405194b0b96073856052753285b165b154b1b05161b0))).map Grid.toRows)
private def box23860_16_gram39_run0 : Option (Grid 12) := box23860_16_gram39_run0Rows.map Grid.ofRows
private theorem box23860_16_gram39_run0_eq : (box23860_16_gram37_right.bind (run row23860Orientation.signs 22 0x43a9a375a543753294b032407385a394425375324351405194b0b96073856052753285b165b154b1b05161b0)) = box23860_16_gram39_run0 := by decide +kernel

private theorem box23860_16_gram39_run : box23860_16_gram37_right.bind (run row23860Orientation.signs 22 0x43a9a375a543753294b032407385a394425375324351405194b0b96073856052753285b165b154b1b05161b0) = box23860_16_gram39_run0 :=
  box23860_16_gram39_run0_eq

def box23860_16_gram39 : Tree 12 := .close 22 0x43a9a375a543753294b032407385a394425375324351405194b0b96073856052753285b165b154b1b05161b0
private theorem box23860_16_gram39_checked : box23860_16_gram39.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram37_right = true :=
  Tree.checkToFrom_close_eq box23860_16_gram39_run (by decide +kernel)

def box23860_16_gram37 : Tree 12 := .split 28 0x73857532738575328430738580b475328430738580b475328430a5b480b4a39494b061b0b96084303210738580b44351b051405121505310 1 11 (97101095218989) box23860_16_gram38 box23860_16_gram39
private theorem box23860_16_gram37_checked : box23860_16_gram37.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram35_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram37_run box23860_16_gram37_left_eq box23860_16_gram37_right_eq box23860_16_gram38_checked box23860_16_gram39_checked

def box23860_16_gram35 : Tree 12 := .split 2 0x61b554b1 0 5 (176132720119127) box23860_16_gram36 box23860_16_gram37
private theorem box23860_16_gram35_checked : box23860_16_gram35.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram34_left = true :=
  Tree.checkToFrom_split_eq box23860_16_gram35_run box23860_16_gram35_left_eq box23860_16_gram35_right_eq box23860_16_gram36_checked box23860_16_gram37_checked

private def box23860_16_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram34_right.bind (run row23860Orientation.signs 29 0x73857532738575327385753295b673856052753264b061b0b9609460654073856052753265407385753264b0405161b5738554b1b05121303210))).map Grid.toRows)
private def box23860_16_gram40_run0 : Option (Grid 12) := box23860_16_gram40_run0Rows.map Grid.ofRows
private theorem box23860_16_gram40_run0_eq : (box23860_16_gram34_right.bind (run row23860Orientation.signs 29 0x73857532738575327385753295b673856052753264b061b0b9609460654073856052753265407385753264b0405161b5738554b1b05121303210)) = box23860_16_gram40_run0 := by decide +kernel

private theorem box23860_16_gram40_run : box23860_16_gram34_right.bind (run row23860Orientation.signs 29 0x73857532738575327385753295b673856052753264b061b0b9609460654073856052753265407385753264b0405161b5738554b1b05121303210) = box23860_16_gram40_run0 :=
  box23860_16_gram40_run0_eq

private def box23860_16_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram40_run0 0 0 0 5 (176132720119127) false).map Grid.toRows)
private def box23860_16_gram40_left : Option (Grid 12) := box23860_16_gram40_leftRows.map Grid.ofRows
private theorem box23860_16_gram40_left_eq : splitChild? row23860Orientation.signs box23860_16_gram40_run0 0 0 0 5 (176132720119127) false = box23860_16_gram40_left := by decide +kernel

private def box23860_16_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram40_run0 0 0 0 5 (176132720119127) true).map Grid.toRows)
private def box23860_16_gram40_right : Option (Grid 12) := box23860_16_gram40_rightRows.map Grid.ofRows
private theorem box23860_16_gram40_right_eq : splitChild? row23860Orientation.signs box23860_16_gram40_run0 0 0 0 5 (176132720119127) true = box23860_16_gram40_right := by decide +kernel

private def box23860_16_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram40_left.bind (run row23860Orientation.signs 32 0x3097739670969076738597a4975395439043635276427342634270426042753242517621432164b094604260213074207120321074a994a795b6738597a497536052753271324251654194b064b061b0b96095604260213074203210738595b37053605275324261b35143514251b051405132502150954065405310))).map Grid.toRows)
private def box23860_16_gram41_run0 : Option (Grid 12) := box23860_16_gram41_run0Rows.map Grid.ofRows
private theorem box23860_16_gram41_run0_eq : (box23860_16_gram40_left.bind (run row23860Orientation.signs 32 0x3097739670969076738597a4975395439043635276427342634270426042753242517621432164b094604260213074207120321074a994a795b6738597a497536052753271324251654194b064b061b0b96095604260213074203210738595b37053605275324261b35143514251b051405132502150954065405310)) = box23860_16_gram41_run0 := by decide +kernel

private def box23860_16_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram41_run0.bind (run row23860Orientation.signs 30 0x3097739670969076738597a4975395439043635276427342634270426042753242517621432164b094604260213074207120321074a994a795b67385))).map Grid.toRows)
private def box23860_16_gram41_run32 : Option (Grid 12) := box23860_16_gram41_run32Rows.map Grid.ofRows
private theorem box23860_16_gram41_run32_eq : (box23860_16_gram41_run0.bind (run row23860Orientation.signs 30 0x3097739670969076738597a4975395439043635276427342634270426042753242517621432164b094604260213074207120321074a994a795b67385)) = box23860_16_gram41_run32 := by decide +kernel

private theorem box23860_16_gram41_run : box23860_16_gram40_left.bind (run row23860Orientation.signs 62 0x3097739670969076738597a4975395439043635276427342634270426042753242517621432164b094604260213074207120321074a994a795b6738597a497536052753271324251654194b064b061b0b96095604260213074203210738595b37053605275324261b35143514251b051405132502150954065405310) = box23860_16_gram41_run32 :=
  run_from_eq row23860Orientation.signs 32 30 0x3097739670969076738597a4975395439043635276427342634270426042753242517621432164b094604260213074207120321074a994a795b6738597a497536052753271324251654194b064b061b0b96095604260213074203210738595b37053605275324261b35143514251b051405132502150954065405310 box23860_16_gram41_run0_eq (box23860_16_gram41_run32_eq)

def box23860_16_gram41 : Tree 12 := .close 62 0x3097739670969076738597a4975395439043635276427342634270426042753242517621432164b094604260213074207120321074a994a795b6738597a497536052753271324251654194b064b061b0b96095604260213074203210738595b37053605275324261b35143514251b051405132502150954065405310
private theorem box23860_16_gram41_checked : box23860_16_gram41.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram40_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram41_run (by decide +kernel)

private def box23860_16_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram40_right.bind (run row23860Orientation.signs 32 0x63a9a375a543a5327532a6406340a3b9a0b9a395a072ba4095b6a543a243a072a5b4a39495b37053a243a37294b064b0b9603210738542536052b3514351b0512150954065405310))).map Grid.toRows)
private def box23860_16_gram42_run0 : Option (Grid 12) := box23860_16_gram42_run0Rows.map Grid.ofRows
private theorem box23860_16_gram42_run0_eq : (box23860_16_gram40_right.bind (run row23860Orientation.signs 32 0x63a9a375a543a5327532a6406340a3b9a0b9a395a072ba4095b6a543a243a072a5b4a39495b37053a243a37294b064b0b9603210738542536052b3514351b0512150954065405310)) = box23860_16_gram42_run0 := by decide +kernel

private def box23860_16_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram42_run0.bind (run row23860Orientation.signs 4 0x63a9a375a543a532))).map Grid.toRows)
private def box23860_16_gram42_run32 : Option (Grid 12) := box23860_16_gram42_run32Rows.map Grid.ofRows
private theorem box23860_16_gram42_run32_eq : (box23860_16_gram42_run0.bind (run row23860Orientation.signs 4 0x63a9a375a543a532)) = box23860_16_gram42_run32 := by decide +kernel

private theorem box23860_16_gram42_run : box23860_16_gram40_right.bind (run row23860Orientation.signs 36 0x63a9a375a543a5327532a6406340a3b9a0b9a395a072ba4095b6a543a243a072a5b4a39495b37053a243a37294b064b0b9603210738542536052b3514351b0512150954065405310) = box23860_16_gram42_run32 :=
  run_from_eq row23860Orientation.signs 32 4 0x63a9a375a543a5327532a6406340a3b9a0b9a395a072ba4095b6a543a243a072a5b4a39495b37053a243a37294b064b0b9603210738542536052b3514351b0512150954065405310 box23860_16_gram42_run0_eq (box23860_16_gram42_run32_eq)

def box23860_16_gram42 : Tree 12 := .close 36 0x63a9a375a543a5327532a6406340a3b9a0b9a395a072ba4095b6a543a243a072a5b4a39495b37053a243a37294b064b0b9603210738542536052b3514351b0512150954065405310
private theorem box23860_16_gram42_checked : box23860_16_gram42.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram40_right = true :=
  Tree.checkToFrom_close_eq box23860_16_gram42_run (by decide +kernel)

def box23860_16_gram40 : Tree 12 := .split 29 0x73857532738575327385753295b673856052753264b061b0b9609460654073856052753265407385753264b0405161b5738554b1b05121303210 0 5 (176132720119127) box23860_16_gram41 box23860_16_gram42
private theorem box23860_16_gram40_checked : box23860_16_gram40.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram34_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram40_run box23860_16_gram40_left_eq box23860_16_gram40_right_eq box23860_16_gram41_checked box23860_16_gram42_checked

def box23860_16_gram34 : Tree 12 := .split 10 0x2130321021532130321060527032215065405310 1 11 (102860330666751) box23860_16_gram35 box23860_16_gram40
private theorem box23860_16_gram34_checked : box23860_16_gram34.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram33_left = true :=
  Tree.checkToFrom_split_eq box23860_16_gram34_run box23860_16_gram34_left_eq box23860_16_gram34_right_eq box23860_16_gram35_checked box23860_16_gram40_checked

private theorem box23860_16_gram43_run : box23860_16_gram33_right.bind (run row23860Orientation.signs 0 0x0) = box23860_16_gram33_right :=
  run_from_zero row23860Orientation.signs 0 box23860_16_gram33_right

private def box23860_16_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram33_right 0 0 1 11 (102860330666751) false).map Grid.toRows)
private def box23860_16_gram43_left : Option (Grid 12) := box23860_16_gram43_leftRows.map Grid.ofRows
private theorem box23860_16_gram43_left_eq : splitChild? row23860Orientation.signs box23860_16_gram33_right 0 0 1 11 (102860330666751) false = box23860_16_gram43_left := by decide +kernel

private def box23860_16_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram33_right 0 0 1 11 (102860330666751) true).map Grid.toRows)
private def box23860_16_gram43_right : Option (Grid 12) := box23860_16_gram43_rightRows.map Grid.ofRows
private theorem box23860_16_gram43_right_eq : splitChild? row23860Orientation.signs box23860_16_gram33_right 0 0 1 11 (102860330666751) true = box23860_16_gram43_right := by decide +kernel

private def box23860_16_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram43_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_16_gram44_run0 : Option (Grid 12) := box23860_16_gram44_run0Rows.map Grid.ofRows
private theorem box23860_16_gram44_run0_eq : (box23860_16_gram43_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_16_gram44_run0 := by decide +kernel

private theorem box23860_16_gram44_run : box23860_16_gram43_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_16_gram44_run0 :=
  box23860_16_gram44_run0_eq

private def box23860_16_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram44_run0 0 0 0 5 (196662965604670) false).map Grid.toRows)
private def box23860_16_gram44_left : Option (Grid 12) := box23860_16_gram44_leftRows.map Grid.ofRows
private theorem box23860_16_gram44_left_eq : splitChild? row23860Orientation.signs box23860_16_gram44_run0 0 0 0 5 (196662965604670) false = box23860_16_gram44_left := by decide +kernel

private def box23860_16_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram44_run0 0 0 0 5 (196662965604670) true).map Grid.toRows)
private def box23860_16_gram44_right : Option (Grid 12) := box23860_16_gram44_rightRows.map Grid.ofRows
private theorem box23860_16_gram44_right_eq : splitChild? row23860Orientation.signs box23860_16_gram44_run0 0 0 0 5 (196662965604670) true = box23860_16_gram44_right := by decide +kernel

private def box23860_16_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram44_left.bind (run row23860Orientation.signs 8 0xa541a143605243514051654095305310))).map Grid.toRows)
private def box23860_16_gram45_run0 : Option (Grid 12) := box23860_16_gram45_run0Rows.map Grid.ofRows
private theorem box23860_16_gram45_run0_eq : (box23860_16_gram44_left.bind (run row23860Orientation.signs 8 0xa541a143605243514051654095305310)) = box23860_16_gram45_run0 := by decide +kernel

private theorem box23860_16_gram45_run : box23860_16_gram44_left.bind (run row23860Orientation.signs 8 0xa541a143605243514051654095305310) = box23860_16_gram45_run0 :=
  box23860_16_gram45_run0_eq

private def box23860_16_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram45_run0 0 0 1 11 (97101095218989) false).map Grid.toRows)
private def box23860_16_gram45_left : Option (Grid 12) := box23860_16_gram45_leftRows.map Grid.ofRows
private theorem box23860_16_gram45_left_eq : splitChild? row23860Orientation.signs box23860_16_gram45_run0 0 0 1 11 (97101095218989) false = box23860_16_gram45_left := by decide +kernel

private def box23860_16_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram45_run0 0 0 1 11 (97101095218989) true).map Grid.toRows)
private def box23860_16_gram45_right : Option (Grid 12) := box23860_16_gram45_rightRows.map Grid.ofRows
private theorem box23860_16_gram45_right_eq : splitChild? row23860Orientation.signs box23860_16_gram45_run0 0 0 1 11 (97101095218989) true = box23860_16_gram45_right := by decide +kernel

private def box23860_16_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram45_left.bind (run row23860Orientation.signs 32 0xa06464a3a693a6436043a0724031a3b963a943a9a3b8a895a875a543a243753264b0ba90ba40a6406340a3957385a375a09498b3a543a043a0727532a3957385a5439543a2436042753294b032407385a39442537532703243514051953194b064b091b0b9603240b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_16_gram46_run0 : Option (Grid 12) := box23860_16_gram46_run0Rows.map Grid.ofRows
private theorem box23860_16_gram46_run0_eq : (box23860_16_gram45_left.bind (run row23860Orientation.signs 32 0xa06464a3a693a6436043a0724031a3b963a943a9a3b8a895a875a543a243753264b0ba90ba40a6406340a3957385a375a09498b3a543a043a0727532a3957385a5439543a2436042753294b032407385a39442537532703243514051953194b064b091b0b9603240b3107385425385b154b1b051)) = box23860_16_gram46_run0 := by decide +kernel

private def box23860_16_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram46_run0.bind (run row23860Orientation.signs 26 0xa06464a3a693a6436043a0724031a3b963a943a9a3b8a895a875a543a243753264b0ba90ba40a6406340a3957385a375a09498b3))).map Grid.toRows)
private def box23860_16_gram46_run32 : Option (Grid 12) := box23860_16_gram46_run32Rows.map Grid.ofRows
private theorem box23860_16_gram46_run32_eq : (box23860_16_gram46_run0.bind (run row23860Orientation.signs 26 0xa06464a3a693a6436043a0724031a3b963a943a9a3b8a895a875a543a243753264b0ba90ba40a6406340a3957385a375a09498b3)) = box23860_16_gram46_run32 := by decide +kernel

private theorem box23860_16_gram46_run : box23860_16_gram45_left.bind (run row23860Orientation.signs 58 0xa06464a3a693a6436043a0724031a3b963a943a9a3b8a895a875a543a243753264b0ba90ba40a6406340a3957385a375a09498b3a543a043a0727532a3957385a5439543a2436042753294b032407385a39442537532703243514051953194b064b091b0b9603240b3107385425385b154b1b051) = box23860_16_gram46_run32 :=
  run_from_eq row23860Orientation.signs 32 26 0xa06464a3a693a6436043a0724031a3b963a943a9a3b8a895a875a543a243753264b0ba90ba40a6406340a3957385a375a09498b3a543a043a0727532a3957385a5439543a2436042753294b032407385a39442537532703243514051953194b064b091b0b9603240b3107385425385b154b1b051 box23860_16_gram46_run0_eq (box23860_16_gram46_run32_eq)

def box23860_16_gram46 : Tree 12 := .close 58 0xa06464a3a693a6436043a0724031a3b963a943a9a3b8a895a875a543a243753264b0ba90ba40a6406340a3957385a375a09498b3a543a043a0727532a3957385a5439543a2436042753294b032407385a39442537532703243514051953194b064b091b0b9603240b3107385425385b154b1b051
private theorem box23860_16_gram46_checked : box23860_16_gram46.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram45_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram46_run (by decide +kernel)

private def box23860_16_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram45_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a5439543753294a0ba90ba403240a3957385a37598b34253a543a043a0727532a3957385a543a24375327032954194b032407385a394425343514051953194b091b0b96085b154b1b351b051))).map Grid.toRows)
private def box23860_16_gram47_run0 : Option (Grid 12) := box23860_16_gram47_run0Rows.map Grid.ofRows
private theorem box23860_16_gram47_run0_eq : (box23860_16_gram45_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a5439543753294a0ba90ba403240a3957385a37598b34253a543a043a0727532a3957385a543a24375327032954194b032407385a394425343514051953194b091b0b96085b154b1b351b051)) = box23860_16_gram47_run0 := by decide +kernel

private def box23860_16_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram47_run0.bind (run row23860Orientation.signs 10 0x43a9a3b8a895a875a5439543753294a0ba90ba40))).map Grid.toRows)
private def box23860_16_gram47_run32 : Option (Grid 12) := box23860_16_gram47_run32Rows.map Grid.ofRows
private theorem box23860_16_gram47_run32_eq : (box23860_16_gram47_run0.bind (run row23860Orientation.signs 10 0x43a9a3b8a895a875a5439543753294a0ba90ba40)) = box23860_16_gram47_run32 := by decide +kernel

private theorem box23860_16_gram47_run : box23860_16_gram45_right.bind (run row23860Orientation.signs 42 0x43a9a3b8a895a875a5439543753294a0ba90ba403240a3957385a37598b34253a543a043a0727532a3957385a543a24375327032954194b032407385a394425343514051953194b091b0b96085b154b1b351b051) = box23860_16_gram47_run32 :=
  run_from_eq row23860Orientation.signs 32 10 0x43a9a3b8a895a875a5439543753294a0ba90ba403240a3957385a37598b34253a543a043a0727532a3957385a543a24375327032954194b032407385a394425343514051953194b091b0b96085b154b1b351b051 box23860_16_gram47_run0_eq (box23860_16_gram47_run32_eq)

def box23860_16_gram47 : Tree 12 := .close 42 0x43a9a3b8a895a875a5439543753294a0ba90ba403240a3957385a37598b34253a543a043a0727532a3957385a543a24375327032954194b032407385a394425343514051953194b091b0b96085b154b1b351b051
private theorem box23860_16_gram47_checked : box23860_16_gram47.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram45_right = true :=
  Tree.checkToFrom_close_eq box23860_16_gram47_run (by decide +kernel)

def box23860_16_gram45 : Tree 12 := .split 8 0xa541a143605243514051654095305310 1 11 (97101095218989) box23860_16_gram46 box23860_16_gram47
private theorem box23860_16_gram45_checked : box23860_16_gram45.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram44_left = true :=
  Tree.checkToFrom_split_eq box23860_16_gram45_run box23860_16_gram45_left_eq box23860_16_gram45_right_eq box23860_16_gram46_checked box23860_16_gram47_checked

private def box23860_16_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram44_right.bind (run row23860Orientation.signs 17 0xa243a372321042532153a243a372a541321073854253a14343514051215095305310))).map Grid.toRows)
private def box23860_16_gram48_run0 : Option (Grid 12) := box23860_16_gram48_run0Rows.map Grid.ofRows
private theorem box23860_16_gram48_run0_eq : (box23860_16_gram44_right.bind (run row23860Orientation.signs 17 0xa243a372321042532153a243a372a541321073854253a14343514051215095305310)) = box23860_16_gram48_run0 := by decide +kernel

private theorem box23860_16_gram48_run : box23860_16_gram44_right.bind (run row23860Orientation.signs 17 0xa243a372321042532153a243a372a541321073854253a14343514051215095305310) = box23860_16_gram48_run0 :=
  box23860_16_gram48_run0_eq

private def box23860_16_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram48_run0 0 0 1 11 (97101095218989) false).map Grid.toRows)
private def box23860_16_gram48_left : Option (Grid 12) := box23860_16_gram48_leftRows.map Grid.ofRows
private theorem box23860_16_gram48_left_eq : splitChild? row23860Orientation.signs box23860_16_gram48_run0 0 0 1 11 (97101095218989) false = box23860_16_gram48_left := by decide +kernel

private def box23860_16_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram48_run0 0 0 1 11 (97101095218989) true).map Grid.toRows)
private def box23860_16_gram48_right : Option (Grid 12) := box23860_16_gram48_rightRows.map Grid.ofRows
private theorem box23860_16_gram48_right_eq : splitChild? row23860Orientation.signs box23860_16_gram48_run0 0 0 1 11 (97101095218989) true = box23860_16_gram48_right := by decide +kernel

private def box23860_16_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram48_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a54394b0b960ba40a395a375a094a5439543a043a07260427532703294b064b0b960a3954253a5439543a243904394b0b9603240a3957385a3944253a54395439043a372604243514051953194b091b0b9603240425385b154b1b351b051))).map Grid.toRows)
private def box23860_16_gram49_run0 : Option (Grid 12) := box23860_16_gram49_run0Rows.map Grid.ofRows
private theorem box23860_16_gram49_run0_eq : (box23860_16_gram48_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a54394b0b960ba40a395a375a094a5439543a043a07260427532703294b064b0b960a3954253a5439543a243904394b0b9603240a3957385a3944253a54395439043a372604243514051953194b091b0b9603240425385b154b1b351b051)) = box23860_16_gram49_run0 := by decide +kernel

private def box23860_16_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram49_run0.bind (run row23860Orientation.signs 20 0x43a9a3b8a895a87598b3a54394b0b960ba40a395a375a094a5439543a043a07260427532703294b0))).map Grid.toRows)
private def box23860_16_gram49_run32 : Option (Grid 12) := box23860_16_gram49_run32Rows.map Grid.ofRows
private theorem box23860_16_gram49_run32_eq : (box23860_16_gram49_run0.bind (run row23860Orientation.signs 20 0x43a9a3b8a895a87598b3a54394b0b960ba40a395a375a094a5439543a043a07260427532703294b0)) = box23860_16_gram49_run32 := by decide +kernel

private theorem box23860_16_gram49_run : box23860_16_gram48_left.bind (run row23860Orientation.signs 52 0x43a9a3b8a895a87598b3a54394b0b960ba40a395a375a094a5439543a043a07260427532703294b064b0b960a3954253a5439543a243904394b0b9603240a3957385a3944253a54395439043a372604243514051953194b091b0b9603240425385b154b1b351b051) = box23860_16_gram49_run32 :=
  run_from_eq row23860Orientation.signs 32 20 0x43a9a3b8a895a87598b3a54394b0b960ba40a395a375a094a5439543a043a07260427532703294b064b0b960a3954253a5439543a243904394b0b9603240a3957385a3944253a54395439043a372604243514051953194b091b0b9603240425385b154b1b351b051 box23860_16_gram49_run0_eq (box23860_16_gram49_run32_eq)

def box23860_16_gram49 : Tree 12 := .close 52 0x43a9a3b8a895a87598b3a54394b0b960ba40a395a375a094a5439543a043a07260427532703294b064b0b960a3954253a5439543a243904394b0b9603240a3957385a3944253a54395439043a372604243514051953194b091b0b9603240425385b154b1b351b051
private theorem box23860_16_gram49_checked : box23860_16_gram49.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram48_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram49_run (by decide +kernel)

private def box23860_16_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram48_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a543ba40a395a5439543a043a072703294b0a395a543a2433240a395a3944253a5439543a37243514051953194b091b0b96085b154b1b351b051))).map Grid.toRows)
private def box23860_16_gram50_run0 : Option (Grid 12) := box23860_16_gram50_run0Rows.map Grid.ofRows
private theorem box23860_16_gram50_run0_eq : (box23860_16_gram48_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a543ba40a395a5439543a043a072703294b0a395a543a2433240a395a3944253a5439543a37243514051953194b091b0b96085b154b1b351b051)) = box23860_16_gram50_run0 := by decide +kernel

private def box23860_16_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram50_run0.bind (run row23860Orientation.signs 2 0x43a9a3b8))).map Grid.toRows)
private def box23860_16_gram50_run32 : Option (Grid 12) := box23860_16_gram50_run32Rows.map Grid.ofRows
private theorem box23860_16_gram50_run32_eq : (box23860_16_gram50_run0.bind (run row23860Orientation.signs 2 0x43a9a3b8)) = box23860_16_gram50_run32 := by decide +kernel

private theorem box23860_16_gram50_run : box23860_16_gram48_right.bind (run row23860Orientation.signs 34 0x43a9a3b8a895a87598b3a543ba40a395a5439543a043a072703294b0a395a543a2433240a395a3944253a5439543a37243514051953194b091b0b96085b154b1b351b051) = box23860_16_gram50_run32 :=
  run_from_eq row23860Orientation.signs 32 2 0x43a9a3b8a895a87598b3a543ba40a395a5439543a043a072703294b0a395a543a2433240a395a3944253a5439543a37243514051953194b091b0b96085b154b1b351b051 box23860_16_gram50_run0_eq (box23860_16_gram50_run32_eq)

def box23860_16_gram50 : Tree 12 := .close 34 0x43a9a3b8a895a87598b3a543ba40a395a5439543a043a072703294b0a395a543a2433240a395a3944253a5439543a37243514051953194b091b0b96085b154b1b351b051
private theorem box23860_16_gram50_checked : box23860_16_gram50.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram48_right = true :=
  Tree.checkToFrom_close_eq box23860_16_gram50_run (by decide +kernel)

def box23860_16_gram48 : Tree 12 := .split 17 0xa243a372321042532153a243a372a541321073854253a14343514051215095305310 1 11 (97101095218989) box23860_16_gram49 box23860_16_gram50
private theorem box23860_16_gram48_checked : box23860_16_gram48.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram44_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram48_run box23860_16_gram48_left_eq box23860_16_gram48_right_eq box23860_16_gram49_checked box23860_16_gram50_checked

def box23860_16_gram44 : Tree 12 := .split 1 0x54b1 0 5 (196662965604670) box23860_16_gram45 box23860_16_gram48
private theorem box23860_16_gram44_checked : box23860_16_gram44.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram43_left = true :=
  Tree.checkToFrom_split_eq box23860_16_gram44_run box23860_16_gram44_left_eq box23860_16_gram44_right_eq box23860_16_gram45_checked box23860_16_gram48_checked

private def box23860_16_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram43_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_16_gram51_run0 : Option (Grid 12) := box23860_16_gram51_run0Rows.map Grid.ofRows
private theorem box23860_16_gram51_run0_eq : (box23860_16_gram43_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_16_gram51_run0 := by decide +kernel

private theorem box23860_16_gram51_run : box23860_16_gram43_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_16_gram51_run0 :=
  box23860_16_gram51_run0_eq

private def box23860_16_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram51_run0 0 0 0 5 (196662965604670) false).map Grid.toRows)
private def box23860_16_gram51_left : Option (Grid 12) := box23860_16_gram51_leftRows.map Grid.ofRows
private theorem box23860_16_gram51_left_eq : splitChild? row23860Orientation.signs box23860_16_gram51_run0 0 0 0 5 (196662965604670) false = box23860_16_gram51_left := by decide +kernel

private def box23860_16_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram51_run0 0 0 0 5 (196662965604670) true).map Grid.toRows)
private def box23860_16_gram51_right : Option (Grid 12) := box23860_16_gram51_rightRows.map Grid.ofRows
private theorem box23860_16_gram51_right_eq : splitChild? row23860Orientation.signs box23860_16_gram51_run0 0 0 0 5 (196662965604670) true = box23860_16_gram51_right := by decide +kernel

private def box23860_16_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram51_left.bind (run row23860Orientation.signs 32 0x63a9a3b8a875a853a543ba90ba40a640a3b9a072a3406340a240a0b9ba40a072a243a3944253705394b064b0b9603210738560527032b3514351b0514051215065405310))).map Grid.toRows)
private def box23860_16_gram52_run0 : Option (Grid 12) := box23860_16_gram52_run0Rows.map Grid.ofRows
private theorem box23860_16_gram52_run0_eq : (box23860_16_gram51_left.bind (run row23860Orientation.signs 32 0x63a9a3b8a875a853a543ba90ba40a640a3b9a072a3406340a240a0b9ba40a072a243a3944253705394b064b0b9603210738560527032b3514351b0514051215065405310)) = box23860_16_gram52_run0 := by decide +kernel

private def box23860_16_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram52_run0.bind (run row23860Orientation.signs 2 0x63a9a3b8))).map Grid.toRows)
private def box23860_16_gram52_run32 : Option (Grid 12) := box23860_16_gram52_run32Rows.map Grid.ofRows
private theorem box23860_16_gram52_run32_eq : (box23860_16_gram52_run0.bind (run row23860Orientation.signs 2 0x63a9a3b8)) = box23860_16_gram52_run32 := by decide +kernel

private theorem box23860_16_gram52_run : box23860_16_gram51_left.bind (run row23860Orientation.signs 34 0x63a9a3b8a875a853a543ba90ba40a640a3b9a072a3406340a240a0b9ba40a072a243a3944253705394b064b0b9603210738560527032b3514351b0514051215065405310) = box23860_16_gram52_run32 :=
  run_from_eq row23860Orientation.signs 32 2 0x63a9a3b8a875a853a543ba90ba40a640a3b9a072a3406340a240a0b9ba40a072a243a3944253705394b064b0b9603210738560527032b3514351b0514051215065405310 box23860_16_gram52_run0_eq (box23860_16_gram52_run32_eq)

def box23860_16_gram52 : Tree 12 := .close 34 0x63a9a3b8a875a853a543ba90ba40a640a3b9a072a3406340a240a0b9ba40a072a243a3944253705394b064b0b9603210738560527032b3514351b0514051215065405310
private theorem box23860_16_gram52_checked : box23860_16_gram52.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram51_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram52_run (by decide +kernel)

private def box23860_16_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram51_right.bind (run row23860Orientation.signs 18 0xa072a24370323210a39442532153a54194b0b960321073854351b0514051215095305310))).map Grid.toRows)
private def box23860_16_gram53_run0 : Option (Grid 12) := box23860_16_gram53_run0Rows.map Grid.ofRows
private theorem box23860_16_gram53_run0_eq : (box23860_16_gram51_right.bind (run row23860Orientation.signs 18 0xa072a24370323210a39442532153a54194b0b960321073854351b0514051215095305310)) = box23860_16_gram53_run0 := by decide +kernel

private theorem box23860_16_gram53_run : box23860_16_gram51_right.bind (run row23860Orientation.signs 18 0xa072a24370323210a39442532153a54194b0b960321073854351b0514051215095305310) = box23860_16_gram53_run0 :=
  box23860_16_gram53_run0_eq

private def box23860_16_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram53_run0 0 0 1 11 (108619566114512) false).map Grid.toRows)
private def box23860_16_gram53_left : Option (Grid 12) := box23860_16_gram53_leftRows.map Grid.ofRows
private theorem box23860_16_gram53_left_eq : splitChild? row23860Orientation.signs box23860_16_gram53_run0 0 0 1 11 (108619566114512) false = box23860_16_gram53_left := by decide +kernel

private def box23860_16_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram53_run0 0 0 1 11 (108619566114512) true).map Grid.toRows)
private def box23860_16_gram53_right : Option (Grid 12) := box23860_16_gram53_rightRows.map Grid.ofRows
private theorem box23860_16_gram53_right_eq : splitChild? row23860Orientation.signs box23860_16_gram53_run0 0 0 1 11 (108619566114512) true = box23860_16_gram53_right := by decide +kernel

private def box23860_16_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram53_left.bind (run row23860Orientation.signs 16 0x43a9a3b8a875a543a3b9a395a5434351954194b091b0b960ba4054b1b351b051))).map Grid.toRows)
private def box23860_16_gram54_run0 : Option (Grid 12) := box23860_16_gram54_run0Rows.map Grid.ofRows
private theorem box23860_16_gram54_run0_eq : (box23860_16_gram53_left.bind (run row23860Orientation.signs 16 0x43a9a3b8a875a543a3b9a395a5434351954194b091b0b960ba4054b1b351b051)) = box23860_16_gram54_run0 := by decide +kernel

private theorem box23860_16_gram54_run : box23860_16_gram53_left.bind (run row23860Orientation.signs 16 0x43a9a3b8a875a543a3b9a395a5434351954194b091b0b960ba4054b1b351b051) = box23860_16_gram54_run0 :=
  box23860_16_gram54_run0_eq

def box23860_16_gram54 : Tree 12 := .close 16 0x43a9a3b8a875a543a3b9a395a5434351954194b091b0b960ba4054b1b351b051
private theorem box23860_16_gram54_checked : box23860_16_gram54.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram53_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram54_run (by decide +kernel)

private def box23860_16_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram53_right.bind (run row23860Orientation.signs 19 0x43a9a3b8a875a543a53294b0a3b9a395a394a54343514051954191b0b960ba4054b1b351b051))).map Grid.toRows)
private def box23860_16_gram55_run0 : Option (Grid 12) := box23860_16_gram55_run0Rows.map Grid.ofRows
private theorem box23860_16_gram55_run0_eq : (box23860_16_gram53_right.bind (run row23860Orientation.signs 19 0x43a9a3b8a875a543a53294b0a3b9a395a394a54343514051954191b0b960ba4054b1b351b051)) = box23860_16_gram55_run0 := by decide +kernel

private theorem box23860_16_gram55_run : box23860_16_gram53_right.bind (run row23860Orientation.signs 19 0x43a9a3b8a875a543a53294b0a3b9a395a394a54343514051954191b0b960ba4054b1b351b051) = box23860_16_gram55_run0 :=
  box23860_16_gram55_run0_eq

def box23860_16_gram55 : Tree 12 := .close 19 0x43a9a3b8a875a543a53294b0a3b9a395a394a54343514051954191b0b960ba4054b1b351b051
private theorem box23860_16_gram55_checked : box23860_16_gram55.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram53_right = true :=
  Tree.checkToFrom_close_eq box23860_16_gram55_run (by decide +kernel)

def box23860_16_gram53 : Tree 12 := .split 18 0xa072a24370323210a39442532153a54194b0b960321073854351b0514051215095305310 1 11 (108619566114512) box23860_16_gram54 box23860_16_gram55
private theorem box23860_16_gram53_checked : box23860_16_gram53.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram51_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram53_run box23860_16_gram53_left_eq box23860_16_gram53_right_eq box23860_16_gram54_checked box23860_16_gram55_checked

def box23860_16_gram51 : Tree 12 := .split 1 0x54b1 0 5 (196662965604670) box23860_16_gram52 box23860_16_gram53
private theorem box23860_16_gram51_checked : box23860_16_gram51.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram43_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram51_run box23860_16_gram51_left_eq box23860_16_gram51_right_eq box23860_16_gram52_checked box23860_16_gram53_checked

def box23860_16_gram43 : Tree 12 := .split 0 0x0 1 11 (102860330666751) box23860_16_gram44 box23860_16_gram51
private theorem box23860_16_gram43_checked : box23860_16_gram43.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram33_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram43_run box23860_16_gram43_left_eq box23860_16_gram43_right_eq box23860_16_gram44_checked box23860_16_gram51_checked

def box23860_16_gram33 : Tree 12 := .split 1 0x54b1 0 5 (186397842861899) box23860_16_gram34 box23860_16_gram43
theorem box23860_16_gram33_checked : box23860_16_gram33.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram33_run box23860_16_gram33_left_eq box23860_16_gram33_right_eq box23860_16_gram34_checked box23860_16_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
