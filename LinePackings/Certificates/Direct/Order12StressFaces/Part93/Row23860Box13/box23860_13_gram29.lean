module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box13.Bounds

/-! # Gram checks for row 23860 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram7_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_13_gram29_run0 : Option (Grid 12) := box23860_13_gram29_run0Rows.map Grid.ofRows
private theorem box23860_13_gram29_run0_eq : (box23860_13_gram7_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_13_gram29_run0 := by decide +kernel

private theorem box23860_13_gram29_run : box23860_13_gram7_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_13_gram29_run0 :=
  box23860_13_gram29_run0_eq

private def box23860_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram29_run0 0 0 0 5 (185811711999163) false).map Grid.toRows)
private def box23860_13_gram29_left : Option (Grid 12) := box23860_13_gram29_leftRows.map Grid.ofRows
private theorem box23860_13_gram29_left_eq : splitChild? row23860Orientation.signs box23860_13_gram29_run0 0 0 0 5 (185811711999163) false = box23860_13_gram29_left := by decide +kernel

private def box23860_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram29_run0 0 0 0 5 (185811711999163) true).map Grid.toRows)
private def box23860_13_gram29_right : Option (Grid 12) := box23860_13_gram29_rightRows.map Grid.ofRows
private theorem box23860_13_gram29_right_eq : splitChild? row23860Orientation.signs box23860_13_gram29_run0 0 0 0 5 (185811711999163) true = box23860_13_gram29_right := by decide +kernel

private def box23860_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram29_left.bind (run row23860Orientation.signs 5 0x60527032215065405310))).map Grid.toRows)
private def box23860_13_gram30_run0 : Option (Grid 12) := box23860_13_gram30_run0Rows.map Grid.ofRows
private theorem box23860_13_gram30_run0_eq : (box23860_13_gram29_left.bind (run row23860Orientation.signs 5 0x60527032215065405310)) = box23860_13_gram30_run0 := by decide +kernel

private theorem box23860_13_gram30_run : box23860_13_gram29_left.bind (run row23860Orientation.signs 5 0x60527032215065405310) = box23860_13_gram30_run0 :=
  box23860_13_gram30_run0_eq

private def box23860_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram30_run0 0 0 1 11 (101878972027678) false).map Grid.toRows)
private def box23860_13_gram30_left : Option (Grid 12) := box23860_13_gram30_leftRows.map Grid.ofRows
private theorem box23860_13_gram30_left_eq : splitChild? row23860Orientation.signs box23860_13_gram30_run0 0 0 1 11 (101878972027678) false = box23860_13_gram30_left := by decide +kernel

private def box23860_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram30_run0 0 0 1 11 (101878972027678) true).map Grid.toRows)
private def box23860_13_gram30_right : Option (Grid 12) := box23860_13_gram30_rightRows.map Grid.ofRows
private theorem box23860_13_gram30_right_eq : splitChild? row23860Orientation.signs box23860_13_gram30_run0 0 0 1 11 (101878972027678) true = box23860_13_gram30_right := by decide +kernel

private def box23860_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram30_left.bind (run row23860Orientation.signs 13 0x738575327385753273857532738595b6b96061b554b1b0513210))).map Grid.toRows)
private def box23860_13_gram31_run0 : Option (Grid 12) := box23860_13_gram31_run0Rows.map Grid.ofRows
private theorem box23860_13_gram31_run0_eq : (box23860_13_gram30_left.bind (run row23860Orientation.signs 13 0x738575327385753273857532738595b6b96061b554b1b0513210)) = box23860_13_gram31_run0 := by decide +kernel

private theorem box23860_13_gram31_run : box23860_13_gram30_left.bind (run row23860Orientation.signs 13 0x738575327385753273857532738595b6b96061b554b1b0513210) = box23860_13_gram31_run0 :=
  box23860_13_gram31_run0_eq

private def box23860_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram31_run0 0 0 0 5 (175530600755223) false).map Grid.toRows)
private def box23860_13_gram31_left : Option (Grid 12) := box23860_13_gram31_leftRows.map Grid.ofRows
private theorem box23860_13_gram31_left_eq : splitChild? row23860Orientation.signs box23860_13_gram31_run0 0 0 0 5 (175530600755223) false = box23860_13_gram31_left := by decide +kernel

private def box23860_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram31_run0 0 0 0 5 (175530600755223) true).map Grid.toRows)
private def box23860_13_gram31_right : Option (Grid 12) := box23860_13_gram31_rightRows.map Grid.ofRows
private theorem box23860_13_gram31_right_eq : splitChild? row23860Orientation.signs box23860_13_gram31_run0 0 0 0 5 (175530600755223) true = box23860_13_gram31_right := by decide +kernel

private def box23860_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram31_left.bind (run row23860Orientation.signs 32 0x207470644273764273427032742074a994a7738597a497534253753285b14251762194b064b061b0b96095606540213074207120321073854253815371537053605275324351b05140513250215095305310))).map Grid.toRows)
private def box23860_13_gram32_run0 : Option (Grid 12) := box23860_13_gram32_run0Rows.map Grid.ofRows
private theorem box23860_13_gram32_run0_eq : (box23860_13_gram31_left.bind (run row23860Orientation.signs 32 0x207470644273764273427032742074a994a7738597a497534253753285b14251762194b064b061b0b96095606540213074207120321073854253815371537053605275324351b05140513250215095305310)) = box23860_13_gram32_run0 := by decide +kernel

private def box23860_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram32_run0.bind (run row23860Orientation.signs 9 0x207470644273764273427032742074a994a7))).map Grid.toRows)
private def box23860_13_gram32_run32 : Option (Grid 12) := box23860_13_gram32_run32Rows.map Grid.ofRows
private theorem box23860_13_gram32_run32_eq : (box23860_13_gram32_run0.bind (run row23860Orientation.signs 9 0x207470644273764273427032742074a994a7)) = box23860_13_gram32_run32 := by decide +kernel

private theorem box23860_13_gram32_run : box23860_13_gram31_left.bind (run row23860Orientation.signs 41 0x207470644273764273427032742074a994a7738597a497534253753285b14251762194b064b061b0b96095606540213074207120321073854253815371537053605275324351b05140513250215095305310) = box23860_13_gram32_run32 :=
  run_from_eq row23860Orientation.signs 32 9 0x207470644273764273427032742074a994a7738597a497534253753285b14251762194b064b061b0b96095606540213074207120321073854253815371537053605275324351b05140513250215095305310 box23860_13_gram32_run0_eq (box23860_13_gram32_run32_eq)

def box23860_13_gram32 : Tree 12 := .close 41 0x207470644273764273427032742074a994a7738597a497534253753285b14251762194b064b061b0b96095606540213074207120321073854253815371537053605275324351b05140513250215095305310
private theorem box23860_13_gram32_checked : box23860_13_gram32.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box23860_13_gram32_run (by decide +kernel)

private def box23860_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram31_right.bind (run row23860Orientation.signs 32 0x537475a3a573a543a3727342a532a240a3b9a0b974a994a77385a37597a4a3949753a543a0727532ba40954074a994a7738597a497537053a072753274a9738597a49753a2437532742095b67385a5b4a394ba644253753294b064b0b9603210738570537532b3514351b05140513250215095305310))).map Grid.toRows)
private def box23860_13_gram33_run0 : Option (Grid 12) := box23860_13_gram33_run0Rows.map Grid.ofRows
private theorem box23860_13_gram33_run0_eq : (box23860_13_gram31_right.bind (run row23860Orientation.signs 32 0x537475a3a573a543a3727342a532a240a3b9a0b974a994a77385a37597a4a3949753a543a0727532ba40954074a994a7738597a497537053a072753274a9738597a49753a2437532742095b67385a5b4a394ba644253753294b064b0b9603210738570537532b3514351b05140513250215095305310)) = box23860_13_gram33_run0 := by decide +kernel

private def box23860_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram33_run0.bind (run row23860Orientation.signs 27 0x537475a3a573a543a3727342a532a240a3b9a0b974a994a77385a37597a4a3949753a543a0727532ba40954074a994a7738597a49753))).map Grid.toRows)
private def box23860_13_gram33_run32 : Option (Grid 12) := box23860_13_gram33_run32Rows.map Grid.ofRows
private theorem box23860_13_gram33_run32_eq : (box23860_13_gram33_run0.bind (run row23860Orientation.signs 27 0x537475a3a573a543a3727342a532a240a3b9a0b974a994a77385a37597a4a3949753a543a0727532ba40954074a994a7738597a49753)) = box23860_13_gram33_run32 := by decide +kernel

private theorem box23860_13_gram33_run : box23860_13_gram31_right.bind (run row23860Orientation.signs 59 0x537475a3a573a543a3727342a532a240a3b9a0b974a994a77385a37597a4a3949753a543a0727532ba40954074a994a7738597a497537053a072753274a9738597a49753a2437532742095b67385a5b4a394ba644253753294b064b0b9603210738570537532b3514351b05140513250215095305310) = box23860_13_gram33_run32 :=
  run_from_eq row23860Orientation.signs 32 27 0x537475a3a573a543a3727342a532a240a3b9a0b974a994a77385a37597a4a3949753a543a0727532ba40954074a994a7738597a497537053a072753274a9738597a49753a2437532742095b67385a5b4a394ba644253753294b064b0b9603210738570537532b3514351b05140513250215095305310 box23860_13_gram33_run0_eq (box23860_13_gram33_run32_eq)

def box23860_13_gram33 : Tree 12 := .close 59 0x537475a3a573a543a3727342a532a240a3b9a0b974a994a77385a37597a4a3949753a543a0727532ba40954074a994a7738597a497537053a072753274a9738597a49753a2437532742095b67385a5b4a394ba644253753294b064b0b9603210738570537532b3514351b05140513250215095305310
private theorem box23860_13_gram33_checked : box23860_13_gram33.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box23860_13_gram33_run (by decide +kernel)

def box23860_13_gram31 : Tree 12 := .split 13 0x738575327385753273857532738595b6b96061b554b1b0513210 0 5 (175530600755223) box23860_13_gram32 box23860_13_gram33
private theorem box23860_13_gram31_checked : box23860_13_gram31.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box23860_13_gram31_run box23860_13_gram31_left_eq box23860_13_gram31_right_eq box23860_13_gram32_checked box23860_13_gram33_checked

private def box23860_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram30_right.bind (run row23860Orientation.signs 32 0x95b6738597a4753261b0b960946042607420738570536052753264b0426065407385605275326540738575327385ba64753264b0738575324251405161b5738554b1b0513210))).map Grid.toRows)
private def box23860_13_gram34_run0 : Option (Grid 12) := box23860_13_gram34_run0Rows.map Grid.ofRows
private theorem box23860_13_gram34_run0_eq : (box23860_13_gram30_right.bind (run row23860Orientation.signs 32 0x95b6738597a4753261b0b960946042607420738570536052753264b0426065407385605275326540738575327385ba64753264b0738575324251405161b5738554b1b0513210)) = box23860_13_gram34_run0 := by decide +kernel

private def box23860_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram34_run0.bind (run row23860Orientation.signs 3 0x95b6738597a4))).map Grid.toRows)
private def box23860_13_gram34_run32 : Option (Grid 12) := box23860_13_gram34_run32Rows.map Grid.ofRows
private theorem box23860_13_gram34_run32_eq : (box23860_13_gram34_run0.bind (run row23860Orientation.signs 3 0x95b6738597a4)) = box23860_13_gram34_run32 := by decide +kernel

private theorem box23860_13_gram34_run : box23860_13_gram30_right.bind (run row23860Orientation.signs 35 0x95b6738597a4753261b0b960946042607420738570536052753264b0426065407385605275326540738575327385ba64753264b0738575324251405161b5738554b1b0513210) = box23860_13_gram34_run32 :=
  run_from_eq row23860Orientation.signs 32 3 0x95b6738597a4753261b0b960946042607420738570536052753264b0426065407385605275326540738575327385ba64753264b0738575324251405161b5738554b1b0513210 box23860_13_gram34_run0_eq (box23860_13_gram34_run32_eq)

private def box23860_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram34_run32 0 0 0 5 (175530600755223) false).map Grid.toRows)
private def box23860_13_gram34_left : Option (Grid 12) := box23860_13_gram34_leftRows.map Grid.ofRows
private theorem box23860_13_gram34_left_eq : splitChild? row23860Orientation.signs box23860_13_gram34_run32 0 0 0 5 (175530600755223) false = box23860_13_gram34_left := by decide +kernel

private def box23860_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram34_run32 0 0 0 5 (175530600755223) true).map Grid.toRows)
private def box23860_13_gram34_right : Option (Grid 12) := box23860_13_gram34_rightRows.map Grid.ofRows
private theorem box23860_13_gram34_right_eq : splitChild? row23860Orientation.signs box23860_13_gram34_run32 0 0 0 5 (175530600755223) true = box23860_13_gram34_right := by decide +kernel

private def box23860_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram34_left.bind (run row23860Orientation.signs 25 0x94a797a49753753294b0b96095607420321074a9738595b39753605275324261b3514251b051405195602150954065405310))).map Grid.toRows)
private def box23860_13_gram35_run0 : Option (Grid 12) := box23860_13_gram35_run0Rows.map Grid.ofRows
private theorem box23860_13_gram35_run0_eq : (box23860_13_gram34_left.bind (run row23860Orientation.signs 25 0x94a797a49753753294b0b96095607420321074a9738595b39753605275324261b3514251b051405195602150954065405310)) = box23860_13_gram35_run0 := by decide +kernel

private theorem box23860_13_gram35_run : box23860_13_gram34_left.bind (run row23860Orientation.signs 25 0x94a797a49753753294b0b96095607420321074a9738595b39753605275324261b3514251b051405195602150954065405310) = box23860_13_gram35_run0 :=
  box23860_13_gram35_run0_eq

def box23860_13_gram35 : Tree 12 := .close 25 0x94a797a49753753294b0b96095607420321074a9738595b39753605275324261b3514251b051405195602150954065405310
private theorem box23860_13_gram35_checked : box23860_13_gram35.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box23860_13_gram35_run (by decide +kernel)

private def box23860_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram34_right.bind (run row23860Orientation.signs 32 0x743243515431423174a943a994a77385a37597a49753a543753294604260742074a994a795b67385a37597a4a39495b397534253a54360527532654194b064b061b0b9604260742032107385a5b4a39495b3425360527532b3514351b051405132502150954065405310))).map Grid.toRows)
private def box23860_13_gram36_run0 : Option (Grid 12) := box23860_13_gram36_run0Rows.map Grid.ofRows
private theorem box23860_13_gram36_run0_eq : (box23860_13_gram34_right.bind (run row23860Orientation.signs 32 0x743243515431423174a943a994a77385a37597a49753a543753294604260742074a994a795b67385a37597a4a39495b397534253a54360527532654194b064b061b0b9604260742032107385a5b4a39495b3425360527532b3514351b051405132502150954065405310)) = box23860_13_gram36_run0 := by decide +kernel

private def box23860_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram36_run0.bind (run row23860Orientation.signs 21 0x743243515431423174a943a994a77385a37597a49753a543753294604260742074a994a795b67385a375))).map Grid.toRows)
private def box23860_13_gram36_run32 : Option (Grid 12) := box23860_13_gram36_run32Rows.map Grid.ofRows
private theorem box23860_13_gram36_run32_eq : (box23860_13_gram36_run0.bind (run row23860Orientation.signs 21 0x743243515431423174a943a994a77385a37597a49753a543753294604260742074a994a795b67385a375)) = box23860_13_gram36_run32 := by decide +kernel

private theorem box23860_13_gram36_run : box23860_13_gram34_right.bind (run row23860Orientation.signs 53 0x743243515431423174a943a994a77385a37597a49753a543753294604260742074a994a795b67385a37597a4a39495b397534253a54360527532654194b064b061b0b9604260742032107385a5b4a39495b3425360527532b3514351b051405132502150954065405310) = box23860_13_gram36_run32 :=
  run_from_eq row23860Orientation.signs 32 21 0x743243515431423174a943a994a77385a37597a49753a543753294604260742074a994a795b67385a37597a4a39495b397534253a54360527532654194b064b061b0b9604260742032107385a5b4a39495b3425360527532b3514351b051405132502150954065405310 box23860_13_gram36_run0_eq (box23860_13_gram36_run32_eq)

def box23860_13_gram36 : Tree 12 := .close 53 0x743243515431423174a943a994a77385a37597a49753a543753294604260742074a994a795b67385a37597a4a39495b397534253a54360527532654194b064b061b0b9604260742032107385a5b4a39495b3425360527532b3514351b051405132502150954065405310
private theorem box23860_13_gram36_checked : box23860_13_gram36.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box23860_13_gram36_run (by decide +kernel)

def box23860_13_gram34 : Tree 12 := .split 35 0x95b6738597a4753261b0b960946042607420738570536052753264b0426065407385605275326540738575327385ba64753264b0738575324251405161b5738554b1b0513210 0 5 (175530600755223) box23860_13_gram35 box23860_13_gram36
private theorem box23860_13_gram34_checked : box23860_13_gram34.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box23860_13_gram34_run box23860_13_gram34_left_eq box23860_13_gram34_right_eq box23860_13_gram35_checked box23860_13_gram36_checked

def box23860_13_gram30 : Tree 12 := .split 5 0x60527032215065405310 1 11 (101878972027678) box23860_13_gram31 box23860_13_gram34
private theorem box23860_13_gram30_checked : box23860_13_gram30.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box23860_13_gram30_run box23860_13_gram30_left_eq box23860_13_gram30_right_eq box23860_13_gram31_checked box23860_13_gram34_checked

private theorem box23860_13_gram37_run : box23860_13_gram29_right.bind (run row23860Orientation.signs 0 0x0) = box23860_13_gram29_right :=
  run_from_zero row23860Orientation.signs 0 box23860_13_gram29_right

private def box23860_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram29_right 0 0 1 11 (101878972027678) false).map Grid.toRows)
private def box23860_13_gram37_left : Option (Grid 12) := box23860_13_gram37_leftRows.map Grid.ofRows
private theorem box23860_13_gram37_left_eq : splitChild? row23860Orientation.signs box23860_13_gram29_right 0 0 1 11 (101878972027678) false = box23860_13_gram37_left := by decide +kernel

private def box23860_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram29_right 0 0 1 11 (101878972027678) true).map Grid.toRows)
private def box23860_13_gram37_right : Option (Grid 12) := box23860_13_gram37_rightRows.map Grid.ofRows
private theorem box23860_13_gram37_right_eq : splitChild? row23860Orientation.signs box23860_13_gram29_right 0 0 1 11 (101878972027678) true = box23860_13_gram37_right := by decide +kernel

private def box23860_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram37_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_13_gram38_run0 : Option (Grid 12) := box23860_13_gram38_run0Rows.map Grid.ofRows
private theorem box23860_13_gram38_run0_eq : (box23860_13_gram37_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_13_gram38_run0 := by decide +kernel

private theorem box23860_13_gram38_run : box23860_13_gram37_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_13_gram38_run0 :=
  box23860_13_gram38_run0_eq

private def box23860_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram38_run0 0 0 0 5 (196092823243103) false).map Grid.toRows)
private def box23860_13_gram38_left : Option (Grid 12) := box23860_13_gram38_leftRows.map Grid.ofRows
private theorem box23860_13_gram38_left_eq : splitChild? row23860Orientation.signs box23860_13_gram38_run0 0 0 0 5 (196092823243103) false = box23860_13_gram38_left := by decide +kernel

private def box23860_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram38_run0 0 0 0 5 (196092823243103) true).map Grid.toRows)
private def box23860_13_gram38_right : Option (Grid 12) := box23860_13_gram38_rightRows.map Grid.ofRows
private theorem box23860_13_gram38_right_eq : splitChild? row23860Orientation.signs box23860_13_gram38_run0 0 0 0 5 (196092823243103) true = box23860_13_gram38_right := by decide +kernel

private def box23860_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram38_left.bind (run row23860Orientation.signs 32 0x7385705375327385753273857532738575327385a2437532a5417385a394753294b0b960321073854253a143605270324351b051405132502150654095305310))).map Grid.toRows)
private def box23860_13_gram39_run0 : Option (Grid 12) := box23860_13_gram39_run0Rows.map Grid.ofRows
private theorem box23860_13_gram39_run0_eq : (box23860_13_gram38_left.bind (run row23860Orientation.signs 32 0x7385705375327385753273857532738575327385a2437532a5417385a394753294b0b960321073854253a143605270324351b051405132502150654095305310)) = box23860_13_gram39_run0 := by decide +kernel

private theorem box23860_13_gram39_run : box23860_13_gram38_left.bind (run row23860Orientation.signs 32 0x7385705375327385753273857532738575327385a2437532a5417385a394753294b0b960321073854253a143605270324351b051405132502150654095305310) = box23860_13_gram39_run0 :=
  box23860_13_gram39_run0_eq

private def box23860_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram39_run0 0 0 1 11 (96073696335491) false).map Grid.toRows)
private def box23860_13_gram39_left : Option (Grid 12) := box23860_13_gram39_leftRows.map Grid.ofRows
private theorem box23860_13_gram39_left_eq : splitChild? row23860Orientation.signs box23860_13_gram39_run0 0 0 1 11 (96073696335491) false = box23860_13_gram39_left := by decide +kernel

private def box23860_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram39_run0 0 0 1 11 (96073696335491) true).map Grid.toRows)
private def box23860_13_gram39_right : Option (Grid 12) := box23860_13_gram39_rightRows.map Grid.ofRows
private theorem box23860_13_gram39_right_eq : splitChild? row23860Orientation.signs box23860_13_gram39_run0 0 0 1 11 (96073696335491) true = box23860_13_gram39_right := by decide +kernel

private def box23860_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram39_left.bind (run row23860Orientation.signs 31 0x94a797a49753954373427532743294b0324074a994a7738597a4975342539543753243514051953194b091b0b9603240742073854253753285b154b1b051))).map Grid.toRows)
private def box23860_13_gram40_run0 : Option (Grid 12) := box23860_13_gram40_run0Rows.map Grid.ofRows
private theorem box23860_13_gram40_run0_eq : (box23860_13_gram39_left.bind (run row23860Orientation.signs 31 0x94a797a49753954373427532743294b0324074a994a7738597a4975342539543753243514051953194b091b0b9603240742073854253753285b154b1b051)) = box23860_13_gram40_run0 := by decide +kernel

private theorem box23860_13_gram40_run : box23860_13_gram39_left.bind (run row23860Orientation.signs 31 0x94a797a49753954373427532743294b0324074a994a7738597a4975342539543753243514051953194b091b0b9603240742073854253753285b154b1b051) = box23860_13_gram40_run0 :=
  box23860_13_gram40_run0_eq

def box23860_13_gram40 : Tree 12 := .close 31 0x94a797a49753954373427532743294b0324074a994a7738597a4975342539543753243514051953194b091b0b9603240742073854253753285b154b1b051
private theorem box23860_13_gram40_checked : box23860_13_gram40.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box23860_13_gram40_run (by decide +kernel)

private def box23860_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram39_right.bind (run row23860Orientation.signs 29 0x5397958797a573a598b39753a543a53275323240a3b9a3957385a5437532435140519541953194b091b0b960ba40b3107385a07285b154b1b051))).map Grid.toRows)
private def box23860_13_gram41_run0 : Option (Grid 12) := box23860_13_gram41_run0Rows.map Grid.ofRows
private theorem box23860_13_gram41_run0_eq : (box23860_13_gram39_right.bind (run row23860Orientation.signs 29 0x5397958797a573a598b39753a543a53275323240a3b9a3957385a5437532435140519541953194b091b0b960ba40b3107385a07285b154b1b051)) = box23860_13_gram41_run0 := by decide +kernel

private theorem box23860_13_gram41_run : box23860_13_gram39_right.bind (run row23860Orientation.signs 29 0x5397958797a573a598b39753a543a53275323240a3b9a3957385a5437532435140519541953194b091b0b960ba40b3107385a07285b154b1b051) = box23860_13_gram41_run0 :=
  box23860_13_gram41_run0_eq

def box23860_13_gram41 : Tree 12 := .close 29 0x5397958797a573a598b39753a543a53275323240a3b9a3957385a5437532435140519541953194b091b0b960ba40b3107385a07285b154b1b051
private theorem box23860_13_gram41_checked : box23860_13_gram41.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box23860_13_gram41_run (by decide +kernel)

def box23860_13_gram39 : Tree 12 := .split 32 0x7385705375327385753273857532738575327385a2437532a5417385a394753294b0b960321073854253a143605270324351b051405132502150654095305310 1 11 (96073696335491) box23860_13_gram40 box23860_13_gram41
private theorem box23860_13_gram39_checked : box23860_13_gram39.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box23860_13_gram39_run box23860_13_gram39_left_eq box23860_13_gram39_right_eq box23860_13_gram40_checked box23860_13_gram41_checked

private def box23860_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram38_right.bind (run row23860Orientation.signs 19 0x32102153a243a3944253a541953194b091b0b96032404253a1434351b0514051215095305310))).map Grid.toRows)
private def box23860_13_gram42_run0 : Option (Grid 12) := box23860_13_gram42_run0Rows.map Grid.ofRows
private theorem box23860_13_gram42_run0_eq : (box23860_13_gram38_right.bind (run row23860Orientation.signs 19 0x32102153a243a3944253a541953194b091b0b96032404253a1434351b0514051215095305310)) = box23860_13_gram42_run0 := by decide +kernel

private theorem box23860_13_gram42_run : box23860_13_gram38_right.bind (run row23860Orientation.signs 19 0x32102153a243a3944253a541953194b091b0b96032404253a1434351b0514051215095305310) = box23860_13_gram42_run0 :=
  box23860_13_gram42_run0_eq

private def box23860_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram42_run0 0 0 1 11 (96073696335491) false).map Grid.toRows)
private def box23860_13_gram42_left : Option (Grid 12) := box23860_13_gram42_leftRows.map Grid.ofRows
private theorem box23860_13_gram42_left_eq : splitChild? row23860Orientation.signs box23860_13_gram42_run0 0 0 1 11 (96073696335491) false = box23860_13_gram42_left := by decide +kernel

private def box23860_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram42_run0 0 0 1 11 (96073696335491) true).map Grid.toRows)
private def box23860_13_gram42_right : Option (Grid 12) := box23860_13_gram42_rightRows.map Grid.ofRows
private theorem box23860_13_gram42_right_eq : splitChild? row23860Orientation.signs box23860_13_gram42_run0 0 0 1 11 (96073696335491) true = box23860_13_gram42_right := by decide +kernel

private def box23860_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram42_left.bind (run row23860Orientation.signs 28 0x74a994a7978597a475327432324074a994a79785738597a498b342539543753274324351405194b0b96032407385425385b154b1b351b051))).map Grid.toRows)
private def box23860_13_gram43_run0 : Option (Grid 12) := box23860_13_gram43_run0Rows.map Grid.ofRows
private theorem box23860_13_gram43_run0_eq : (box23860_13_gram42_left.bind (run row23860Orientation.signs 28 0x74a994a7978597a475327432324074a994a79785738597a498b342539543753274324351405194b0b96032407385425385b154b1b351b051)) = box23860_13_gram43_run0 := by decide +kernel

private theorem box23860_13_gram43_run : box23860_13_gram42_left.bind (run row23860Orientation.signs 28 0x74a994a7978597a475327432324074a994a79785738597a498b342539543753274324351405194b0b96032407385425385b154b1b351b051) = box23860_13_gram43_run0 :=
  box23860_13_gram43_run0_eq

def box23860_13_gram43 : Tree 12 := .close 28 0x74a994a7978597a475327432324074a994a79785738597a498b342539543753274324351405194b0b96032407385425385b154b1b351b051
private theorem box23860_13_gram43_checked : box23860_13_gram43.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box23860_13_gram43_run (by decide +kernel)

private def box23860_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram42_right.bind (run row23860Orientation.signs 32 0x97a497b3b783b753745373427532b940324074a943a9a3b894a797a5a89597857385a875987597a498b34253a54395437532743294b0b960ba40324074a994a7a3959785738597a4ba6498b34253a5439543a07260427532743270324351405194b064b0b96032407385425385b154b1b351b051))).map Grid.toRows)
private def box23860_13_gram44_run0 : Option (Grid 12) := box23860_13_gram44_run0Rows.map Grid.ofRows
private theorem box23860_13_gram44_run0_eq : (box23860_13_gram42_right.bind (run row23860Orientation.signs 32 0x97a497b3b783b753745373427532b940324074a943a9a3b894a797a5a89597857385a875987597a498b34253a54395437532743294b0b960ba40324074a994a7a3959785738597a4ba6498b34253a5439543a07260427532743270324351405194b064b0b96032407385425385b154b1b351b051)) = box23860_13_gram44_run0 := by decide +kernel

private def box23860_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram44_run0.bind (run row23860Orientation.signs 26 0x97a497b3b783b753745373427532b940324074a943a9a3b894a797a5a89597857385a875987597a498b34253a543954375327432))).map Grid.toRows)
private def box23860_13_gram44_run32 : Option (Grid 12) := box23860_13_gram44_run32Rows.map Grid.ofRows
private theorem box23860_13_gram44_run32_eq : (box23860_13_gram44_run0.bind (run row23860Orientation.signs 26 0x97a497b3b783b753745373427532b940324074a943a9a3b894a797a5a89597857385a875987597a498b34253a543954375327432)) = box23860_13_gram44_run32 := by decide +kernel

private theorem box23860_13_gram44_run : box23860_13_gram42_right.bind (run row23860Orientation.signs 58 0x97a497b3b783b753745373427532b940324074a943a9a3b894a797a5a89597857385a875987597a498b34253a54395437532743294b0b960ba40324074a994a7a3959785738597a4ba6498b34253a5439543a07260427532743270324351405194b064b0b96032407385425385b154b1b351b051) = box23860_13_gram44_run32 :=
  run_from_eq row23860Orientation.signs 32 26 0x97a497b3b783b753745373427532b940324074a943a9a3b894a797a5a89597857385a875987597a498b34253a54395437532743294b0b960ba40324074a994a7a3959785738597a4ba6498b34253a5439543a07260427532743270324351405194b064b0b96032407385425385b154b1b351b051 box23860_13_gram44_run0_eq (box23860_13_gram44_run32_eq)

def box23860_13_gram44 : Tree 12 := .close 58 0x97a497b3b783b753745373427532b940324074a943a9a3b894a797a5a89597857385a875987597a498b34253a54395437532743294b0b960ba40324074a994a7a3959785738597a4ba6498b34253a5439543a07260427532743270324351405194b064b0b96032407385425385b154b1b351b051
private theorem box23860_13_gram44_checked : box23860_13_gram44.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box23860_13_gram44_run (by decide +kernel)

def box23860_13_gram42 : Tree 12 := .split 19 0x32102153a243a3944253a541953194b091b0b96032404253a1434351b0514051215095305310 1 11 (96073696335491) box23860_13_gram43 box23860_13_gram44
private theorem box23860_13_gram42_checked : box23860_13_gram42.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box23860_13_gram42_run box23860_13_gram42_left_eq box23860_13_gram42_right_eq box23860_13_gram43_checked box23860_13_gram44_checked

def box23860_13_gram38 : Tree 12 := .split 1 0x54b1 0 5 (196092823243103) box23860_13_gram39 box23860_13_gram42
private theorem box23860_13_gram38_checked : box23860_13_gram38.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box23860_13_gram38_run box23860_13_gram38_left_eq box23860_13_gram38_right_eq box23860_13_gram39_checked box23860_13_gram42_checked

private def box23860_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram37_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_13_gram45_run0 : Option (Grid 12) := box23860_13_gram45_run0Rows.map Grid.ofRows
private theorem box23860_13_gram45_run0_eq : (box23860_13_gram37_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_13_gram45_run0 := by decide +kernel

private theorem box23860_13_gram45_run : box23860_13_gram37_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_13_gram45_run0 :=
  box23860_13_gram45_run0_eq

private def box23860_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram45_run0 0 0 0 5 (196092823243103) false).map Grid.toRows)
private def box23860_13_gram45_left : Option (Grid 12) := box23860_13_gram45_leftRows.map Grid.ofRows
private theorem box23860_13_gram45_left_eq : splitChild? row23860Orientation.signs box23860_13_gram45_run0 0 0 0 5 (196092823243103) false = box23860_13_gram45_left := by decide +kernel

private def box23860_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram45_run0 0 0 0 5 (196092823243103) true).map Grid.toRows)
private def box23860_13_gram45_right : Option (Grid 12) := box23860_13_gram45_rightRows.map Grid.ofRows
private theorem box23860_13_gram45_right_eq : splitChild? row23860Orientation.signs box23860_13_gram45_run0 0 0 0 5 (196092823243103) true = box23860_13_gram45_right := by decide +kernel

private def box23860_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram45_left.bind (run row23860Orientation.signs 32 0x63a9a3b8a875a5b4a562ba90a690ba40a640a0b9a072ba406340a243a072a394ba6442537053a243a37294b064b0b96032107385425360527032b3514351b05140513250215065405310))).map Grid.toRows)
private def box23860_13_gram46_run0 : Option (Grid 12) := box23860_13_gram46_run0Rows.map Grid.ofRows
private theorem box23860_13_gram46_run0_eq : (box23860_13_gram45_left.bind (run row23860Orientation.signs 32 0x63a9a3b8a875a5b4a562ba90a690ba40a640a0b9a072ba406340a243a072a394ba6442537053a243a37294b064b0b96032107385425360527032b3514351b05140513250215065405310)) = box23860_13_gram46_run0 := by decide +kernel

private def box23860_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram46_run0.bind (run row23860Orientation.signs 5 0x63a9a3b8a875a5b4a562))).map Grid.toRows)
private def box23860_13_gram46_run32 : Option (Grid 12) := box23860_13_gram46_run32Rows.map Grid.ofRows
private theorem box23860_13_gram46_run32_eq : (box23860_13_gram46_run0.bind (run row23860Orientation.signs 5 0x63a9a3b8a875a5b4a562)) = box23860_13_gram46_run32 := by decide +kernel

private theorem box23860_13_gram46_run : box23860_13_gram45_left.bind (run row23860Orientation.signs 37 0x63a9a3b8a875a5b4a562ba90a690ba40a640a0b9a072ba406340a243a072a394ba6442537053a243a37294b064b0b96032107385425360527032b3514351b05140513250215065405310) = box23860_13_gram46_run32 :=
  run_from_eq row23860Orientation.signs 32 5 0x63a9a3b8a875a5b4a562ba90a690ba40a640a0b9a072ba406340a243a072a394ba6442537053a243a37294b064b0b96032107385425360527032b3514351b05140513250215065405310 box23860_13_gram46_run0_eq (box23860_13_gram46_run32_eq)

def box23860_13_gram46 : Tree 12 := .close 37 0x63a9a3b8a875a5b4a562ba90a690ba40a640a0b9a072ba406340a243a072a394ba6442537053a243a37294b064b0b96032107385425360527032b3514351b05140513250215065405310
private theorem box23860_13_gram46_checked : box23860_13_gram46.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box23860_13_gram46_run (by decide +kernel)

private def box23860_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram45_right.bind (run row23860Orientation.signs 23 0x43a9a3b8a875a543a3b9ba40a0727032a2433210a3944253215394b0b96032107385b3514351b051405121505310))).map Grid.toRows)
private def box23860_13_gram47_run0 : Option (Grid 12) := box23860_13_gram47_run0Rows.map Grid.ofRows
private theorem box23860_13_gram47_run0_eq : (box23860_13_gram45_right.bind (run row23860Orientation.signs 23 0x43a9a3b8a875a543a3b9ba40a0727032a2433210a3944253215394b0b96032107385b3514351b051405121505310)) = box23860_13_gram47_run0 := by decide +kernel

private theorem box23860_13_gram47_run : box23860_13_gram45_right.bind (run row23860Orientation.signs 23 0x43a9a3b8a875a543a3b9ba40a0727032a2433210a3944253215394b0b96032107385b3514351b051405121505310) = box23860_13_gram47_run0 :=
  box23860_13_gram47_run0_eq

def box23860_13_gram47 : Tree 12 := .close 23 0x43a9a3b8a875a543a3b9ba40a0727032a2433210a3944253215394b0b96032107385b3514351b051405121505310
private theorem box23860_13_gram47_checked : box23860_13_gram47.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box23860_13_gram47_run (by decide +kernel)

def box23860_13_gram45 : Tree 12 := .split 1 0x54b1 0 5 (196092823243103) box23860_13_gram46 box23860_13_gram47
private theorem box23860_13_gram45_checked : box23860_13_gram45.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box23860_13_gram45_run box23860_13_gram45_left_eq box23860_13_gram45_right_eq box23860_13_gram46_checked box23860_13_gram47_checked

def box23860_13_gram37 : Tree 12 := .split 0 0x0 1 11 (101878972027678) box23860_13_gram38 box23860_13_gram45
private theorem box23860_13_gram37_checked : box23860_13_gram37.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box23860_13_gram37_run box23860_13_gram37_left_eq box23860_13_gram37_right_eq box23860_13_gram38_checked box23860_13_gram45_checked

def box23860_13_gram29 : Tree 12 := .split 1 0x54b1 0 5 (185811711999163) box23860_13_gram30 box23860_13_gram37
theorem box23860_13_gram29_checked : box23860_13_gram29.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_13_gram29_run box23860_13_gram29_left_eq box23860_13_gram29_right_eq box23860_13_gram30_checked box23860_13_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
