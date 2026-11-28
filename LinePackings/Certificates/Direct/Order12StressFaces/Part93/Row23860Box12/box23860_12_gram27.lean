module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box12.Bounds

/-! # Gram checks for row 23860 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram7_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_12_gram27_run0 : Option (Grid 12) := box23860_12_gram27_run0Rows.map Grid.ofRows
private theorem box23860_12_gram27_run0_eq : (box23860_12_gram7_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_12_gram27_run0 := by decide +kernel

private theorem box23860_12_gram27_run : box23860_12_gram7_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_12_gram27_run0 :=
  box23860_12_gram27_run0_eq

private def box23860_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram27_run0 0 0 0 5 (185615652419476) false).map Grid.toRows)
private def box23860_12_gram27_left : Option (Grid 12) := box23860_12_gram27_leftRows.map Grid.ofRows
private theorem box23860_12_gram27_left_eq : splitChild? row23860Orientation.signs box23860_12_gram27_run0 0 0 0 5 (185615652419476) false = box23860_12_gram27_left := by decide +kernel

private def box23860_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram27_run0 0 0 0 5 (185615652419476) true).map Grid.toRows)
private def box23860_12_gram27_right : Option (Grid 12) := box23860_12_gram27_rightRows.map Grid.ofRows
private theorem box23860_12_gram27_right_eq : splitChild? row23860Orientation.signs box23860_12_gram27_run0 0 0 0 5 (185615652419476) true = box23860_12_gram27_right := by decide +kernel

private def box23860_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram27_left.bind (run row23860Orientation.signs 7 0x2130321060527032215065405310))).map Grid.toRows)
private def box23860_12_gram28_run0 : Option (Grid 12) := box23860_12_gram28_run0Rows.map Grid.ofRows
private theorem box23860_12_gram28_run0_eq : (box23860_12_gram27_left.bind (run row23860Orientation.signs 7 0x2130321060527032215065405310)) = box23860_12_gram28_run0 := by decide +kernel

private theorem box23860_12_gram28_run : box23860_12_gram27_left.bind (run row23860Orientation.signs 7 0x2130321060527032215065405310) = box23860_12_gram28_run0 :=
  box23860_12_gram28_run0_eq

private def box23860_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram28_run0 0 0 1 11 (101493843031802) false).map Grid.toRows)
private def box23860_12_gram28_left : Option (Grid 12) := box23860_12_gram28_leftRows.map Grid.ofRows
private theorem box23860_12_gram28_left_eq : splitChild? row23860Orientation.signs box23860_12_gram28_run0 0 0 1 11 (101493843031802) false = box23860_12_gram28_left := by decide +kernel

private def box23860_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram28_run0 0 0 1 11 (101493843031802) true).map Grid.toRows)
private def box23860_12_gram28_right : Option (Grid 12) := box23860_12_gram28_rightRows.map Grid.ofRows
private theorem box23860_12_gram28_right_eq : splitChild? row23860Orientation.signs box23860_12_gram28_run0 0 0 1 11 (101493843031802) true = box23860_12_gram28_right := by decide +kernel

private def box23860_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram28_left.bind (run row23860Orientation.signs 12 0x73857532946095b673857532405164b0b960738554b1b051))).map Grid.toRows)
private def box23860_12_gram29_run0 : Option (Grid 12) := box23860_12_gram29_run0Rows.map Grid.ofRows
private theorem box23860_12_gram29_run0_eq : (box23860_12_gram28_left.bind (run row23860Orientation.signs 12 0x73857532946095b673857532405164b0b960738554b1b051)) = box23860_12_gram29_run0 := by decide +kernel

private theorem box23860_12_gram29_run : box23860_12_gram28_left.bind (run row23860Orientation.signs 12 0x73857532946095b673857532405164b0b960738554b1b051) = box23860_12_gram29_run0 :=
  box23860_12_gram29_run0_eq

private def box23860_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram29_run0 0 0 0 5 (175328870362426) false).map Grid.toRows)
private def box23860_12_gram29_left : Option (Grid 12) := box23860_12_gram29_leftRows.map Grid.ofRows
private theorem box23860_12_gram29_left_eq : splitChild? row23860Orientation.signs box23860_12_gram29_run0 0 0 0 5 (175328870362426) false = box23860_12_gram29_left := by decide +kernel

private def box23860_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram29_run0 0 0 0 5 (175328870362426) true).map Grid.toRows)
private def box23860_12_gram29_right : Option (Grid 12) := box23860_12_gram29_rightRows.map Grid.ofRows
private theorem box23860_12_gram29_right_eq : splitChild? row23860Orientation.signs box23860_12_gram29_run0 0 0 0 5 (175328870362426) true = box23860_12_gram29_right := by decide +kernel

private def box23860_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram29_left.bind (run row23860Orientation.signs 24 0x74a994a797a49753753294b0b96095609460954074203210738542537053605275324351b05140513250215065405310))).map Grid.toRows)
private def box23860_12_gram30_run0 : Option (Grid 12) := box23860_12_gram30_run0Rows.map Grid.ofRows
private theorem box23860_12_gram30_run0_eq : (box23860_12_gram29_left.bind (run row23860Orientation.signs 24 0x74a994a797a49753753294b0b96095609460954074203210738542537053605275324351b05140513250215065405310)) = box23860_12_gram30_run0 := by decide +kernel

private theorem box23860_12_gram30_run : box23860_12_gram29_left.bind (run row23860Orientation.signs 24 0x74a994a797a49753753294b0b96095609460954074203210738542537053605275324351b05140513250215065405310) = box23860_12_gram30_run0 :=
  box23860_12_gram30_run0_eq

def box23860_12_gram30 : Tree 12 := .close 24 0x74a994a797a49753753294b0b96095609460954074203210738542537053605275324351b05140513250215065405310
private theorem box23860_12_gram30_checked : box23860_12_gram30.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box23860_12_gram30_run (by decide +kernel)

private def box23860_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram29_right.bind (run row23860Orientation.signs 32 0x5397958797a498b374a994a797a497537532742074a995b6738597a497534253753294b0b960742032107385425370537532b3514351b05140513250215095305310))).map Grid.toRows)
private def box23860_12_gram31_run0 : Option (Grid 12) := box23860_12_gram31_run0Rows.map Grid.ofRows
private theorem box23860_12_gram31_run0_eq : (box23860_12_gram29_right.bind (run row23860Orientation.signs 32 0x5397958797a498b374a994a797a497537532742074a995b6738597a497534253753294b0b960742032107385425370537532b3514351b05140513250215095305310)) = box23860_12_gram31_run0 := by decide +kernel

private def box23860_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram31_run0.bind (run row23860Orientation.signs 1 0x5397))).map Grid.toRows)
private def box23860_12_gram31_run32 : Option (Grid 12) := box23860_12_gram31_run32Rows.map Grid.ofRows
private theorem box23860_12_gram31_run32_eq : (box23860_12_gram31_run0.bind (run row23860Orientation.signs 1 0x5397)) = box23860_12_gram31_run32 := by decide +kernel

private theorem box23860_12_gram31_run : box23860_12_gram29_right.bind (run row23860Orientation.signs 33 0x5397958797a498b374a994a797a497537532742074a995b6738597a497534253753294b0b960742032107385425370537532b3514351b05140513250215095305310) = box23860_12_gram31_run32 :=
  run_from_eq row23860Orientation.signs 32 1 0x5397958797a498b374a994a797a497537532742074a995b6738597a497534253753294b0b960742032107385425370537532b3514351b05140513250215095305310 box23860_12_gram31_run0_eq (box23860_12_gram31_run32_eq)

def box23860_12_gram31 : Tree 12 := .close 33 0x5397958797a498b374a994a797a497537532742074a995b6738597a497534253753294b0b960742032107385425370537532b3514351b05140513250215095305310
private theorem box23860_12_gram31_checked : box23860_12_gram31.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box23860_12_gram31_run (by decide +kernel)

def box23860_12_gram29 : Tree 12 := .split 12 0x73857532946095b673857532405164b0b960738554b1b051 0 5 (175328870362426) box23860_12_gram30 box23860_12_gram31
private theorem box23860_12_gram29_checked : box23860_12_gram29.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box23860_12_gram29_run box23860_12_gram29_left_eq box23860_12_gram29_right_eq box23860_12_gram30_checked box23860_12_gram31_checked

private def box23860_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram28_right.bind (run row23860Orientation.signs 32 0x95b697a4b9609460742073856052753264b061b04260654073856052753264b06540738570536052753264b065407385605275326540738542536052753264b065404310738575324351405161b5738554b1b05121303210))).map Grid.toRows)
private def box23860_12_gram32_run0 : Option (Grid 12) := box23860_12_gram32_run0Rows.map Grid.ofRows
private theorem box23860_12_gram32_run0_eq : (box23860_12_gram28_right.bind (run row23860Orientation.signs 32 0x95b697a4b9609460742073856052753264b061b04260654073856052753264b06540738570536052753264b065407385605275326540738542536052753264b065404310738575324351405161b5738554b1b05121303210)) = box23860_12_gram32_run0 := by decide +kernel

private def box23860_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram32_run0.bind (run row23860Orientation.signs 12 0x95b697a4b9609460742073856052753264b061b042606540))).map Grid.toRows)
private def box23860_12_gram32_run32 : Option (Grid 12) := box23860_12_gram32_run32Rows.map Grid.ofRows
private theorem box23860_12_gram32_run32_eq : (box23860_12_gram32_run0.bind (run row23860Orientation.signs 12 0x95b697a4b9609460742073856052753264b061b042606540)) = box23860_12_gram32_run32 := by decide +kernel

private theorem box23860_12_gram32_run : box23860_12_gram28_right.bind (run row23860Orientation.signs 44 0x95b697a4b9609460742073856052753264b061b04260654073856052753264b06540738570536052753264b065407385605275326540738542536052753264b065404310738575324351405161b5738554b1b05121303210) = box23860_12_gram32_run32 :=
  run_from_eq row23860Orientation.signs 32 12 0x95b697a4b9609460742073856052753264b061b04260654073856052753264b06540738570536052753264b065407385605275326540738542536052753264b065404310738575324351405161b5738554b1b05121303210 box23860_12_gram32_run0_eq (box23860_12_gram32_run32_eq)

private def box23860_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram32_run32 0 0 0 5 (175328870362426) false).map Grid.toRows)
private def box23860_12_gram32_left : Option (Grid 12) := box23860_12_gram32_leftRows.map Grid.ofRows
private theorem box23860_12_gram32_left_eq : splitChild? row23860Orientation.signs box23860_12_gram32_run32 0 0 0 5 (175328870362426) false = box23860_12_gram32_left := by decide +kernel

private def box23860_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram32_run32 0 0 0 5 (175328870362426) true).map Grid.toRows)
private def box23860_12_gram32_right : Option (Grid 12) := box23860_12_gram32_rightRows.map Grid.ofRows
private theorem box23860_12_gram32_right_eq : splitChild? row23860Orientation.signs box23860_12_gram32_run32 0 0 0 5 (175328870362426) true = box23860_12_gram32_right := by decide +kernel

private def box23860_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram32_left.bind (run row23860Orientation.signs 32 0x7396738597a476549753635276427532762164b0956094606340213074207120321074a994a773859753715360527532426143514251b0514051956032502150954065405310))).map Grid.toRows)
private def box23860_12_gram33_run0 : Option (Grid 12) := box23860_12_gram33_run0Rows.map Grid.ofRows
private theorem box23860_12_gram33_run0_eq : (box23860_12_gram32_left.bind (run row23860Orientation.signs 32 0x7396738597a476549753635276427532762164b0956094606340213074207120321074a994a773859753715360527532426143514251b0514051956032502150954065405310)) = box23860_12_gram33_run0 := by decide +kernel

private def box23860_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram33_run0.bind (run row23860Orientation.signs 3 0x7396738597a4))).map Grid.toRows)
private def box23860_12_gram33_run32 : Option (Grid 12) := box23860_12_gram33_run32Rows.map Grid.ofRows
private theorem box23860_12_gram33_run32_eq : (box23860_12_gram33_run0.bind (run row23860Orientation.signs 3 0x7396738597a4)) = box23860_12_gram33_run32 := by decide +kernel

private theorem box23860_12_gram33_run : box23860_12_gram32_left.bind (run row23860Orientation.signs 35 0x7396738597a476549753635276427532762164b0956094606340213074207120321074a994a773859753715360527532426143514251b0514051956032502150954065405310) = box23860_12_gram33_run32 :=
  run_from_eq row23860Orientation.signs 32 3 0x7396738597a476549753635276427532762164b0956094606340213074207120321074a994a773859753715360527532426143514251b0514051956032502150954065405310 box23860_12_gram33_run0_eq (box23860_12_gram33_run32_eq)

def box23860_12_gram33 : Tree 12 := .close 35 0x7396738597a476549753635276427532762164b0956094606340213074207120321074a994a773859753715360527532426143514251b0514051956032502150954065405310
private theorem box23860_12_gram33_checked : box23860_12_gram33.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box23860_12_gram33_run (by decide +kernel)

private def box23860_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram32_right.bind (run row23860Orientation.signs 32 0x5397958797a473a4a39498b397539543b340742074a943a994a795b67385a37597a497534253a543753294b0b9607420321074a97385a5b4a39495b39753425360527532b3514351b051405132502150954065405310))).map Grid.toRows)
private def box23860_12_gram34_run0 : Option (Grid 12) := box23860_12_gram34_run0Rows.map Grid.ofRows
private theorem box23860_12_gram34_run0_eq : (box23860_12_gram32_right.bind (run row23860Orientation.signs 32 0x5397958797a473a4a39498b397539543b340742074a943a994a795b67385a37597a497534253a543753294b0b9607420321074a97385a5b4a39495b39753425360527532b3514351b051405132502150954065405310)) = box23860_12_gram34_run0 := by decide +kernel

private def box23860_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram34_run0.bind (run row23860Orientation.signs 11 0x5397958797a473a4a39498b397539543b340742074a9))).map Grid.toRows)
private def box23860_12_gram34_run32 : Option (Grid 12) := box23860_12_gram34_run32Rows.map Grid.ofRows
private theorem box23860_12_gram34_run32_eq : (box23860_12_gram34_run0.bind (run row23860Orientation.signs 11 0x5397958797a473a4a39498b397539543b340742074a9)) = box23860_12_gram34_run32 := by decide +kernel

private theorem box23860_12_gram34_run : box23860_12_gram32_right.bind (run row23860Orientation.signs 43 0x5397958797a473a4a39498b397539543b340742074a943a994a795b67385a37597a497534253a543753294b0b9607420321074a97385a5b4a39495b39753425360527532b3514351b051405132502150954065405310) = box23860_12_gram34_run32 :=
  run_from_eq row23860Orientation.signs 32 11 0x5397958797a473a4a39498b397539543b340742074a943a994a795b67385a37597a497534253a543753294b0b9607420321074a97385a5b4a39495b39753425360527532b3514351b051405132502150954065405310 box23860_12_gram34_run0_eq (box23860_12_gram34_run32_eq)

def box23860_12_gram34 : Tree 12 := .close 43 0x5397958797a473a4a39498b397539543b340742074a943a994a795b67385a37597a497534253a543753294b0b9607420321074a97385a5b4a39495b39753425360527532b3514351b051405132502150954065405310
private theorem box23860_12_gram34_checked : box23860_12_gram34.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box23860_12_gram34_run (by decide +kernel)

def box23860_12_gram32 : Tree 12 := .split 44 0x95b697a4b9609460742073856052753264b061b04260654073856052753264b06540738570536052753264b065407385605275326540738542536052753264b065404310738575324351405161b5738554b1b05121303210 0 5 (175328870362426) box23860_12_gram33 box23860_12_gram34
private theorem box23860_12_gram32_checked : box23860_12_gram32.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box23860_12_gram32_run box23860_12_gram32_left_eq box23860_12_gram32_right_eq box23860_12_gram33_checked box23860_12_gram34_checked

def box23860_12_gram28 : Tree 12 := .split 7 0x2130321060527032215065405310 1 11 (101493843031802) box23860_12_gram29 box23860_12_gram32
private theorem box23860_12_gram28_checked : box23860_12_gram28.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box23860_12_gram28_run box23860_12_gram28_left_eq box23860_12_gram28_right_eq box23860_12_gram29_checked box23860_12_gram32_checked

private def box23860_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram27_right.bind (run row23860Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23860_12_gram35_run0 : Option (Grid 12) := box23860_12_gram35_run0Rows.map Grid.ofRows
private theorem box23860_12_gram35_run0_eq : (box23860_12_gram27_right.bind (run row23860Orientation.signs 2 0x73855310)) = box23860_12_gram35_run0 := by decide +kernel

private theorem box23860_12_gram35_run : box23860_12_gram27_right.bind (run row23860Orientation.signs 2 0x73855310) = box23860_12_gram35_run0 :=
  box23860_12_gram35_run0_eq

private def box23860_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram35_run0 0 0 1 11 (101493843031802) false).map Grid.toRows)
private def box23860_12_gram35_left : Option (Grid 12) := box23860_12_gram35_leftRows.map Grid.ofRows
private theorem box23860_12_gram35_left_eq : splitChild? row23860Orientation.signs box23860_12_gram35_run0 0 0 1 11 (101493843031802) false = box23860_12_gram35_left := by decide +kernel

private def box23860_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram35_run0 0 0 1 11 (101493843031802) true).map Grid.toRows)
private def box23860_12_gram35_right : Option (Grid 12) := box23860_12_gram35_rightRows.map Grid.ofRows
private theorem box23860_12_gram35_right_eq : splitChild? row23860Orientation.signs box23860_12_gram35_run0 0 0 1 11 (101493843031802) true = box23860_12_gram35_right := by decide +kernel

private def box23860_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram35_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_12_gram36_run0 : Option (Grid 12) := box23860_12_gram36_run0Rows.map Grid.ofRows
private theorem box23860_12_gram36_run0_eq : (box23860_12_gram35_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_12_gram36_run0 := by decide +kernel

private theorem box23860_12_gram36_run : box23860_12_gram35_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_12_gram36_run0 :=
  box23860_12_gram36_run0_eq

private def box23860_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram36_run0 0 0 0 5 (195902434476526) false).map Grid.toRows)
private def box23860_12_gram36_left : Option (Grid 12) := box23860_12_gram36_leftRows.map Grid.ofRows
private theorem box23860_12_gram36_left_eq : splitChild? row23860Orientation.signs box23860_12_gram36_run0 0 0 0 5 (195902434476526) false = box23860_12_gram36_left := by decide +kernel

private def box23860_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram36_run0 0 0 0 5 (195902434476526) true).map Grid.toRows)
private def box23860_12_gram36_right : Option (Grid 12) := box23860_12_gram36_rightRows.map Grid.ofRows
private theorem box23860_12_gram36_right_eq : splitChild? row23860Orientation.signs box23860_12_gram36_run0 0 0 0 5 (195902434476526) true = box23860_12_gram36_right := by decide +kernel

private def box23860_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram36_left.bind (run row23860Orientation.signs 18 0xa1b4ba40a0727053a243a394425394b0b9603210605270324351b0514051215065405310))).map Grid.toRows)
private def box23860_12_gram37_run0 : Option (Grid 12) := box23860_12_gram37_run0Rows.map Grid.ofRows
private theorem box23860_12_gram37_run0_eq : (box23860_12_gram36_left.bind (run row23860Orientation.signs 18 0xa1b4ba40a0727053a243a394425394b0b9603210605270324351b0514051215065405310)) = box23860_12_gram37_run0 := by decide +kernel

private theorem box23860_12_gram37_run : box23860_12_gram36_left.bind (run row23860Orientation.signs 18 0xa1b4ba40a0727053a243a394425394b0b9603210605270324351b0514051215065405310) = box23860_12_gram37_run0 :=
  box23860_12_gram37_run0_eq

private def box23860_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram37_run0 0 0 1 11 (95677433392814) false).map Grid.toRows)
private def box23860_12_gram37_left : Option (Grid 12) := box23860_12_gram37_leftRows.map Grid.ofRows
private theorem box23860_12_gram37_left_eq : splitChild? row23860Orientation.signs box23860_12_gram37_run0 0 0 1 11 (95677433392814) false = box23860_12_gram37_left := by decide +kernel

private def box23860_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram37_run0 0 0 1 11 (95677433392814) true).map Grid.toRows)
private def box23860_12_gram37_right : Option (Grid 12) := box23860_12_gram37_rightRows.map Grid.ofRows
private theorem box23860_12_gram37_right_eq : splitChild? row23860Orientation.signs box23860_12_gram37_run0 0 0 1 11 (95677433392814) true = box23860_12_gram37_right := by decide +kernel

private def box23860_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram37_left.bind (run row23860Orientation.signs 23 0x43a9a3b8a895a87598b3a54343519541953194b0a3b091b094a0b960ba40b310a0b985b154b1a0b1b051954191b0))).map Grid.toRows)
private def box23860_12_gram38_run0 : Option (Grid 12) := box23860_12_gram38_run0Rows.map Grid.ofRows
private theorem box23860_12_gram38_run0_eq : (box23860_12_gram37_left.bind (run row23860Orientation.signs 23 0x43a9a3b8a895a87598b3a54343519541953194b0a3b091b094a0b960ba40b310a0b985b154b1a0b1b051954191b0)) = box23860_12_gram38_run0 := by decide +kernel

private theorem box23860_12_gram38_run : box23860_12_gram37_left.bind (run row23860Orientation.signs 23 0x43a9a3b8a895a87598b3a54343519541953194b0a3b091b094a0b960ba40b310a0b985b154b1a0b1b051954191b0) = box23860_12_gram38_run0 :=
  box23860_12_gram38_run0_eq

def box23860_12_gram38 : Tree 12 := .close 23 0x43a9a3b8a895a87598b3a54343519541953194b0a3b091b094a0b960ba40b310a0b985b154b1a0b1b051954191b0
private theorem box23860_12_gram38_checked : box23860_12_gram38.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box23860_12_gram38_run (by decide +kernel)

private def box23860_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram37_right.bind (run row23860Orientation.signs 15 0x43a9a3b8a875a54375324351a541a340b310a0b9738585b154b1a0b1b051))).map Grid.toRows)
private def box23860_12_gram39_run0 : Option (Grid 12) := box23860_12_gram39_run0Rows.map Grid.ofRows
private theorem box23860_12_gram39_run0_eq : (box23860_12_gram37_right.bind (run row23860Orientation.signs 15 0x43a9a3b8a875a54375324351a541a340b310a0b9738585b154b1a0b1b051)) = box23860_12_gram39_run0 := by decide +kernel

private theorem box23860_12_gram39_run : box23860_12_gram37_right.bind (run row23860Orientation.signs 15 0x43a9a3b8a875a54375324351a541a340b310a0b9738585b154b1a0b1b051) = box23860_12_gram39_run0 :=
  box23860_12_gram39_run0_eq

def box23860_12_gram39 : Tree 12 := .close 15 0x43a9a3b8a875a54375324351a541a340b310a0b9738585b154b1a0b1b051
private theorem box23860_12_gram39_checked : box23860_12_gram39.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box23860_12_gram39_run (by decide +kernel)

def box23860_12_gram37 : Tree 12 := .split 18 0xa1b4ba40a0727053a243a394425394b0b9603210605270324351b0514051215065405310 1 11 (95677433392814) box23860_12_gram38 box23860_12_gram39
private theorem box23860_12_gram37_checked : box23860_12_gram37.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box23860_12_gram37_run box23860_12_gram37_left_eq box23860_12_gram37_right_eq box23860_12_gram38_checked box23860_12_gram39_checked

private def box23860_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram36_right.bind (run row23860Orientation.signs 18 0x97a474203210425321537032953194b091b0b960321073854351b0514051215095305310))).map Grid.toRows)
private def box23860_12_gram40_run0 : Option (Grid 12) := box23860_12_gram40_run0Rows.map Grid.ofRows
private theorem box23860_12_gram40_run0_eq : (box23860_12_gram36_right.bind (run row23860Orientation.signs 18 0x97a474203210425321537032953194b091b0b960321073854351b0514051215095305310)) = box23860_12_gram40_run0 := by decide +kernel

private theorem box23860_12_gram40_run : box23860_12_gram36_right.bind (run row23860Orientation.signs 18 0x97a474203210425321537032953194b091b0b960321073854351b0514051215095305310) = box23860_12_gram40_run0 :=
  box23860_12_gram40_run0_eq

private def box23860_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram40_run0 0 0 1 11 (95677433392814) false).map Grid.toRows)
private def box23860_12_gram40_left : Option (Grid 12) := box23860_12_gram40_leftRows.map Grid.ofRows
private theorem box23860_12_gram40_left_eq : splitChild? row23860Orientation.signs box23860_12_gram40_run0 0 0 1 11 (95677433392814) false = box23860_12_gram40_left := by decide +kernel

private def box23860_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram40_run0 0 0 1 11 (95677433392814) true).map Grid.toRows)
private def box23860_12_gram40_right : Option (Grid 12) := box23860_12_gram40_rightRows.map Grid.ofRows
private theorem box23860_12_gram40_right_eq : splitChild? row23860Orientation.signs box23860_12_gram40_run0 0 0 1 11 (95677433392814) true = box23860_12_gram40_right := by decide +kernel

private def box23860_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram40_left.bind (run row23860Orientation.signs 25 0x437274a994a79785738597a498b34253954375327432435194b0b960324074a99785738598b395b3425385b154b1b351b051))).map Grid.toRows)
private def box23860_12_gram41_run0 : Option (Grid 12) := box23860_12_gram41_run0Rows.map Grid.ofRows
private theorem box23860_12_gram41_run0_eq : (box23860_12_gram40_left.bind (run row23860Orientation.signs 25 0x437274a994a79785738597a498b34253954375327432435194b0b960324074a99785738598b395b3425385b154b1b351b051)) = box23860_12_gram41_run0 := by decide +kernel

private theorem box23860_12_gram41_run : box23860_12_gram40_left.bind (run row23860Orientation.signs 25 0x437274a994a79785738597a498b34253954375327432435194b0b960324074a99785738598b395b3425385b154b1b351b051) = box23860_12_gram41_run0 :=
  box23860_12_gram41_run0_eq

def box23860_12_gram41 : Tree 12 := .close 25 0x437274a994a79785738597a498b34253954375327432435194b0b960324074a99785738598b395b3425385b154b1b351b051
private theorem box23860_12_gram41_checked : box23860_12_gram41.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box23860_12_gram41_run (by decide +kernel)

private def box23860_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram40_right.bind (run row23860Orientation.signs 32 0xb17575b471b4b754b783745373427532324074a994a79785738597a498b39543753274324351405194b0b96074a99785738597a498b374534253954385b154b1b351b051))).map Grid.toRows)
private def box23860_12_gram42_run0 : Option (Grid 12) := box23860_12_gram42_run0Rows.map Grid.ofRows
private theorem box23860_12_gram42_run0_eq : (box23860_12_gram40_right.bind (run row23860Orientation.signs 32 0xb17575b471b4b754b783745373427532324074a994a79785738597a498b39543753274324351405194b0b96074a99785738597a498b374534253954385b154b1b351b051)) = box23860_12_gram42_run0 := by decide +kernel

private def box23860_12_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram42_run0.bind (run row23860Orientation.signs 2 0xb17575b4))).map Grid.toRows)
private def box23860_12_gram42_run32 : Option (Grid 12) := box23860_12_gram42_run32Rows.map Grid.ofRows
private theorem box23860_12_gram42_run32_eq : (box23860_12_gram42_run0.bind (run row23860Orientation.signs 2 0xb17575b4)) = box23860_12_gram42_run32 := by decide +kernel

private theorem box23860_12_gram42_run : box23860_12_gram40_right.bind (run row23860Orientation.signs 34 0xb17575b471b4b754b783745373427532324074a994a79785738597a498b39543753274324351405194b0b96074a99785738597a498b374534253954385b154b1b351b051) = box23860_12_gram42_run32 :=
  run_from_eq row23860Orientation.signs 32 2 0xb17575b471b4b754b783745373427532324074a994a79785738597a498b39543753274324351405194b0b96074a99785738597a498b374534253954385b154b1b351b051 box23860_12_gram42_run0_eq (box23860_12_gram42_run32_eq)

def box23860_12_gram42 : Tree 12 := .close 34 0xb17575b471b4b754b783745373427532324074a994a79785738597a498b39543753274324351405194b0b96074a99785738597a498b374534253954385b154b1b351b051
private theorem box23860_12_gram42_checked : box23860_12_gram42.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box23860_12_gram42_run (by decide +kernel)

def box23860_12_gram40 : Tree 12 := .split 18 0x97a474203210425321537032953194b091b0b960321073854351b0514051215095305310 1 11 (95677433392814) box23860_12_gram41 box23860_12_gram42
private theorem box23860_12_gram40_checked : box23860_12_gram40.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box23860_12_gram40_run box23860_12_gram40_left_eq box23860_12_gram40_right_eq box23860_12_gram41_checked box23860_12_gram42_checked

def box23860_12_gram36 : Tree 12 := .split 1 0x54b1 0 5 (195902434476526) box23860_12_gram37 box23860_12_gram40
private theorem box23860_12_gram36_checked : box23860_12_gram36.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box23860_12_gram36_run box23860_12_gram36_left_eq box23860_12_gram36_right_eq box23860_12_gram37_checked box23860_12_gram40_checked

private def box23860_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram35_right.bind (run row23860Orientation.signs 3 0x4253435154b1))).map Grid.toRows)
private def box23860_12_gram43_run0 : Option (Grid 12) := box23860_12_gram43_run0Rows.map Grid.ofRows
private theorem box23860_12_gram43_run0_eq : (box23860_12_gram35_right.bind (run row23860Orientation.signs 3 0x4253435154b1)) = box23860_12_gram43_run0 := by decide +kernel

private theorem box23860_12_gram43_run : box23860_12_gram35_right.bind (run row23860Orientation.signs 3 0x4253435154b1) = box23860_12_gram43_run0 :=
  box23860_12_gram43_run0_eq

private def box23860_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram43_run0 0 0 0 5 (195902434476526) false).map Grid.toRows)
private def box23860_12_gram43_left : Option (Grid 12) := box23860_12_gram43_leftRows.map Grid.ofRows
private theorem box23860_12_gram43_left_eq : splitChild? row23860Orientation.signs box23860_12_gram43_run0 0 0 0 5 (195902434476526) false = box23860_12_gram43_left := by decide +kernel

private def box23860_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram43_run0 0 0 0 5 (195902434476526) true).map Grid.toRows)
private def box23860_12_gram43_right : Option (Grid 12) := box23860_12_gram43_rightRows.map Grid.ofRows
private theorem box23860_12_gram43_right_eq : splitChild? row23860Orientation.signs box23860_12_gram43_run0 0 0 0 5 (195902434476526) true = box23860_12_gram43_right := by decide +kernel

private def box23860_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram43_left.bind (run row23860Orientation.signs 32 0x5397958797a573a5a395738598b39753a5439543a5327532954194b0b9a094a0ba40a2409130a3b9a0b9a3957385a37590a4a543a0727532ba40a3957385a543a243a0727532a5b4a39442537053a243a3729541953194b091b0b960321073854253a243a37260527032b3514351b051405132502150654095305310))).map Grid.toRows)
private def box23860_12_gram44_run0 : Option (Grid 12) := box23860_12_gram44_run0Rows.map Grid.ofRows
private theorem box23860_12_gram44_run0_eq : (box23860_12_gram43_left.bind (run row23860Orientation.signs 32 0x5397958797a573a5a395738598b39753a5439543a5327532954194b0b9a094a0ba40a2409130a3b9a0b9a3957385a37590a4a543a0727532ba40a3957385a543a243a0727532a5b4a39442537053a243a3729541953194b091b0b960321073854253a243a37260527032b3514351b051405132502150654095305310)) = box23860_12_gram44_run0 := by decide +kernel

private def box23860_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram44_run0.bind (run row23860Orientation.signs 30 0x5397958797a573a5a395738598b39753a5439543a5327532954194b0b9a094a0ba40a2409130a3b9a0b9a3957385a37590a4a543a0727532ba40a395))).map Grid.toRows)
private def box23860_12_gram44_run32 : Option (Grid 12) := box23860_12_gram44_run32Rows.map Grid.ofRows
private theorem box23860_12_gram44_run32_eq : (box23860_12_gram44_run0.bind (run row23860Orientation.signs 30 0x5397958797a573a5a395738598b39753a5439543a5327532954194b0b9a094a0ba40a2409130a3b9a0b9a3957385a37590a4a543a0727532ba40a395)) = box23860_12_gram44_run32 := by decide +kernel

private theorem box23860_12_gram44_run : box23860_12_gram43_left.bind (run row23860Orientation.signs 62 0x5397958797a573a5a395738598b39753a5439543a5327532954194b0b9a094a0ba40a2409130a3b9a0b9a3957385a37590a4a543a0727532ba40a3957385a543a243a0727532a5b4a39442537053a243a3729541953194b091b0b960321073854253a243a37260527032b3514351b051405132502150654095305310) = box23860_12_gram44_run32 :=
  run_from_eq row23860Orientation.signs 32 30 0x5397958797a573a5a395738598b39753a5439543a5327532954194b0b9a094a0ba40a2409130a3b9a0b9a3957385a37590a4a543a0727532ba40a3957385a543a243a0727532a5b4a39442537053a243a3729541953194b091b0b960321073854253a243a37260527032b3514351b051405132502150654095305310 box23860_12_gram44_run0_eq (box23860_12_gram44_run32_eq)

def box23860_12_gram44 : Tree 12 := .close 62 0x5397958797a573a5a395738598b39753a5439543a5327532954194b0b9a094a0ba40a2409130a3b9a0b9a3957385a37590a4a543a0727532ba40a3957385a543a243a0727532a5b4a39442537053a243a3729541953194b091b0b960321073854253a243a37260527032b3514351b051405132502150654095305310
private theorem box23860_12_gram44_checked : box23860_12_gram44.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box23860_12_gram44_run (by decide +kernel)

private def box23860_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram43_right.bind (run row23860Orientation.signs 32 0xa59895a798a597a59785a87598b39853a5439543a532b9a094a0ba40a3b9a0b9a072ba40a243a07270323210a39542532153a543a2433210a394a541954194b091b0b960b3514351b0514051215095305310))).map Grid.toRows)
private def box23860_12_gram45_run0 : Option (Grid 12) := box23860_12_gram45_run0Rows.map Grid.ofRows
private theorem box23860_12_gram45_run0_eq : (box23860_12_gram43_right.bind (run row23860Orientation.signs 32 0xa59895a798a597a59785a87598b39853a5439543a532b9a094a0ba40a3b9a0b9a072ba40a243a07270323210a39542532153a543a2433210a394a541954194b091b0b960b3514351b0514051215095305310)) = box23860_12_gram45_run0 := by decide +kernel

private def box23860_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram45_run0.bind (run row23860Orientation.signs 9 0xa59895a798a597a59785a87598b39853a543))).map Grid.toRows)
private def box23860_12_gram45_run32 : Option (Grid 12) := box23860_12_gram45_run32Rows.map Grid.ofRows
private theorem box23860_12_gram45_run32_eq : (box23860_12_gram45_run0.bind (run row23860Orientation.signs 9 0xa59895a798a597a59785a87598b39853a543)) = box23860_12_gram45_run32 := by decide +kernel

private theorem box23860_12_gram45_run : box23860_12_gram43_right.bind (run row23860Orientation.signs 41 0xa59895a798a597a59785a87598b39853a5439543a532b9a094a0ba40a3b9a0b9a072ba40a243a07270323210a39542532153a543a2433210a394a541954194b091b0b960b3514351b0514051215095305310) = box23860_12_gram45_run32 :=
  run_from_eq row23860Orientation.signs 32 9 0xa59895a798a597a59785a87598b39853a5439543a532b9a094a0ba40a3b9a0b9a072ba40a243a07270323210a39542532153a543a2433210a394a541954194b091b0b960b3514351b0514051215095305310 box23860_12_gram45_run0_eq (box23860_12_gram45_run32_eq)

def box23860_12_gram45 : Tree 12 := .close 41 0xa59895a798a597a59785a87598b39853a5439543a532b9a094a0ba40a3b9a0b9a072ba40a243a07270323210a39542532153a543a2433210a394a541954194b091b0b960b3514351b0514051215095305310
private theorem box23860_12_gram45_checked : box23860_12_gram45.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box23860_12_gram45_run (by decide +kernel)

def box23860_12_gram43 : Tree 12 := .split 3 0x4253435154b1 0 5 (195902434476526) box23860_12_gram44 box23860_12_gram45
private theorem box23860_12_gram43_checked : box23860_12_gram43.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box23860_12_gram43_run box23860_12_gram43_left_eq box23860_12_gram43_right_eq box23860_12_gram44_checked box23860_12_gram45_checked

def box23860_12_gram35 : Tree 12 := .split 2 0x73855310 1 11 (101493843031802) box23860_12_gram36 box23860_12_gram43
private theorem box23860_12_gram35_checked : box23860_12_gram35.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box23860_12_gram35_run box23860_12_gram35_left_eq box23860_12_gram35_right_eq box23860_12_gram36_checked box23860_12_gram43_checked

def box23860_12_gram27 : Tree 12 := .split 1 0x54b1 0 5 (185615652419476) box23860_12_gram28 box23860_12_gram35
theorem box23860_12_gram27_checked : box23860_12_gram27.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_12_gram27_run box23860_12_gram27_left_eq box23860_12_gram27_right_eq box23860_12_gram28_checked box23860_12_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
