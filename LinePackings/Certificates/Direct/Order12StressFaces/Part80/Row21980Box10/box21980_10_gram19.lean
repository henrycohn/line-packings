module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box10.Bounds

/-! # Gram checks for row 21980 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21980_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram1_right.bind (run row21980Orientation.signs 5 0x54327032432121303210))).map Grid.toRows)
private def box21980_10_gram19_run0 : Option (Grid 12) := box21980_10_gram19_run0Rows.map Grid.ofRows
private theorem box21980_10_gram19_run0_eq : (box21980_10_gram1_right.bind (run row21980Orientation.signs 5 0x54327032432121303210)) = box21980_10_gram19_run0 := by decide +kernel

private theorem box21980_10_gram19_run : box21980_10_gram1_right.bind (run row21980Orientation.signs 5 0x54327032432121303210) = box21980_10_gram19_run0 :=
  box21980_10_gram19_run0_eq

private def box21980_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram19_run0 0 0 1 6 (-123632349056587) false).map Grid.toRows)
private def box21980_10_gram19_left : Option (Grid 12) := box21980_10_gram19_leftRows.map Grid.ofRows
private theorem box21980_10_gram19_left_eq : splitChild? row21980Orientation.signs box21980_10_gram19_run0 0 0 1 6 (-123632349056587) false = box21980_10_gram19_left := by decide +kernel

private def box21980_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram19_run0 0 0 1 6 (-123632349056587) true).map Grid.toRows)
private def box21980_10_gram19_right : Option (Grid 12) := box21980_10_gram19_rightRows.map Grid.ofRows
private theorem box21980_10_gram19_right_eq : splitChild? row21980Orientation.signs box21980_10_gram19_run0 0 0 1 6 (-123632349056587) true = box21980_10_gram19_right := by decide +kernel

private def box21980_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram19_left.bind (run row21980Orientation.signs 1 0x6021))).map Grid.toRows)
private def box21980_10_gram20_run0 : Option (Grid 12) := box21980_10_gram20_run0Rows.map Grid.ofRows
private theorem box21980_10_gram20_run0_eq : (box21980_10_gram19_left.bind (run row21980Orientation.signs 1 0x6021)) = box21980_10_gram20_run0 := by decide +kernel

private theorem box21980_10_gram20_run : box21980_10_gram19_left.bind (run row21980Orientation.signs 1 0x6021) = box21980_10_gram20_run0 :=
  box21980_10_gram20_run0_eq

def box21980_10_gram20 : Tree 12 := .close 1 0x6021
private theorem box21980_10_gram20_checked : box21980_10_gram20.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box21980_10_gram20_run (by decide +kernel)

private theorem box21980_10_gram21_run : box21980_10_gram19_right.bind (run row21980Orientation.signs 0 0x0) = box21980_10_gram19_right :=
  run_from_zero row21980Orientation.signs 0 box21980_10_gram19_right

private def box21980_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram19_right 0 0 1 6 (-109493383540343) false).map Grid.toRows)
private def box21980_10_gram21_left : Option (Grid 12) := box21980_10_gram21_leftRows.map Grid.ofRows
private theorem box21980_10_gram21_left_eq : splitChild? row21980Orientation.signs box21980_10_gram19_right 0 0 1 6 (-109493383540343) false = box21980_10_gram21_left := by decide +kernel

private def box21980_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram19_right 0 0 1 6 (-109493383540343) true).map Grid.toRows)
private def box21980_10_gram21_right : Option (Grid 12) := box21980_10_gram21_rightRows.map Grid.ofRows
private theorem box21980_10_gram21_right_eq : splitChild? row21980Orientation.signs box21980_10_gram19_right 0 0 1 6 (-109493383540343) true = box21980_10_gram21_right := by decide +kernel

private def box21980_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram21_left.bind (run row21980Orientation.signs 1 0x5461))).map Grid.toRows)
private def box21980_10_gram22_run0 : Option (Grid 12) := box21980_10_gram22_run0Rows.map Grid.ofRows
private theorem box21980_10_gram22_run0_eq : (box21980_10_gram21_left.bind (run row21980Orientation.signs 1 0x5461)) = box21980_10_gram22_run0 := by decide +kernel

private theorem box21980_10_gram22_run : box21980_10_gram21_left.bind (run row21980Orientation.signs 1 0x5461) = box21980_10_gram22_run0 :=
  box21980_10_gram22_run0_eq

private def box21980_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram22_run0 0 0 1 2 (96637891142234) false).map Grid.toRows)
private def box21980_10_gram22_left : Option (Grid 12) := box21980_10_gram22_leftRows.map Grid.ofRows
private theorem box21980_10_gram22_left_eq : splitChild? row21980Orientation.signs box21980_10_gram22_run0 0 0 1 2 (96637891142234) false = box21980_10_gram22_left := by decide +kernel

private def box21980_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram22_run0 0 0 1 2 (96637891142234) true).map Grid.toRows)
private def box21980_10_gram22_right : Option (Grid 12) := box21980_10_gram22_rightRows.map Grid.ofRows
private theorem box21980_10_gram22_right_eq : splitChild? row21980Orientation.signs box21980_10_gram22_run0 0 0 1 2 (96637891142234) true = box21980_10_gram22_right := by decide +kernel

private def box21980_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram22_left.bind (run row21980Orientation.signs 32 0x63b99043b352b251b6419460b1a5a1659043653243616031946063b9b352b251b641b1a5a165653263b9b352b251b641b1a5a165a13240516521542163215321432150213210))).map Grid.toRows)
private def box21980_10_gram23_run0 : Option (Grid 12) := box21980_10_gram23_run0Rows.map Grid.ofRows
private theorem box21980_10_gram23_run0_eq : (box21980_10_gram22_left.bind (run row21980Orientation.signs 32 0x63b99043b352b251b6419460b1a5a1659043653243616031946063b9b352b251b641b1a5a165653263b9b352b251b641b1a5a165a13240516521542163215321432150213210)) = box21980_10_gram23_run0 := by decide +kernel

private def box21980_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram23_run0.bind (run row21980Orientation.signs 3 0x63b99043b352))).map Grid.toRows)
private def box21980_10_gram23_run32 : Option (Grid 12) := box21980_10_gram23_run32Rows.map Grid.ofRows
private theorem box21980_10_gram23_run32_eq : (box21980_10_gram23_run0.bind (run row21980Orientation.signs 3 0x63b99043b352)) = box21980_10_gram23_run32 := by decide +kernel

private theorem box21980_10_gram23_run : box21980_10_gram22_left.bind (run row21980Orientation.signs 35 0x63b99043b352b251b6419460b1a5a1659043653243616031946063b9b352b251b641b1a5a165653263b9b352b251b641b1a5a165a13240516521542163215321432150213210) = box21980_10_gram23_run32 :=
  run_from_eq row21980Orientation.signs 32 3 0x63b99043b352b251b6419460b1a5a1659043653243616031946063b9b352b251b641b1a5a165653263b9b352b251b641b1a5a165a13240516521542163215321432150213210 box21980_10_gram23_run0_eq (box21980_10_gram23_run32_eq)

private def box21980_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram23_run32 0 0 1 6 (-116562866298465) false).map Grid.toRows)
private def box21980_10_gram23_left : Option (Grid 12) := box21980_10_gram23_leftRows.map Grid.ofRows
private theorem box21980_10_gram23_left_eq : splitChild? row21980Orientation.signs box21980_10_gram23_run32 0 0 1 6 (-116562866298465) false = box21980_10_gram23_left := by decide +kernel

private def box21980_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram23_run32 0 0 1 6 (-116562866298465) true).map Grid.toRows)
private def box21980_10_gram23_right : Option (Grid 12) := box21980_10_gram23_rightRows.map Grid.ofRows
private theorem box21980_10_gram23_right_eq : splitChild? row21980Orientation.signs box21980_10_gram23_run32 0 0 1 6 (-116562866298465) true = box21980_10_gram23_right := by decide +kernel

private def box21980_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram23_left.bind (run row21980Orientation.signs 1 0x6021))).map Grid.toRows)
private def box21980_10_gram24_run0 : Option (Grid 12) := box21980_10_gram24_run0Rows.map Grid.ofRows
private theorem box21980_10_gram24_run0_eq : (box21980_10_gram23_left.bind (run row21980Orientation.signs 1 0x6021)) = box21980_10_gram24_run0 := by decide +kernel

private theorem box21980_10_gram24_run : box21980_10_gram23_left.bind (run row21980Orientation.signs 1 0x6021) = box21980_10_gram24_run0 :=
  box21980_10_gram24_run0_eq

def box21980_10_gram24 : Tree 12 := .close 1 0x6021
private theorem box21980_10_gram24_checked : box21980_10_gram24.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box21980_10_gram24_run (by decide +kernel)

private def box21980_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram23_right.bind (run row21980Orientation.signs 32 0xb094b064906490434361405194b0b690b490946054ba63b9b4a5b065b0949043b352653243614051543194b0b690b4909460b640b21063b9b1a5a165b065b0949043b35265324361b641603194b0b6909460b24063b9b1a5a165b065b0949043b352b05265324361b641b690946063b9b296b1a5a16592439043b352b05265324361b64160319460923063b9b296b1a5a16592439043b35265324361b2514051b64160319460923063b9b4a5b1a5a1659043653254614361b64160319460))).map Grid.toRows)
private def box21980_10_gram25_run0 : Option (Grid 12) := box21980_10_gram25_run0Rows.map Grid.ofRows
private theorem box21980_10_gram25_run0_eq : (box21980_10_gram23_right.bind (run row21980Orientation.signs 32 0xb094b064906490434361405194b0b690b490946054ba63b9b4a5b065b0949043b352653243614051543194b0b690b4909460b640b21063b9b1a5a165b065b0949043b35265324361b641603194b0b6909460b24063b9b1a5a165b065b0949043b352b05265324361b641b690946063b9b296b1a5a16592439043b352b05265324361b64160319460923063b9b296b1a5a16592439043b35265324361b2514051b64160319460923063b9b4a5b1a5a1659043653254614361b64160319460)) = box21980_10_gram25_run0 := by decide +kernel

private def box21980_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram25_run0.bind (run row21980Orientation.signs 32 0xb094b064906490434361405194b0b690b490946054ba63b9b4a5b065b0949043b352653243614051543194b0b690b4909460b640b21063b9b1a5a165b065b0949043b35265324361b641603194b0b6909460b24063b9b1a5a165b065b0949043b352b05265324361b641b690946063b9b296b1a5a16592439043b352b052))).map Grid.toRows)
private def box21980_10_gram25_run32 : Option (Grid 12) := box21980_10_gram25_run32Rows.map Grid.ofRows
private theorem box21980_10_gram25_run32_eq : (box21980_10_gram25_run0.bind (run row21980Orientation.signs 32 0xb094b064906490434361405194b0b690b490946054ba63b9b4a5b065b0949043b352653243614051543194b0b690b4909460b640b21063b9b1a5a165b065b0949043b35265324361b641603194b0b6909460b24063b9b1a5a165b065b0949043b352b05265324361b641b690946063b9b296b1a5a16592439043b352b052)) = box21980_10_gram25_run32 := by decide +kernel

private def box21980_10_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram25_run32.bind (run row21980Orientation.signs 31 0xb094b064906490434361405194b0b690b490946054ba63b9b4a5b065b0949043b352653243614051543194b0b690b4909460b640b21063b9b1a5a165b065))).map Grid.toRows)
private def box21980_10_gram25_run64 : Option (Grid 12) := box21980_10_gram25_run64Rows.map Grid.ofRows
private theorem box21980_10_gram25_run64_eq : (box21980_10_gram25_run32.bind (run row21980Orientation.signs 31 0xb094b064906490434361405194b0b690b490946054ba63b9b4a5b065b0949043b352653243614051543194b0b690b4909460b640b21063b9b1a5a165b065)) = box21980_10_gram25_run64 := by decide +kernel

private theorem box21980_10_gram25_run : box21980_10_gram23_right.bind (run row21980Orientation.signs 95 0xb094b064906490434361405194b0b690b490946054ba63b9b4a5b065b0949043b352653243614051543194b0b690b4909460b640b21063b9b1a5a165b065b0949043b35265324361b641603194b0b6909460b24063b9b1a5a165b065b0949043b352b05265324361b641b690946063b9b296b1a5a16592439043b352b05265324361b64160319460923063b9b296b1a5a16592439043b35265324361b2514051b64160319460923063b9b4a5b1a5a1659043653254614361b64160319460) = box21980_10_gram25_run64 :=
  run_from_eq row21980Orientation.signs 32 63 0xb094b064906490434361405194b0b690b490946054ba63b9b4a5b065b0949043b352653243614051543194b0b690b4909460b640b21063b9b1a5a165b065b0949043b35265324361b641603194b0b6909460b24063b9b1a5a165b065b0949043b352b05265324361b641b690946063b9b296b1a5a16592439043b352b05265324361b64160319460923063b9b296b1a5a16592439043b35265324361b2514051b64160319460923063b9b4a5b1a5a1659043653254614361b64160319460 box21980_10_gram25_run0_eq (run_from_eq row21980Orientation.signs 32 31 0xb094b064906490434361405194b0b690b490946054ba63b9b4a5b065b0949043b352653243614051543194b0b690b4909460b640b21063b9b1a5a165b065b0949043b35265324361b641603194b0b6909460b24063b9b1a5a165b065b0949043b352b05265324361b641b690946063b9b296b1a5a16592439043b352b052 box21980_10_gram25_run32_eq (box21980_10_gram25_run64_eq))

def box21980_10_gram25 : Tree 12 := .close 95 0xb094b064906490434361405194b0b690b490946054ba63b9b4a5b065b0949043b352653243614051543194b0b690b4909460b640b21063b9b1a5a165b065b0949043b35265324361b641603194b0b6909460b24063b9b1a5a165b065b0949043b352b05265324361b641b690946063b9b296b1a5a16592439043b352b05265324361b64160319460923063b9b296b1a5a16592439043b35265324361b2514051b64160319460923063b9b4a5b1a5a1659043653254614361b64160319460
private theorem box21980_10_gram25_checked : box21980_10_gram25.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box21980_10_gram25_run (by decide +kernel)

def box21980_10_gram23 : Tree 12 := .split 35 0x63b99043b352b251b6419460b1a5a1659043653243616031946063b9b352b251b641b1a5a165653263b9b352b251b641b1a5a165a13240516521542163215321432150213210 1 6 (-116562866298465) box21980_10_gram24 box21980_10_gram25
private theorem box21980_10_gram23_checked : box21980_10_gram23.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box21980_10_gram23_run box21980_10_gram23_left_eq box21980_10_gram23_right_eq box21980_10_gram24_checked box21980_10_gram25_checked

private def box21980_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram22_right.bind (run row21980Orientation.signs 1 0x6021))).map Grid.toRows)
private def box21980_10_gram26_run0 : Option (Grid 12) := box21980_10_gram26_run0Rows.map Grid.ofRows
private theorem box21980_10_gram26_run0_eq : (box21980_10_gram22_right.bind (run row21980Orientation.signs 1 0x6021)) = box21980_10_gram26_run0 := by decide +kernel

private theorem box21980_10_gram26_run : box21980_10_gram22_right.bind (run row21980Orientation.signs 1 0x6021) = box21980_10_gram26_run0 :=
  box21980_10_gram26_run0_eq

def box21980_10_gram26 : Tree 12 := .close 1 0x6021
private theorem box21980_10_gram26_checked : box21980_10_gram26.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box21980_10_gram26_run (by decide +kernel)

def box21980_10_gram22 : Tree 12 := .split 1 0x5461 1 2 (96637891142234) box21980_10_gram23 box21980_10_gram26
private theorem box21980_10_gram22_checked : box21980_10_gram22.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box21980_10_gram22_run box21980_10_gram22_left_eq box21980_10_gram22_right_eq box21980_10_gram23_checked box21980_10_gram26_checked

private def box21980_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram21_right.bind (run row21980Orientation.signs 3 0x716474205461))).map Grid.toRows)
private def box21980_10_gram27_run0 : Option (Grid 12) := box21980_10_gram27_run0Rows.map Grid.ofRows
private theorem box21980_10_gram27_run0_eq : (box21980_10_gram21_right.bind (run row21980Orientation.signs 3 0x716474205461)) = box21980_10_gram27_run0 := by decide +kernel

private theorem box21980_10_gram27_run : box21980_10_gram21_right.bind (run row21980Orientation.signs 3 0x716474205461) = box21980_10_gram27_run0 :=
  box21980_10_gram27_run0_eq

private def box21980_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram27_run0 0 0 1 2 (96637891142234) false).map Grid.toRows)
private def box21980_10_gram27_left : Option (Grid 12) := box21980_10_gram27_leftRows.map Grid.ofRows
private theorem box21980_10_gram27_left_eq : splitChild? row21980Orientation.signs box21980_10_gram27_run0 0 0 1 2 (96637891142234) false = box21980_10_gram27_left := by decide +kernel

private def box21980_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram27_run0 0 0 1 2 (96637891142234) true).map Grid.toRows)
private def box21980_10_gram27_right : Option (Grid 12) := box21980_10_gram27_rightRows.map Grid.ofRows
private theorem box21980_10_gram27_right_eq : splitChild? row21980Orientation.signs box21980_10_gram27_run0 0 0 1 2 (96637891142234) true = box21980_10_gram27_right := by decide +kernel

private def box21980_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram27_left.bind (run row21980Orientation.signs 19 0x63727385753273857532b021b1a57385a152b052a1327451b251542153214321502171203210))).map Grid.toRows)
private def box21980_10_gram28_run0 : Option (Grid 12) := box21980_10_gram28_run0Rows.map Grid.ofRows
private theorem box21980_10_gram28_run0_eq : (box21980_10_gram27_left.bind (run row21980Orientation.signs 19 0x63727385753273857532b021b1a57385a152b052a1327451b251542153214321502171203210)) = box21980_10_gram28_run0 := by decide +kernel

private theorem box21980_10_gram28_run : box21980_10_gram27_left.bind (run row21980Orientation.signs 19 0x63727385753273857532b021b1a57385a152b052a1327451b251542153214321502171203210) = box21980_10_gram28_run0 :=
  box21980_10_gram28_run0_eq

private def box21980_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram28_run0 0 0 1 6 (-102423900782221) false).map Grid.toRows)
private def box21980_10_gram28_left : Option (Grid 12) := box21980_10_gram28_leftRows.map Grid.ofRows
private theorem box21980_10_gram28_left_eq : splitChild? row21980Orientation.signs box21980_10_gram28_run0 0 0 1 6 (-102423900782221) false = box21980_10_gram28_left := by decide +kernel

private def box21980_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram28_run0 0 0 1 6 (-102423900782221) true).map Grid.toRows)
private def box21980_10_gram28_right : Option (Grid 12) := box21980_10_gram28_rightRows.map Grid.ofRows
private theorem box21980_10_gram28_right_eq : splitChild? row21980Orientation.signs box21980_10_gram28_run0 0 0 1 6 (-102423900782221) true = box21980_10_gram28_right := by decide +kernel

private def box21980_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram28_left.bind (run row21980Orientation.signs 6 0x4051b641b4a5706254616031))).map Grid.toRows)
private def box21980_10_gram29_run0 : Option (Grid 12) := box21980_10_gram29_run0Rows.map Grid.ofRows
private theorem box21980_10_gram29_run0_eq : (box21980_10_gram28_left.bind (run row21980Orientation.signs 6 0x4051b641b4a5706254616031)) = box21980_10_gram29_run0 := by decide +kernel

private theorem box21980_10_gram29_run : box21980_10_gram28_left.bind (run row21980Orientation.signs 6 0x4051b641b4a5706254616031) = box21980_10_gram29_run0 :=
  box21980_10_gram29_run0_eq

private def box21980_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram29_run0 0 0 1 2 (91632751059556) false).map Grid.toRows)
private def box21980_10_gram29_left : Option (Grid 12) := box21980_10_gram29_leftRows.map Grid.ofRows
private theorem box21980_10_gram29_left_eq : splitChild? row21980Orientation.signs box21980_10_gram29_run0 0 0 1 2 (91632751059556) false = box21980_10_gram29_left := by decide +kernel

private def box21980_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram29_run0 0 0 1 2 (91632751059556) true).map Grid.toRows)
private def box21980_10_gram29_right : Option (Grid 12) := box21980_10_gram29_rightRows.map Grid.ofRows
private theorem box21980_10_gram29_right_eq : splitChild? row21980Orientation.signs box21980_10_gram29_run0 0 0 1 2 (91632751059556) true = box21980_10_gram29_right := by decide +kernel

private def box21980_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram29_left.bind (run row21980Orientation.signs 32 0x63b5b365b394436194b0b690b4909460b6406310b065b0949043653243616031b6909460631063b99043b352b0524361b251b6416031946063b9b4a5b1a59043b352a152a1424051b241542153214321502194603210))).map Grid.toRows)
private def box21980_10_gram30_run0 : Option (Grid 12) := box21980_10_gram30_run0Rows.map Grid.ofRows
private theorem box21980_10_gram30_run0_eq : (box21980_10_gram29_left.bind (run row21980Orientation.signs 32 0x63b5b365b394436194b0b690b4909460b6406310b065b0949043653243616031b6909460631063b99043b352b0524361b251b6416031946063b9b4a5b1a59043b352a152a1424051b241542153214321502194603210)) = box21980_10_gram30_run0 := by decide +kernel

private def box21980_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram30_run0.bind (run row21980Orientation.signs 11 0x63b5b365b394436194b0b690b4909460b6406310b065))).map Grid.toRows)
private def box21980_10_gram30_run32 : Option (Grid 12) := box21980_10_gram30_run32Rows.map Grid.ofRows
private theorem box21980_10_gram30_run32_eq : (box21980_10_gram30_run0.bind (run row21980Orientation.signs 11 0x63b5b365b394436194b0b690b4909460b6406310b065)) = box21980_10_gram30_run32 := by decide +kernel

private theorem box21980_10_gram30_run : box21980_10_gram29_left.bind (run row21980Orientation.signs 43 0x63b5b365b394436194b0b690b4909460b6406310b065b0949043653243616031b6909460631063b99043b352b0524361b251b6416031946063b9b4a5b1a59043b352a152a1424051b241542153214321502194603210) = box21980_10_gram30_run32 :=
  run_from_eq row21980Orientation.signs 32 11 0x63b5b365b394436194b0b690b4909460b6406310b065b0949043653243616031b6909460631063b99043b352b0524361b251b6416031946063b9b4a5b1a59043b352a152a1424051b241542153214321502194603210 box21980_10_gram30_run0_eq (box21980_10_gram30_run32_eq)

def box21980_10_gram30 : Tree 12 := .close 43 0x63b5b365b394436194b0b690b4909460b6406310b065b0949043653243616031b6909460631063b99043b352b0524361b251b6416031946063b9b4a5b1a59043b352a152a1424051b241542153214321502194603210
private theorem box21980_10_gram30_checked : box21980_10_gram30.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box21980_10_gram30_run (by decide +kernel)

private def box21980_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram29_right.bind (run row21980Orientation.signs 32 0xa5b454615421b49094604276b065b0949043653274614361432194b0b6909460712063b9b0964276b065b69390437062b352653274614361b251b6416031946063b9b4a5b1a590436372b352a152a1327132b251405154217321532143215021946071203210))).map Grid.toRows)
private def box21980_10_gram31_run0 : Option (Grid 12) := box21980_10_gram31_run0Rows.map Grid.ofRows
private theorem box21980_10_gram31_run0_eq : (box21980_10_gram29_right.bind (run row21980Orientation.signs 32 0xa5b454615421b49094604276b065b0949043653274614361432194b0b6909460712063b9b0964276b065b69390437062b352653274614361b251b6416031946063b9b4a5b1a590436372b352a152a1327132b251405154217321532143215021946071203210)) = box21980_10_gram31_run0 := by decide +kernel

private def box21980_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram31_run0.bind (run row21980Orientation.signs 19 0xa5b454615421b49094604276b065b0949043653274614361432194b0b6909460712063b9b096))).map Grid.toRows)
private def box21980_10_gram31_run32 : Option (Grid 12) := box21980_10_gram31_run32Rows.map Grid.ofRows
private theorem box21980_10_gram31_run32_eq : (box21980_10_gram31_run0.bind (run row21980Orientation.signs 19 0xa5b454615421b49094604276b065b0949043653274614361432194b0b6909460712063b9b096)) = box21980_10_gram31_run32 := by decide +kernel

private theorem box21980_10_gram31_run : box21980_10_gram29_right.bind (run row21980Orientation.signs 51 0xa5b454615421b49094604276b065b0949043653274614361432194b0b6909460712063b9b0964276b065b69390437062b352653274614361b251b6416031946063b9b4a5b1a590436372b352a152a1327132b251405154217321532143215021946071203210) = box21980_10_gram31_run32 :=
  run_from_eq row21980Orientation.signs 32 19 0xa5b454615421b49094604276b065b0949043653274614361432194b0b6909460712063b9b0964276b065b69390437062b352653274614361b251b6416031946063b9b4a5b1a590436372b352a152a1327132b251405154217321532143215021946071203210 box21980_10_gram31_run0_eq (box21980_10_gram31_run32_eq)

def box21980_10_gram31 : Tree 12 := .close 51 0xa5b454615421b49094604276b065b0949043653274614361432194b0b6909460712063b9b0964276b065b69390437062b352653274614361b251b6416031946063b9b4a5b1a590436372b352a152a1327132b251405154217321532143215021946071203210
private theorem box21980_10_gram31_checked : box21980_10_gram31.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box21980_10_gram31_run (by decide +kernel)

def box21980_10_gram29 : Tree 12 := .split 6 0x4051b641b4a5706254616031 1 2 (91632751059556) box21980_10_gram30 box21980_10_gram31
private theorem box21980_10_gram29_checked : box21980_10_gram29.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box21980_10_gram29_run box21980_10_gram29_left_eq box21980_10_gram29_right_eq box21980_10_gram30_checked box21980_10_gram31_checked

private def box21980_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram28_right.bind (run row21980Orientation.signs 21 0xb096904394609043946090439460904394609043946042767461436140516310716470625461b6416031))).map Grid.toRows)
private def box21980_10_gram32_run0 : Option (Grid 12) := box21980_10_gram32_run0Rows.map Grid.ofRows
private theorem box21980_10_gram32_run0_eq : (box21980_10_gram28_right.bind (run row21980Orientation.signs 21 0xb096904394609043946090439460904394609043946042767461436140516310716470625461b6416031)) = box21980_10_gram32_run0 := by decide +kernel

private theorem box21980_10_gram32_run : box21980_10_gram28_right.bind (run row21980Orientation.signs 21 0xb096904394609043946090439460904394609043946042767461436140516310716470625461b6416031) = box21980_10_gram32_run0 :=
  box21980_10_gram32_run0_eq

private def box21980_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram32_run0 0 0 1 2 (91632751059556) false).map Grid.toRows)
private def box21980_10_gram32_left : Option (Grid 12) := box21980_10_gram32_leftRows.map Grid.ofRows
private theorem box21980_10_gram32_left_eq : splitChild? row21980Orientation.signs box21980_10_gram32_run0 0 0 1 2 (91632751059556) false = box21980_10_gram32_left := by decide +kernel

private def box21980_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram32_run0 0 0 1 2 (91632751059556) true).map Grid.toRows)
private def box21980_10_gram32_right : Option (Grid 12) := box21980_10_gram32_rightRows.map Grid.ofRows
private theorem box21980_10_gram32_right_eq : splitChild? row21980Orientation.signs box21980_10_gram32_run0 0 0 1 2 (91632751059556) true = box21980_10_gram32_right := by decide +kernel

private def box21980_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram32_left.bind (run row21980Orientation.signs 3 0x643163214321))).map Grid.toRows)
private def box21980_10_gram33_run0 : Option (Grid 12) := box21980_10_gram33_run0Rows.map Grid.ofRows
private theorem box21980_10_gram33_run0_eq : (box21980_10_gram32_left.bind (run row21980Orientation.signs 3 0x643163214321)) = box21980_10_gram33_run0 := by decide +kernel

private theorem box21980_10_gram33_run : box21980_10_gram32_left.bind (run row21980Orientation.signs 3 0x643163214321) = box21980_10_gram33_run0 :=
  box21980_10_gram33_run0_eq

def box21980_10_gram33 : Tree 12 := .close 3 0x643163214321
private theorem box21980_10_gram33_checked : box21980_10_gram33.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box21980_10_gram33_run (by decide +kernel)

private def box21980_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram32_right.bind (run row21980Orientation.signs 32 0x40b9b4a5b065b693946354639043b35265324361632194606310b21063b9b09490434051b64160315421946063b94276b4a5b0659043b352b05265327461b25140515421532143215021b690946071203210))).map Grid.toRows)
private def box21980_10_gram34_run0 : Option (Grid 12) := box21980_10_gram34_run0Rows.map Grid.ofRows
private theorem box21980_10_gram34_run0_eq : (box21980_10_gram32_right.bind (run row21980Orientation.signs 32 0x40b9b4a5b065b693946354639043b35265324361632194606310b21063b9b09490434051b64160315421946063b94276b4a5b0659043b352b05265327461b25140515421532143215021b690946071203210)) = box21980_10_gram34_run0 := by decide +kernel

private def box21980_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram34_run0.bind (run row21980Orientation.signs 9 0x40b9b4a5b065b693946354639043b3526532))).map Grid.toRows)
private def box21980_10_gram34_run32 : Option (Grid 12) := box21980_10_gram34_run32Rows.map Grid.ofRows
private theorem box21980_10_gram34_run32_eq : (box21980_10_gram34_run0.bind (run row21980Orientation.signs 9 0x40b9b4a5b065b693946354639043b3526532)) = box21980_10_gram34_run32 := by decide +kernel

private theorem box21980_10_gram34_run : box21980_10_gram32_right.bind (run row21980Orientation.signs 41 0x40b9b4a5b065b693946354639043b35265324361632194606310b21063b9b09490434051b64160315421946063b94276b4a5b0659043b352b05265327461b25140515421532143215021b690946071203210) = box21980_10_gram34_run32 :=
  run_from_eq row21980Orientation.signs 32 9 0x40b9b4a5b065b693946354639043b35265324361632194606310b21063b9b09490434051b64160315421946063b94276b4a5b0659043b352b05265327461b25140515421532143215021b690946071203210 box21980_10_gram34_run0_eq (box21980_10_gram34_run32_eq)

def box21980_10_gram34 : Tree 12 := .close 41 0x40b9b4a5b065b693946354639043b35265324361632194606310b21063b9b09490434051b64160315421946063b94276b4a5b0659043b352b05265327461b25140515421532143215021b690946071203210
private theorem box21980_10_gram34_checked : box21980_10_gram34.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box21980_10_gram34_run (by decide +kernel)

def box21980_10_gram32 : Tree 12 := .split 21 0xb096904394609043946090439460904394609043946042767461436140516310716470625461b6416031 1 2 (91632751059556) box21980_10_gram33 box21980_10_gram34
private theorem box21980_10_gram32_checked : box21980_10_gram32.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box21980_10_gram32_run box21980_10_gram32_left_eq box21980_10_gram32_right_eq box21980_10_gram33_checked box21980_10_gram34_checked

def box21980_10_gram28 : Tree 12 := .split 19 0x63727385753273857532b021b1a57385a152b052a1327451b251542153214321502171203210 1 6 (-102423900782221) box21980_10_gram29 box21980_10_gram32
private theorem box21980_10_gram28_checked : box21980_10_gram28.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box21980_10_gram28_run box21980_10_gram28_left_eq box21980_10_gram28_right_eq box21980_10_gram29_checked box21980_10_gram32_checked

private def box21980_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram27_right.bind (run row21980Orientation.signs 32 0x738563727532a13271324051542153215021946021307120321042767385607275327461405154215321213071203210713270322130321073857451542153215021213071203210))).map Grid.toRows)
private def box21980_10_gram35_run0 : Option (Grid 12) := box21980_10_gram35_run0Rows.map Grid.ofRows
private theorem box21980_10_gram35_run0_eq : (box21980_10_gram27_right.bind (run row21980Orientation.signs 32 0x738563727532a13271324051542153215021946021307120321042767385607275327461405154215321213071203210713270322130321073857451542153215021213071203210)) = box21980_10_gram35_run0 := by decide +kernel

private def box21980_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram35_run0.bind (run row21980Orientation.signs 4 0x738563727532a132))).map Grid.toRows)
private def box21980_10_gram35_run32 : Option (Grid 12) := box21980_10_gram35_run32Rows.map Grid.ofRows
private theorem box21980_10_gram35_run32_eq : (box21980_10_gram35_run0.bind (run row21980Orientation.signs 4 0x738563727532a132)) = box21980_10_gram35_run32 := by decide +kernel

private theorem box21980_10_gram35_run : box21980_10_gram27_right.bind (run row21980Orientation.signs 36 0x738563727532a13271324051542153215021946021307120321042767385607275327461405154215321213071203210713270322130321073857451542153215021213071203210) = box21980_10_gram35_run32 :=
  run_from_eq row21980Orientation.signs 32 4 0x738563727532a13271324051542153215021946021307120321042767385607275327461405154215321213071203210713270322130321073857451542153215021213071203210 box21980_10_gram35_run0_eq (box21980_10_gram35_run32_eq)

private def box21980_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram35_run32 0 0 1 6 (-102423900782221) false).map Grid.toRows)
private def box21980_10_gram35_left : Option (Grid 12) := box21980_10_gram35_leftRows.map Grid.ofRows
private theorem box21980_10_gram35_left_eq : splitChild? row21980Orientation.signs box21980_10_gram35_run32 0 0 1 6 (-102423900782221) false = box21980_10_gram35_left := by decide +kernel

private def box21980_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram35_run32 0 0 1 6 (-102423900782221) true).map Grid.toRows)
private def box21980_10_gram35_right : Option (Grid 12) := box21980_10_gram35_rightRows.map Grid.ofRows
private theorem box21980_10_gram35_right_eq : splitChild? row21980Orientation.signs box21980_10_gram35_run32 0 0 1 6 (-102423900782221) true = box21980_10_gram35_right := by decide +kernel

private def box21980_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram35_left.bind (run row21980Orientation.signs 32 0xb064b693b352b2614051b690b640b21054ba63b9b396b4a5b065b094b6939043b35265325432436194b0b4909460b640b21063b9b396b065b0949043b35294b0b6909460b296b096b06592439043653243616031b6909460923063b9b0969043b352b052b2514051b6419460b1a59043a14254614361426160316321))).map Grid.toRows)
private def box21980_10_gram36_run0 : Option (Grid 12) := box21980_10_gram36_run0Rows.map Grid.ofRows
private theorem box21980_10_gram36_run0_eq : (box21980_10_gram35_left.bind (run row21980Orientation.signs 32 0xb064b693b352b2614051b690b640b21054ba63b9b396b4a5b065b094b6939043b35265325432436194b0b4909460b640b21063b9b396b065b0949043b35294b0b6909460b296b096b06592439043653243616031b6909460923063b9b0969043b352b052b2514051b6419460b1a59043a14254614361426160316321)) = box21980_10_gram36_run0 := by decide +kernel

private def box21980_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram36_run0.bind (run row21980Orientation.signs 30 0xb064b693b352b2614051b690b640b21054ba63b9b396b4a5b065b094b6939043b35265325432436194b0b4909460b640b21063b9b396b065b0949043))).map Grid.toRows)
private def box21980_10_gram36_run32 : Option (Grid 12) := box21980_10_gram36_run32Rows.map Grid.ofRows
private theorem box21980_10_gram36_run32_eq : (box21980_10_gram36_run0.bind (run row21980Orientation.signs 30 0xb064b693b352b2614051b690b640b21054ba63b9b396b4a5b065b094b6939043b35265325432436194b0b4909460b640b21063b9b396b065b0949043)) = box21980_10_gram36_run32 := by decide +kernel

private theorem box21980_10_gram36_run : box21980_10_gram35_left.bind (run row21980Orientation.signs 62 0xb064b693b352b2614051b690b640b21054ba63b9b396b4a5b065b094b6939043b35265325432436194b0b4909460b640b21063b9b396b065b0949043b35294b0b6909460b296b096b06592439043653243616031b6909460923063b9b0969043b352b052b2514051b6419460b1a59043a14254614361426160316321) = box21980_10_gram36_run32 :=
  run_from_eq row21980Orientation.signs 32 30 0xb064b693b352b2614051b690b640b21054ba63b9b396b4a5b065b094b6939043b35265325432436194b0b4909460b640b21063b9b396b065b0949043b35294b0b6909460b296b096b06592439043653243616031b6909460923063b9b0969043b352b052b2514051b6419460b1a59043a14254614361426160316321 box21980_10_gram36_run0_eq (box21980_10_gram36_run32_eq)

def box21980_10_gram36 : Tree 12 := .close 62 0xb064b693b352b2614051b690b640b21054ba63b9b396b4a5b065b094b6939043b35265325432436194b0b4909460b640b21063b9b396b065b0949043b35294b0b6909460b296b096b06592439043653243616031b6909460923063b9b0969043b352b052b2514051b6419460b1a59043a14254614361426160316321
private theorem box21980_10_gram36_checked : box21980_10_gram36.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box21980_10_gram36_run (by decide +kernel)

private def box21980_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram35_right.bind (run row21980Orientation.signs 20 0x9043946090439460904394604361603163b9b352b251b641b1a5a142405154216310427674616031))).map Grid.toRows)
private def box21980_10_gram37_run0 : Option (Grid 12) := box21980_10_gram37_run0Rows.map Grid.ofRows
private theorem box21980_10_gram37_run0_eq : (box21980_10_gram35_right.bind (run row21980Orientation.signs 20 0x9043946090439460904394604361603163b9b352b251b641b1a5a142405154216310427674616031)) = box21980_10_gram37_run0 := by decide +kernel

private theorem box21980_10_gram37_run : box21980_10_gram35_right.bind (run row21980Orientation.signs 20 0x9043946090439460904394604361603163b9b352b251b641b1a5a142405154216310427674616031) = box21980_10_gram37_run0 :=
  box21980_10_gram37_run0_eq

private def box21980_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram37_run0 0 0 1 2 (100301785731597) false).map Grid.toRows)
private def box21980_10_gram37_left : Option (Grid 12) := box21980_10_gram37_leftRows.map Grid.ofRows
private theorem box21980_10_gram37_left_eq : splitChild? row21980Orientation.signs box21980_10_gram37_run0 0 0 1 2 (100301785731597) false = box21980_10_gram37_left := by decide +kernel

private def box21980_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram37_run0 0 0 1 2 (100301785731597) true).map Grid.toRows)
private def box21980_10_gram37_right : Option (Grid 12) := box21980_10_gram37_rightRows.map Grid.ofRows
private theorem box21980_10_gram37_right_eq : splitChild? row21980Orientation.signs box21980_10_gram37_run0 0 0 1 2 (100301785731597) true = box21980_10_gram37_right := by decide +kernel

private def box21980_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram37_left.bind (run row21980Orientation.signs 32 0xb490946040b9b4a5b065b094b6939043b352653254614361542194b0b4909460b24063b9b396b0964276b4a5b065b6939043b352653274614361b2514051b6416031542194b0946063b94276b4a5b1a5b065b69390436372b352b0526532a13271327461b251405154217321532143215021946071203210))).map Grid.toRows)
private def box21980_10_gram38_run0 : Option (Grid 12) := box21980_10_gram38_run0Rows.map Grid.ofRows
private theorem box21980_10_gram38_run0_eq : (box21980_10_gram37_left.bind (run row21980Orientation.signs 32 0xb490946040b9b4a5b065b094b6939043b352653254614361542194b0b4909460b24063b9b396b0964276b4a5b065b6939043b352653274614361b2514051b6416031542194b0946063b94276b4a5b1a5b065b69390436372b352b0526532a13271327461b251405154217321532143215021946071203210)) = box21980_10_gram38_run0 := by decide +kernel

private def box21980_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram38_run0.bind (run row21980Orientation.signs 28 0xb490946040b9b4a5b065b094b6939043b352653254614361542194b0b4909460b24063b9b396b0964276b4a5b065b6939043b35265327461))).map Grid.toRows)
private def box21980_10_gram38_run32 : Option (Grid 12) := box21980_10_gram38_run32Rows.map Grid.ofRows
private theorem box21980_10_gram38_run32_eq : (box21980_10_gram38_run0.bind (run row21980Orientation.signs 28 0xb490946040b9b4a5b065b094b6939043b352653254614361542194b0b4909460b24063b9b396b0964276b4a5b065b6939043b35265327461)) = box21980_10_gram38_run32 := by decide +kernel

private theorem box21980_10_gram38_run : box21980_10_gram37_left.bind (run row21980Orientation.signs 60 0xb490946040b9b4a5b065b094b6939043b352653254614361542194b0b4909460b24063b9b396b0964276b4a5b065b6939043b352653274614361b2514051b6416031542194b0946063b94276b4a5b1a5b065b69390436372b352b0526532a13271327461b251405154217321532143215021946071203210) = box21980_10_gram38_run32 :=
  run_from_eq row21980Orientation.signs 32 28 0xb490946040b9b4a5b065b094b6939043b352653254614361542194b0b4909460b24063b9b396b0964276b4a5b065b6939043b352653274614361b2514051b6416031542194b0946063b94276b4a5b1a5b065b69390436372b352b0526532a13271327461b251405154217321532143215021946071203210 box21980_10_gram38_run0_eq (box21980_10_gram38_run32_eq)

def box21980_10_gram38 : Tree 12 := .close 60 0xb490946040b9b4a5b065b094b6939043b352653254614361542194b0b4909460b24063b9b396b0964276b4a5b065b6939043b352653274614361b2514051b6416031542194b0946063b94276b4a5b1a5b065b69390436372b352b0526532a13271327461b251405154217321532143215021946071203210
private theorem box21980_10_gram38_checked : box21980_10_gram38.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box21980_10_gram38_run (by decide +kernel)

private def box21980_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram37_right.bind (run row21980Orientation.signs 32 0xb094b064b6939043b3524361405154319460b24063b9b396b096b4a5b065b69390436372b3524361b251b6416031542173215321432194b0321063b94276b4a5b1a5b065b69390436372b352b052a1426532a1327461b251405154217321532143215021213071203210))).map Grid.toRows)
private def box21980_10_gram39_run0 : Option (Grid 12) := box21980_10_gram39_run0Rows.map Grid.ofRows
private theorem box21980_10_gram39_run0_eq : (box21980_10_gram37_right.bind (run row21980Orientation.signs 32 0xb094b064b6939043b3524361405154319460b24063b9b396b096b4a5b065b69390436372b3524361b251b6416031542173215321432194b0321063b94276b4a5b1a5b065b69390436372b352b052a1426532a1327461b251405154217321532143215021213071203210)) = box21980_10_gram39_run0 := by decide +kernel

private def box21980_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram39_run0.bind (run row21980Orientation.signs 21 0xb094b064b6939043b3524361405154319460b24063b9b396b096b4a5b065b69390436372b3524361b251))).map Grid.toRows)
private def box21980_10_gram39_run32 : Option (Grid 12) := box21980_10_gram39_run32Rows.map Grid.ofRows
private theorem box21980_10_gram39_run32_eq : (box21980_10_gram39_run0.bind (run row21980Orientation.signs 21 0xb094b064b6939043b3524361405154319460b24063b9b396b096b4a5b065b69390436372b3524361b251)) = box21980_10_gram39_run32 := by decide +kernel

private theorem box21980_10_gram39_run : box21980_10_gram37_right.bind (run row21980Orientation.signs 53 0xb094b064b6939043b3524361405154319460b24063b9b396b096b4a5b065b69390436372b3524361b251b6416031542173215321432194b0321063b94276b4a5b1a5b065b69390436372b352b052a1426532a1327461b251405154217321532143215021213071203210) = box21980_10_gram39_run32 :=
  run_from_eq row21980Orientation.signs 32 21 0xb094b064b6939043b3524361405154319460b24063b9b396b096b4a5b065b69390436372b3524361b251b6416031542173215321432194b0321063b94276b4a5b1a5b065b69390436372b352b052a1426532a1327461b251405154217321532143215021213071203210 box21980_10_gram39_run0_eq (box21980_10_gram39_run32_eq)

def box21980_10_gram39 : Tree 12 := .close 53 0xb094b064b6939043b3524361405154319460b24063b9b396b096b4a5b065b69390436372b3524361b251b6416031542173215321432194b0321063b94276b4a5b1a5b065b69390436372b352b052a1426532a1327461b251405154217321532143215021213071203210
private theorem box21980_10_gram39_checked : box21980_10_gram39.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box21980_10_gram39_run (by decide +kernel)

def box21980_10_gram37 : Tree 12 := .split 20 0x9043946090439460904394604361603163b9b352b251b641b1a5a142405154216310427674616031 1 2 (100301785731597) box21980_10_gram38 box21980_10_gram39
private theorem box21980_10_gram37_checked : box21980_10_gram37.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box21980_10_gram37_run box21980_10_gram37_left_eq box21980_10_gram37_right_eq box21980_10_gram38_checked box21980_10_gram39_checked

def box21980_10_gram35 : Tree 12 := .split 36 0x738563727532a13271324051542153215021946021307120321042767385607275327461405154215321213071203210713270322130321073857451542153215021213071203210 1 6 (-102423900782221) box21980_10_gram36 box21980_10_gram37
private theorem box21980_10_gram35_checked : box21980_10_gram35.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box21980_10_gram35_run box21980_10_gram35_left_eq box21980_10_gram35_right_eq box21980_10_gram36_checked box21980_10_gram37_checked

def box21980_10_gram27 : Tree 12 := .split 3 0x716474205461 1 2 (96637891142234) box21980_10_gram28 box21980_10_gram35
private theorem box21980_10_gram27_checked : box21980_10_gram27.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box21980_10_gram27_run box21980_10_gram27_left_eq box21980_10_gram27_right_eq box21980_10_gram28_checked box21980_10_gram35_checked

def box21980_10_gram21 : Tree 12 := .split 0 0x0 1 6 (-109493383540343) box21980_10_gram22 box21980_10_gram27
private theorem box21980_10_gram21_checked : box21980_10_gram21.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box21980_10_gram21_run box21980_10_gram21_left_eq box21980_10_gram21_right_eq box21980_10_gram22_checked box21980_10_gram27_checked

def box21980_10_gram19 : Tree 12 := .split 5 0x54327032432121303210 1 6 (-123632349056587) box21980_10_gram20 box21980_10_gram21
theorem box21980_10_gram19_checked : box21980_10_gram19.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box21980_10_gram19_run box21980_10_gram19_left_eq box21980_10_gram19_right_eq box21980_10_gram20_checked box21980_10_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
