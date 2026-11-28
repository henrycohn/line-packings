module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box02.Bounds

/-! # Gram checks for row 21995 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_2_gram2_run : box21995_2_gram1_left.bind (run row21995Orientation.signs 0 0x0) = box21995_2_gram1_left :=
  run_from_zero row21995Orientation.signs 0 box21995_2_gram1_left

private def box21995_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram1_left 0 0 0 5 (161737369898638) false).map Grid.toRows)
private def box21995_2_gram2_left : Option (Grid 12) := box21995_2_gram2_leftRows.map Grid.ofRows
private theorem box21995_2_gram2_left_eq : splitChild? row21995Orientation.signs box21995_2_gram1_left 0 0 0 5 (161737369898638) false = box21995_2_gram2_left := by decide +kernel

private def box21995_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram1_left 0 0 0 5 (161737369898638) true).map Grid.toRows)
private def box21995_2_gram2_right : Option (Grid 12) := box21995_2_gram2_rightRows.map Grid.ofRows
private theorem box21995_2_gram2_right_eq : splitChild? row21995Orientation.signs box21995_2_gram1_left 0 0 0 5 (161737369898638) true = box21995_2_gram2_right := by decide +kernel

private def box21995_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram2_left.bind (run row21995Orientation.signs 32 0xa194a164916361828672637286b176b1b781823194a0b690a690946021502130321086b9a1b8a0877385b1a461a482538153715380537053b052753271327032b25140515021b690a690b4902150b6402130532053103210a1b8a8b7a0877385b283825380537053b352b052753254b1b781b2515021b49021508130213053103210a8b77385b283825371538053b0527532b781b751b251b321502121502130532032107385b285718582537153502121505310))).map Grid.toRows)
private def box21995_2_gram3_run0 : Option (Grid 12) := box21995_2_gram3_run0Rows.map Grid.ofRows
private theorem box21995_2_gram3_run0_eq : (box21995_2_gram2_left.bind (run row21995Orientation.signs 32 0xa194a164916361828672637286b176b1b781823194a0b690a690946021502130321086b9a1b8a0877385b1a461a482538153715380537053b052753271327032b25140515021b690a690b4902150b6402130532053103210a1b8a8b7a0877385b283825380537053b352b052753254b1b781b2515021b49021508130213053103210a8b77385b283825371538053b0527532b781b751b251b321502121502130532032107385b285718582537153502121505310)) = box21995_2_gram3_run0 := by decide +kernel

private def box21995_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram3_run0.bind (run row21995Orientation.signs 32 0xa194a164916361828672637286b176b1b781823194a0b690a690946021502130321086b9a1b8a0877385b1a461a482538153715380537053b052753271327032b25140515021b690a690b4902150b6402130532053103210a1b8a8b7a0877385b283825380537053b352b052753254b1b781b251))).map Grid.toRows)
private def box21995_2_gram3_run32 : Option (Grid 12) := box21995_2_gram3_run32Rows.map Grid.ofRows
private theorem box21995_2_gram3_run32_eq : (box21995_2_gram3_run0.bind (run row21995Orientation.signs 32 0xa194a164916361828672637286b176b1b781823194a0b690a690946021502130321086b9a1b8a0877385b1a461a482538153715380537053b052753271327032b25140515021b690a690b4902150b6402130532053103210a1b8a8b7a0877385b283825380537053b352b052753254b1b781b251)) = box21995_2_gram3_run32 := by decide +kernel

private def box21995_2_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram3_run32.bind (run row21995Orientation.signs 26 0xa194a164916361828672637286b176b1b781823194a0b690a690946021502130321086b9a1b8a0877385b1a461a4825381537153))).map Grid.toRows)
private def box21995_2_gram3_run64 : Option (Grid 12) := box21995_2_gram3_run64Rows.map Grid.ofRows
private theorem box21995_2_gram3_run64_eq : (box21995_2_gram3_run32.bind (run row21995Orientation.signs 26 0xa194a164916361828672637286b176b1b781823194a0b690a690946021502130321086b9a1b8a0877385b1a461a4825381537153)) = box21995_2_gram3_run64 := by decide +kernel

private theorem box21995_2_gram3_run : box21995_2_gram2_left.bind (run row21995Orientation.signs 90 0xa194a164916361828672637286b176b1b781823194a0b690a690946021502130321086b9a1b8a0877385b1a461a482538153715380537053b052753271327032b25140515021b690a690b4902150b6402130532053103210a1b8a8b7a0877385b283825380537053b352b052753254b1b781b2515021b49021508130213053103210a8b77385b283825371538053b0527532b781b751b251b321502121502130532032107385b285718582537153502121505310) = box21995_2_gram3_run64 :=
  run_from_eq row21995Orientation.signs 32 58 0xa194a164916361828672637286b176b1b781823194a0b690a690946021502130321086b9a1b8a0877385b1a461a482538153715380537053b052753271327032b25140515021b690a690b4902150b6402130532053103210a1b8a8b7a0877385b283825380537053b352b052753254b1b781b2515021b49021508130213053103210a8b77385b283825371538053b0527532b781b751b251b321502121502130532032107385b285718582537153502121505310 box21995_2_gram3_run0_eq (run_from_eq row21995Orientation.signs 32 26 0xa194a164916361828672637286b176b1b781823194a0b690a690946021502130321086b9a1b8a0877385b1a461a482538153715380537053b052753271327032b25140515021b690a690b4902150b6402130532053103210a1b8a8b7a0877385b283825380537053b352b052753254b1b781b251 box21995_2_gram3_run32_eq (box21995_2_gram3_run64_eq))

def box21995_2_gram3 : Tree 12 := .close 90 0xa194a164916361828672637286b176b1b781823194a0b690a690946021502130321086b9a1b8a0877385b1a461a482538153715380537053b052753271327032b25140515021b690a690b4902150b6402130532053103210a1b8a8b7a0877385b283825380537053b352b052753254b1b781b2515021b49021508130213053103210a8b77385b283825371538053b0527532b781b751b251b321502121502130532032107385b285718582537153502121505310
private theorem box21995_2_gram3_checked : box21995_2_gram3.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box21995_2_gram3_run (by decide +kernel)

private def box21995_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram2_right.bind (run row21995Orientation.signs 1 0x7185))).map Grid.toRows)
private def box21995_2_gram4_run0 : Option (Grid 12) := box21995_2_gram4_run0Rows.map Grid.ofRows
private theorem box21995_2_gram4_run0_eq : (box21995_2_gram2_right.bind (run row21995Orientation.signs 1 0x7185)) = box21995_2_gram4_run0 := by decide +kernel

private theorem box21995_2_gram4_run : box21995_2_gram2_right.bind (run row21995Orientation.signs 1 0x7185) = box21995_2_gram4_run0 :=
  box21995_2_gram4_run0_eq

private def box21995_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram4_run0 0 0 1 11 (39396362540814) false).map Grid.toRows)
private def box21995_2_gram4_left : Option (Grid 12) := box21995_2_gram4_leftRows.map Grid.ofRows
private theorem box21995_2_gram4_left_eq : splitChild? row21995Orientation.signs box21995_2_gram4_run0 0 0 1 11 (39396362540814) false = box21995_2_gram4_left := by decide +kernel

private def box21995_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram4_run0 0 0 1 11 (39396362540814) true).map Grid.toRows)
private def box21995_2_gram4_right : Option (Grid 12) := box21995_2_gram4_rightRows.map Grid.ofRows
private theorem box21995_2_gram4_right_eq : splitChild? row21995Orientation.signs box21995_2_gram4_run0 0 0 1 11 (39396362540814) true = box21995_2_gram4_right := by decide +kernel

private def box21995_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram4_left.bind (run row21995Orientation.signs 27 0x90b4b0a490a4a094b4818451b051a051405194a040a984a7a5b174b1b4a154a1b781a051a541a1b8a8b7a1b581b571b554b1b781b751))).map Grid.toRows)
private def box21995_2_gram5_run0 : Option (Grid 12) := box21995_2_gram5_run0Rows.map Grid.ofRows
private theorem box21995_2_gram5_run0_eq : (box21995_2_gram4_left.bind (run row21995Orientation.signs 27 0x90b4b0a490a4a094b4818451b051a051405194a040a984a7a5b174b1b4a154a1b781a051a541a1b8a8b7a1b581b571b554b1b781b751)) = box21995_2_gram5_run0 := by decide +kernel

private theorem box21995_2_gram5_run : box21995_2_gram4_left.bind (run row21995Orientation.signs 27 0x90b4b0a490a4a094b4818451b051a051405194a040a984a7a5b174b1b4a154a1b781a051a541a1b8a8b7a1b581b571b554b1b781b751) = box21995_2_gram5_run0 :=
  box21995_2_gram5_run0_eq

def box21995_2_gram5 : Tree 12 := .close 27 0x90b4b0a490a4a094b4818451b051a051405194a040a984a7a5b174b1b4a154a1b781a051a541a1b8a8b7a1b581b571b554b1b781b751
private theorem box21995_2_gram5_checked : box21995_2_gram5.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box21995_2_gram5_run (by decide +kernel)

private theorem box21995_2_gram6_run : box21995_2_gram4_right.bind (run row21995Orientation.signs 0 0x0) = box21995_2_gram4_right :=
  run_from_zero row21995Orientation.signs 0 box21995_2_gram4_right

private def box21995_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram4_right 0 0 0 5 (183316780378975) false).map Grid.toRows)
private def box21995_2_gram6_left : Option (Grid 12) := box21995_2_gram6_leftRows.map Grid.ofRows
private theorem box21995_2_gram6_left_eq : splitChild? row21995Orientation.signs box21995_2_gram4_right 0 0 0 5 (183316780378975) false = box21995_2_gram6_left := by decide +kernel

private def box21995_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram4_right 0 0 0 5 (183316780378975) true).map Grid.toRows)
private def box21995_2_gram6_right : Option (Grid 12) := box21995_2_gram6_rightRows.map Grid.ofRows
private theorem box21995_2_gram6_right_eq : splitChild? row21995Orientation.signs box21995_2_gram4_right 0 0 0 5 (183316780378975) true = box21995_2_gram6_right := by decide +kernel

private def box21995_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram6_left.bind (run row21995Orientation.signs 9 0xb1a4a1b8a8b7b781b751b4907153b0515310))).map Grid.toRows)
private def box21995_2_gram7_run0 : Option (Grid 12) := box21995_2_gram7_run0Rows.map Grid.ofRows
private theorem box21995_2_gram7_run0_eq : (box21995_2_gram6_left.bind (run row21995Orientation.signs 9 0xb1a4a1b8a8b7b781b751b4907153b0515310)) = box21995_2_gram7_run0 := by decide +kernel

private theorem box21995_2_gram7_run : box21995_2_gram6_left.bind (run row21995Orientation.signs 9 0xb1a4a1b8a8b7b781b751b4907153b0515310) = box21995_2_gram7_run0 :=
  box21995_2_gram7_run0_eq

def box21995_2_gram7 : Tree 12 := .close 9 0xb1a4a1b8a8b7b781b751b4907153b0515310
private theorem box21995_2_gram7_checked : box21995_2_gram7.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box21995_2_gram7_run (by decide +kernel)

private def box21995_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram6_right.bind (run row21995Orientation.signs 28 0xa490946090a4a094a0b140b1b4a1b051a051a1b8a1b4b1a4b4a1a1b8a8b7b781b7517185a1b471537532b490321073852153b05121505310))).map Grid.toRows)
private def box21995_2_gram8_run0 : Option (Grid 12) := box21995_2_gram8_run0Rows.map Grid.ofRows
private theorem box21995_2_gram8_run0_eq : (box21995_2_gram6_right.bind (run row21995Orientation.signs 28 0xa490946090a4a094a0b140b1b4a1b051a051a1b8a1b4b1a4b4a1a1b8a8b7b781b7517185a1b471537532b490321073852153b05121505310)) = box21995_2_gram8_run0 := by decide +kernel

private theorem box21995_2_gram8_run : box21995_2_gram6_right.bind (run row21995Orientation.signs 28 0xa490946090a4a094a0b140b1b4a1b051a051a1b8a1b4b1a4b4a1a1b8a8b7b781b7517185a1b471537532b490321073852153b05121505310) = box21995_2_gram8_run0 :=
  box21995_2_gram8_run0_eq

def box21995_2_gram8 : Tree 12 := .close 28 0xa490946090a4a094a0b140b1b4a1b051a051a1b8a1b4b1a4b4a1a1b8a8b7b781b7517185a1b471537532b490321073852153b05121505310
private theorem box21995_2_gram8_checked : box21995_2_gram8.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box21995_2_gram8_run (by decide +kernel)

def box21995_2_gram6 : Tree 12 := .split 0 0x0 0 5 (183316780378975) box21995_2_gram7 box21995_2_gram8
private theorem box21995_2_gram6_checked : box21995_2_gram6.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box21995_2_gram6_run box21995_2_gram6_left_eq box21995_2_gram6_right_eq box21995_2_gram7_checked box21995_2_gram8_checked

def box21995_2_gram4 : Tree 12 := .split 1 0x7185 1 11 (39396362540814) box21995_2_gram5 box21995_2_gram6
private theorem box21995_2_gram4_checked : box21995_2_gram4.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box21995_2_gram4_run box21995_2_gram4_left_eq box21995_2_gram4_right_eq box21995_2_gram5_checked box21995_2_gram6_checked

def box21995_2_gram2 : Tree 12 := .split 0 0x0 0 5 (161737369898638) box21995_2_gram3 box21995_2_gram4
theorem box21995_2_gram2_checked : box21995_2_gram2.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box21995_2_gram2_run box21995_2_gram2_left_eq box21995_2_gram2_right_eq box21995_2_gram3_checked box21995_2_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
