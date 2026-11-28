module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

/-! # Gram checks for row 21995 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_10_gram47_run : box21995_10_gram37_right.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram37_right :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram37_right

private def box21995_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram37_right 0 0 0 5 (175620698837816) false).map Grid.toRows)
private def box21995_10_gram47_left : Option (Grid 12) := box21995_10_gram47_leftRows.map Grid.ofRows
private theorem box21995_10_gram47_left_eq : splitChild? row21995Orientation.signs box21995_10_gram37_right 0 0 0 5 (175620698837816) false = box21995_10_gram47_left := by decide +kernel

private def box21995_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram37_right 0 0 0 5 (175620698837816) true).map Grid.toRows)
private def box21995_10_gram47_right : Option (Grid 12) := box21995_10_gram47_rightRows.map Grid.ofRows
private theorem box21995_10_gram47_right_eq : splitChild? row21995Orientation.signs box21995_10_gram37_right 0 0 0 5 (175620698837816) true = box21995_10_gram47_right := by decide +kernel

private def box21995_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram47_left.bind (run row21995Orientation.signs 32 0x713221303210a8b77385b7327532b781b321213071203210738575327132b25121303210738575322130321073857053753221303210738575322130b72032107385b351b251b05121505310))).map Grid.toRows)
private def box21995_10_gram48_run0 : Option (Grid 12) := box21995_10_gram48_run0Rows.map Grid.ofRows
private theorem box21995_10_gram48_run0_eq : (box21995_10_gram47_left.bind (run row21995Orientation.signs 32 0x713221303210a8b77385b7327532b781b321213071203210738575327132b25121303210738575322130321073857053753221303210738575322130b72032107385b351b251b05121505310)) = box21995_10_gram48_run0 := by decide +kernel

private def box21995_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram48_run0.bind (run row21995Orientation.signs 6 0x713221303210a8b77385b732))).map Grid.toRows)
private def box21995_10_gram48_run32 : Option (Grid 12) := box21995_10_gram48_run32Rows.map Grid.ofRows
private theorem box21995_10_gram48_run32_eq : (box21995_10_gram48_run0.bind (run row21995Orientation.signs 6 0x713221303210a8b77385b732)) = box21995_10_gram48_run32 := by decide +kernel

private theorem box21995_10_gram48_run : box21995_10_gram47_left.bind (run row21995Orientation.signs 38 0x713221303210a8b77385b7327532b781b321213071203210738575327132b25121303210738575322130321073857053753221303210738575322130b72032107385b351b251b05121505310) = box21995_10_gram48_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x713221303210a8b77385b7327532b781b321213071203210738575327132b25121303210738575322130321073857053753221303210738575322130b72032107385b351b251b05121505310 box21995_10_gram48_run0_eq (box21995_10_gram48_run32_eq)

private def box21995_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram48_run32 0 0 1 11 (86665350417711) false).map Grid.toRows)
private def box21995_10_gram48_left : Option (Grid 12) := box21995_10_gram48_leftRows.map Grid.ofRows
private theorem box21995_10_gram48_left_eq : splitChild? row21995Orientation.signs box21995_10_gram48_run32 0 0 1 11 (86665350417711) false = box21995_10_gram48_left := by decide +kernel

private def box21995_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram48_run32 0 0 1 11 (86665350417711) true).map Grid.toRows)
private def box21995_10_gram48_right : Option (Grid 12) := box21995_10_gram48_rightRows.map Grid.ofRows
private theorem box21995_10_gram48_right_eq : splitChild? row21995Orientation.signs box21995_10_gram48_run32 0 0 1 11 (86665350417711) true = box21995_10_gram48_right := by decide +kernel

private def box21995_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram48_left.bind (run row21995Orientation.signs 32 0x82b1b281b2612130321081ba82a7a2872196a1b561a4a264a16492a3a273a2538253a8b1a6b1a5b185b142b1b4a1a32181ba82a7a587a287a1b5738561a4a164a25382537532a8b1a6b1a5b185b1a32181baa1b8a587a287738561a4a16481537532a8b185b1a6b0a1b87385a16482538153753285b1a0b1a051a6b0a3b8a1b8a5877385a16481537532a8b185b1a0b1a051a6b0a1b8a587a0877385a16481538053705361b27532a8b185b1a0b1a6b091b0b690a1b8a8b7a0877385a1649083815380537053b732753285b1a0b1a6b0a8b7a0877385a16498b381538053705361b2a0b2b732753285b1a6b0b690b310b210a1b8a8b7a187a0877385815380537053a0b2b732753285b1b781b351b251b051))).map Grid.toRows)
private def box21995_10_gram49_run0 : Option (Grid 12) := box21995_10_gram49_run0Rows.map Grid.ofRows
private theorem box21995_10_gram49_run0_eq : (box21995_10_gram48_left.bind (run row21995Orientation.signs 32 0x82b1b281b2612130321081ba82a7a2872196a1b561a4a264a16492a3a273a2538253a8b1a6b1a5b185b142b1b4a1a32181ba82a7a587a287a1b5738561a4a164a25382537532a8b1a6b1a5b185b1a32181baa1b8a587a287738561a4a16481537532a8b185b1a6b0a1b87385a16482538153753285b1a0b1a051a6b0a3b8a1b8a5877385a16481537532a8b185b1a0b1a051a6b0a1b8a587a0877385a16481538053705361b27532a8b185b1a0b1a6b091b0b690a1b8a8b7a0877385a1649083815380537053b732753285b1a0b1a6b0a8b7a0877385a16498b381538053705361b2a0b2b732753285b1a6b0b690b310b210a1b8a8b7a187a0877385815380537053a0b2b732753285b1b781b351b251b051)) = box21995_10_gram49_run0 := by decide +kernel

private def box21995_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram49_run0.bind (run row21995Orientation.signs 32 0x82b1b281b2612130321081ba82a7a2872196a1b561a4a264a16492a3a273a2538253a8b1a6b1a5b185b142b1b4a1a32181ba82a7a587a287a1b5738561a4a164a25382537532a8b1a6b1a5b185b1a32181baa1b8a587a287738561a4a16481537532a8b185b1a6b0a1b87385a16482538153753285b1a0b1a051a6b0a3b8a1b8a5877385a16481537532a8b185b1a0b1a051a6b0a1b8a587a0877385a16481538053705361b27532a8b185b1a0b1a6b091b0b690a1b8a8b7a0877385a1649083815380537053b732753285b1a0b1a6b0a8b7))).map Grid.toRows)
private def box21995_10_gram49_run32 : Option (Grid 12) := box21995_10_gram49_run32Rows.map Grid.ofRows
private theorem box21995_10_gram49_run32_eq : (box21995_10_gram49_run0.bind (run row21995Orientation.signs 32 0x82b1b281b2612130321081ba82a7a2872196a1b561a4a264a16492a3a273a2538253a8b1a6b1a5b185b142b1b4a1a32181ba82a7a587a287a1b5738561a4a164a25382537532a8b1a6b1a5b185b1a32181baa1b8a587a287738561a4a16481537532a8b185b1a6b0a1b87385a16482538153753285b1a0b1a051a6b0a3b8a1b8a5877385a16481537532a8b185b1a0b1a051a6b0a1b8a587a0877385a16481538053705361b27532a8b185b1a0b1a6b091b0b690a1b8a8b7a0877385a1649083815380537053b732753285b1a0b1a6b0a8b7)) = box21995_10_gram49_run32 := by decide +kernel

private def box21995_10_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram49_run32.bind (run row21995Orientation.signs 32 0x82b1b281b2612130321081ba82a7a2872196a1b561a4a264a16492a3a273a2538253a8b1a6b1a5b185b142b1b4a1a32181ba82a7a587a287a1b5738561a4a164a25382537532a8b1a6b1a5b185b1a32181baa1b8a587a287738561a4a16481537532a8b185b1a6b0a1b87385a16482538153753285b1a0b1a051a6b0a3b8a1b8a5877385a16481537532a8b185b1a0b1a051))).map Grid.toRows)
private def box21995_10_gram49_run64 : Option (Grid 12) := box21995_10_gram49_run64Rows.map Grid.ofRows
private theorem box21995_10_gram49_run64_eq : (box21995_10_gram49_run32.bind (run row21995Orientation.signs 32 0x82b1b281b2612130321081ba82a7a2872196a1b561a4a264a16492a3a273a2538253a8b1a6b1a5b185b142b1b4a1a32181ba82a7a587a287a1b5738561a4a164a25382537532a8b1a6b1a5b185b1a32181baa1b8a587a287738561a4a16481537532a8b185b1a6b0a1b87385a16482538153753285b1a0b1a051a6b0a3b8a1b8a5877385a16481537532a8b185b1a0b1a051)) = box21995_10_gram49_run64 := by decide +kernel

private def box21995_10_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram49_run64.bind (run row21995Orientation.signs 32 0x82b1b281b2612130321081ba82a7a2872196a1b561a4a264a16492a3a273a2538253a8b1a6b1a5b185b142b1b4a1a32181ba82a7a587a287a1b5738561a4a164a25382537532a8b1a6b1a5b185b1a32181ba))).map Grid.toRows)
private def box21995_10_gram49_run96 : Option (Grid 12) := box21995_10_gram49_run96Rows.map Grid.ofRows
private theorem box21995_10_gram49_run96_eq : (box21995_10_gram49_run64.bind (run row21995Orientation.signs 32 0x82b1b281b2612130321081ba82a7a2872196a1b561a4a264a16492a3a273a2538253a8b1a6b1a5b185b142b1b4a1a32181ba82a7a587a287a1b5738561a4a164a25382537532a8b1a6b1a5b185b1a32181ba)) = box21995_10_gram49_run96 := by decide +kernel

private def box21995_10_gram49_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram49_run96.bind (run row21995Orientation.signs 9 0x82b1b281b2612130321081ba82a7a2872196))).map Grid.toRows)
private def box21995_10_gram49_run128 : Option (Grid 12) := box21995_10_gram49_run128Rows.map Grid.ofRows
private theorem box21995_10_gram49_run128_eq : (box21995_10_gram49_run96.bind (run row21995Orientation.signs 9 0x82b1b281b2612130321081ba82a7a2872196)) = box21995_10_gram49_run128 := by decide +kernel

private theorem box21995_10_gram49_run : box21995_10_gram48_left.bind (run row21995Orientation.signs 137 0x82b1b281b2612130321081ba82a7a2872196a1b561a4a264a16492a3a273a2538253a8b1a6b1a5b185b142b1b4a1a32181ba82a7a587a287a1b5738561a4a164a25382537532a8b1a6b1a5b185b1a32181baa1b8a587a287738561a4a16481537532a8b185b1a6b0a1b87385a16482538153753285b1a0b1a051a6b0a3b8a1b8a5877385a16481537532a8b185b1a0b1a051a6b0a1b8a587a0877385a16481538053705361b27532a8b185b1a0b1a6b091b0b690a1b8a8b7a0877385a1649083815380537053b732753285b1a0b1a6b0a8b7a0877385a16498b381538053705361b2a0b2b732753285b1a6b0b690b310b210a1b8a8b7a187a0877385815380537053a0b2b732753285b1b781b351b251b051) = box21995_10_gram49_run128 :=
  run_from_eq row21995Orientation.signs 32 105 0x82b1b281b2612130321081ba82a7a2872196a1b561a4a264a16492a3a273a2538253a8b1a6b1a5b185b142b1b4a1a32181ba82a7a587a287a1b5738561a4a164a25382537532a8b1a6b1a5b185b1a32181baa1b8a587a287738561a4a16481537532a8b185b1a6b0a1b87385a16482538153753285b1a0b1a051a6b0a3b8a1b8a5877385a16481537532a8b185b1a0b1a051a6b0a1b8a587a0877385a16481538053705361b27532a8b185b1a0b1a6b091b0b690a1b8a8b7a0877385a1649083815380537053b732753285b1a0b1a6b0a8b7a0877385a16498b381538053705361b2a0b2b732753285b1a6b0b690b310b210a1b8a8b7a187a0877385815380537053a0b2b732753285b1b781b351b251b051 box21995_10_gram49_run0_eq (run_from_eq row21995Orientation.signs 32 73 0x82b1b281b2612130321081ba82a7a2872196a1b561a4a264a16492a3a273a2538253a8b1a6b1a5b185b142b1b4a1a32181ba82a7a587a287a1b5738561a4a164a25382537532a8b1a6b1a5b185b1a32181baa1b8a587a287738561a4a16481537532a8b185b1a6b0a1b87385a16482538153753285b1a0b1a051a6b0a3b8a1b8a5877385a16481537532a8b185b1a0b1a051a6b0a1b8a587a0877385a16481538053705361b27532a8b185b1a0b1a6b091b0b690a1b8a8b7a0877385a1649083815380537053b732753285b1a0b1a6b0a8b7 box21995_10_gram49_run32_eq (run_from_eq row21995Orientation.signs 32 41 0x82b1b281b2612130321081ba82a7a2872196a1b561a4a264a16492a3a273a2538253a8b1a6b1a5b185b142b1b4a1a32181ba82a7a587a287a1b5738561a4a164a25382537532a8b1a6b1a5b185b1a32181baa1b8a587a287738561a4a16481537532a8b185b1a6b0a1b87385a16482538153753285b1a0b1a051a6b0a3b8a1b8a5877385a16481537532a8b185b1a0b1a051 box21995_10_gram49_run64_eq (run_from_eq row21995Orientation.signs 32 9 0x82b1b281b2612130321081ba82a7a2872196a1b561a4a264a16492a3a273a2538253a8b1a6b1a5b185b142b1b4a1a32181ba82a7a587a287a1b5738561a4a164a25382537532a8b1a6b1a5b185b1a32181ba box21995_10_gram49_run96_eq (box21995_10_gram49_run128_eq))))

def box21995_10_gram49 : Tree 12 := .close 137 0x82b1b281b2612130321081ba82a7a2872196a1b561a4a264a16492a3a273a2538253a8b1a6b1a5b185b142b1b4a1a32181ba82a7a587a287a1b5738561a4a164a25382537532a8b1a6b1a5b185b1a32181baa1b8a587a287738561a4a16481537532a8b185b1a6b0a1b87385a16482538153753285b1a0b1a051a6b0a3b8a1b8a5877385a16481537532a8b185b1a0b1a051a6b0a1b8a587a0877385a16481538053705361b27532a8b185b1a0b1a6b091b0b690a1b8a8b7a0877385a1649083815380537053b732753285b1a0b1a6b0a8b7a0877385a16498b381538053705361b2a0b2b732753285b1a6b0b690b310b210a1b8a8b7a187a0877385815380537053a0b2b732753285b1b781b351b251b051
private theorem box21995_10_gram49_checked : box21995_10_gram49.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram48_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram49_run (by decide +kernel)

private def box21995_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram48_right.bind (run row21995Orientation.signs 21 0xa0877385753285b1a8b773858153805385b181537053b732753285b1b690b31073858153a0b285b1b051))).map Grid.toRows)
private def box21995_10_gram50_run0 : Option (Grid 12) := box21995_10_gram50_run0Rows.map Grid.ofRows
private theorem box21995_10_gram50_run0_eq : (box21995_10_gram48_right.bind (run row21995Orientation.signs 21 0xa0877385753285b1a8b773858153805385b181537053b732753285b1b690b31073858153a0b285b1b051)) = box21995_10_gram50_run0 := by decide +kernel

private theorem box21995_10_gram50_run : box21995_10_gram48_right.bind (run row21995Orientation.signs 21 0xa0877385753285b1a8b773858153805385b181537053b732753285b1b690b31073858153a0b285b1b051) = box21995_10_gram50_run0 :=
  box21995_10_gram50_run0_eq

private def box21995_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram50_run0 0 0 0 5 (170248868958323) false).map Grid.toRows)
private def box21995_10_gram50_left : Option (Grid 12) := box21995_10_gram50_leftRows.map Grid.ofRows
private theorem box21995_10_gram50_left_eq : splitChild? row21995Orientation.signs box21995_10_gram50_run0 0 0 0 5 (170248868958323) false = box21995_10_gram50_left := by decide +kernel

private def box21995_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram50_run0 0 0 0 5 (170248868958323) true).map Grid.toRows)
private def box21995_10_gram50_right : Option (Grid 12) := box21995_10_gram50_rightRows.map Grid.ofRows
private theorem box21995_10_gram50_right_eq : splitChild? row21995Orientation.signs box21995_10_gram50_run0 0 0 0 5 (170248868958323) true = box21995_10_gram50_right := by decide +kernel

private def box21995_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram50_left.bind (run row21995Orientation.signs 32 0x73212130321071baa1b8a8b77385a16461b2b7327532813285b182b1b781b251b321a6b0b690213053203210a187a08773858253815380537053a8b2a0b27532713282b1b251b05121505310))).map Grid.toRows)
private def box21995_10_gram51_run0 : Option (Grid 12) := box21995_10_gram51_run0Rows.map Grid.ofRows
private theorem box21995_10_gram51_run0_eq : (box21995_10_gram50_left.bind (run row21995Orientation.signs 32 0x73212130321071baa1b8a8b77385a16461b2b7327532813285b182b1b781b251b321a6b0b690213053203210a187a08773858253815380537053a8b2a0b27532713282b1b251b05121505310)) = box21995_10_gram51_run0 := by decide +kernel

private def box21995_10_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram51_run0.bind (run row21995Orientation.signs 6 0x73212130321071baa1b8a8b7))).map Grid.toRows)
private def box21995_10_gram51_run32 : Option (Grid 12) := box21995_10_gram51_run32Rows.map Grid.ofRows
private theorem box21995_10_gram51_run32_eq : (box21995_10_gram51_run0.bind (run row21995Orientation.signs 6 0x73212130321071baa1b8a8b7)) = box21995_10_gram51_run32 := by decide +kernel

private theorem box21995_10_gram51_run : box21995_10_gram50_left.bind (run row21995Orientation.signs 38 0x73212130321071baa1b8a8b77385a16461b2b7327532813285b182b1b781b251b321a6b0b690213053203210a187a08773858253815380537053a8b2a0b27532713282b1b251b05121505310) = box21995_10_gram51_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x73212130321071baa1b8a8b77385a16461b2b7327532813285b182b1b781b251b321a6b0b690213053203210a187a08773858253815380537053a8b2a0b27532713282b1b251b05121505310 box21995_10_gram51_run0_eq (box21995_10_gram51_run32_eq)

def box21995_10_gram51 : Tree 12 := .close 38 0x73212130321071baa1b8a8b77385a16461b2b7327532813285b182b1b781b251b321a6b0b690213053203210a187a08773858253815380537053a8b2a0b27532713282b1b251b05121505310
private theorem box21995_10_gram51_checked : box21995_10_gram51.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram50_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram51_run (by decide +kernel)

private def box21995_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram50_right.bind (run row21995Orientation.signs 32 0x71baa16461b2b7327132a6b0b69021303210a0877385908380537053753285b1a0b1b251a1b021303210a8b7a187a0877385a16498b381538053705361b2a0b2b7327532b351b251b051a6b021505310))).map Grid.toRows)
private def box21995_10_gram52_run0 : Option (Grid 12) := box21995_10_gram52_run0Rows.map Grid.ofRows
private theorem box21995_10_gram52_run0_eq : (box21995_10_gram50_right.bind (run row21995Orientation.signs 32 0x71baa16461b2b7327132a6b0b69021303210a0877385908380537053753285b1a0b1b251a1b021303210a8b7a187a0877385a16498b381538053705361b2a0b2b7327532b351b251b051a6b021505310)) = box21995_10_gram52_run0 := by decide +kernel

private def box21995_10_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram52_run0.bind (run row21995Orientation.signs 8 0x71baa16461b2b7327132a6b0b6902130))).map Grid.toRows)
private def box21995_10_gram52_run32 : Option (Grid 12) := box21995_10_gram52_run32Rows.map Grid.ofRows
private theorem box21995_10_gram52_run32_eq : (box21995_10_gram52_run0.bind (run row21995Orientation.signs 8 0x71baa16461b2b7327132a6b0b6902130)) = box21995_10_gram52_run32 := by decide +kernel

private theorem box21995_10_gram52_run : box21995_10_gram50_right.bind (run row21995Orientation.signs 40 0x71baa16461b2b7327132a6b0b69021303210a0877385908380537053753285b1a0b1b251a1b021303210a8b7a187a0877385a16498b381538053705361b2a0b2b7327532b351b251b051a6b021505310) = box21995_10_gram52_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0x71baa16461b2b7327132a6b0b69021303210a0877385908380537053753285b1a0b1b251a1b021303210a8b7a187a0877385a16498b381538053705361b2a0b2b7327532b351b251b051a6b021505310 box21995_10_gram52_run0_eq (box21995_10_gram52_run32_eq)

def box21995_10_gram52 : Tree 12 := .close 40 0x71baa16461b2b7327132a6b0b69021303210a0877385908380537053753285b1a0b1b251a1b021303210a8b7a187a0877385a16498b381538053705361b2a0b2b7327532b351b251b051a6b021505310
private theorem box21995_10_gram52_checked : box21995_10_gram52.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram50_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram52_run (by decide +kernel)

def box21995_10_gram50 : Tree 12 := .split 21 0xa0877385753285b1a8b773858153805385b181537053b732753285b1b690b31073858153a0b285b1b051 0 5 (170248868958323) box21995_10_gram51 box21995_10_gram52
private theorem box21995_10_gram50_checked : box21995_10_gram50.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram48_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram50_run box21995_10_gram50_left_eq box21995_10_gram50_right_eq box21995_10_gram51_checked box21995_10_gram52_checked

def box21995_10_gram48 : Tree 12 := .split 38 0x713221303210a8b77385b7327532b781b321213071203210738575327132b25121303210738575322130321073857053753221303210738575322130b72032107385b351b251b05121505310 1 11 (86665350417711) box21995_10_gram49 box21995_10_gram50
private theorem box21995_10_gram48_checked : box21995_10_gram48.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram47_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram48_run box21995_10_gram48_left_eq box21995_10_gram48_right_eq box21995_10_gram49_checked box21995_10_gram50_checked

private def box21995_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram47_right.bind (run row21995Orientation.signs 1 0x5310))).map Grid.toRows)
private def box21995_10_gram53_run0 : Option (Grid 12) := box21995_10_gram53_run0Rows.map Grid.ofRows
private theorem box21995_10_gram53_run0_eq : (box21995_10_gram47_right.bind (run row21995Orientation.signs 1 0x5310)) = box21995_10_gram53_run0 := by decide +kernel

private theorem box21995_10_gram53_run : box21995_10_gram47_right.bind (run row21995Orientation.signs 1 0x5310) = box21995_10_gram53_run0 :=
  box21995_10_gram53_run0_eq

private def box21995_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram53_run0 0 0 1 11 (86665350417711) false).map Grid.toRows)
private def box21995_10_gram53_left : Option (Grid 12) := box21995_10_gram53_leftRows.map Grid.ofRows
private theorem box21995_10_gram53_left_eq : splitChild? row21995Orientation.signs box21995_10_gram53_run0 0 0 1 11 (86665350417711) false = box21995_10_gram53_left := by decide +kernel

private def box21995_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram53_run0 0 0 1 11 (86665350417711) true).map Grid.toRows)
private def box21995_10_gram53_right : Option (Grid 12) := box21995_10_gram53_rightRows.map Grid.ofRows
private theorem box21995_10_gram53_right_eq : splitChild? row21995Orientation.signs box21995_10_gram53_run0 0 0 1 11 (86665350417711) true = box21995_10_gram53_right := by decide +kernel

private def box21995_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram53_left.bind (run row21995Orientation.signs 7 0x908398b3b3107385805385b1b051))).map Grid.toRows)
private def box21995_10_gram54_run0 : Option (Grid 12) := box21995_10_gram54_run0Rows.map Grid.ofRows
private theorem box21995_10_gram54_run0_eq : (box21995_10_gram53_left.bind (run row21995Orientation.signs 7 0x908398b3b3107385805385b1b051)) = box21995_10_gram54_run0 := by decide +kernel

private theorem box21995_10_gram54_run : box21995_10_gram53_left.bind (run row21995Orientation.signs 7 0x908398b3b3107385805385b1b051) = box21995_10_gram54_run0 :=
  box21995_10_gram54_run0_eq

private def box21995_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram54_run0 0 0 0 5 (180992528717309) false).map Grid.toRows)
private def box21995_10_gram54_left : Option (Grid 12) := box21995_10_gram54_leftRows.map Grid.ofRows
private theorem box21995_10_gram54_left_eq : splitChild? row21995Orientation.signs box21995_10_gram54_run0 0 0 0 5 (180992528717309) false = box21995_10_gram54_left := by decide +kernel

private def box21995_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram54_run0 0 0 0 5 (180992528717309) true).map Grid.toRows)
private def box21995_10_gram54_right : Option (Grid 12) := box21995_10_gram54_rightRows.map Grid.ofRows
private theorem box21995_10_gram54_right_eq : splitChild? row21995Orientation.signs box21995_10_gram54_run0 0 0 0 5 (180992528717309) true = box21995_10_gram54_right := by decide +kernel

private def box21995_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram54_left.bind (run row21995Orientation.signs 32 0xa762a6427642a6b176b1a2b142b1b7a1b4a1a271b261b62174ba71baa1b8a28761a4a164815361b2b732a8b1a6b0b690b460a1b8a8b773859083b732753285b1a0b1b781b690a1b8a8b7a1877385a16498b39083815361b2b7327532713285b1b781a6b0b6907120b3103210a087738598b3815380537053a8b2a0b2b7327532713282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram55_run0 : Option (Grid 12) := box21995_10_gram55_run0Rows.map Grid.ofRows
private theorem box21995_10_gram55_run0_eq : (box21995_10_gram54_left.bind (run row21995Orientation.signs 32 0xa762a6427642a6b176b1a2b142b1b7a1b4a1a271b261b62174ba71baa1b8a28761a4a164815361b2b732a8b1a6b0b690b460a1b8a8b773859083b732753285b1a0b1b781b690a1b8a8b7a1877385a16498b39083815361b2b7327532713285b1b781a6b0b6907120b3103210a087738598b3815380537053a8b2a0b2b7327532713282b1b351b251b051325021505310)) = box21995_10_gram55_run0 := by decide +kernel

private def box21995_10_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram55_run0.bind (run row21995Orientation.signs 32 0xa762a6427642a6b176b1a2b142b1b7a1b4a1a271b261b62174ba71baa1b8a28761a4a164815361b2b732a8b1a6b0b690b460a1b8a8b773859083b732753285b1a0b1b781b690a1b8a8b7a1877385a164))).map Grid.toRows)
private def box21995_10_gram55_run32 : Option (Grid 12) := box21995_10_gram55_run32Rows.map Grid.ofRows
private theorem box21995_10_gram55_run32_eq : (box21995_10_gram55_run0.bind (run row21995Orientation.signs 32 0xa762a6427642a6b176b1a2b142b1b7a1b4a1a271b261b62174ba71baa1b8a28761a4a164815361b2b732a8b1a6b0b690b460a1b8a8b773859083b732753285b1a0b1b781b690a1b8a8b7a1877385a164)) = box21995_10_gram55_run32 := by decide +kernel

private def box21995_10_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram55_run32.bind (run row21995Orientation.signs 8 0xa762a6427642a6b176b1a2b142b1b7a1))).map Grid.toRows)
private def box21995_10_gram55_run64 : Option (Grid 12) := box21995_10_gram55_run64Rows.map Grid.ofRows
private theorem box21995_10_gram55_run64_eq : (box21995_10_gram55_run32.bind (run row21995Orientation.signs 8 0xa762a6427642a6b176b1a2b142b1b7a1)) = box21995_10_gram55_run64 := by decide +kernel

private theorem box21995_10_gram55_run : box21995_10_gram54_left.bind (run row21995Orientation.signs 72 0xa762a6427642a6b176b1a2b142b1b7a1b4a1a271b261b62174ba71baa1b8a28761a4a164815361b2b732a8b1a6b0b690b460a1b8a8b773859083b732753285b1a0b1b781b690a1b8a8b7a1877385a16498b39083815361b2b7327532713285b1b781a6b0b6907120b3103210a087738598b3815380537053a8b2a0b2b7327532713282b1b351b251b051325021505310) = box21995_10_gram55_run64 :=
  run_from_eq row21995Orientation.signs 32 40 0xa762a6427642a6b176b1a2b142b1b7a1b4a1a271b261b62174ba71baa1b8a28761a4a164815361b2b732a8b1a6b0b690b460a1b8a8b773859083b732753285b1a0b1b781b690a1b8a8b7a1877385a16498b39083815361b2b7327532713285b1b781a6b0b6907120b3103210a087738598b3815380537053a8b2a0b2b7327532713282b1b351b251b051325021505310 box21995_10_gram55_run0_eq (run_from_eq row21995Orientation.signs 32 8 0xa762a6427642a6b176b1a2b142b1b7a1b4a1a271b261b62174ba71baa1b8a28761a4a164815361b2b732a8b1a6b0b690b460a1b8a8b773859083b732753285b1a0b1b781b690a1b8a8b7a1877385a164 box21995_10_gram55_run32_eq (box21995_10_gram55_run64_eq))

def box21995_10_gram55 : Tree 12 := .close 72 0xa762a6427642a6b176b1a2b142b1b7a1b4a1a271b261b62174ba71baa1b8a28761a4a164815361b2b732a8b1a6b0b690b460a1b8a8b773859083b732753285b1a0b1b781b690a1b8a8b7a1877385a16498b39083815361b2b7327532713285b1b781a6b0b6907120b3103210a087738598b3815380537053a8b2a0b2b7327532713282b1b351b251b051325021505310
private theorem box21995_10_gram55_checked : box21995_10_gram55.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram54_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram55_run (by decide +kernel)

private def box21995_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram54_right.bind (run row21995Orientation.signs 32 0xb26161a4a6b0a1b8a8b1a0b1a1b8a8b7a164b732a132b781a6b061b0b6907385a2b3a0b390837532713271203210a3b8738598b38053a8b2a3b2a0b2b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram56_run0 : Option (Grid 12) := box21995_10_gram56_run0Rows.map Grid.ofRows
private theorem box21995_10_gram56_run0_eq : (box21995_10_gram54_right.bind (run row21995Orientation.signs 32 0xb26161a4a6b0a1b8a8b1a0b1a1b8a8b7a164b732a132b781a6b061b0b6907385a2b3a0b390837532713271203210a3b8738598b38053a8b2a3b2a0b2b7327532b351b251b051325021505310)) = box21995_10_gram56_run0 := by decide +kernel

private def box21995_10_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram56_run0.bind (run row21995Orientation.signs 6 0xb26161a4a6b0a1b8a8b1a0b1))).map Grid.toRows)
private def box21995_10_gram56_run32 : Option (Grid 12) := box21995_10_gram56_run32Rows.map Grid.ofRows
private theorem box21995_10_gram56_run32_eq : (box21995_10_gram56_run0.bind (run row21995Orientation.signs 6 0xb26161a4a6b0a1b8a8b1a0b1)) = box21995_10_gram56_run32 := by decide +kernel

private theorem box21995_10_gram56_run : box21995_10_gram54_right.bind (run row21995Orientation.signs 38 0xb26161a4a6b0a1b8a8b1a0b1a1b8a8b7a164b732a132b781a6b061b0b6907385a2b3a0b390837532713271203210a3b8738598b38053a8b2a3b2a0b2b7327532b351b251b051325021505310) = box21995_10_gram56_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0xb26161a4a6b0a1b8a8b1a0b1a1b8a8b7a164b732a132b781a6b061b0b6907385a2b3a0b390837532713271203210a3b8738598b38053a8b2a3b2a0b2b7327532b351b251b051325021505310 box21995_10_gram56_run0_eq (box21995_10_gram56_run32_eq)

def box21995_10_gram56 : Tree 12 := .close 38 0xb26161a4a6b0a1b8a8b1a0b1a1b8a8b7a164b732a132b781a6b061b0b6907385a2b3a0b390837532713271203210a3b8738598b38053a8b2a3b2a0b2b7327532b351b251b051325021505310
private theorem box21995_10_gram56_checked : box21995_10_gram56.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram56_run (by decide +kernel)

def box21995_10_gram54 : Tree 12 := .split 7 0x908398b3b3107385805385b1b051 0 5 (180992528717309) box21995_10_gram55 box21995_10_gram56
private theorem box21995_10_gram54_checked : box21995_10_gram54.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram54_run box21995_10_gram54_left_eq box21995_10_gram54_right_eq box21995_10_gram55_checked box21995_10_gram56_checked

private def box21995_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram53_right.bind (run row21995Orientation.signs 2 0x738585b1))).map Grid.toRows)
private def box21995_10_gram57_run0 : Option (Grid 12) := box21995_10_gram57_run0Rows.map Grid.ofRows
private theorem box21995_10_gram57_run0_eq : (box21995_10_gram53_right.bind (run row21995Orientation.signs 2 0x738585b1)) = box21995_10_gram57_run0 := by decide +kernel

private theorem box21995_10_gram57_run : box21995_10_gram53_right.bind (run row21995Orientation.signs 2 0x738585b1) = box21995_10_gram57_run0 :=
  box21995_10_gram57_run0_eq

private def box21995_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram57_run0 0 0 0 5 (180992528717309) false).map Grid.toRows)
private def box21995_10_gram57_left : Option (Grid 12) := box21995_10_gram57_leftRows.map Grid.ofRows
private theorem box21995_10_gram57_left_eq : splitChild? row21995Orientation.signs box21995_10_gram57_run0 0 0 0 5 (180992528717309) false = box21995_10_gram57_left := by decide +kernel

private def box21995_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram57_run0 0 0 0 5 (180992528717309) true).map Grid.toRows)
private def box21995_10_gram57_right : Option (Grid 12) := box21995_10_gram57_rightRows.map Grid.ofRows
private theorem box21995_10_gram57_right_eq : splitChild? row21995Orientation.signs box21995_10_gram57_run0 0 0 0 5 (180992528717309) true = box21995_10_gram57_right := by decide +kernel

private def box21995_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram57_left.bind (run row21995Orientation.signs 32 0xa175a16475a3a57361b2a37275327132a6b1a5b1a2b1b281a371a2718271a321732171baa1b8a8b7738561a4a164a2738153b7327532713285b1b781a6b0a3b071baa3b8a1b8a8b7a187a0877385a16481538053705361b2b7327532713285b1a2b1a0b1a091b781a6b091b0b690a8b7a187a0877385a164908381538053705361b2b7327532713285b1b781a6b0b690a8b7a087738598b39083815380537053a8b27532713285b1b7817120b3103210738598b382538153a0b2b73275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram58_run0 : Option (Grid 12) := box21995_10_gram58_run0Rows.map Grid.ofRows
private theorem box21995_10_gram58_run0_eq : (box21995_10_gram57_left.bind (run row21995Orientation.signs 32 0xa175a16475a3a57361b2a37275327132a6b1a5b1a2b1b281a371a2718271a321732171baa1b8a8b7738561a4a164a2738153b7327532713285b1b781a6b0a3b071baa3b8a1b8a8b7a187a0877385a16481538053705361b2b7327532713285b1a2b1a0b1a091b781a6b091b0b690a8b7a187a0877385a164908381538053705361b2b7327532713285b1b781a6b0b690a8b7a087738598b39083815380537053a8b27532713285b1b7817120b3103210738598b382538153a0b2b73275327132b351b251b051325021505310)) = box21995_10_gram58_run0 := by decide +kernel

private def box21995_10_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram58_run0.bind (run row21995Orientation.signs 32 0xa175a16475a3a57361b2a37275327132a6b1a5b1a2b1b281a371a2718271a321732171baa1b8a8b7738561a4a164a2738153b7327532713285b1b781a6b0a3b071baa3b8a1b8a8b7a187a0877385a16481538053705361b2b7327532713285b1a2b1a0b1a091b781a6b091b0b690a8b7a187a0877385a164908381538053705361b2b7327532713285b1b781))).map Grid.toRows)
private def box21995_10_gram58_run32 : Option (Grid 12) := box21995_10_gram58_run32Rows.map Grid.ofRows
private theorem box21995_10_gram58_run32_eq : (box21995_10_gram58_run0.bind (run row21995Orientation.signs 32 0xa175a16475a3a57361b2a37275327132a6b1a5b1a2b1b281a371a2718271a321732171baa1b8a8b7738561a4a164a2738153b7327532713285b1b781a6b0a3b071baa3b8a1b8a8b7a187a0877385a16481538053705361b2b7327532713285b1a2b1a0b1a091b781a6b091b0b690a8b7a187a0877385a164908381538053705361b2b7327532713285b1b781)) = box21995_10_gram58_run32 := by decide +kernel

private def box21995_10_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram58_run32.bind (run row21995Orientation.signs 32 0xa175a16475a3a57361b2a37275327132a6b1a5b1a2b1b281a371a2718271a321732171baa1b8a8b7738561a4a164a2738153b7327532713285b1b781a6b0a3b071baa3b8a1b8a8b7a187a087))).map Grid.toRows)
private def box21995_10_gram58_run64 : Option (Grid 12) := box21995_10_gram58_run64Rows.map Grid.ofRows
private theorem box21995_10_gram58_run64_eq : (box21995_10_gram58_run32.bind (run row21995Orientation.signs 32 0xa175a16475a3a57361b2a37275327132a6b1a5b1a2b1b281a371a2718271a321732171baa1b8a8b7738561a4a164a2738153b7327532713285b1b781a6b0a3b071baa3b8a1b8a8b7a187a087)) = box21995_10_gram58_run64 := by decide +kernel

private def box21995_10_gram58_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram58_run64.bind (run row21995Orientation.signs 6 0xa175a16475a3a57361b2a372))).map Grid.toRows)
private def box21995_10_gram58_run96 : Option (Grid 12) := box21995_10_gram58_run96Rows.map Grid.ofRows
private theorem box21995_10_gram58_run96_eq : (box21995_10_gram58_run64.bind (run row21995Orientation.signs 6 0xa175a16475a3a57361b2a372)) = box21995_10_gram58_run96 := by decide +kernel

private theorem box21995_10_gram58_run : box21995_10_gram57_left.bind (run row21995Orientation.signs 102 0xa175a16475a3a57361b2a37275327132a6b1a5b1a2b1b281a371a2718271a321732171baa1b8a8b7738561a4a164a2738153b7327532713285b1b781a6b0a3b071baa3b8a1b8a8b7a187a0877385a16481538053705361b2b7327532713285b1a2b1a0b1a091b781a6b091b0b690a8b7a187a0877385a164908381538053705361b2b7327532713285b1b781a6b0b690a8b7a087738598b39083815380537053a8b27532713285b1b7817120b3103210738598b382538153a0b2b73275327132b351b251b051325021505310) = box21995_10_gram58_run96 :=
  run_from_eq row21995Orientation.signs 32 70 0xa175a16475a3a57361b2a37275327132a6b1a5b1a2b1b281a371a2718271a321732171baa1b8a8b7738561a4a164a2738153b7327532713285b1b781a6b0a3b071baa3b8a1b8a8b7a187a0877385a16481538053705361b2b7327532713285b1a2b1a0b1a091b781a6b091b0b690a8b7a187a0877385a164908381538053705361b2b7327532713285b1b781a6b0b690a8b7a087738598b39083815380537053a8b27532713285b1b7817120b3103210738598b382538153a0b2b73275327132b351b251b051325021505310 box21995_10_gram58_run0_eq (run_from_eq row21995Orientation.signs 32 38 0xa175a16475a3a57361b2a37275327132a6b1a5b1a2b1b281a371a2718271a321732171baa1b8a8b7738561a4a164a2738153b7327532713285b1b781a6b0a3b071baa3b8a1b8a8b7a187a0877385a16481538053705361b2b7327532713285b1a2b1a0b1a091b781a6b091b0b690a8b7a187a0877385a164908381538053705361b2b7327532713285b1b781 box21995_10_gram58_run32_eq (run_from_eq row21995Orientation.signs 32 6 0xa175a16475a3a57361b2a37275327132a6b1a5b1a2b1b281a371a2718271a321732171baa1b8a8b7738561a4a164a2738153b7327532713285b1b781a6b0a3b071baa3b8a1b8a8b7a187a087 box21995_10_gram58_run64_eq (box21995_10_gram58_run96_eq)))

def box21995_10_gram58 : Tree 12 := .close 102 0xa175a16475a3a57361b2a37275327132a6b1a5b1a2b1b281a371a2718271a321732171baa1b8a8b7738561a4a164a2738153b7327532713285b1b781a6b0a3b071baa3b8a1b8a8b7a187a0877385a16481538053705361b2b7327532713285b1a2b1a0b1a091b781a6b091b0b690a8b7a187a0877385a164908381538053705361b2b7327532713285b1b781a6b0b690a8b7a087738598b39083815380537053a8b27532713285b1b7817120b3103210738598b382538153a0b2b73275327132b351b251b051325021505310
private theorem box21995_10_gram58_checked : box21995_10_gram58.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram57_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram58_run (by decide +kernel)

private def box21995_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram57_right.bind (run row21995Orientation.signs 32 0x219691a461a4a16492a39283a132a6b1a2b1a2718271a321946071ba61a4a164a27340b1b4a1a6b0a3b0b460a3b8a1b8a087a164a0b1a8914051a6b0a187a087a164a832b73254b1a6b0a3b0a0b1a09191b0b690b460a187a0877385a164a2b3908361b2705275327132a6b0b690a3b8a087738598b380b390838253a8b2705275327120b3103210738598b3825380537053a0b27532b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram59_run0 : Option (Grid 12) := box21995_10_gram59_run0Rows.map Grid.ofRows
private theorem box21995_10_gram59_run0_eq : (box21995_10_gram57_right.bind (run row21995Orientation.signs 32 0x219691a461a4a16492a39283a132a6b1a2b1a2718271a321946071ba61a4a164a27340b1b4a1a6b0a3b0b460a3b8a1b8a087a164a0b1a8914051a6b0a187a087a164a832b73254b1a6b0a3b0a0b1a09191b0b690b460a187a0877385a164a2b3908361b2705275327132a6b0b690a3b8a087738598b380b390838253a8b2705275327120b3103210738598b3825380537053a0b27532b351b251b051325021505310)) = box21995_10_gram59_run0 := by decide +kernel

private def box21995_10_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram59_run0.bind (run row21995Orientation.signs 32 0x219691a461a4a16492a39283a132a6b1a2b1a2718271a321946071ba61a4a164a27340b1b4a1a6b0a3b0b460a3b8a1b8a087a164a0b1a8914051a6b0a187a087a164a832b73254b1a6b0a3b0a0b1a09191b0b690b460a187a0877385a164a2b39083))).map Grid.toRows)
private def box21995_10_gram59_run32 : Option (Grid 12) := box21995_10_gram59_run32Rows.map Grid.ofRows
private theorem box21995_10_gram59_run32_eq : (box21995_10_gram59_run0.bind (run row21995Orientation.signs 32 0x219691a461a4a16492a39283a132a6b1a2b1a2718271a321946071ba61a4a164a27340b1b4a1a6b0a3b0b460a3b8a1b8a087a164a0b1a8914051a6b0a187a087a164a832b73254b1a6b0a3b0a0b1a09191b0b690b460a187a0877385a164a2b39083)) = box21995_10_gram59_run32 := by decide +kernel

private def box21995_10_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram59_run32.bind (run row21995Orientation.signs 17 0x219691a461a4a16492a39283a132a6b1a2b1a2718271a321946071ba61a4a164a273))).map Grid.toRows)
private def box21995_10_gram59_run64 : Option (Grid 12) := box21995_10_gram59_run64Rows.map Grid.ofRows
private theorem box21995_10_gram59_run64_eq : (box21995_10_gram59_run32.bind (run row21995Orientation.signs 17 0x219691a461a4a16492a39283a132a6b1a2b1a2718271a321946071ba61a4a164a273)) = box21995_10_gram59_run64 := by decide +kernel

private theorem box21995_10_gram59_run : box21995_10_gram57_right.bind (run row21995Orientation.signs 81 0x219691a461a4a16492a39283a132a6b1a2b1a2718271a321946071ba61a4a164a27340b1b4a1a6b0a3b0b460a3b8a1b8a087a164a0b1a8914051a6b0a187a087a164a832b73254b1a6b0a3b0a0b1a09191b0b690b460a187a0877385a164a2b3908361b2705275327132a6b0b690a3b8a087738598b380b390838253a8b2705275327120b3103210738598b3825380537053a0b27532b351b251b051325021505310) = box21995_10_gram59_run64 :=
  run_from_eq row21995Orientation.signs 32 49 0x219691a461a4a16492a39283a132a6b1a2b1a2718271a321946071ba61a4a164a27340b1b4a1a6b0a3b0b460a3b8a1b8a087a164a0b1a8914051a6b0a187a087a164a832b73254b1a6b0a3b0a0b1a09191b0b690b460a187a0877385a164a2b3908361b2705275327132a6b0b690a3b8a087738598b380b390838253a8b2705275327120b3103210738598b3825380537053a0b27532b351b251b051325021505310 box21995_10_gram59_run0_eq (run_from_eq row21995Orientation.signs 32 17 0x219691a461a4a16492a39283a132a6b1a2b1a2718271a321946071ba61a4a164a27340b1b4a1a6b0a3b0b460a3b8a1b8a087a164a0b1a8914051a6b0a187a087a164a832b73254b1a6b0a3b0a0b1a09191b0b690b460a187a0877385a164a2b39083 box21995_10_gram59_run32_eq (box21995_10_gram59_run64_eq))

def box21995_10_gram59 : Tree 12 := .close 81 0x219691a461a4a16492a39283a132a6b1a2b1a2718271a321946071ba61a4a164a27340b1b4a1a6b0a3b0b460a3b8a1b8a087a164a0b1a8914051a6b0a187a087a164a832b73254b1a6b0a3b0a0b1a09191b0b690b460a187a0877385a164a2b3908361b2705275327132a6b0b690a3b8a087738598b380b390838253a8b2705275327120b3103210738598b3825380537053a0b27532b351b251b051325021505310
private theorem box21995_10_gram59_checked : box21995_10_gram59.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram57_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram59_run (by decide +kernel)

def box21995_10_gram57 : Tree 12 := .split 2 0x738585b1 0 5 (180992528717309) box21995_10_gram58 box21995_10_gram59
private theorem box21995_10_gram57_checked : box21995_10_gram57.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram57_run box21995_10_gram57_left_eq box21995_10_gram57_right_eq box21995_10_gram58_checked box21995_10_gram59_checked

def box21995_10_gram53 : Tree 12 := .split 1 0x5310 1 11 (86665350417711) box21995_10_gram54 box21995_10_gram57
private theorem box21995_10_gram53_checked : box21995_10_gram53.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram47_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram53_run box21995_10_gram53_left_eq box21995_10_gram53_right_eq box21995_10_gram54_checked box21995_10_gram57_checked

def box21995_10_gram47 : Tree 12 := .split 0 0x0 0 5 (175620698837816) box21995_10_gram48 box21995_10_gram53
theorem box21995_10_gram47_checked : box21995_10_gram47.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram47_run box21995_10_gram47_left_eq box21995_10_gram47_right_eq box21995_10_gram48_checked box21995_10_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
