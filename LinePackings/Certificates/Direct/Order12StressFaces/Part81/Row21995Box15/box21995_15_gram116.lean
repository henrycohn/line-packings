module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

/-! # Gram checks for row 21995 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram115_left.bind (run row21995Orientation.signs 8 0x71327032712073857032325021505310))).map Grid.toRows)
private def box21995_15_gram116_run0 : Option (Grid 12) := box21995_15_gram116_run0Rows.map Grid.ofRows
private theorem box21995_15_gram116_run0_eq : (box21995_15_gram115_left.bind (run row21995Orientation.signs 8 0x71327032712073857032325021505310)) = box21995_15_gram116_run0 := by decide +kernel

private theorem box21995_15_gram116_run : box21995_15_gram115_left.bind (run row21995Orientation.signs 8 0x71327032712073857032325021505310) = box21995_15_gram116_run0 :=
  box21995_15_gram116_run0_eq

private def box21995_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram116_run0 0 0 1 11 (88635463576268) false).map Grid.toRows)
private def box21995_15_gram116_left : Option (Grid 12) := box21995_15_gram116_leftRows.map Grid.ofRows
private theorem box21995_15_gram116_left_eq : splitChild? row21995Orientation.signs box21995_15_gram116_run0 0 0 1 11 (88635463576268) false = box21995_15_gram116_left := by decide +kernel

private def box21995_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram116_run0 0 0 1 11 (88635463576268) true).map Grid.toRows)
private def box21995_15_gram116_right : Option (Grid 12) := box21995_15_gram116_rightRows.map Grid.ofRows
private theorem box21995_15_gram116_right_eq : splitChild? row21995Orientation.signs box21995_15_gram116_run0 0 0 1 11 (88635463576268) true = box21995_15_gram116_right := by decide +kernel

private def box21995_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram116_left.bind (run row21995Orientation.signs 5 0x98b3a187a8b2b351b251))).map Grid.toRows)
private def box21995_15_gram117_run0 : Option (Grid 12) := box21995_15_gram117_run0Rows.map Grid.ofRows
private theorem box21995_15_gram117_run0_eq : (box21995_15_gram116_left.bind (run row21995Orientation.signs 5 0x98b3a187a8b2b351b251)) = box21995_15_gram117_run0 := by decide +kernel

private theorem box21995_15_gram117_run : box21995_15_gram116_left.bind (run row21995Orientation.signs 5 0x98b3a187a8b2b351b251) = box21995_15_gram117_run0 :=
  box21995_15_gram117_run0_eq

private def box21995_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram117_run0 0 0 0 5 (180153353839795) false).map Grid.toRows)
private def box21995_15_gram117_left : Option (Grid 12) := box21995_15_gram117_leftRows.map Grid.ofRows
private theorem box21995_15_gram117_left_eq : splitChild? row21995Orientation.signs box21995_15_gram117_run0 0 0 0 5 (180153353839795) false = box21995_15_gram117_left := by decide +kernel

private def box21995_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram117_run0 0 0 0 5 (180153353839795) true).map Grid.toRows)
private def box21995_15_gram117_right : Option (Grid 12) := box21995_15_gram117_rightRows.map Grid.ofRows
private theorem box21995_15_gram117_right_eq : splitChild? row21995Orientation.signs box21995_15_gram117_run0 0 0 0 5 (180153353839795) true = box21995_15_gram117_right := by decide +kernel

private def box21995_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram117_left.bind (run row21995Orientation.signs 32 0xa0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a164a0b140b1b4a1a6b0b460a164a0b140b1b4a1a6b0b460a087a16470527532a0b140b1b4a1a6b0b460a0877385a16470527532a0b140b1b4a1a6b0b4607385a1647532a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a1b8a0877385a16461b2705275328132a0b1a6b0b690a8b7a0877385a16482b39083825361b27052b7327532b7817321a6b0b69071203210a087738598b390838053a8b2a0b270527532713282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_15_gram118_run0 : Option (Grid 12) := box21995_15_gram118_run0Rows.map Grid.ofRows
private theorem box21995_15_gram118_run0_eq : (box21995_15_gram117_left.bind (run row21995Orientation.signs 32 0xa0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a164a0b140b1b4a1a6b0b460a164a0b140b1b4a1a6b0b460a087a16470527532a0b140b1b4a1a6b0b460a0877385a16470527532a0b140b1b4a1a6b0b4607385a1647532a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a1b8a0877385a16461b2705275328132a0b1a6b0b690a8b7a0877385a16482b39083825361b27052b7327532b7817321a6b0b69071203210a087738598b390838053a8b2a0b270527532713282b1b351b251b051325021505310)) = box21995_15_gram118_run0 := by decide +kernel

private def box21995_15_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram118_run0.bind (run row21995Orientation.signs 32 0xa0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a164a0b140b1b4a1a6b0b460a164a0b140b1b4a1a6b0b460a087a16470527532a0b140b1b4a1a6b0b460a0877385a16470527532a0b140b1b4a1a6b0b4607385a1647532a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a1b8a0877385a16461b2705275328132a0b1a6b0b690a8b7a087))).map Grid.toRows)
private def box21995_15_gram118_run32 : Option (Grid 12) := box21995_15_gram118_run32Rows.map Grid.ofRows
private theorem box21995_15_gram118_run32_eq : (box21995_15_gram118_run0.bind (run row21995Orientation.signs 32 0xa0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a164a0b140b1b4a1a6b0b460a164a0b140b1b4a1a6b0b460a087a16470527532a0b140b1b4a1a6b0b460a0877385a16470527532a0b140b1b4a1a6b0b4607385a1647532a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a1b8a0877385a16461b2705275328132a0b1a6b0b690a8b7a087)) = box21995_15_gram118_run32 := by decide +kernel

private def box21995_15_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram118_run32.bind (run row21995Orientation.signs 32 0xa0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a164a0b140b1b4a1a6b0b460a164a0b140b1b4a1a6b0b460a087a16470527532a0b140b1b4a1a6b0b460a0877385a16470527532))).map Grid.toRows)
private def box21995_15_gram118_run64 : Option (Grid 12) := box21995_15_gram118_run64Rows.map Grid.ofRows
private theorem box21995_15_gram118_run64_eq : (box21995_15_gram118_run32.bind (run row21995Orientation.signs 32 0xa0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a164a0b140b1b4a1a6b0b460a164a0b140b1b4a1a6b0b460a087a16470527532a0b140b1b4a1a6b0b460a0877385a16470527532)) = box21995_15_gram118_run64 := by decide +kernel

private def box21995_15_gram118_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram118_run64.bind (run row21995Orientation.signs 7 0xa0b140b1b4a0b460a16440b1a6b0))).map Grid.toRows)
private def box21995_15_gram118_run96 : Option (Grid 12) := box21995_15_gram118_run96Rows.map Grid.ofRows
private theorem box21995_15_gram118_run96_eq : (box21995_15_gram118_run64.bind (run row21995Orientation.signs 7 0xa0b140b1b4a0b460a16440b1a6b0)) = box21995_15_gram118_run96 := by decide +kernel

private theorem box21995_15_gram118_run : box21995_15_gram117_left.bind (run row21995Orientation.signs 103 0xa0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a164a0b140b1b4a1a6b0b460a164a0b140b1b4a1a6b0b460a087a16470527532a0b140b1b4a1a6b0b460a0877385a16470527532a0b140b1b4a1a6b0b4607385a1647532a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a1b8a0877385a16461b2705275328132a0b1a6b0b690a8b7a0877385a16482b39083825361b27052b7327532b7817321a6b0b69071203210a087738598b390838053a8b2a0b270527532713282b1b351b251b051325021505310) = box21995_15_gram118_run96 :=
  run_from_eq row21995Orientation.signs 32 71 0xa0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a164a0b140b1b4a1a6b0b460a164a0b140b1b4a1a6b0b460a087a16470527532a0b140b1b4a1a6b0b460a0877385a16470527532a0b140b1b4a1a6b0b4607385a1647532a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a1b8a0877385a16461b2705275328132a0b1a6b0b690a8b7a0877385a16482b39083825361b27052b7327532b7817321a6b0b69071203210a087738598b390838053a8b2a0b270527532713282b1b351b251b051325021505310 box21995_15_gram118_run0_eq (run_from_eq row21995Orientation.signs 32 39 0xa0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a164a0b140b1b4a1a6b0b460a164a0b140b1b4a1a6b0b460a087a16470527532a0b140b1b4a1a6b0b460a0877385a16470527532a0b140b1b4a1a6b0b4607385a1647532a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a1b8a0877385a16461b2705275328132a0b1a6b0b690a8b7a087 box21995_15_gram118_run32_eq (run_from_eq row21995Orientation.signs 32 7 0xa0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a164a0b140b1b4a1a6b0b460a164a0b140b1b4a1a6b0b460a087a16470527532a0b140b1b4a1a6b0b460a0877385a16470527532 box21995_15_gram118_run64_eq (box21995_15_gram118_run96_eq)))

private def box21995_15_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram118_run96 0 0 1 11 (85964595775238) false).map Grid.toRows)
private def box21995_15_gram118_left : Option (Grid 12) := box21995_15_gram118_leftRows.map Grid.ofRows
private theorem box21995_15_gram118_left_eq : splitChild? row21995Orientation.signs box21995_15_gram118_run96 0 0 1 11 (85964595775238) false = box21995_15_gram118_left := by decide +kernel

private def box21995_15_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram118_run96 0 0 1 11 (85964595775238) true).map Grid.toRows)
private def box21995_15_gram118_right : Option (Grid 12) := box21995_15_gram118_rightRows.map Grid.ofRows
private theorem box21995_15_gram118_right_eq : splitChild? row21995Orientation.signs box21995_15_gram118_run96 0 0 1 11 (85964595775238) true = box21995_15_gram118_right := by decide +kernel

private def box21995_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram118_left.bind (run row21995Orientation.signs 32 0xa06460a2a672a072a642764276b1a2b142b140b1b7a1a271b461b4a0b69074ba71ba429661a4a1649283908361b2a072a132a2b1a0b140b1b4a1b461b721a6b094b0b4a0b69071baa3b8a287a08761a4a16498b382b380b3908361b27052b7327532a132a8b1a2b1a0b140b1b4a1a6b0a3b0b690b460b310a3b8a1b8a287a0877385a16498b382b380b361b28132a8b185b182b1a0b140b1b4a1b351b251b051a6b0b460))).map Grid.toRows)
private def box21995_15_gram119_run0 : Option (Grid 12) := box21995_15_gram119_run0Rows.map Grid.ofRows
private theorem box21995_15_gram119_run0_eq : (box21995_15_gram118_left.bind (run row21995Orientation.signs 32 0xa06460a2a672a072a642764276b1a2b142b140b1b7a1a271b461b4a0b69074ba71ba429661a4a1649283908361b2a072a132a2b1a0b140b1b4a1b461b721a6b094b0b4a0b69071baa3b8a287a08761a4a16498b382b380b3908361b27052b7327532a132a8b1a2b1a0b140b1b4a1a6b0a3b0b690b460b310a3b8a1b8a287a0877385a16498b382b380b361b28132a8b185b182b1a0b140b1b4a1b351b251b051a6b0b460)) = box21995_15_gram119_run0 := by decide +kernel

private def box21995_15_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram119_run0.bind (run row21995Orientation.signs 32 0xa06460a2a672a072a642764276b1a2b142b140b1b7a1a271b461b4a0b69074ba71ba429661a4a1649283908361b2a072a132a2b1a0b140b1b4a1b461b721a6b094b0b4a0b69071baa3b8a287a08761a4a16498b382b380b3908361b27052b7327532a132))).map Grid.toRows)
private def box21995_15_gram119_run32 : Option (Grid 12) := box21995_15_gram119_run32Rows.map Grid.ofRows
private theorem box21995_15_gram119_run32_eq : (box21995_15_gram119_run0.bind (run row21995Orientation.signs 32 0xa06460a2a672a072a642764276b1a2b142b140b1b7a1a271b461b4a0b69074ba71ba429661a4a1649283908361b2a072a132a2b1a0b140b1b4a1b461b721a6b094b0b4a0b69071baa3b8a287a08761a4a16498b382b380b3908361b27052b7327532a132)) = box21995_15_gram119_run32 := by decide +kernel

private def box21995_15_gram119_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram119_run32.bind (run row21995Orientation.signs 18 0xa06460a2a672a072a642764276b1a2b142b140b1b7a1a271b461b4a0b69074ba71ba4296))).map Grid.toRows)
private def box21995_15_gram119_run64 : Option (Grid 12) := box21995_15_gram119_run64Rows.map Grid.ofRows
private theorem box21995_15_gram119_run64_eq : (box21995_15_gram119_run32.bind (run row21995Orientation.signs 18 0xa06460a2a672a072a642764276b1a2b142b140b1b7a1a271b461b4a0b69074ba71ba4296)) = box21995_15_gram119_run64 := by decide +kernel

private theorem box21995_15_gram119_run : box21995_15_gram118_left.bind (run row21995Orientation.signs 82 0xa06460a2a672a072a642764276b1a2b142b140b1b7a1a271b461b4a0b69074ba71ba429661a4a1649283908361b2a072a132a2b1a0b140b1b4a1b461b721a6b094b0b4a0b69071baa3b8a287a08761a4a16498b382b380b3908361b27052b7327532a132a8b1a2b1a0b140b1b4a1a6b0a3b0b690b460b310a3b8a1b8a287a0877385a16498b382b380b361b28132a8b185b182b1a0b140b1b4a1b351b251b051a6b0b460) = box21995_15_gram119_run64 :=
  run_from_eq row21995Orientation.signs 32 50 0xa06460a2a672a072a642764276b1a2b142b140b1b7a1a271b461b4a0b69074ba71ba429661a4a1649283908361b2a072a132a2b1a0b140b1b4a1b461b721a6b094b0b4a0b69071baa3b8a287a08761a4a16498b382b380b3908361b27052b7327532a132a8b1a2b1a0b140b1b4a1a6b0a3b0b690b460b310a3b8a1b8a287a0877385a16498b382b380b361b28132a8b185b182b1a0b140b1b4a1b351b251b051a6b0b460 box21995_15_gram119_run0_eq (run_from_eq row21995Orientation.signs 32 18 0xa06460a2a672a072a642764276b1a2b142b140b1b7a1a271b461b4a0b69074ba71ba429661a4a1649283908361b2a072a132a2b1a0b140b1b4a1b461b721a6b094b0b4a0b69071baa3b8a287a08761a4a16498b382b380b3908361b27052b7327532a132 box21995_15_gram119_run32_eq (box21995_15_gram119_run64_eq))

def box21995_15_gram119 : Tree 12 := .close 82 0xa06460a2a672a072a642764276b1a2b142b140b1b7a1a271b461b4a0b69074ba71ba429661a4a1649283908361b2a072a132a2b1a0b140b1b4a1b461b721a6b094b0b4a0b69071baa3b8a287a08761a4a16498b382b380b3908361b27052b7327532a132a8b1a2b1a0b140b1b4a1a6b0a3b0b690b460b310a3b8a1b8a287a0877385a16498b382b380b361b28132a8b185b182b1a0b140b1b4a1b351b251b051a6b0b460
private theorem box21995_15_gram119_checked : box21995_15_gram119.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram118_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram119_run (by decide +kernel)

private def box21995_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram118_right.bind (run row21995Orientation.signs 32 0xa642a2b142b1a271b261a6b0a1b0b4a0b69071ba21a7a287429661a4a1649283908361b2a072a132a8b1a2b1a0b140b1b4a1b461b721a6b094b0b4a0b69071baa3b8a28761a4a16498b382b3908361b2a072a132a8b1a2b1a0b140b1b721a321a6b0b4a0b690b460b31071baa3b8a1b8a287a087a16498b382b380b361b2b7328132a8b182b1a0b140b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram120_run0 : Option (Grid 12) := box21995_15_gram120_run0Rows.map Grid.ofRows
private theorem box21995_15_gram120_run0_eq : (box21995_15_gram118_right.bind (run row21995Orientation.signs 32 0xa642a2b142b1a271b261a6b0a1b0b4a0b69071ba21a7a287429661a4a1649283908361b2a072a132a8b1a2b1a0b140b1b4a1b461b721a6b094b0b4a0b69071baa3b8a28761a4a16498b382b3908361b2a072a132a8b1a2b1a0b140b1b721a321a6b0b4a0b690b460b31071baa3b8a1b8a287a087a16498b382b380b361b2b7328132a8b182b1a0b140b1b351b251b051)) = box21995_15_gram120_run0 := by decide +kernel

private def box21995_15_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram120_run0.bind (run row21995Orientation.signs 32 0xa642a2b142b1a271b261a6b0a1b0b4a0b69071ba21a7a287429661a4a1649283908361b2a072a132a8b1a2b1a0b140b1b4a1b461b721a6b094b0b4a0b69071baa3b8a28761a4a16498b382b3908361b2))).map Grid.toRows)
private def box21995_15_gram120_run32 : Option (Grid 12) := box21995_15_gram120_run32Rows.map Grid.ofRows
private theorem box21995_15_gram120_run32_eq : (box21995_15_gram120_run0.bind (run row21995Orientation.signs 32 0xa642a2b142b1a271b261a6b0a1b0b4a0b69071ba21a7a287429661a4a1649283908361b2a072a132a8b1a2b1a0b140b1b4a1b461b721a6b094b0b4a0b69071baa3b8a28761a4a16498b382b3908361b2)) = box21995_15_gram120_run32 := by decide +kernel

private def box21995_15_gram120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram120_run32.bind (run row21995Orientation.signs 8 0xa642a2b142b1a271b261a6b0a1b0b4a0))).map Grid.toRows)
private def box21995_15_gram120_run64 : Option (Grid 12) := box21995_15_gram120_run64Rows.map Grid.ofRows
private theorem box21995_15_gram120_run64_eq : (box21995_15_gram120_run32.bind (run row21995Orientation.signs 8 0xa642a2b142b1a271b261a6b0a1b0b4a0)) = box21995_15_gram120_run64 := by decide +kernel

private theorem box21995_15_gram120_run : box21995_15_gram118_right.bind (run row21995Orientation.signs 72 0xa642a2b142b1a271b261a6b0a1b0b4a0b69071ba21a7a287429661a4a1649283908361b2a072a132a8b1a2b1a0b140b1b4a1b461b721a6b094b0b4a0b69071baa3b8a28761a4a16498b382b3908361b2a072a132a8b1a2b1a0b140b1b721a321a6b0b4a0b690b460b31071baa3b8a1b8a287a087a16498b382b380b361b2b7328132a8b182b1a0b140b1b351b251b051) = box21995_15_gram120_run64 :=
  run_from_eq row21995Orientation.signs 32 40 0xa642a2b142b1a271b261a6b0a1b0b4a0b69071ba21a7a287429661a4a1649283908361b2a072a132a8b1a2b1a0b140b1b4a1b461b721a6b094b0b4a0b69071baa3b8a28761a4a16498b382b3908361b2a072a132a8b1a2b1a0b140b1b721a321a6b0b4a0b690b460b31071baa3b8a1b8a287a087a16498b382b380b361b2b7328132a8b182b1a0b140b1b351b251b051 box21995_15_gram120_run0_eq (run_from_eq row21995Orientation.signs 32 8 0xa642a2b142b1a271b261a6b0a1b0b4a0b69071ba21a7a287429661a4a1649283908361b2a072a132a8b1a2b1a0b140b1b4a1b461b721a6b094b0b4a0b69071baa3b8a28761a4a16498b382b3908361b2 box21995_15_gram120_run32_eq (box21995_15_gram120_run64_eq))

def box21995_15_gram120 : Tree 12 := .close 72 0xa642a2b142b1a271b261a6b0a1b0b4a0b69071ba21a7a287429661a4a1649283908361b2a072a132a8b1a2b1a0b140b1b4a1b461b721a6b094b0b4a0b69071baa3b8a28761a4a16498b382b3908361b2a072a132a8b1a2b1a0b140b1b721a321a6b0b4a0b690b460b31071baa3b8a1b8a287a087a16498b382b380b361b2b7328132a8b182b1a0b140b1b351b251b051
private theorem box21995_15_gram120_checked : box21995_15_gram120.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram118_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram120_run (by decide +kernel)

def box21995_15_gram118 : Tree 12 := .split 103 0xa0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a164a0b140b1b4a1a6b0b460a164a0b140b1b4a1a6b0b460a087a16470527532a0b140b1b4a1a6b0b460a0877385a16470527532a0b140b1b4a1a6b0b4607385a1647532a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a1b8a0877385a16461b2705275328132a0b1a6b0b690a8b7a0877385a16482b39083825361b27052b7327532b7817321a6b0b69071203210a087738598b390838053a8b2a0b270527532713282b1b351b251b051325021505310 1 11 (85964595775238) box21995_15_gram119 box21995_15_gram120
private theorem box21995_15_gram118_checked : box21995_15_gram118.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram117_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram118_run box21995_15_gram118_left_eq box21995_15_gram118_right_eq box21995_15_gram119_checked box21995_15_gram120_checked

private def box21995_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram117_right.bind (run row21995Orientation.signs 32 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a1b8a0877385a16461b27052a83275328132a6b0b690a0877385a2b382b39083825370527532732171203210a3b8738598b38053a8b2a3b2a0b27532b351b251b051325021505310))).map Grid.toRows)
private def box21995_15_gram121_run0 : Option (Grid 12) := box21995_15_gram121_run0Rows.map Grid.ofRows
private theorem box21995_15_gram121_run0_eq : (box21995_15_gram117_right.bind (run row21995Orientation.signs 32 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a1b8a0877385a16461b27052a83275328132a6b0b690a0877385a2b382b39083825370527532732171203210a3b8738598b38053a8b2a3b2a0b27532b351b251b051325021505310)) = box21995_15_gram121_run0 := by decide +kernel

private def box21995_15_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram121_run0.bind (run row21995Orientation.signs 16 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a1b8a0877385a164))).map Grid.toRows)
private def box21995_15_gram121_run32 : Option (Grid 12) := box21995_15_gram121_run32Rows.map Grid.ofRows
private theorem box21995_15_gram121_run32_eq : (box21995_15_gram121_run0.bind (run row21995Orientation.signs 16 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a1b8a0877385a164)) = box21995_15_gram121_run32 := by decide +kernel

private theorem box21995_15_gram121_run : box21995_15_gram117_right.bind (run row21995Orientation.signs 48 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a1b8a0877385a16461b27052a83275328132a6b0b690a0877385a2b382b39083825370527532732171203210a3b8738598b38053a8b2a3b2a0b27532b351b251b051325021505310) = box21995_15_gram121_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a1b8a0877385a16461b27052a83275328132a6b0b690a0877385a2b382b39083825370527532732171203210a3b8738598b38053a8b2a3b2a0b27532b351b251b051325021505310 box21995_15_gram121_run0_eq (box21995_15_gram121_run32_eq)

private def box21995_15_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram121_run32 0 0 1 11 (85964595775238) false).map Grid.toRows)
private def box21995_15_gram121_left : Option (Grid 12) := box21995_15_gram121_leftRows.map Grid.ofRows
private theorem box21995_15_gram121_left_eq : splitChild? row21995Orientation.signs box21995_15_gram121_run32 0 0 1 11 (85964595775238) false = box21995_15_gram121_left := by decide +kernel

private def box21995_15_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram121_run32 0 0 1 11 (85964595775238) true).map Grid.toRows)
private def box21995_15_gram121_right : Option (Grid 12) := box21995_15_gram121_rightRows.map Grid.ofRows
private theorem box21995_15_gram121_right_eq : splitChild? row21995Orientation.signs box21995_15_gram121_run32 0 0 1 11 (85964595775238) true = box21995_15_gram121_right := by decide +kernel

private def box21995_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram121_left.bind (run row21995Orientation.signs 32 0xb2a1a271b261b690712071ba219661a4a16492a39283908361b2b762a13276b1a2b1b7a1a6b091b0b690a3b8a28761a4a16498b382b3a0b3908361b2a132a8b1a2b1a0b1a6b0a3b0b690b310a3b8a287a087a16498b382b380b361b2a8b1a0b1b351b251b051b721a6b0))).map Grid.toRows)
private def box21995_15_gram122_run0 : Option (Grid 12) := box21995_15_gram122_run0Rows.map Grid.ofRows
private theorem box21995_15_gram122_run0_eq : (box21995_15_gram121_left.bind (run row21995Orientation.signs 32 0xb2a1a271b261b690712071ba219661a4a16492a39283908361b2b762a13276b1a2b1b7a1a6b091b0b690a3b8a28761a4a16498b382b3a0b3908361b2a132a8b1a2b1a0b1a6b0a3b0b690b310a3b8a287a087a16498b382b380b361b2a8b1a0b1b351b251b051b721a6b0)) = box21995_15_gram122_run0 := by decide +kernel

private def box21995_15_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram122_run0.bind (run row21995Orientation.signs 21 0xb2a1a271b261b690712071ba219661a4a16492a39283908361b2b762a13276b1a2b1b7a1a6b091b0b690))).map Grid.toRows)
private def box21995_15_gram122_run32 : Option (Grid 12) := box21995_15_gram122_run32Rows.map Grid.ofRows
private theorem box21995_15_gram122_run32_eq : (box21995_15_gram122_run0.bind (run row21995Orientation.signs 21 0xb2a1a271b261b690712071ba219661a4a16492a39283908361b2b762a13276b1a2b1b7a1a6b091b0b690)) = box21995_15_gram122_run32 := by decide +kernel

private theorem box21995_15_gram122_run : box21995_15_gram121_left.bind (run row21995Orientation.signs 53 0xb2a1a271b261b690712071ba219661a4a16492a39283908361b2b762a13276b1a2b1b7a1a6b091b0b690a3b8a28761a4a16498b382b3a0b3908361b2a132a8b1a2b1a0b1a6b0a3b0b690b310a3b8a287a087a16498b382b380b361b2a8b1a0b1b351b251b051b721a6b0) = box21995_15_gram122_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0xb2a1a271b261b690712071ba219661a4a16492a39283908361b2b762a13276b1a2b1b7a1a6b091b0b690a3b8a28761a4a16498b382b3a0b3908361b2a132a8b1a2b1a0b1a6b0a3b0b690b310a3b8a287a087a16498b382b380b361b2a8b1a0b1b351b251b051b721a6b0 box21995_15_gram122_run0_eq (box21995_15_gram122_run32_eq)

def box21995_15_gram122 : Tree 12 := .close 53 0xb2a1a271b261b690712071ba219661a4a16492a39283908361b2b762a13276b1a2b1b7a1a6b091b0b690a3b8a28761a4a16498b382b3a0b3908361b2a132a8b1a2b1a0b1a6b0a3b0b690b310a3b8a287a087a16498b382b380b361b2a8b1a0b1b351b251b051b721a6b0
private theorem box21995_15_gram122_checked : box21995_15_gram122.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram121_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram122_run (by decide +kernel)

private def box21995_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram121_right.bind (run row21995Orientation.signs 31 0x20a770a2a072a2b1a0b1a27171baa16461b2a132a2b1b721a321a6b0b69071baa3b8a1b8a287a087a16482b380b361b2b732a8b1a0b1b351b251b051a6b0))).map Grid.toRows)
private def box21995_15_gram123_run0 : Option (Grid 12) := box21995_15_gram123_run0Rows.map Grid.ofRows
private theorem box21995_15_gram123_run0_eq : (box21995_15_gram121_right.bind (run row21995Orientation.signs 31 0x20a770a2a072a2b1a0b1a27171baa16461b2a132a2b1b721a321a6b0b69071baa3b8a1b8a287a087a16482b380b361b2b732a8b1a0b1b351b251b051a6b0)) = box21995_15_gram123_run0 := by decide +kernel

private theorem box21995_15_gram123_run : box21995_15_gram121_right.bind (run row21995Orientation.signs 31 0x20a770a2a072a2b1a0b1a27171baa16461b2a132a2b1b721a321a6b0b69071baa3b8a1b8a287a087a16482b380b361b2b732a8b1a0b1b351b251b051a6b0) = box21995_15_gram123_run0 :=
  box21995_15_gram123_run0_eq

def box21995_15_gram123 : Tree 12 := .close 31 0x20a770a2a072a2b1a0b1a27171baa16461b2a132a2b1b721a321a6b0b69071baa3b8a1b8a287a087a16482b380b361b2b732a8b1a0b1b351b251b051a6b0
private theorem box21995_15_gram123_checked : box21995_15_gram123.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram121_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram123_run (by decide +kernel)

def box21995_15_gram121 : Tree 12 := .split 48 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a1b8a0877385a16461b27052a83275328132a6b0b690a0877385a2b382b39083825370527532732171203210a3b8738598b38053a8b2a3b2a0b27532b351b251b051325021505310 1 11 (85964595775238) box21995_15_gram122 box21995_15_gram123
private theorem box21995_15_gram121_checked : box21995_15_gram121.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram117_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram121_run box21995_15_gram121_left_eq box21995_15_gram121_right_eq box21995_15_gram122_checked box21995_15_gram123_checked

def box21995_15_gram117 : Tree 12 := .split 5 0x98b3a187a8b2b351b251 0 5 (180153353839795) box21995_15_gram118 box21995_15_gram121
private theorem box21995_15_gram117_checked : box21995_15_gram117.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram116_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram117_run box21995_15_gram117_left_eq box21995_15_gram117_right_eq box21995_15_gram118_checked box21995_15_gram121_checked

private theorem box21995_15_gram124_run : box21995_15_gram116_right.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram116_right :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram116_right

private def box21995_15_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram116_right 0 0 0 5 (180153353839795) false).map Grid.toRows)
private def box21995_15_gram124_left : Option (Grid 12) := box21995_15_gram124_leftRows.map Grid.ofRows
private theorem box21995_15_gram124_left_eq : splitChild? row21995Orientation.signs box21995_15_gram116_right 0 0 0 5 (180153353839795) false = box21995_15_gram124_left := by decide +kernel

private def box21995_15_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram116_right 0 0 0 5 (180153353839795) true).map Grid.toRows)
private def box21995_15_gram124_right : Option (Grid 12) := box21995_15_gram124_rightRows.map Grid.ofRows
private theorem box21995_15_gram124_right_eq : splitChild? row21995Orientation.signs box21995_15_gram116_right 0 0 0 5 (180153353839795) true = box21995_15_gram124_right := by decide +kernel

private def box21995_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram124_left.bind (run row21995Orientation.signs 32 0xa164a0b1a6b0a164a0b1a6b0a1b8a087a1647052a8327532a0b1a6b0a3b0a3b8a0877385a16470527532a2b1a0b1a6b0a0877385a164a6b0a8b7a0b1b781a087a16461b27052b732753281327132a6b0b690a187a087738582b3908373217120321098b380b382538053a8b2a0b270527532713282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_15_gram125_run0 : Option (Grid 12) := box21995_15_gram125_run0Rows.map Grid.ofRows
private theorem box21995_15_gram125_run0_eq : (box21995_15_gram124_left.bind (run row21995Orientation.signs 32 0xa164a0b1a6b0a164a0b1a6b0a1b8a087a1647052a8327532a0b1a6b0a3b0a3b8a0877385a16470527532a2b1a0b1a6b0a0877385a164a6b0a8b7a0b1b781a087a16461b27052b732753281327132a6b0b690a187a087738582b3908373217120321098b380b382538053a8b2a0b270527532713282b1b351b251b051325021505310)) = box21995_15_gram125_run0 := by decide +kernel

private def box21995_15_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram125_run0.bind (run row21995Orientation.signs 32 0xa164a0b1a6b0a164a0b1a6b0a1b8a087a1647052a8327532a0b1a6b0a3b0a3b8a0877385a16470527532a2b1a0b1a6b0a0877385a164a6b0a8b7a0b1b781a087a164))).map Grid.toRows)
private def box21995_15_gram125_run32 : Option (Grid 12) := box21995_15_gram125_run32Rows.map Grid.ofRows
private theorem box21995_15_gram125_run32_eq : (box21995_15_gram125_run0.bind (run row21995Orientation.signs 32 0xa164a0b1a6b0a164a0b1a6b0a1b8a087a1647052a8327532a0b1a6b0a3b0a3b8a0877385a16470527532a2b1a0b1a6b0a0877385a164a6b0a8b7a0b1b781a087a164)) = box21995_15_gram125_run32 := by decide +kernel

private def box21995_15_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram125_run32.bind (run row21995Orientation.signs 1 0xa164))).map Grid.toRows)
private def box21995_15_gram125_run64 : Option (Grid 12) := box21995_15_gram125_run64Rows.map Grid.ofRows
private theorem box21995_15_gram125_run64_eq : (box21995_15_gram125_run32.bind (run row21995Orientation.signs 1 0xa164)) = box21995_15_gram125_run64 := by decide +kernel

private theorem box21995_15_gram125_run : box21995_15_gram124_left.bind (run row21995Orientation.signs 65 0xa164a0b1a6b0a164a0b1a6b0a1b8a087a1647052a8327532a0b1a6b0a3b0a3b8a0877385a16470527532a2b1a0b1a6b0a0877385a164a6b0a8b7a0b1b781a087a16461b27052b732753281327132a6b0b690a187a087738582b3908373217120321098b380b382538053a8b2a0b270527532713282b1b351b251b051325021505310) = box21995_15_gram125_run64 :=
  run_from_eq row21995Orientation.signs 32 33 0xa164a0b1a6b0a164a0b1a6b0a1b8a087a1647052a8327532a0b1a6b0a3b0a3b8a0877385a16470527532a2b1a0b1a6b0a0877385a164a6b0a8b7a0b1b781a087a16461b27052b732753281327132a6b0b690a187a087738582b3908373217120321098b380b382538053a8b2a0b270527532713282b1b351b251b051325021505310 box21995_15_gram125_run0_eq (run_from_eq row21995Orientation.signs 32 1 0xa164a0b1a6b0a164a0b1a6b0a1b8a087a1647052a8327532a0b1a6b0a3b0a3b8a0877385a16470527532a2b1a0b1a6b0a0877385a164a6b0a8b7a0b1b781a087a164 box21995_15_gram125_run32_eq (box21995_15_gram125_run64_eq))

private def box21995_15_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram125_run64 0 0 1 11 (91306331377298) false).map Grid.toRows)
private def box21995_15_gram125_left : Option (Grid 12) := box21995_15_gram125_leftRows.map Grid.ofRows
private theorem box21995_15_gram125_left_eq : splitChild? row21995Orientation.signs box21995_15_gram125_run64 0 0 1 11 (91306331377298) false = box21995_15_gram125_left := by decide +kernel

private def box21995_15_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram125_run64 0 0 1 11 (91306331377298) true).map Grid.toRows)
private def box21995_15_gram125_right : Option (Grid 12) := box21995_15_gram125_rightRows.map Grid.ofRows
private theorem box21995_15_gram125_right_eq : splitChild? row21995Orientation.signs box21995_15_gram125_run64 0 0 1 11 (91306331377298) true = box21995_15_gram125_right := by decide +kernel

private def box21995_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram125_left.bind (run row21995Orientation.signs 32 0xa06460a2a672a072a642764276b174b1a2b142b140b1b7a1a271b461b4a0b69071ba61a4a164908361b2a072a132a2b140b1b4a1b461b721a321a6b0b69071baa3b8a287a08761a4a16498b382b380b3908361b260b2b732a132a8b1a0b1a6b0a3b0b690b310a3b8a287a0877385a16498b382b380b361b260b2a8b185b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram126_run0 : Option (Grid 12) := box21995_15_gram126_run0Rows.map Grid.ofRows
private theorem box21995_15_gram126_run0_eq : (box21995_15_gram125_left.bind (run row21995Orientation.signs 32 0xa06460a2a672a072a642764276b174b1a2b142b140b1b7a1a271b461b4a0b69071ba61a4a164908361b2a072a132a2b140b1b4a1b461b721a321a6b0b69071baa3b8a287a08761a4a16498b382b380b3908361b260b2b732a132a8b1a0b1a6b0a3b0b690b310a3b8a287a0877385a16498b382b380b361b260b2a8b185b1b351b251b051)) = box21995_15_gram126_run0 := by decide +kernel

private def box21995_15_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram126_run0.bind (run row21995Orientation.signs 32 0xa06460a2a672a072a642764276b174b1a2b142b140b1b7a1a271b461b4a0b69071ba61a4a164908361b2a072a132a2b140b1b4a1b461b721a321a6b0b69071baa3b8a287))).map Grid.toRows)
private def box21995_15_gram126_run32 : Option (Grid 12) := box21995_15_gram126_run32Rows.map Grid.ofRows
private theorem box21995_15_gram126_run32_eq : (box21995_15_gram126_run0.bind (run row21995Orientation.signs 32 0xa06460a2a672a072a642764276b174b1a2b142b140b1b7a1a271b461b4a0b69071ba61a4a164908361b2a072a132a2b140b1b4a1b461b721a321a6b0b69071baa3b8a287)) = box21995_15_gram126_run32 := by decide +kernel

private def box21995_15_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram126_run32.bind (run row21995Orientation.signs 2 0xa06460a2))).map Grid.toRows)
private def box21995_15_gram126_run64 : Option (Grid 12) := box21995_15_gram126_run64Rows.map Grid.ofRows
private theorem box21995_15_gram126_run64_eq : (box21995_15_gram126_run32.bind (run row21995Orientation.signs 2 0xa06460a2)) = box21995_15_gram126_run64 := by decide +kernel

private theorem box21995_15_gram126_run : box21995_15_gram125_left.bind (run row21995Orientation.signs 66 0xa06460a2a672a072a642764276b174b1a2b142b140b1b7a1a271b461b4a0b69071ba61a4a164908361b2a072a132a2b140b1b4a1b461b721a321a6b0b69071baa3b8a287a08761a4a16498b382b380b3908361b260b2b732a132a8b1a0b1a6b0a3b0b690b310a3b8a287a0877385a16498b382b380b361b260b2a8b185b1b351b251b051) = box21995_15_gram126_run64 :=
  run_from_eq row21995Orientation.signs 32 34 0xa06460a2a672a072a642764276b174b1a2b142b140b1b7a1a271b461b4a0b69071ba61a4a164908361b2a072a132a2b140b1b4a1b461b721a321a6b0b69071baa3b8a287a08761a4a16498b382b380b3908361b260b2b732a132a8b1a0b1a6b0a3b0b690b310a3b8a287a0877385a16498b382b380b361b260b2a8b185b1b351b251b051 box21995_15_gram126_run0_eq (run_from_eq row21995Orientation.signs 32 2 0xa06460a2a672a072a642764276b174b1a2b142b140b1b7a1a271b461b4a0b69071ba61a4a164908361b2a072a132a2b140b1b4a1b461b721a321a6b0b69071baa3b8a287 box21995_15_gram126_run32_eq (box21995_15_gram126_run64_eq))

def box21995_15_gram126 : Tree 12 := .close 66 0xa06460a2a672a072a642764276b174b1a2b142b140b1b7a1a271b461b4a0b69071ba61a4a164908361b2a072a132a2b140b1b4a1b461b721a321a6b0b69071baa3b8a287a08761a4a16498b382b380b3908361b260b2b732a132a8b1a0b1a6b0a3b0b690b310a3b8a287a0877385a16498b382b380b361b260b2a8b185b1b351b251b051
private theorem box21995_15_gram126_checked : box21995_15_gram126.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram125_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram126_run (by decide +kernel)

private def box21995_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram125_right.bind (run row21995Orientation.signs 32 0x21a7a287a16461b2a2b1a6b0b69071baa16482b3908361b260b2a072a132a2b1a0b1a6b0a3b0b690b310a3b8a1b8a287a087a16498b382b380b3825361b260b2b732a8b1a0b1b351b251b051a6b0))).map Grid.toRows)
private def box21995_15_gram127_run0 : Option (Grid 12) := box21995_15_gram127_run0Rows.map Grid.ofRows
private theorem box21995_15_gram127_run0_eq : (box21995_15_gram125_right.bind (run row21995Orientation.signs 32 0x21a7a287a16461b2a2b1a6b0b69071baa16482b3908361b260b2a072a132a2b1a0b1a6b0a3b0b690b310a3b8a1b8a287a087a16498b382b380b3825361b260b2b732a8b1a0b1b351b251b051a6b0)) = box21995_15_gram127_run0 := by decide +kernel

private def box21995_15_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram127_run0.bind (run row21995Orientation.signs 7 0x21a7a287a16461b2a2b1a6b0b690))).map Grid.toRows)
private def box21995_15_gram127_run32 : Option (Grid 12) := box21995_15_gram127_run32Rows.map Grid.ofRows
private theorem box21995_15_gram127_run32_eq : (box21995_15_gram127_run0.bind (run row21995Orientation.signs 7 0x21a7a287a16461b2a2b1a6b0b690)) = box21995_15_gram127_run32 := by decide +kernel

private theorem box21995_15_gram127_run : box21995_15_gram125_right.bind (run row21995Orientation.signs 39 0x21a7a287a16461b2a2b1a6b0b69071baa16482b3908361b260b2a072a132a2b1a0b1a6b0a3b0b690b310a3b8a1b8a287a087a16498b382b380b3825361b260b2b732a8b1a0b1b351b251b051a6b0) = box21995_15_gram127_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0x21a7a287a16461b2a2b1a6b0b69071baa16482b3908361b260b2a072a132a2b1a0b1a6b0a3b0b690b310a3b8a1b8a287a087a16498b382b380b3825361b260b2b732a8b1a0b1b351b251b051a6b0 box21995_15_gram127_run0_eq (box21995_15_gram127_run32_eq)

def box21995_15_gram127 : Tree 12 := .close 39 0x21a7a287a16461b2a2b1a6b0b69071baa16482b3908361b260b2a072a132a2b1a0b1a6b0a3b0b690b310a3b8a1b8a287a087a16498b382b380b3825361b260b2b732a8b1a0b1b351b251b051a6b0
private theorem box21995_15_gram127_checked : box21995_15_gram127.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram125_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram127_run (by decide +kernel)

def box21995_15_gram125 : Tree 12 := .split 65 0xa164a0b1a6b0a164a0b1a6b0a1b8a087a1647052a8327532a0b1a6b0a3b0a3b8a0877385a16470527532a2b1a0b1a6b0a0877385a164a6b0a8b7a0b1b781a087a16461b27052b732753281327132a6b0b690a187a087738582b3908373217120321098b380b382538053a8b2a0b270527532713282b1b351b251b051325021505310 1 11 (91306331377298) box21995_15_gram126 box21995_15_gram127
private theorem box21995_15_gram125_checked : box21995_15_gram125.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram124_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram125_run box21995_15_gram125_left_eq box21995_15_gram125_right_eq box21995_15_gram126_checked box21995_15_gram127_checked

private def box21995_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram124_right.bind (run row21995Orientation.signs 32 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a1b8a087a1647052a83275327132a6b0a3b07385a0b1a164a2b361b275328132a6b0b690a087738582b390838253a8b27052753271203210a3b8a187738598b382b38053a8b2a0b275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_15_gram128_run0 : Option (Grid 12) := box21995_15_gram128_run0Rows.map Grid.ofRows
private theorem box21995_15_gram128_run0_eq : (box21995_15_gram124_right.bind (run row21995Orientation.signs 32 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a1b8a087a1647052a83275327132a6b0a3b07385a0b1a164a2b361b275328132a6b0b690a087738582b390838253a8b27052753271203210a3b8a187738598b382b38053a8b2a0b275327132b351b251b051325021505310)) = box21995_15_gram128_run0 := by decide +kernel

private def box21995_15_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram128_run0.bind (run row21995Orientation.signs 24 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a1b8a087a1647052a83275327132a6b0a3b07385a0b1a164))).map Grid.toRows)
private def box21995_15_gram128_run32 : Option (Grid 12) := box21995_15_gram128_run32Rows.map Grid.ofRows
private theorem box21995_15_gram128_run32_eq : (box21995_15_gram128_run0.bind (run row21995Orientation.signs 24 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a1b8a087a1647052a83275327132a6b0a3b07385a0b1a164)) = box21995_15_gram128_run32 := by decide +kernel

private theorem box21995_15_gram128_run : box21995_15_gram124_right.bind (run row21995Orientation.signs 56 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a1b8a087a1647052a83275327132a6b0a3b07385a0b1a164a2b361b275328132a6b0b690a087738582b390838253a8b27052753271203210a3b8a187738598b382b38053a8b2a0b275327132b351b251b051325021505310) = box21995_15_gram128_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a1b8a087a1647052a83275327132a6b0a3b07385a0b1a164a2b361b275328132a6b0b690a087738582b390838253a8b27052753271203210a3b8a187738598b382b38053a8b2a0b275327132b351b251b051325021505310 box21995_15_gram128_run0_eq (box21995_15_gram128_run32_eq)

private def box21995_15_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram128_run32 0 0 1 11 (91306331377298) false).map Grid.toRows)
private def box21995_15_gram128_left : Option (Grid 12) := box21995_15_gram128_leftRows.map Grid.ofRows
private theorem box21995_15_gram128_left_eq : splitChild? row21995Orientation.signs box21995_15_gram128_run32 0 0 1 11 (91306331377298) false = box21995_15_gram128_left := by decide +kernel

private def box21995_15_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram128_run32 0 0 1 11 (91306331377298) true).map Grid.toRows)
private def box21995_15_gram128_right : Option (Grid 12) := box21995_15_gram128_rightRows.map Grid.ofRows
private theorem box21995_15_gram128_right_eq : splitChild? row21995Orientation.signs box21995_15_gram128_run32 0 0 1 11 (91306331377298) true = box21995_15_gram128_right := by decide +kernel

private def box21995_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram128_left.bind (run row21995Orientation.signs 32 0x521021a7a16461b2a132a2b1a271a6b0b69071baa164908361b260b2a072a132a2b1a0b1b721a6b0a3b0b690a3b8a1b8a287a087a16498b382b380b361b260b2a8b1a0b1b351b251b051a6b0))).map Grid.toRows)
private def box21995_15_gram129_run0 : Option (Grid 12) := box21995_15_gram129_run0Rows.map Grid.ofRows
private theorem box21995_15_gram129_run0_eq : (box21995_15_gram128_left.bind (run row21995Orientation.signs 32 0x521021a7a16461b2a132a2b1a271a6b0b69071baa164908361b260b2a072a132a2b1a0b1b721a6b0a3b0b690a3b8a1b8a287a087a16498b382b380b361b260b2a8b1a0b1b351b251b051a6b0)) = box21995_15_gram129_run0 := by decide +kernel

private def box21995_15_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram129_run0.bind (run row21995Orientation.signs 6 0x521021a7a16461b2a132a2b1))).map Grid.toRows)
private def box21995_15_gram129_run32 : Option (Grid 12) := box21995_15_gram129_run32Rows.map Grid.ofRows
private theorem box21995_15_gram129_run32_eq : (box21995_15_gram129_run0.bind (run row21995Orientation.signs 6 0x521021a7a16461b2a132a2b1)) = box21995_15_gram129_run32 := by decide +kernel

private theorem box21995_15_gram129_run : box21995_15_gram128_left.bind (run row21995Orientation.signs 38 0x521021a7a16461b2a132a2b1a271a6b0b69071baa164908361b260b2a072a132a2b1a0b1b721a6b0a3b0b690a3b8a1b8a287a087a16498b382b380b361b260b2a8b1a0b1b351b251b051a6b0) = box21995_15_gram129_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x521021a7a16461b2a132a2b1a271a6b0b69071baa164908361b260b2a072a132a2b1a0b1b721a6b0a3b0b690a3b8a1b8a287a087a16498b382b380b361b260b2a8b1a0b1b351b251b051a6b0 box21995_15_gram129_run0_eq (box21995_15_gram129_run32_eq)

def box21995_15_gram129 : Tree 12 := .close 38 0x521021a7a16461b2a132a2b1a271a6b0b69071baa164908361b260b2a072a132a2b1a0b1b721a6b0a3b0b690a3b8a1b8a287a087a16498b382b380b361b260b2a8b1a0b1b351b251b051a6b0
private theorem box21995_15_gram129_checked : box21995_15_gram129.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram128_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram129_run (by decide +kernel)

private def box21995_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram128_right.bind (run row21995Orientation.signs 32 0x219661a4928361b2a172a2b1a2718271a6b0b69071baa16498b3908361b260b2a072a132a2b1b721a321a6b091b0b690b31071baa3b8a287a087a16498b382b380b361b260b2a8b1a0b1b351b251b051b721))).map Grid.toRows)
private def box21995_15_gram130_run0 : Option (Grid 12) := box21995_15_gram130_run0Rows.map Grid.ofRows
private theorem box21995_15_gram130_run0_eq : (box21995_15_gram128_right.bind (run row21995Orientation.signs 32 0x219661a4928361b2a172a2b1a2718271a6b0b69071baa16498b3908361b260b2a072a132a2b1b721a321a6b091b0b690b31071baa3b8a287a087a16498b382b380b361b260b2a8b1a0b1b351b251b051b721)) = box21995_15_gram130_run0 := by decide +kernel

private def box21995_15_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram130_run0.bind (run row21995Orientation.signs 9 0x219661a4928361b2a172a2b1a2718271a6b0))).map Grid.toRows)
private def box21995_15_gram130_run32 : Option (Grid 12) := box21995_15_gram130_run32Rows.map Grid.ofRows
private theorem box21995_15_gram130_run32_eq : (box21995_15_gram130_run0.bind (run row21995Orientation.signs 9 0x219661a4928361b2a172a2b1a2718271a6b0)) = box21995_15_gram130_run32 := by decide +kernel

private theorem box21995_15_gram130_run : box21995_15_gram128_right.bind (run row21995Orientation.signs 41 0x219661a4928361b2a172a2b1a2718271a6b0b69071baa16498b3908361b260b2a072a132a2b1b721a321a6b091b0b690b31071baa3b8a287a087a16498b382b380b361b260b2a8b1a0b1b351b251b051b721) = box21995_15_gram130_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0x219661a4928361b2a172a2b1a2718271a6b0b69071baa16498b3908361b260b2a072a132a2b1b721a321a6b091b0b690b31071baa3b8a287a087a16498b382b380b361b260b2a8b1a0b1b351b251b051b721 box21995_15_gram130_run0_eq (box21995_15_gram130_run32_eq)

def box21995_15_gram130 : Tree 12 := .close 41 0x219661a4928361b2a172a2b1a2718271a6b0b69071baa16498b3908361b260b2a072a132a2b1b721a321a6b091b0b690b31071baa3b8a287a087a16498b382b380b361b260b2a8b1a0b1b351b251b051b721
private theorem box21995_15_gram130_checked : box21995_15_gram130.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram128_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram130_run (by decide +kernel)

def box21995_15_gram128 : Tree 12 := .split 56 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a1b8a087a1647052a83275327132a6b0a3b07385a0b1a164a2b361b275328132a6b0b690a087738582b390838253a8b27052753271203210a3b8a187738598b382b38053a8b2a0b275327132b351b251b051325021505310 1 11 (91306331377298) box21995_15_gram129 box21995_15_gram130
private theorem box21995_15_gram128_checked : box21995_15_gram128.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram124_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram128_run box21995_15_gram128_left_eq box21995_15_gram128_right_eq box21995_15_gram129_checked box21995_15_gram130_checked

def box21995_15_gram124 : Tree 12 := .split 0 0x0 0 5 (180153353839795) box21995_15_gram125 box21995_15_gram128
private theorem box21995_15_gram124_checked : box21995_15_gram124.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram116_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram124_run box21995_15_gram124_left_eq box21995_15_gram124_right_eq box21995_15_gram125_checked box21995_15_gram128_checked

def box21995_15_gram116 : Tree 12 := .split 8 0x71327032712073857032325021505310 1 11 (88635463576268) box21995_15_gram117 box21995_15_gram124
theorem box21995_15_gram116_checked : box21995_15_gram116.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram115_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram116_run box21995_15_gram116_left_eq box21995_15_gram116_right_eq box21995_15_gram117_checked box21995_15_gram124_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
