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
private theorem box21995_15_gram82_run : box21995_15_gram70_right.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram70_right :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram70_right

private def box21995_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram70_right 0 0 0 5 (172095489164438) false).map Grid.toRows)
private def box21995_15_gram82_left : Option (Grid 12) := box21995_15_gram82_leftRows.map Grid.ofRows
private theorem box21995_15_gram82_left_eq : splitChild? row21995Orientation.signs box21995_15_gram70_right 0 0 0 5 (172095489164438) false = box21995_15_gram82_left := by decide +kernel

private def box21995_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram70_right 0 0 0 5 (172095489164438) true).map Grid.toRows)
private def box21995_15_gram82_right : Option (Grid 12) := box21995_15_gram82_rightRows.map Grid.ofRows
private theorem box21995_15_gram82_right_eq : splitChild? row21995Orientation.signs box21995_15_gram70_right 0 0 0 5 (172095489164438) true = box21995_15_gram82_right := by decide +kernel

private def box21995_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram82_left.bind (run row21995Orientation.signs 8 0x32512130532032512130532032102150))).map Grid.toRows)
private def box21995_15_gram83_run0 : Option (Grid 12) := box21995_15_gram83_run0Rows.map Grid.ofRows
private theorem box21995_15_gram83_run0_eq : (box21995_15_gram82_left.bind (run row21995Orientation.signs 8 0x32512130532032512130532032102150)) = box21995_15_gram83_run0 := by decide +kernel

private theorem box21995_15_gram83_run : box21995_15_gram82_left.bind (run row21995Orientation.signs 8 0x32512130532032512130532032102150) = box21995_15_gram83_run0 :=
  box21995_15_gram83_run0_eq

def box21995_15_gram83 : Tree 12 := .close 8 0x32512130532032512130532032102150
private theorem box21995_15_gram83_checked : box21995_15_gram83.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram82_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram83_run (by decide +kernel)

private def box21995_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram82_right.bind (run row21995Orientation.signs 7 0x7132213071203210213032102150))).map Grid.toRows)
private def box21995_15_gram84_run0 : Option (Grid 12) := box21995_15_gram84_run0Rows.map Grid.ofRows
private theorem box21995_15_gram84_run0_eq : (box21995_15_gram82_right.bind (run row21995Orientation.signs 7 0x7132213071203210213032102150)) = box21995_15_gram84_run0 := by decide +kernel

private theorem box21995_15_gram84_run : box21995_15_gram82_right.bind (run row21995Orientation.signs 7 0x7132213071203210213032102150) = box21995_15_gram84_run0 :=
  box21995_15_gram84_run0_eq

private def box21995_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram84_run0 0 0 1 11 (88635463576268) false).map Grid.toRows)
private def box21995_15_gram84_left : Option (Grid 12) := box21995_15_gram84_leftRows.map Grid.ofRows
private theorem box21995_15_gram84_left_eq : splitChild? row21995Orientation.signs box21995_15_gram84_run0 0 0 1 11 (88635463576268) false = box21995_15_gram84_left := by decide +kernel

private def box21995_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram84_run0 0 0 1 11 (88635463576268) true).map Grid.toRows)
private def box21995_15_gram84_right : Option (Grid 12) := box21995_15_gram84_rightRows.map Grid.ofRows
private theorem box21995_15_gram84_right_eq : splitChild? row21995Orientation.signs box21995_15_gram84_run0 0 0 1 11 (88635463576268) true = box21995_15_gram84_right := by decide +kernel

private def box21995_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram84_left.bind (run row21995Orientation.signs 7 0xa3b8a8b798b3b310b781b051b721))).map Grid.toRows)
private def box21995_15_gram85_run0 : Option (Grid 12) := box21995_15_gram85_run0Rows.map Grid.ofRows
private theorem box21995_15_gram85_run0_eq : (box21995_15_gram84_left.bind (run row21995Orientation.signs 7 0xa3b8a8b798b3b310b781b051b721)) = box21995_15_gram85_run0 := by decide +kernel

private theorem box21995_15_gram85_run : box21995_15_gram84_left.bind (run row21995Orientation.signs 7 0xa3b8a8b798b3b310b781b051b721) = box21995_15_gram85_run0 :=
  box21995_15_gram85_run0_eq

private def box21995_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram85_run0 0 0 0 5 (174781444056224) false).map Grid.toRows)
private def box21995_15_gram85_left : Option (Grid 12) := box21995_15_gram85_leftRows.map Grid.ofRows
private theorem box21995_15_gram85_left_eq : splitChild? row21995Orientation.signs box21995_15_gram85_run0 0 0 0 5 (174781444056224) false = box21995_15_gram85_left := by decide +kernel

private def box21995_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram85_run0 0 0 0 5 (174781444056224) true).map Grid.toRows)
private def box21995_15_gram85_right : Option (Grid 12) := box21995_15_gram85_rightRows.map Grid.ofRows
private theorem box21995_15_gram85_right_eq : splitChild? row21995Orientation.signs box21995_15_gram85_run0 0 0 0 5 (174781444056224) true = box21995_15_gram85_right := by decide +kernel

private def box21995_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram85_left.bind (run row21995Orientation.signs 32 0x21a7a164a27361b2a132a2b1a271a321a6b0b690a2877385a16482b39083805361b2a0727532a132a8b185b1a2b1a0b1b251a321a6b0b690213053207120321071baa3b8a1b8a287a0877385a16498b382b380b39083805361b2705275328132a8b185b1a0b1b251b721b321a6b0b6902130532071203210a1b8a0877385a16498b382b380b39083805361b27052753281327132a0b1b251b321a6b0b690213053203210a8b7a0877385a16498b382b380b39083825361b2a0b27052b7327532b251b3217321a6b0b69021303210a8b7a087a1b5738598b3a5b380b390838053a0b27052b7327532b351b251b051735021505310))).map Grid.toRows)
private def box21995_15_gram86_run0 : Option (Grid 12) := box21995_15_gram86_run0Rows.map Grid.ofRows
private theorem box21995_15_gram86_run0_eq : (box21995_15_gram85_left.bind (run row21995Orientation.signs 32 0x21a7a164a27361b2a132a2b1a271a321a6b0b690a2877385a16482b39083805361b2a0727532a132a8b185b1a2b1a0b1b251a321a6b0b690213053207120321071baa3b8a1b8a287a0877385a16498b382b380b39083805361b2705275328132a8b185b1a0b1b251b721b321a6b0b6902130532071203210a1b8a0877385a16498b382b380b39083805361b27052753281327132a0b1b251b321a6b0b690213053203210a8b7a0877385a16498b382b380b39083825361b2a0b27052b7327532b251b3217321a6b0b69021303210a8b7a087a1b5738598b3a5b380b390838053a0b27052b7327532b351b251b051735021505310)) = box21995_15_gram86_run0 := by decide +kernel

private def box21995_15_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram86_run0.bind (run row21995Orientation.signs 32 0x21a7a164a27361b2a132a2b1a271a321a6b0b690a2877385a16482b39083805361b2a0727532a132a8b185b1a2b1a0b1b251a321a6b0b690213053207120321071baa3b8a1b8a287a0877385a16498b382b380b39083805361b2705275328132a8b185b1a0b1b251b721b321a6b0b6902130532071203210a1b8a0877385a16498b382b380b39083805361b27052753281327132a0b1b251b321a6b0b690213053203210a8b7a0877385a16498b382b380b39083))).map Grid.toRows)
private def box21995_15_gram86_run32 : Option (Grid 12) := box21995_15_gram86_run32Rows.map Grid.ofRows
private theorem box21995_15_gram86_run32_eq : (box21995_15_gram86_run0.bind (run row21995Orientation.signs 32 0x21a7a164a27361b2a132a2b1a271a321a6b0b690a2877385a16482b39083805361b2a0727532a132a8b185b1a2b1a0b1b251a321a6b0b690213053207120321071baa3b8a1b8a287a0877385a16498b382b380b39083805361b2705275328132a8b185b1a0b1b251b721b321a6b0b6902130532071203210a1b8a0877385a16498b382b380b39083805361b27052753281327132a0b1b251b321a6b0b690213053203210a8b7a0877385a16498b382b380b39083)) = box21995_15_gram86_run32 := by decide +kernel

private def box21995_15_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram86_run32.bind (run row21995Orientation.signs 32 0x21a7a164a27361b2a132a2b1a271a321a6b0b690a2877385a16482b39083805361b2a0727532a132a8b185b1a2b1a0b1b251a321a6b0b690213053207120321071baa3b8a1b8a287a0877385a16498b382b380b39083805361b2705275328132a8b185b1a0b1b251b721b321a6b0b69021305320))).map Grid.toRows)
private def box21995_15_gram86_run64 : Option (Grid 12) := box21995_15_gram86_run64Rows.map Grid.ofRows
private theorem box21995_15_gram86_run64_eq : (box21995_15_gram86_run32.bind (run row21995Orientation.signs 32 0x21a7a164a27361b2a132a2b1a271a321a6b0b690a2877385a16482b39083805361b2a0727532a132a8b185b1a2b1a0b1b251a321a6b0b690213053207120321071baa3b8a1b8a287a0877385a16498b382b380b39083805361b2705275328132a8b185b1a0b1b251b721b321a6b0b69021305320)) = box21995_15_gram86_run64 := by decide +kernel

private def box21995_15_gram86_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram86_run64.bind (run row21995Orientation.signs 26 0x21a7a164a27361b2a132a2b1a271a321a6b0b690a2877385a16482b39083805361b2a0727532a132a8b185b1a2b1a0b1b251a321))).map Grid.toRows)
private def box21995_15_gram86_run96 : Option (Grid 12) := box21995_15_gram86_run96Rows.map Grid.ofRows
private theorem box21995_15_gram86_run96_eq : (box21995_15_gram86_run64.bind (run row21995Orientation.signs 26 0x21a7a164a27361b2a132a2b1a271a321a6b0b690a2877385a16482b39083805361b2a0727532a132a8b185b1a2b1a0b1b251a321)) = box21995_15_gram86_run96 := by decide +kernel

private theorem box21995_15_gram86_run : box21995_15_gram85_left.bind (run row21995Orientation.signs 122 0x21a7a164a27361b2a132a2b1a271a321a6b0b690a2877385a16482b39083805361b2a0727532a132a8b185b1a2b1a0b1b251a321a6b0b690213053207120321071baa3b8a1b8a287a0877385a16498b382b380b39083805361b2705275328132a8b185b1a0b1b251b721b321a6b0b6902130532071203210a1b8a0877385a16498b382b380b39083805361b27052753281327132a0b1b251b321a6b0b690213053203210a8b7a0877385a16498b382b380b39083825361b2a0b27052b7327532b251b3217321a6b0b69021303210a8b7a087a1b5738598b3a5b380b390838053a0b27052b7327532b351b251b051735021505310) = box21995_15_gram86_run96 :=
  run_from_eq row21995Orientation.signs 32 90 0x21a7a164a27361b2a132a2b1a271a321a6b0b690a2877385a16482b39083805361b2a0727532a132a8b185b1a2b1a0b1b251a321a6b0b690213053207120321071baa3b8a1b8a287a0877385a16498b382b380b39083805361b2705275328132a8b185b1a0b1b251b721b321a6b0b6902130532071203210a1b8a0877385a16498b382b380b39083805361b27052753281327132a0b1b251b321a6b0b690213053203210a8b7a0877385a16498b382b380b39083825361b2a0b27052b7327532b251b3217321a6b0b69021303210a8b7a087a1b5738598b3a5b380b390838053a0b27052b7327532b351b251b051735021505310 box21995_15_gram86_run0_eq (run_from_eq row21995Orientation.signs 32 58 0x21a7a164a27361b2a132a2b1a271a321a6b0b690a2877385a16482b39083805361b2a0727532a132a8b185b1a2b1a0b1b251a321a6b0b690213053207120321071baa3b8a1b8a287a0877385a16498b382b380b39083805361b2705275328132a8b185b1a0b1b251b721b321a6b0b6902130532071203210a1b8a0877385a16498b382b380b39083805361b27052753281327132a0b1b251b321a6b0b690213053203210a8b7a0877385a16498b382b380b39083 box21995_15_gram86_run32_eq (run_from_eq row21995Orientation.signs 32 26 0x21a7a164a27361b2a132a2b1a271a321a6b0b690a2877385a16482b39083805361b2a0727532a132a8b185b1a2b1a0b1b251a321a6b0b690213053207120321071baa3b8a1b8a287a0877385a16498b382b380b39083805361b2705275328132a8b185b1a0b1b251b721b321a6b0b69021305320 box21995_15_gram86_run64_eq (box21995_15_gram86_run96_eq)))

def box21995_15_gram86 : Tree 12 := .close 122 0x21a7a164a27361b2a132a2b1a271a321a6b0b690a2877385a16482b39083805361b2a0727532a132a8b185b1a2b1a0b1b251a321a6b0b690213053207120321071baa3b8a1b8a287a0877385a16498b382b380b39083805361b2705275328132a8b185b1a0b1b251b721b321a6b0b6902130532071203210a1b8a0877385a16498b382b380b39083805361b27052753281327132a0b1b251b321a6b0b690213053203210a8b7a0877385a16498b382b380b39083825361b2a0b27052b7327532b251b3217321a6b0b69021303210a8b7a087a1b5738598b3a5b380b390838053a0b27052b7327532b351b251b051735021505310
private theorem box21995_15_gram86_checked : box21995_15_gram86.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram85_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram86_run (by decide +kernel)

private def box21995_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram85_right.bind (run row21995Orientation.signs 32 0xa164a6b0a0b1a164a6b0a0878253805361b270527532813285b1a0b1b251213071203210a1b87385a16461b2753281327321a6b0b690213071203210a8b7a087738582b390838253a0b27052b7327532b2517321213071203210a1b5738598b3a5b380b38053b351b05121505310))).map Grid.toRows)
private def box21995_15_gram87_run0 : Option (Grid 12) := box21995_15_gram87_run0Rows.map Grid.ofRows
private theorem box21995_15_gram87_run0_eq : (box21995_15_gram85_right.bind (run row21995Orientation.signs 32 0xa164a6b0a0b1a164a6b0a0878253805361b270527532813285b1a0b1b251213071203210a1b87385a16461b2753281327321a6b0b690213071203210a8b7a087738582b390838253a0b27052b7327532b2517321213071203210a1b5738598b3a5b380b38053b351b05121505310)) = box21995_15_gram87_run0 := by decide +kernel

private def box21995_15_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram87_run0.bind (run row21995Orientation.signs 23 0xa164a6b0a0b1a164a6b0a0878253805361b270527532813285b1a0b1b251213071203210a1b87385a16461b27532))).map Grid.toRows)
private def box21995_15_gram87_run32 : Option (Grid 12) := box21995_15_gram87_run32Rows.map Grid.ofRows
private theorem box21995_15_gram87_run32_eq : (box21995_15_gram87_run0.bind (run row21995Orientation.signs 23 0xa164a6b0a0b1a164a6b0a0878253805361b270527532813285b1a0b1b251213071203210a1b87385a16461b27532)) = box21995_15_gram87_run32 := by decide +kernel

private theorem box21995_15_gram87_run : box21995_15_gram85_right.bind (run row21995Orientation.signs 55 0xa164a6b0a0b1a164a6b0a0878253805361b270527532813285b1a0b1b251213071203210a1b87385a16461b2753281327321a6b0b690213071203210a8b7a087738582b390838253a0b27052b7327532b2517321213071203210a1b5738598b3a5b380b38053b351b05121505310) = box21995_15_gram87_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0xa164a6b0a0b1a164a6b0a0878253805361b270527532813285b1a0b1b251213071203210a1b87385a16461b2753281327321a6b0b690213071203210a8b7a087738582b390838253a0b27052b7327532b2517321213071203210a1b5738598b3a5b380b38053b351b05121505310 box21995_15_gram87_run0_eq (box21995_15_gram87_run32_eq)

private def box21995_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram87_run32 0 0 1 11 (85964595775238) false).map Grid.toRows)
private def box21995_15_gram87_left : Option (Grid 12) := box21995_15_gram87_leftRows.map Grid.ofRows
private theorem box21995_15_gram87_left_eq : splitChild? row21995Orientation.signs box21995_15_gram87_run32 0 0 1 11 (85964595775238) false = box21995_15_gram87_left := by decide +kernel

private def box21995_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram87_run32 0 0 1 11 (85964595775238) true).map Grid.toRows)
private def box21995_15_gram87_right : Option (Grid 12) := box21995_15_gram87_rightRows.map Grid.ofRows
private theorem box21995_15_gram87_right_eq : splitChild? row21995Orientation.signs box21995_15_gram87_run32 0 0 1 11 (85964595775238) true = box21995_15_gram87_right := by decide +kernel

private def box21995_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram87_left.bind (run row21995Orientation.signs 32 0xb261b251b69021a7a28761a4a164908361b2a132a8b1a2b1a6b0b69071baa3b8a287a16498b382b3908361b2a072a1328132a8b1a2b1a0b1b721a321a6b0b690b31071baa3b8a1b8a287a087a16498b382b380b361b2b7328132a8b182b1a0b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram88_run0 : Option (Grid 12) := box21995_15_gram88_run0Rows.map Grid.ofRows
private theorem box21995_15_gram88_run0_eq : (box21995_15_gram87_left.bind (run row21995Orientation.signs 32 0xb261b251b69021a7a28761a4a164908361b2a132a8b1a2b1a6b0b69071baa3b8a287a16498b382b3908361b2a072a1328132a8b1a2b1a0b1b721a321a6b0b690b31071baa3b8a1b8a287a087a16498b382b380b361b2b7328132a8b182b1a0b1b351b251b051)) = box21995_15_gram88_run0 := by decide +kernel

private def box21995_15_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram88_run0.bind (run row21995Orientation.signs 19 0xb261b251b69021a7a28761a4a164908361b2a132a8b1a2b1a6b0b69071baa3b8a287a16498b3))).map Grid.toRows)
private def box21995_15_gram88_run32 : Option (Grid 12) := box21995_15_gram88_run32Rows.map Grid.ofRows
private theorem box21995_15_gram88_run32_eq : (box21995_15_gram88_run0.bind (run row21995Orientation.signs 19 0xb261b251b69021a7a28761a4a164908361b2a132a8b1a2b1a6b0b69071baa3b8a287a16498b3)) = box21995_15_gram88_run32 := by decide +kernel

private theorem box21995_15_gram88_run : box21995_15_gram87_left.bind (run row21995Orientation.signs 51 0xb261b251b69021a7a28761a4a164908361b2a132a8b1a2b1a6b0b69071baa3b8a287a16498b382b3908361b2a072a1328132a8b1a2b1a0b1b721a321a6b0b690b31071baa3b8a1b8a287a087a16498b382b380b361b2b7328132a8b182b1a0b1b351b251b051) = box21995_15_gram88_run32 :=
  run_from_eq row21995Orientation.signs 32 19 0xb261b251b69021a7a28761a4a164908361b2a132a8b1a2b1a6b0b69071baa3b8a287a16498b382b3908361b2a072a1328132a8b1a2b1a0b1b721a321a6b0b690b31071baa3b8a1b8a287a087a16498b382b380b361b2b7328132a8b182b1a0b1b351b251b051 box21995_15_gram88_run0_eq (box21995_15_gram88_run32_eq)

def box21995_15_gram88 : Tree 12 := .close 51 0xb261b251b69021a7a28761a4a164908361b2a132a8b1a2b1a6b0b69071baa3b8a287a16498b382b3908361b2a072a1328132a8b1a2b1a0b1b721a321a6b0b690b31071baa3b8a1b8a287a087a16498b382b380b361b2b7328132a8b182b1a0b1b351b251b051
private theorem box21995_15_gram88_checked : box21995_15_gram88.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram87_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram88_run (by decide +kernel)

private def box21995_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram87_right.bind (run row21995Orientation.signs 27 0x21a7a164a2b1a6b0b69071baa1649083a072a2b1a0b1b721a6b071baa1b8a287a087a16498b382b380b361b2b732a8b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram89_run0 : Option (Grid 12) := box21995_15_gram89_run0Rows.map Grid.ofRows
private theorem box21995_15_gram89_run0_eq : (box21995_15_gram87_right.bind (run row21995Orientation.signs 27 0x21a7a164a2b1a6b0b69071baa1649083a072a2b1a0b1b721a6b071baa1b8a287a087a16498b382b380b361b2b732a8b1b351b251b051)) = box21995_15_gram89_run0 := by decide +kernel

private theorem box21995_15_gram89_run : box21995_15_gram87_right.bind (run row21995Orientation.signs 27 0x21a7a164a2b1a6b0b69071baa1649083a072a2b1a0b1b721a6b071baa1b8a287a087a16498b382b380b361b2b732a8b1b351b251b051) = box21995_15_gram89_run0 :=
  box21995_15_gram89_run0_eq

def box21995_15_gram89 : Tree 12 := .close 27 0x21a7a164a2b1a6b0b69071baa1649083a072a2b1a0b1b721a6b071baa1b8a287a087a16498b382b380b361b2b732a8b1b351b251b051
private theorem box21995_15_gram89_checked : box21995_15_gram89.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram87_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram89_run (by decide +kernel)

def box21995_15_gram87 : Tree 12 := .split 55 0xa164a6b0a0b1a164a6b0a0878253805361b270527532813285b1a0b1b251213071203210a1b87385a16461b2753281327321a6b0b690213071203210a8b7a087738582b390838253a0b27052b7327532b2517321213071203210a1b5738598b3a5b380b38053b351b05121505310 1 11 (85964595775238) box21995_15_gram88 box21995_15_gram89
private theorem box21995_15_gram87_checked : box21995_15_gram87.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram85_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram87_run box21995_15_gram87_left_eq box21995_15_gram87_right_eq box21995_15_gram88_checked box21995_15_gram89_checked

def box21995_15_gram85 : Tree 12 := .split 7 0xa3b8a8b798b3b310b781b051b721 0 5 (174781444056224) box21995_15_gram86 box21995_15_gram87
private theorem box21995_15_gram85_checked : box21995_15_gram85.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram84_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram85_run box21995_15_gram85_left_eq box21995_15_gram85_right_eq box21995_15_gram86_checked box21995_15_gram87_checked

private theorem box21995_15_gram90_run : box21995_15_gram84_right.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram84_right :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram84_right

private def box21995_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram84_right 0 0 0 5 (174781444056224) false).map Grid.toRows)
private def box21995_15_gram90_left : Option (Grid 12) := box21995_15_gram90_leftRows.map Grid.ofRows
private theorem box21995_15_gram90_left_eq : splitChild? row21995Orientation.signs box21995_15_gram84_right 0 0 0 5 (174781444056224) false = box21995_15_gram90_left := by decide +kernel

private def box21995_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram84_right 0 0 0 5 (174781444056224) true).map Grid.toRows)
private def box21995_15_gram90_right : Option (Grid 12) := box21995_15_gram90_rightRows.map Grid.ofRows
private theorem box21995_15_gram90_right_eq : splitChild? row21995Orientation.signs box21995_15_gram84_right 0 0 0 5 (174781444056224) true = box21995_15_gram90_right := by decide +kernel

private def box21995_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram90_left.bind (run row21995Orientation.signs 32 0xb753b3827532b7818271732171ba73b8a187a16482b361b281328271b251b721b321a6b0b69021307120321071baa16482b39083805361b260b2b732a0b1b251a6b0b690213053203210a0877385a16498b380b39083805361b27052753285b1a0b1b321a6b0b69021305320321073b8a8b7a0877385a16498b39083805361b260b27052b73275328132b251b3217321a6b0b6902130532071203210a8b7a087738598b382b380b390838253a8b2a0b260b27052b732753282b1b781b251b721b3217321b690213071203210738598b37132b351b251b05121505310))).map Grid.toRows)
private def box21995_15_gram91_run0 : Option (Grid 12) := box21995_15_gram91_run0Rows.map Grid.ofRows
private theorem box21995_15_gram91_run0_eq : (box21995_15_gram90_left.bind (run row21995Orientation.signs 32 0xb753b3827532b7818271732171ba73b8a187a16482b361b281328271b251b721b321a6b0b69021307120321071baa16482b39083805361b260b2b732a0b1b251a6b0b690213053203210a0877385a16498b380b39083805361b27052753285b1a0b1b321a6b0b69021305320321073b8a8b7a0877385a16498b39083805361b260b27052b73275328132b251b3217321a6b0b6902130532071203210a8b7a087738598b382b380b390838253a8b2a0b260b27052b732753282b1b781b251b721b3217321b690213071203210738598b37132b351b251b05121505310)) = box21995_15_gram91_run0 := by decide +kernel

private def box21995_15_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram91_run0.bind (run row21995Orientation.signs 32 0xb753b3827532b7818271732171ba73b8a187a16482b361b281328271b251b721b321a6b0b69021307120321071baa16482b39083805361b260b2b732a0b1b251a6b0b690213053203210a0877385a16498b380b39083805361b27052753285b1a0b1b321a6b0b69021305320321073b8a8b7a0877385a16498b39083805361b260b27052b73275328132b251b3217321a6b0b6902130532071203210))).map Grid.toRows)
private def box21995_15_gram91_run32 : Option (Grid 12) := box21995_15_gram91_run32Rows.map Grid.ofRows
private theorem box21995_15_gram91_run32_eq : (box21995_15_gram91_run0.bind (run row21995Orientation.signs 32 0xb753b3827532b7818271732171ba73b8a187a16482b361b281328271b251b721b321a6b0b69021307120321071baa16482b39083805361b260b2b732a0b1b251a6b0b690213053203210a0877385a16498b380b39083805361b27052753285b1a0b1b321a6b0b69021305320321073b8a8b7a0877385a16498b39083805361b260b27052b73275328132b251b3217321a6b0b6902130532071203210)) = box21995_15_gram91_run32 := by decide +kernel

private def box21995_15_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram91_run32.bind (run row21995Orientation.signs 32 0xb753b3827532b7818271732171ba73b8a187a16482b361b281328271b251b721b321a6b0b69021307120321071baa16482b39083805361b260b2b732a0b1b251a6b0b690213053203210a0877385a16498b380b39083805361b27052))).map Grid.toRows)
private def box21995_15_gram91_run64 : Option (Grid 12) := box21995_15_gram91_run64Rows.map Grid.ofRows
private theorem box21995_15_gram91_run64_eq : (box21995_15_gram91_run32.bind (run row21995Orientation.signs 32 0xb753b3827532b7818271732171ba73b8a187a16482b361b281328271b251b721b321a6b0b69021307120321071baa16482b39083805361b260b2b732a0b1b251a6b0b690213053203210a0877385a16498b380b39083805361b27052)) = box21995_15_gram91_run64 := by decide +kernel

private def box21995_15_gram91_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram91_run64.bind (run row21995Orientation.signs 14 0xb753b3827532b7818271732171ba73b8a187a16482b361b281328271))).map Grid.toRows)
private def box21995_15_gram91_run96 : Option (Grid 12) := box21995_15_gram91_run96Rows.map Grid.ofRows
private theorem box21995_15_gram91_run96_eq : (box21995_15_gram91_run64.bind (run row21995Orientation.signs 14 0xb753b3827532b7818271732171ba73b8a187a16482b361b281328271)) = box21995_15_gram91_run96 := by decide +kernel

private theorem box21995_15_gram91_run : box21995_15_gram90_left.bind (run row21995Orientation.signs 110 0xb753b3827532b7818271732171ba73b8a187a16482b361b281328271b251b721b321a6b0b69021307120321071baa16482b39083805361b260b2b732a0b1b251a6b0b690213053203210a0877385a16498b380b39083805361b27052753285b1a0b1b321a6b0b69021305320321073b8a8b7a0877385a16498b39083805361b260b27052b73275328132b251b3217321a6b0b6902130532071203210a8b7a087738598b382b380b390838253a8b2a0b260b27052b732753282b1b781b251b721b3217321b690213071203210738598b37132b351b251b05121505310) = box21995_15_gram91_run96 :=
  run_from_eq row21995Orientation.signs 32 78 0xb753b3827532b7818271732171ba73b8a187a16482b361b281328271b251b721b321a6b0b69021307120321071baa16482b39083805361b260b2b732a0b1b251a6b0b690213053203210a0877385a16498b380b39083805361b27052753285b1a0b1b321a6b0b69021305320321073b8a8b7a0877385a16498b39083805361b260b27052b73275328132b251b3217321a6b0b6902130532071203210a8b7a087738598b382b380b390838253a8b2a0b260b27052b732753282b1b781b251b721b3217321b690213071203210738598b37132b351b251b05121505310 box21995_15_gram91_run0_eq (run_from_eq row21995Orientation.signs 32 46 0xb753b3827532b7818271732171ba73b8a187a16482b361b281328271b251b721b321a6b0b69021307120321071baa16482b39083805361b260b2b732a0b1b251a6b0b690213053203210a0877385a16498b380b39083805361b27052753285b1a0b1b321a6b0b69021305320321073b8a8b7a0877385a16498b39083805361b260b27052b73275328132b251b3217321a6b0b6902130532071203210 box21995_15_gram91_run32_eq (run_from_eq row21995Orientation.signs 32 14 0xb753b3827532b7818271732171ba73b8a187a16482b361b281328271b251b721b321a6b0b69021307120321071baa16482b39083805361b260b2b732a0b1b251a6b0b690213053203210a0877385a16498b380b39083805361b27052 box21995_15_gram91_run64_eq (box21995_15_gram91_run96_eq)))

def box21995_15_gram91 : Tree 12 := .close 110 0xb753b3827532b7818271732171ba73b8a187a16482b361b281328271b251b721b321a6b0b69021307120321071baa16482b39083805361b260b2b732a0b1b251a6b0b690213053203210a0877385a16498b380b39083805361b27052753285b1a0b1b321a6b0b69021305320321073b8a8b7a0877385a16498b39083805361b260b27052b73275328132b251b3217321a6b0b6902130532071203210a8b7a087738598b382b380b390838253a8b2a0b260b27052b732753282b1b781b251b721b3217321b690213071203210738598b37132b351b251b05121505310
private theorem box21995_15_gram91_checked : box21995_15_gram91.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram90_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram91_run (by decide +kernel)

private def box21995_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram90_right.bind (run row21995Orientation.signs 32 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a087a16461b270527532a6b0213071203210a0877385705275328132a0b17385a16482b38253b251a6b021303210a0b121303210a187a087a16461b2b2517321a6b0213071203210a8b7a087b781b69021303210a8b79083a0b27052b73275327132b781b251b7217321213071203210738598b380b3805375327132b351b05121505310))).map Grid.toRows)
private def box21995_15_gram92_run0 : Option (Grid 12) := box21995_15_gram92_run0Rows.map Grid.ofRows
private theorem box21995_15_gram92_run0_eq : (box21995_15_gram90_right.bind (run row21995Orientation.signs 32 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a087a16461b270527532a6b0213071203210a0877385705275328132a0b17385a16482b38253b251a6b021303210a0b121303210a187a087a16461b2b2517321a6b0213071203210a8b7a087b781b69021303210a8b79083a0b27052b73275327132b781b251b7217321213071203210738598b380b3805375327132b351b05121505310)) = box21995_15_gram92_run0 := by decide +kernel

private def box21995_15_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram92_run0.bind (run row21995Orientation.signs 32 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a087a16461b270527532a6b0213071203210a0877385705275328132a0b17385a16482b38253b251a6b021303210a0b121303210a187a087a16461b2b2517321a6b02130))).map Grid.toRows)
private def box21995_15_gram92_run32 : Option (Grid 12) := box21995_15_gram92_run32Rows.map Grid.ofRows
private theorem box21995_15_gram92_run32_eq : (box21995_15_gram92_run0.bind (run row21995Orientation.signs 32 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a087a16461b270527532a6b0213071203210a0877385705275328132a0b17385a16482b38253b251a6b021303210a0b121303210a187a087a16461b2b2517321a6b02130)) = box21995_15_gram92_run32 := by decide +kernel

private def box21995_15_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram92_run32.bind (run row21995Orientation.signs 11 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a087a164))).map Grid.toRows)
private def box21995_15_gram92_run64 : Option (Grid 12) := box21995_15_gram92_run64Rows.map Grid.ofRows
private theorem box21995_15_gram92_run64_eq : (box21995_15_gram92_run32.bind (run row21995Orientation.signs 11 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a087a164)) = box21995_15_gram92_run64 := by decide +kernel

private theorem box21995_15_gram92_run : box21995_15_gram90_right.bind (run row21995Orientation.signs 75 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a087a16461b270527532a6b0213071203210a0877385705275328132a0b17385a16482b38253b251a6b021303210a0b121303210a187a087a16461b2b2517321a6b0213071203210a8b7a087b781b69021303210a8b79083a0b27052b73275327132b781b251b7217321213071203210738598b380b3805375327132b351b05121505310) = box21995_15_gram92_run64 :=
  run_from_eq row21995Orientation.signs 32 43 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a087a16461b270527532a6b0213071203210a0877385705275328132a0b17385a16482b38253b251a6b021303210a0b121303210a187a087a16461b2b2517321a6b0213071203210a8b7a087b781b69021303210a8b79083a0b27052b73275327132b781b251b7217321213071203210738598b380b3805375327132b351b05121505310 box21995_15_gram92_run0_eq (run_from_eq row21995Orientation.signs 32 11 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a087a16461b270527532a6b0213071203210a0877385705275328132a0b17385a16482b38253b251a6b021303210a0b121303210a187a087a16461b2b2517321a6b02130 box21995_15_gram92_run32_eq (box21995_15_gram92_run64_eq))

private def box21995_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram92_run64 0 0 1 11 (91306331377298) false).map Grid.toRows)
private def box21995_15_gram92_left : Option (Grid 12) := box21995_15_gram92_leftRows.map Grid.ofRows
private theorem box21995_15_gram92_left_eq : splitChild? row21995Orientation.signs box21995_15_gram92_run64 0 0 1 11 (91306331377298) false = box21995_15_gram92_left := by decide +kernel

private def box21995_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram92_run64 0 0 1 11 (91306331377298) true).map Grid.toRows)
private def box21995_15_gram92_right : Option (Grid 12) := box21995_15_gram92_rightRows.map Grid.ofRows
private theorem box21995_15_gram92_right_eq : splitChild? row21995Orientation.signs box21995_15_gram92_run64 0 0 1 11 (91306331377298) true = box21995_15_gram92_right := by decide +kernel

private def box21995_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram92_left.bind (run row21995Orientation.signs 32 0x3271712071ba73b821a7a1b5a16461b2a532a2b1b721a321a6b0b69071baa3b8a287a16482b3908361b2a072b732a132a2b1a0b1a321a6b0b690b310a3b8a1b8a287a0877385a16498b382b380b361b260b28132a8b185b182b1a0b1b351b251b051a6b0))).map Grid.toRows)
private def box21995_15_gram93_run0 : Option (Grid 12) := box21995_15_gram93_run0Rows.map Grid.ofRows
private theorem box21995_15_gram93_run0_eq : (box21995_15_gram92_left.bind (run row21995Orientation.signs 32 0x3271712071ba73b821a7a1b5a16461b2a532a2b1b721a321a6b0b69071baa3b8a287a16482b3908361b2a072b732a132a2b1a0b1a321a6b0b690b310a3b8a1b8a287a0877385a16498b382b380b361b260b28132a8b185b182b1a0b1b351b251b051a6b0)) = box21995_15_gram93_run0 := by decide +kernel

private def box21995_15_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram93_run0.bind (run row21995Orientation.signs 18 0x3271712071ba73b821a7a1b5a16461b2a532a2b1b721a321a6b0b69071baa3b8a287a164))).map Grid.toRows)
private def box21995_15_gram93_run32 : Option (Grid 12) := box21995_15_gram93_run32Rows.map Grid.ofRows
private theorem box21995_15_gram93_run32_eq : (box21995_15_gram93_run0.bind (run row21995Orientation.signs 18 0x3271712071ba73b821a7a1b5a16461b2a532a2b1b721a321a6b0b69071baa3b8a287a164)) = box21995_15_gram93_run32 := by decide +kernel

private theorem box21995_15_gram93_run : box21995_15_gram92_left.bind (run row21995Orientation.signs 50 0x3271712071ba73b821a7a1b5a16461b2a532a2b1b721a321a6b0b69071baa3b8a287a16482b3908361b2a072b732a132a2b1a0b1a321a6b0b690b310a3b8a1b8a287a0877385a16498b382b380b361b260b28132a8b185b182b1a0b1b351b251b051a6b0) = box21995_15_gram93_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0x3271712071ba73b821a7a1b5a16461b2a532a2b1b721a321a6b0b69071baa3b8a287a16482b3908361b2a072b732a132a2b1a0b1a321a6b0b690b310a3b8a1b8a287a0877385a16498b382b380b361b260b28132a8b185b182b1a0b1b351b251b051a6b0 box21995_15_gram93_run0_eq (box21995_15_gram93_run32_eq)

def box21995_15_gram93 : Tree 12 := .close 50 0x3271712071ba73b821a7a1b5a16461b2a532a2b1b721a321a6b0b69071baa3b8a287a16482b3908361b2a072b732a132a2b1a0b1a321a6b0b690b310a3b8a1b8a287a0877385a16498b382b380b361b260b28132a8b185b182b1a0b1b351b251b051a6b0
private theorem box21995_15_gram93_checked : box21995_15_gram93.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram92_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram93_run (by decide +kernel)

private def box21995_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram92_right.bind (run row21995Orientation.signs 22 0x20a7a072a2b1a0b1a271705171baa16461b2a6b0b690a1b8a287a08782b380b360b2b732a0b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram94_run0 : Option (Grid 12) := box21995_15_gram94_run0Rows.map Grid.ofRows
private theorem box21995_15_gram94_run0_eq : (box21995_15_gram92_right.bind (run row21995Orientation.signs 22 0x20a7a072a2b1a0b1a271705171baa16461b2a6b0b690a1b8a287a08782b380b360b2b732a0b1b351b251b051)) = box21995_15_gram94_run0 := by decide +kernel

private theorem box21995_15_gram94_run : box21995_15_gram92_right.bind (run row21995Orientation.signs 22 0x20a7a072a2b1a0b1a271705171baa16461b2a6b0b690a1b8a287a08782b380b360b2b732a0b1b351b251b051) = box21995_15_gram94_run0 :=
  box21995_15_gram94_run0_eq

def box21995_15_gram94 : Tree 12 := .close 22 0x20a7a072a2b1a0b1a271705171baa16461b2a6b0b690a1b8a287a08782b380b360b2b732a0b1b351b251b051
private theorem box21995_15_gram94_checked : box21995_15_gram94.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram92_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram94_run (by decide +kernel)

def box21995_15_gram92 : Tree 12 := .split 75 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a087a16461b270527532a6b0213071203210a0877385705275328132a0b17385a16482b38253b251a6b021303210a0b121303210a187a087a16461b2b2517321a6b0213071203210a8b7a087b781b69021303210a8b79083a0b27052b73275327132b781b251b7217321213071203210738598b380b3805375327132b351b05121505310 1 11 (91306331377298) box21995_15_gram93 box21995_15_gram94
private theorem box21995_15_gram92_checked : box21995_15_gram92.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram90_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram92_run box21995_15_gram92_left_eq box21995_15_gram92_right_eq box21995_15_gram93_checked box21995_15_gram94_checked

def box21995_15_gram90 : Tree 12 := .split 0 0x0 0 5 (174781444056224) box21995_15_gram91 box21995_15_gram92
private theorem box21995_15_gram90_checked : box21995_15_gram90.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram84_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram90_run box21995_15_gram90_left_eq box21995_15_gram90_right_eq box21995_15_gram91_checked box21995_15_gram92_checked

def box21995_15_gram84 : Tree 12 := .split 7 0x7132213071203210213032102150 1 11 (88635463576268) box21995_15_gram85 box21995_15_gram90
private theorem box21995_15_gram84_checked : box21995_15_gram84.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram82_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram84_run box21995_15_gram84_left_eq box21995_15_gram84_right_eq box21995_15_gram85_checked box21995_15_gram90_checked

def box21995_15_gram82 : Tree 12 := .split 0 0x0 0 5 (172095489164438) box21995_15_gram83 box21995_15_gram84
theorem box21995_15_gram82_checked : box21995_15_gram82.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram70_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram82_run box21995_15_gram82_left_eq box21995_15_gram82_right_eq box21995_15_gram83_checked box21995_15_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
