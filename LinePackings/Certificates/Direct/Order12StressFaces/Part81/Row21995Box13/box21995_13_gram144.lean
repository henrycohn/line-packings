module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

/-! # Gram checks for row 21995 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram143_left.bind (run row21995Orientation.signs 6 0x703221303210213032102150))).map Grid.toRows)
private def box21995_13_gram144_run0 : Option (Grid 12) := box21995_13_gram144_run0Rows.map Grid.ofRows
private theorem box21995_13_gram144_run0_eq : (box21995_13_gram143_left.bind (run row21995Orientation.signs 6 0x703221303210213032102150)) = box21995_13_gram144_run0 := by decide +kernel

private theorem box21995_13_gram144_run : box21995_13_gram143_left.bind (run row21995Orientation.signs 6 0x703221303210213032102150) = box21995_13_gram144_run0 :=
  box21995_13_gram144_run0_eq

private def box21995_13_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram144_run0 0 0 1 11 (98798703990782) false).map Grid.toRows)
private def box21995_13_gram144_left : Option (Grid 12) := box21995_13_gram144_leftRows.map Grid.ofRows
private theorem box21995_13_gram144_left_eq : splitChild? row21995Orientation.signs box21995_13_gram144_run0 0 0 1 11 (98798703990782) false = box21995_13_gram144_left := by decide +kernel

private def box21995_13_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram144_run0 0 0 1 11 (98798703990782) true).map Grid.toRows)
private def box21995_13_gram144_right : Option (Grid 12) := box21995_13_gram144_rightRows.map Grid.ofRows
private theorem box21995_13_gram144_right_eq : splitChild? row21995Orientation.signs box21995_13_gram144_run0 0 0 1 11 (98798703990782) true = box21995_13_gram144_right := by decide +kernel

private def box21995_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram144_left.bind (run row21995Orientation.signs 4 0xb690738585b1b051))).map Grid.toRows)
private def box21995_13_gram145_run0 : Option (Grid 12) := box21995_13_gram145_run0Rows.map Grid.ofRows
private theorem box21995_13_gram145_run0_eq : (box21995_13_gram144_left.bind (run row21995Orientation.signs 4 0xb690738585b1b051)) = box21995_13_gram145_run0 := by decide +kernel

private theorem box21995_13_gram145_run : box21995_13_gram144_left.bind (run row21995Orientation.signs 4 0xb690738585b1b051) = box21995_13_gram145_run0 :=
  box21995_13_gram145_run0_eq

private def box21995_13_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram145_run0 0 0 0 5 (171367242271372) false).map Grid.toRows)
private def box21995_13_gram145_left : Option (Grid 12) := box21995_13_gram145_leftRows.map Grid.ofRows
private theorem box21995_13_gram145_left_eq : splitChild? row21995Orientation.signs box21995_13_gram145_run0 0 0 0 5 (171367242271372) false = box21995_13_gram145_left := by decide +kernel

private def box21995_13_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram145_run0 0 0 0 5 (171367242271372) true).map Grid.toRows)
private def box21995_13_gram145_right : Option (Grid 12) := box21995_13_gram145_rightRows.map Grid.ofRows
private theorem box21995_13_gram145_right_eq : splitChild? row21995Orientation.signs box21995_13_gram145_run0 0 0 0 5 (171367242271372) true = box21995_13_gram145_right := by decide +kernel

private def box21995_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram145_left.bind (run row21995Orientation.signs 32 0xb1a7a16461b2b7327132b781b2513251a6b0b6902150213053203210a087738585b380b39083a8b260b27052b7327532713282b1a0b1b2513251b051b32153215021b690215021305320b2103210a1877385a16498b385b361b260b2753281327132b251b051b32173215021a6b0b6902130532071203210a0877385825380537053a8b2a0b260b2753282b1b251b051735021505310))).map Grid.toRows)
private def box21995_13_gram146_run0 : Option (Grid 12) := box21995_13_gram146_run0Rows.map Grid.ofRows
private theorem box21995_13_gram146_run0_eq : (box21995_13_gram145_left.bind (run row21995Orientation.signs 32 0xb1a7a16461b2b7327132b781b2513251a6b0b6902150213053203210a087738585b380b39083a8b260b27052b7327532713282b1a0b1b2513251b051b32153215021b690215021305320b2103210a1877385a16498b385b361b260b2753281327132b251b051b32173215021a6b0b6902130532071203210a0877385825380537053a8b2a0b260b2753282b1b251b051735021505310)) = box21995_13_gram146_run0 := by decide +kernel

private def box21995_13_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram146_run0.bind (run row21995Orientation.signs 32 0xb1a7a16461b2b7327132b781b2513251a6b0b6902150213053203210a087738585b380b39083a8b260b27052b7327532713282b1a0b1b2513251b051b32153215021b690215021305320b2103210a1877385a16498b3))).map Grid.toRows)
private def box21995_13_gram146_run32 : Option (Grid 12) := box21995_13_gram146_run32Rows.map Grid.ofRows
private theorem box21995_13_gram146_run32_eq : (box21995_13_gram146_run0.bind (run row21995Orientation.signs 32 0xb1a7a16461b2b7327132b781b2513251a6b0b6902150213053203210a087738585b380b39083a8b260b27052b7327532713282b1a0b1b2513251b051b32153215021b690215021305320b2103210a1877385a16498b3)) = box21995_13_gram146_run32 := by decide +kernel

private def box21995_13_gram146_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram146_run32.bind (run row21995Orientation.signs 11 0xb1a7a16461b2b7327132b781b2513251a6b0b6902150))).map Grid.toRows)
private def box21995_13_gram146_run64 : Option (Grid 12) := box21995_13_gram146_run64Rows.map Grid.ofRows
private theorem box21995_13_gram146_run64_eq : (box21995_13_gram146_run32.bind (run row21995Orientation.signs 11 0xb1a7a16461b2b7327132b781b2513251a6b0b6902150)) = box21995_13_gram146_run64 := by decide +kernel

private theorem box21995_13_gram146_run : box21995_13_gram145_left.bind (run row21995Orientation.signs 75 0xb1a7a16461b2b7327132b781b2513251a6b0b6902150213053203210a087738585b380b39083a8b260b27052b7327532713282b1a0b1b2513251b051b32153215021b690215021305320b2103210a1877385a16498b385b361b260b2753281327132b251b051b32173215021a6b0b6902130532071203210a0877385825380537053a8b2a0b260b2753282b1b251b051735021505310) = box21995_13_gram146_run64 :=
  run_from_eq row21995Orientation.signs 32 43 0xb1a7a16461b2b7327132b781b2513251a6b0b6902150213053203210a087738585b380b39083a8b260b27052b7327532713282b1a0b1b2513251b051b32153215021b690215021305320b2103210a1877385a16498b385b361b260b2753281327132b251b051b32173215021a6b0b6902130532071203210a0877385825380537053a8b2a0b260b2753282b1b251b051735021505310 box21995_13_gram146_run0_eq (run_from_eq row21995Orientation.signs 32 11 0xb1a7a16461b2b7327132b781b2513251a6b0b6902150213053203210a087738585b380b39083a8b260b27052b7327532713282b1a0b1b2513251b051b32153215021b690215021305320b2103210a1877385a16498b3 box21995_13_gram146_run32_eq (box21995_13_gram146_run64_eq))

def box21995_13_gram146 : Tree 12 := .close 75 0xb1a7a16461b2b7327132b781b2513251a6b0b6902150213053203210a087738585b380b39083a8b260b27052b7327532713282b1a0b1b2513251b051b32153215021b690215021305320b2103210a1877385a16498b385b361b260b2753281327132b251b051b32173215021a6b0b6902130532071203210a0877385825380537053a8b2a0b260b2753282b1b251b051735021505310
private theorem box21995_13_gram146_checked : box21995_13_gram146.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram145_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram146_run (by decide +kernel)

private def box21995_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram145_right.bind (run row21995Orientation.signs 32 0xa8b7a0877385b73275328132a8b7738582538053b732753285b1b78173857052b73275328132713285b1321073858253a0b27532813285b1b251b321213071203210738582537532813285b1b25121303210738582537532813285b12130321073857532813285b182b1b25121303210732121307120b3103210825381537053b05121505310))).map Grid.toRows)
private def box21995_13_gram147_run0 : Option (Grid 12) := box21995_13_gram147_run0Rows.map Grid.ofRows
private theorem box21995_13_gram147_run0_eq : (box21995_13_gram145_right.bind (run row21995Orientation.signs 32 0xa8b7a0877385b73275328132a8b7738582538053b732753285b1b78173857052b73275328132713285b1321073858253a0b27532813285b1b251b321213071203210738582537532813285b1b25121303210738582537532813285b12130321073857532813285b182b1b25121303210732121307120b3103210825381537053b05121505310)) = box21995_13_gram147_run0 := by decide +kernel

private def box21995_13_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram147_run0.bind (run row21995Orientation.signs 32 0xa8b7a0877385b73275328132a8b7738582538053b732753285b1b78173857052b73275328132713285b1321073858253a0b27532813285b1b251b32121307120321073858253))).map Grid.toRows)
private def box21995_13_gram147_run32 : Option (Grid 12) := box21995_13_gram147_run32Rows.map Grid.ofRows
private theorem box21995_13_gram147_run32_eq : (box21995_13_gram147_run0.bind (run row21995Orientation.signs 32 0xa8b7a0877385b73275328132a8b7738582538053b732753285b1b78173857052b73275328132713285b1321073858253a0b27532813285b1b251b32121307120321073858253)) = box21995_13_gram147_run32 := by decide +kernel

private def box21995_13_gram147_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram147_run32.bind (run row21995Orientation.signs 3 0xa8b7a0877385))).map Grid.toRows)
private def box21995_13_gram147_run64 : Option (Grid 12) := box21995_13_gram147_run64Rows.map Grid.ofRows
private theorem box21995_13_gram147_run64_eq : (box21995_13_gram147_run32.bind (run row21995Orientation.signs 3 0xa8b7a0877385)) = box21995_13_gram147_run64 := by decide +kernel

private theorem box21995_13_gram147_run : box21995_13_gram145_right.bind (run row21995Orientation.signs 67 0xa8b7a0877385b73275328132a8b7738582538053b732753285b1b78173857052b73275328132713285b1321073858253a0b27532813285b1b251b321213071203210738582537532813285b1b25121303210738582537532813285b12130321073857532813285b182b1b25121303210732121307120b3103210825381537053b05121505310) = box21995_13_gram147_run64 :=
  run_from_eq row21995Orientation.signs 32 35 0xa8b7a0877385b73275328132a8b7738582538053b732753285b1b78173857052b73275328132713285b1321073858253a0b27532813285b1b251b321213071203210738582537532813285b1b25121303210738582537532813285b12130321073857532813285b182b1b25121303210732121307120b3103210825381537053b05121505310 box21995_13_gram147_run0_eq (run_from_eq row21995Orientation.signs 32 3 0xa8b7a0877385b73275328132a8b7738582538053b732753285b1b78173857052b73275328132713285b1321073858253a0b27532813285b1b251b32121307120321073858253 box21995_13_gram147_run32_eq (box21995_13_gram147_run64_eq))

private def box21995_13_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram147_run64 0 0 1 11 (96063457379687) false).map Grid.toRows)
private def box21995_13_gram147_left : Option (Grid 12) := box21995_13_gram147_leftRows.map Grid.ofRows
private theorem box21995_13_gram147_left_eq : splitChild? row21995Orientation.signs box21995_13_gram147_run64 0 0 1 11 (96063457379687) false = box21995_13_gram147_left := by decide +kernel

private def box21995_13_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram147_run64 0 0 1 11 (96063457379687) true).map Grid.toRows)
private def box21995_13_gram147_right : Option (Grid 12) := box21995_13_gram147_rightRows.map Grid.ofRows
private theorem box21995_13_gram147_right_eq : splitChild? row21995Orientation.signs box21995_13_gram147_run64 0 0 1 11 (96063457379687) true = box21995_13_gram147_right := by decide +kernel

private def box21995_13_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram147_left.bind (run row21995Orientation.signs 32 0x732171ba73b8a164b751a6b071baa16461b2b7327532a0b1a6b0b690a0877385a164908361b2753285b1a0b1a6b0b690a8b7a187a0877385a16498b380b39083815361b260b2b732753285b1a6b0b690b310a8b7a087738598b380b3a0b260b27532813285b182b1b781b351b251b051b321))).map Grid.toRows)
private def box21995_13_gram148_run0 : Option (Grid 12) := box21995_13_gram148_run0Rows.map Grid.ofRows
private theorem box21995_13_gram148_run0_eq : (box21995_13_gram147_left.bind (run row21995Orientation.signs 32 0x732171ba73b8a164b751a6b071baa16461b2b7327532a0b1a6b0b690a0877385a164908361b2753285b1a0b1a6b0b690a8b7a187a0877385a16498b380b39083815361b260b2b732753285b1a6b0b690b310a8b7a087738598b380b3a0b260b27532813285b182b1b781b351b251b051b321)) = box21995_13_gram148_run0 := by decide +kernel

private def box21995_13_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram148_run0.bind (run row21995Orientation.signs 25 0x732171ba73b8a164b751a6b071baa16461b2b7327532a0b1a6b0b690a0877385a164908361b2753285b1a0b1a6b0b690a8b7))).map Grid.toRows)
private def box21995_13_gram148_run32 : Option (Grid 12) := box21995_13_gram148_run32Rows.map Grid.ofRows
private theorem box21995_13_gram148_run32_eq : (box21995_13_gram148_run0.bind (run row21995Orientation.signs 25 0x732171ba73b8a164b751a6b071baa16461b2b7327532a0b1a6b0b690a0877385a164908361b2753285b1a0b1a6b0b690a8b7)) = box21995_13_gram148_run32 := by decide +kernel

private theorem box21995_13_gram148_run : box21995_13_gram147_left.bind (run row21995Orientation.signs 57 0x732171ba73b8a164b751a6b071baa16461b2b7327532a0b1a6b0b690a0877385a164908361b2753285b1a0b1a6b0b690a8b7a187a0877385a16498b380b39083815361b260b2b732753285b1a6b0b690b310a8b7a087738598b380b3a0b260b27532813285b182b1b781b351b251b051b321) = box21995_13_gram148_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0x732171ba73b8a164b751a6b071baa16461b2b7327532a0b1a6b0b690a0877385a164908361b2753285b1a0b1a6b0b690a8b7a187a0877385a16498b380b39083815361b260b2b732753285b1a6b0b690b310a8b7a087738598b380b3a0b260b27532813285b182b1b781b351b251b051b321 box21995_13_gram148_run0_eq (box21995_13_gram148_run32_eq)

def box21995_13_gram148 : Tree 12 := .close 57 0x732171ba73b8a164b751a6b071baa16461b2b7327532a0b1a6b0b690a0877385a164908361b2753285b1a0b1a6b0b690a8b7a187a0877385a16498b380b39083815361b260b2b732753285b1a6b0b690b310a8b7a087738598b380b3a0b260b27532813285b182b1b781b351b251b051b321
private theorem box21995_13_gram148_checked : box21995_13_gram148.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram147_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram148_run (by decide +kernel)

private def box21995_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram147_right.bind (run row21995Orientation.signs 32 0x723171ba73b8a1b7a16461b2b781b751a6b0b69071baa087a164815361b260b2b732753285b1a0b1a6b0b690a8b7a0877385a1649083815361b260b2b732753285b1a0b1a6b0b690a8b7a0877385a16498b380b39083815361b260b2b732753285b1a0b1a6b0b690b310a8b7a187a0877385a16498b380b3815361b2a0b260b2b732753285b1b351b251b051b321a6b0))).map Grid.toRows)
private def box21995_13_gram149_run0 : Option (Grid 12) := box21995_13_gram149_run0Rows.map Grid.ofRows
private theorem box21995_13_gram149_run0_eq : (box21995_13_gram147_right.bind (run row21995Orientation.signs 32 0x723171ba73b8a1b7a16461b2b781b751a6b0b69071baa087a164815361b260b2b732753285b1a0b1a6b0b690a8b7a0877385a1649083815361b260b2b732753285b1a0b1a6b0b690a8b7a0877385a16498b380b39083815361b260b2b732753285b1a0b1a6b0b690b310a8b7a187a0877385a16498b380b3815361b2a0b260b2b732753285b1b351b251b051b321a6b0)) = box21995_13_gram149_run0 := by decide +kernel

private def box21995_13_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram149_run0.bind (run row21995Orientation.signs 32 0x723171ba73b8a1b7a16461b2b781b751a6b0b69071baa087a164815361b260b2b732753285b1a0b1a6b0b690a8b7a0877385a1649083815361b260b2b732753285b1a0b1a6b0b690a8b7a0877385a164))).map Grid.toRows)
private def box21995_13_gram149_run32 : Option (Grid 12) := box21995_13_gram149_run32Rows.map Grid.ofRows
private theorem box21995_13_gram149_run32_eq : (box21995_13_gram149_run0.bind (run row21995Orientation.signs 32 0x723171ba73b8a1b7a16461b2b781b751a6b0b69071baa087a164815361b260b2b732753285b1a0b1a6b0b690a8b7a0877385a1649083815361b260b2b732753285b1a0b1a6b0b690a8b7a0877385a164)) = box21995_13_gram149_run32 := by decide +kernel

private def box21995_13_gram149_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram149_run32.bind (run row21995Orientation.signs 8 0x723171ba73b8a1b7a16461b2b781b751))).map Grid.toRows)
private def box21995_13_gram149_run64 : Option (Grid 12) := box21995_13_gram149_run64Rows.map Grid.ofRows
private theorem box21995_13_gram149_run64_eq : (box21995_13_gram149_run32.bind (run row21995Orientation.signs 8 0x723171ba73b8a1b7a16461b2b781b751)) = box21995_13_gram149_run64 := by decide +kernel

private theorem box21995_13_gram149_run : box21995_13_gram147_right.bind (run row21995Orientation.signs 72 0x723171ba73b8a1b7a16461b2b781b751a6b0b69071baa087a164815361b260b2b732753285b1a0b1a6b0b690a8b7a0877385a1649083815361b260b2b732753285b1a0b1a6b0b690a8b7a0877385a16498b380b39083815361b260b2b732753285b1a0b1a6b0b690b310a8b7a187a0877385a16498b380b3815361b2a0b260b2b732753285b1b351b251b051b321a6b0) = box21995_13_gram149_run64 :=
  run_from_eq row21995Orientation.signs 32 40 0x723171ba73b8a1b7a16461b2b781b751a6b0b69071baa087a164815361b260b2b732753285b1a0b1a6b0b690a8b7a0877385a1649083815361b260b2b732753285b1a0b1a6b0b690a8b7a0877385a16498b380b39083815361b260b2b732753285b1a0b1a6b0b690b310a8b7a187a0877385a16498b380b3815361b2a0b260b2b732753285b1b351b251b051b321a6b0 box21995_13_gram149_run0_eq (run_from_eq row21995Orientation.signs 32 8 0x723171ba73b8a1b7a16461b2b781b751a6b0b69071baa087a164815361b260b2b732753285b1a0b1a6b0b690a8b7a0877385a1649083815361b260b2b732753285b1a0b1a6b0b690a8b7a0877385a164 box21995_13_gram149_run32_eq (box21995_13_gram149_run64_eq))

def box21995_13_gram149 : Tree 12 := .close 72 0x723171ba73b8a1b7a16461b2b781b751a6b0b69071baa087a164815361b260b2b732753285b1a0b1a6b0b690a8b7a0877385a1649083815361b260b2b732753285b1a0b1a6b0b690a8b7a0877385a16498b380b39083815361b260b2b732753285b1a0b1a6b0b690b310a8b7a187a0877385a16498b380b3815361b2a0b260b2b732753285b1b351b251b051b321a6b0
private theorem box21995_13_gram149_checked : box21995_13_gram149.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram147_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram149_run (by decide +kernel)

def box21995_13_gram147 : Tree 12 := .split 67 0xa8b7a0877385b73275328132a8b7738582538053b732753285b1b78173857052b73275328132713285b1321073858253a0b27532813285b1b251b321213071203210738582537532813285b1b25121303210738582537532813285b12130321073857532813285b182b1b25121303210732121307120b3103210825381537053b05121505310 1 11 (96063457379687) box21995_13_gram148 box21995_13_gram149
private theorem box21995_13_gram147_checked : box21995_13_gram147.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram145_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram147_run box21995_13_gram147_left_eq box21995_13_gram147_right_eq box21995_13_gram148_checked box21995_13_gram149_checked

def box21995_13_gram145 : Tree 12 := .split 4 0xb690738585b1b051 0 5 (171367242271372) box21995_13_gram146 box21995_13_gram147
private theorem box21995_13_gram145_checked : box21995_13_gram145.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram144_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram145_run box21995_13_gram145_left_eq box21995_13_gram145_right_eq box21995_13_gram146_checked box21995_13_gram147_checked

private def box21995_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram144_right.bind (run row21995Orientation.signs 3 0x7385b690b051))).map Grid.toRows)
private def box21995_13_gram150_run0 : Option (Grid 12) := box21995_13_gram150_run0Rows.map Grid.ofRows
private theorem box21995_13_gram150_run0_eq : (box21995_13_gram144_right.bind (run row21995Orientation.signs 3 0x7385b690b051)) = box21995_13_gram150_run0 := by decide +kernel

private theorem box21995_13_gram150_run : box21995_13_gram144_right.bind (run row21995Orientation.signs 3 0x7385b690b051) = box21995_13_gram150_run0 :=
  box21995_13_gram150_run0_eq

private def box21995_13_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram150_run0 0 0 0 5 (171367242271372) false).map Grid.toRows)
private def box21995_13_gram150_left : Option (Grid 12) := box21995_13_gram150_leftRows.map Grid.ofRows
private theorem box21995_13_gram150_left_eq : splitChild? row21995Orientation.signs box21995_13_gram150_run0 0 0 0 5 (171367242271372) false = box21995_13_gram150_left := by decide +kernel

private def box21995_13_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram150_run0 0 0 0 5 (171367242271372) true).map Grid.toRows)
private def box21995_13_gram150_right : Option (Grid 12) := box21995_13_gram150_rightRows.map Grid.ofRows
private theorem box21995_13_gram150_right_eq : splitChild? row21995Orientation.signs box21995_13_gram150_run0 0 0 0 5 (171367242271372) true = box21995_13_gram150_right := by decide +kernel

private def box21995_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram150_left.bind (run row21995Orientation.signs 32 0xb1a7a16461b2b7327321a6b0b6902130712071baa0877385a16485b380b39083a8b261b260b27052b7327532a0b1b2513251b051b32153215021a6b0a1b0b6902150213053203210a187a0877385a16498b385b382b380b3a8b261b2a0b260b270527532713282b1b251b051b32173215021a6b0b6902130532071203210a087738580b380537053a8b2a0b260b282b1b351b251b05121505310))).map Grid.toRows)
private def box21995_13_gram151_run0 : Option (Grid 12) := box21995_13_gram151_run0Rows.map Grid.ofRows
private theorem box21995_13_gram151_run0_eq : (box21995_13_gram150_left.bind (run row21995Orientation.signs 32 0xb1a7a16461b2b7327321a6b0b6902130712071baa0877385a16485b380b39083a8b261b260b27052b7327532a0b1b2513251b051b32153215021a6b0a1b0b6902150213053203210a187a0877385a16498b385b382b380b3a8b261b2a0b260b270527532713282b1b251b051b32173215021a6b0b6902130532071203210a087738580b380537053a8b2a0b260b282b1b351b251b05121505310)) = box21995_13_gram151_run0 := by decide +kernel

private def box21995_13_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram151_run0.bind (run row21995Orientation.signs 32 0xb1a7a16461b2b7327321a6b0b6902130712071baa0877385a16485b380b39083a8b261b260b27052b7327532a0b1b2513251b051b32153215021a6b0a1b0b6902150213053203210a187a0877385a16498b385b382b380b3a8b2))).map Grid.toRows)
private def box21995_13_gram151_run32 : Option (Grid 12) := box21995_13_gram151_run32Rows.map Grid.ofRows
private theorem box21995_13_gram151_run32_eq : (box21995_13_gram151_run0.bind (run row21995Orientation.signs 32 0xb1a7a16461b2b7327321a6b0b6902130712071baa0877385a16485b380b39083a8b261b260b27052b7327532a0b1b2513251b051b32153215021a6b0a1b0b6902150213053203210a187a0877385a16498b385b382b380b3a8b2)) = box21995_13_gram151_run32 := by decide +kernel

private def box21995_13_gram151_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram151_run32.bind (run row21995Orientation.signs 13 0xb1a7a16461b2b7327321a6b0b6902130712071baa0877385a164))).map Grid.toRows)
private def box21995_13_gram151_run64 : Option (Grid 12) := box21995_13_gram151_run64Rows.map Grid.ofRows
private theorem box21995_13_gram151_run64_eq : (box21995_13_gram151_run32.bind (run row21995Orientation.signs 13 0xb1a7a16461b2b7327321a6b0b6902130712071baa0877385a164)) = box21995_13_gram151_run64 := by decide +kernel

private theorem box21995_13_gram151_run : box21995_13_gram150_left.bind (run row21995Orientation.signs 77 0xb1a7a16461b2b7327321a6b0b6902130712071baa0877385a16485b380b39083a8b261b260b27052b7327532a0b1b2513251b051b32153215021a6b0a1b0b6902150213053203210a187a0877385a16498b385b382b380b3a8b261b2a0b260b270527532713282b1b251b051b32173215021a6b0b6902130532071203210a087738580b380537053a8b2a0b260b282b1b351b251b05121505310) = box21995_13_gram151_run64 :=
  run_from_eq row21995Orientation.signs 32 45 0xb1a7a16461b2b7327321a6b0b6902130712071baa0877385a16485b380b39083a8b261b260b27052b7327532a0b1b2513251b051b32153215021a6b0a1b0b6902150213053203210a187a0877385a16498b385b382b380b3a8b261b2a0b260b270527532713282b1b251b051b32173215021a6b0b6902130532071203210a087738580b380537053a8b2a0b260b282b1b351b251b05121505310 box21995_13_gram151_run0_eq (run_from_eq row21995Orientation.signs 32 13 0xb1a7a16461b2b7327321a6b0b6902130712071baa0877385a16485b380b39083a8b261b260b27052b7327532a0b1b2513251b051b32153215021a6b0a1b0b6902150213053203210a187a0877385a16498b385b382b380b3a8b2 box21995_13_gram151_run32_eq (box21995_13_gram151_run64_eq))

def box21995_13_gram151 : Tree 12 := .close 77 0xb1a7a16461b2b7327321a6b0b6902130712071baa0877385a16485b380b39083a8b261b260b27052b7327532a0b1b2513251b051b32153215021a6b0a1b0b6902150213053203210a187a0877385a16498b385b382b380b3a8b261b2a0b260b270527532713282b1b251b051b32173215021a6b0b6902130532071203210a087738580b380537053a8b2a0b260b282b1b351b251b05121505310
private theorem box21995_13_gram151_checked : box21995_13_gram151.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram150_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram151_run (by decide +kernel)

private def box21995_13_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram150_right.bind (run row21995Orientation.signs 32 0xb6902130712032107385825360b27052b73275328132713285b121303210738582b375328132b251b32121303210738582b3732121307120b310321082537053b251b05121505310))).map Grid.toRows)
private def box21995_13_gram152_run0 : Option (Grid 12) := box21995_13_gram152_run0Rows.map Grid.ofRows
private theorem box21995_13_gram152_run0_eq : (box21995_13_gram150_right.bind (run row21995Orientation.signs 32 0xb6902130712032107385825360b27052b73275328132713285b121303210738582b375328132b251b32121303210738582b3732121307120b310321082537053b251b05121505310)) = box21995_13_gram152_run0 := by decide +kernel

private def box21995_13_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram152_run0.bind (run row21995Orientation.signs 4 0xb690213071203210))).map Grid.toRows)
private def box21995_13_gram152_run32 : Option (Grid 12) := box21995_13_gram152_run32Rows.map Grid.ofRows
private theorem box21995_13_gram152_run32_eq : (box21995_13_gram152_run0.bind (run row21995Orientation.signs 4 0xb690213071203210)) = box21995_13_gram152_run32 := by decide +kernel

private theorem box21995_13_gram152_run : box21995_13_gram150_right.bind (run row21995Orientation.signs 36 0xb6902130712032107385825360b27052b73275328132713285b121303210738582b375328132b251b32121303210738582b3732121307120b310321082537053b251b05121505310) = box21995_13_gram152_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0xb6902130712032107385825360b27052b73275328132713285b121303210738582b375328132b251b32121303210738582b3732121307120b310321082537053b251b05121505310 box21995_13_gram152_run0_eq (box21995_13_gram152_run32_eq)

private def box21995_13_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram152_run32 0 0 1 11 (101533950601876) false).map Grid.toRows)
private def box21995_13_gram152_left : Option (Grid 12) := box21995_13_gram152_leftRows.map Grid.ofRows
private theorem box21995_13_gram152_left_eq : splitChild? row21995Orientation.signs box21995_13_gram152_run32 0 0 1 11 (101533950601876) false = box21995_13_gram152_left := by decide +kernel

private def box21995_13_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram152_run32 0 0 1 11 (101533950601876) true).map Grid.toRows)
private def box21995_13_gram152_right : Option (Grid 12) := box21995_13_gram152_rightRows.map Grid.ofRows
private theorem box21995_13_gram152_right_eq : splitChild? row21995Orientation.signs box21995_13_gram152_run32 0 0 1 11 (101533950601876) true = box21995_13_gram152_right := by decide +kernel

private def box21995_13_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram152_left.bind (run row21995Orientation.signs 32 0xa18771b5a875a16485b3a573b382a372853275328132a5b175b1a2b1b78182717321a6b0a3b0a1b071ba73b8a8b7a0b7a16461b2a0b1b7817051b721a6b0b69071baa087a16461b260b2b7327532a0b1a6b0b690a8b7a0877385a164908361b260b2b732753285b1a0b1a6b0b6908130a8b7a0877385a16498b382b380b361b260b2b732753285b1a6b0b690b310a8b7a187a087738580b38053a8b2a0b260b2b7327532813285b182b1b781b351b251b051b321))).map Grid.toRows)
private def box21995_13_gram153_run0 : Option (Grid 12) := box21995_13_gram153_run0Rows.map Grid.ofRows
private theorem box21995_13_gram153_run0_eq : (box21995_13_gram152_left.bind (run row21995Orientation.signs 32 0xa18771b5a875a16485b3a573b382a372853275328132a5b175b1a2b1b78182717321a6b0a3b0a1b071ba73b8a8b7a0b7a16461b2a0b1b7817051b721a6b0b69071baa087a16461b260b2b7327532a0b1a6b0b690a8b7a0877385a164908361b260b2b732753285b1a0b1a6b0b6908130a8b7a0877385a16498b382b380b361b260b2b732753285b1a6b0b690b310a8b7a187a087738580b38053a8b2a0b260b2b7327532813285b182b1b781b351b251b051b321)) = box21995_13_gram153_run0 := by decide +kernel

private def box21995_13_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram153_run0.bind (run row21995Orientation.signs 32 0xa18771b5a875a16485b3a573b382a372853275328132a5b175b1a2b1b78182717321a6b0a3b0a1b071ba73b8a8b7a0b7a16461b2a0b1b7817051b721a6b0b69071baa087a16461b260b2b7327532a0b1a6b0b690a8b7a0877385a164908361b260b2b732753285b1a0b1a6b0b6908130a8b7a087))).map Grid.toRows)
private def box21995_13_gram153_run32 : Option (Grid 12) := box21995_13_gram153_run32Rows.map Grid.ofRows
private theorem box21995_13_gram153_run32_eq : (box21995_13_gram153_run0.bind (run row21995Orientation.signs 32 0xa18771b5a875a16485b3a573b382a372853275328132a5b175b1a2b1b78182717321a6b0a3b0a1b071ba73b8a8b7a0b7a16461b2a0b1b7817051b721a6b0b69071baa087a16461b260b2b7327532a0b1a6b0b690a8b7a0877385a164908361b260b2b732753285b1a0b1a6b0b6908130a8b7a087)) = box21995_13_gram153_run32 := by decide +kernel

private def box21995_13_gram153_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram153_run32.bind (run row21995Orientation.signs 26 0xa18771b5a875a16485b3a573b382a372853275328132a5b175b1a2b1b78182717321a6b0a3b0a1b071ba73b8a8b7a0b7a16461b2))).map Grid.toRows)
private def box21995_13_gram153_run64 : Option (Grid 12) := box21995_13_gram153_run64Rows.map Grid.ofRows
private theorem box21995_13_gram153_run64_eq : (box21995_13_gram153_run32.bind (run row21995Orientation.signs 26 0xa18771b5a875a16485b3a573b382a372853275328132a5b175b1a2b1b78182717321a6b0a3b0a1b071ba73b8a8b7a0b7a16461b2)) = box21995_13_gram153_run64 := by decide +kernel

private theorem box21995_13_gram153_run : box21995_13_gram152_left.bind (run row21995Orientation.signs 90 0xa18771b5a875a16485b3a573b382a372853275328132a5b175b1a2b1b78182717321a6b0a3b0a1b071ba73b8a8b7a0b7a16461b2a0b1b7817051b721a6b0b69071baa087a16461b260b2b7327532a0b1a6b0b690a8b7a0877385a164908361b260b2b732753285b1a0b1a6b0b6908130a8b7a0877385a16498b382b380b361b260b2b732753285b1a6b0b690b310a8b7a187a087738580b38053a8b2a0b260b2b7327532813285b182b1b781b351b251b051b321) = box21995_13_gram153_run64 :=
  run_from_eq row21995Orientation.signs 32 58 0xa18771b5a875a16485b3a573b382a372853275328132a5b175b1a2b1b78182717321a6b0a3b0a1b071ba73b8a8b7a0b7a16461b2a0b1b7817051b721a6b0b69071baa087a16461b260b2b7327532a0b1a6b0b690a8b7a0877385a164908361b260b2b732753285b1a0b1a6b0b6908130a8b7a0877385a16498b382b380b361b260b2b732753285b1a6b0b690b310a8b7a187a087738580b38053a8b2a0b260b2b7327532813285b182b1b781b351b251b051b321 box21995_13_gram153_run0_eq (run_from_eq row21995Orientation.signs 32 26 0xa18771b5a875a16485b3a573b382a372853275328132a5b175b1a2b1b78182717321a6b0a3b0a1b071ba73b8a8b7a0b7a16461b2a0b1b7817051b721a6b0b69071baa087a16461b260b2b7327532a0b1a6b0b690a8b7a0877385a164908361b260b2b732753285b1a0b1a6b0b6908130a8b7a087 box21995_13_gram153_run32_eq (box21995_13_gram153_run64_eq))

def box21995_13_gram153 : Tree 12 := .close 90 0xa18771b5a875a16485b3a573b382a372853275328132a5b175b1a2b1b78182717321a6b0a3b0a1b071ba73b8a8b7a0b7a16461b2a0b1b7817051b721a6b0b69071baa087a16461b260b2b7327532a0b1a6b0b690a8b7a0877385a164908361b260b2b732753285b1a0b1a6b0b6908130a8b7a0877385a16498b382b380b361b260b2b732753285b1a6b0b690b310a8b7a187a087738580b38053a8b2a0b260b2b7327532813285b182b1b781b351b251b051b321
private theorem box21995_13_gram153_checked : box21995_13_gram153.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram152_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram153_run (by decide +kernel)

private def box21995_13_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram152_right.bind (run row21995Orientation.signs 32 0xb1a7a164b721a6b0b69071baa0b7a164a0b1b7817051b721a6b071baa087a164a8b261b260b2b7327532a2b1a0b1a6b0a0877385a164a8b2753285b1a0b1a6b0a1b0b6908130a0877385a16482b380b361b260b2753285b1a6b0b690b310a187a087738580b38053a8b2a0b260b2753282b1b351b251b051b321))).map Grid.toRows)
private def box21995_13_gram154_run0 : Option (Grid 12) := box21995_13_gram154_run0Rows.map Grid.ofRows
private theorem box21995_13_gram154_run0_eq : (box21995_13_gram152_right.bind (run row21995Orientation.signs 32 0xb1a7a164b721a6b0b69071baa0b7a164a0b1b7817051b721a6b071baa087a164a8b261b260b2b7327532a2b1a0b1a6b0a0877385a164a8b2753285b1a0b1a6b0a1b0b6908130a0877385a16482b380b361b260b2753285b1a6b0b690b310a187a087738580b38053a8b2a0b260b2753282b1b351b251b051b321)) = box21995_13_gram154_run0 := by decide +kernel

private def box21995_13_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram154_run0.bind (run row21995Orientation.signs 29 0xb1a7a164b721a6b0b69071baa0b7a164a0b1b7817051b721a6b071baa087a164a8b261b260b2b7327532a2b1a0b1a6b0a0877385a164a8b27532))).map Grid.toRows)
private def box21995_13_gram154_run32 : Option (Grid 12) := box21995_13_gram154_run32Rows.map Grid.ofRows
private theorem box21995_13_gram154_run32_eq : (box21995_13_gram154_run0.bind (run row21995Orientation.signs 29 0xb1a7a164b721a6b0b69071baa0b7a164a0b1b7817051b721a6b071baa087a164a8b261b260b2b7327532a2b1a0b1a6b0a0877385a164a8b27532)) = box21995_13_gram154_run32 := by decide +kernel

private theorem box21995_13_gram154_run : box21995_13_gram152_right.bind (run row21995Orientation.signs 61 0xb1a7a164b721a6b0b69071baa0b7a164a0b1b7817051b721a6b071baa087a164a8b261b260b2b7327532a2b1a0b1a6b0a0877385a164a8b2753285b1a0b1a6b0a1b0b6908130a0877385a16482b380b361b260b2753285b1a6b0b690b310a187a087738580b38053a8b2a0b260b2753282b1b351b251b051b321) = box21995_13_gram154_run32 :=
  run_from_eq row21995Orientation.signs 32 29 0xb1a7a164b721a6b0b69071baa0b7a164a0b1b7817051b721a6b071baa087a164a8b261b260b2b7327532a2b1a0b1a6b0a0877385a164a8b2753285b1a0b1a6b0a1b0b6908130a0877385a16482b380b361b260b2753285b1a6b0b690b310a187a087738580b38053a8b2a0b260b2753282b1b351b251b051b321 box21995_13_gram154_run0_eq (box21995_13_gram154_run32_eq)

def box21995_13_gram154 : Tree 12 := .close 61 0xb1a7a164b721a6b0b69071baa0b7a164a0b1b7817051b721a6b071baa087a164a8b261b260b2b7327532a2b1a0b1a6b0a0877385a164a8b2753285b1a0b1a6b0a1b0b6908130a0877385a16482b380b361b260b2753285b1a6b0b690b310a187a087738580b38053a8b2a0b260b2753282b1b351b251b051b321
private theorem box21995_13_gram154_checked : box21995_13_gram154.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram152_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram154_run (by decide +kernel)

def box21995_13_gram152 : Tree 12 := .split 36 0xb6902130712032107385825360b27052b73275328132713285b121303210738582b375328132b251b32121303210738582b3732121307120b310321082537053b251b05121505310 1 11 (101533950601876) box21995_13_gram153 box21995_13_gram154
private theorem box21995_13_gram152_checked : box21995_13_gram152.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram150_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram152_run box21995_13_gram152_left_eq box21995_13_gram152_right_eq box21995_13_gram153_checked box21995_13_gram154_checked

def box21995_13_gram150 : Tree 12 := .split 3 0x7385b690b051 0 5 (171367242271372) box21995_13_gram151 box21995_13_gram152
private theorem box21995_13_gram150_checked : box21995_13_gram150.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram144_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram150_run box21995_13_gram150_left_eq box21995_13_gram150_right_eq box21995_13_gram151_checked box21995_13_gram152_checked

def box21995_13_gram144 : Tree 12 := .split 6 0x703221303210213032102150 1 11 (98798703990782) box21995_13_gram145 box21995_13_gram150
theorem box21995_13_gram144_checked : box21995_13_gram144.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram143_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram144_run box21995_13_gram144_left_eq box21995_13_gram144_right_eq box21995_13_gram145_checked box21995_13_gram150_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
