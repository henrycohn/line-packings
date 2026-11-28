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
private theorem box21995_13_gram347_run : box21995_13_gram346_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram346_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram346_left

private def box21995_13_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram346_left 0 0 0 5 (182108026146858) false).map Grid.toRows)
private def box21995_13_gram347_left : Option (Grid 12) := box21995_13_gram347_leftRows.map Grid.ofRows
private theorem box21995_13_gram347_left_eq : splitChild? row21995Orientation.signs box21995_13_gram346_left 0 0 0 5 (182108026146858) false = box21995_13_gram347_left := by decide +kernel

private def box21995_13_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram346_left 0 0 0 5 (182108026146858) true).map Grid.toRows)
private def box21995_13_gram347_right : Option (Grid 12) := box21995_13_gram347_rightRows.map Grid.ofRows
private theorem box21995_13_gram347_right_eq : splitChild? row21995Orientation.signs box21995_13_gram346_left 0 0 0 5 (182108026146858) true = box21995_13_gram347_right := by decide +kernel

private def box21995_13_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram347_left.bind (run row21995Orientation.signs 12 0x705275327132703273217120321073857032325021505310))).map Grid.toRows)
private def box21995_13_gram348_run0 : Option (Grid 12) := box21995_13_gram348_run0Rows.map Grid.ofRows
private theorem box21995_13_gram348_run0_eq : (box21995_13_gram347_left.bind (run row21995Orientation.signs 12 0x705275327132703273217120321073857032325021505310)) = box21995_13_gram348_run0 := by decide +kernel

private theorem box21995_13_gram348_run : box21995_13_gram347_left.bind (run row21995Orientation.signs 12 0x705275327132703273217120321073857032325021505310) = box21995_13_gram348_run0 :=
  box21995_13_gram348_run0_eq

private def box21995_13_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram348_run0 0 0 1 11 (117945430268443) false).map Grid.toRows)
private def box21995_13_gram348_left : Option (Grid 12) := box21995_13_gram348_leftRows.map Grid.ofRows
private theorem box21995_13_gram348_left_eq : splitChild? row21995Orientation.signs box21995_13_gram348_run0 0 0 1 11 (117945430268443) false = box21995_13_gram348_left := by decide +kernel

private def box21995_13_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram348_run0 0 0 1 11 (117945430268443) true).map Grid.toRows)
private def box21995_13_gram348_right : Option (Grid 12) := box21995_13_gram348_rightRows.map Grid.ofRows
private theorem box21995_13_gram348_right_eq : splitChild? row21995Orientation.signs box21995_13_gram348_run0 0 0 1 11 (117945430268443) true = box21995_13_gram348_right := by decide +kernel

private def box21995_13_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram348_left.bind (run row21995Orientation.signs 20 0x73857532b690738560b27532b690738560b27532b690738598b385b382b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_13_gram349_run0 : Option (Grid 12) := box21995_13_gram349_run0Rows.map Grid.ofRows
private theorem box21995_13_gram349_run0_eq : (box21995_13_gram348_left.bind (run row21995Orientation.signs 20 0x73857532b690738560b27532b690738560b27532b690738598b385b382b360b2b690b310b251b051)) = box21995_13_gram349_run0 := by decide +kernel

private theorem box21995_13_gram349_run : box21995_13_gram348_left.bind (run row21995Orientation.signs 20 0x73857532b690738560b27532b690738560b27532b690738598b385b382b360b2b690b310b251b051) = box21995_13_gram349_run0 :=
  box21995_13_gram349_run0_eq

private def box21995_13_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram349_run0 0 0 0 5 (179422830177986) false).map Grid.toRows)
private def box21995_13_gram349_left : Option (Grid 12) := box21995_13_gram349_leftRows.map Grid.ofRows
private theorem box21995_13_gram349_left_eq : splitChild? row21995Orientation.signs box21995_13_gram349_run0 0 0 0 5 (179422830177986) false = box21995_13_gram349_left := by decide +kernel

private def box21995_13_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram349_run0 0 0 0 5 (179422830177986) true).map Grid.toRows)
private def box21995_13_gram349_right : Option (Grid 12) := box21995_13_gram349_rightRows.map Grid.ofRows
private theorem box21995_13_gram349_right_eq : splitChild? row21995Orientation.signs box21995_13_gram349_run0 0 0 0 5 (179422830177986) true = box21995_13_gram349_right := by decide +kernel

private def box21995_13_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram349_left.bind (run row21995Orientation.signs 32 0x9264928342b1b47194718271b72191b0b460946074ba71ba97b8a197a16498b3908361b260b2b73281329781a6b091b0b690b4608130b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b27052b7327532713290b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram350_run0 : Option (Grid 12) := box21995_13_gram350_run0Rows.map Grid.ofRows
private theorem box21995_13_gram350_run0_eq : (box21995_13_gram349_left.bind (run row21995Orientation.signs 32 0x9264928342b1b47194718271b72191b0b460946074ba71ba97b8a197a16498b3908361b260b2b73281329781a6b091b0b690b4608130b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b27052b7327532713290b1b351b251b051325021505310)) = box21995_13_gram350_run0 := by decide +kernel

private def box21995_13_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram350_run0.bind (run row21995Orientation.signs 23 0x9264928342b1b47194718271b72191b0b460946074ba71ba97b8a197a16498b3908361b260b2b73281329781a6b0))).map Grid.toRows)
private def box21995_13_gram350_run32 : Option (Grid 12) := box21995_13_gram350_run32Rows.map Grid.ofRows
private theorem box21995_13_gram350_run32_eq : (box21995_13_gram350_run0.bind (run row21995Orientation.signs 23 0x9264928342b1b47194718271b72191b0b460946074ba71ba97b8a197a16498b3908361b260b2b73281329781a6b0)) = box21995_13_gram350_run32 := by decide +kernel

private theorem box21995_13_gram350_run : box21995_13_gram349_left.bind (run row21995Orientation.signs 55 0x9264928342b1b47194718271b72191b0b460946074ba71ba97b8a197a16498b3908361b260b2b73281329781a6b091b0b690b4608130b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b27052b7327532713290b1b351b251b051325021505310) = box21995_13_gram350_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0x9264928342b1b47194718271b72191b0b460946074ba71ba97b8a197a16498b3908361b260b2b73281329781a6b091b0b690b4608130b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b27052b7327532713290b1b351b251b051325021505310 box21995_13_gram350_run0_eq (box21995_13_gram350_run32_eq)

def box21995_13_gram350 : Tree 12 := .close 55 0x9264928342b1b47194718271b72191b0b460946074ba71ba97b8a197a16498b3908361b260b2b73281329781a6b091b0b690b4608130b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b27052b7327532713290b1b351b251b051325021505310
private theorem box21995_13_gram350_checked : box21995_13_gram350.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram349_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram350_run (by decide +kernel)

private def box21995_13_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram349_right.bind (run row21995Orientation.signs 32 0x9264928342b1b47194718271b721b460946074ba71ba97b8a197a16461b260b2b732a6b091b0b690b460b7207120b310321097b8a087738598b385b390838053a8b2a0b260b27052b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram351_run0 : Option (Grid 12) := box21995_13_gram351_run0Rows.map Grid.ofRows
private theorem box21995_13_gram351_run0_eq : (box21995_13_gram349_right.bind (run row21995Orientation.signs 32 0x9264928342b1b47194718271b721b460946074ba71ba97b8a197a16461b260b2b732a6b091b0b690b460b7207120b310321097b8a087738598b385b390838053a8b2a0b260b27052b7327532b351b251b051325021505310)) = box21995_13_gram351_run0 := by decide +kernel

private def box21995_13_gram351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram351_run0.bind (run row21995Orientation.signs 12 0x9264928342b1b47194718271b721b460946074ba71ba97b8))).map Grid.toRows)
private def box21995_13_gram351_run32 : Option (Grid 12) := box21995_13_gram351_run32Rows.map Grid.ofRows
private theorem box21995_13_gram351_run32_eq : (box21995_13_gram351_run0.bind (run row21995Orientation.signs 12 0x9264928342b1b47194718271b721b460946074ba71ba97b8)) = box21995_13_gram351_run32 := by decide +kernel

private theorem box21995_13_gram351_run : box21995_13_gram349_right.bind (run row21995Orientation.signs 44 0x9264928342b1b47194718271b721b460946074ba71ba97b8a197a16461b260b2b732a6b091b0b690b460b7207120b310321097b8a087738598b385b390838053a8b2a0b260b27052b7327532b351b251b051325021505310) = box21995_13_gram351_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0x9264928342b1b47194718271b721b460946074ba71ba97b8a197a16461b260b2b732a6b091b0b690b460b7207120b310321097b8a087738598b385b390838053a8b2a0b260b27052b7327532b351b251b051325021505310 box21995_13_gram351_run0_eq (box21995_13_gram351_run32_eq)

def box21995_13_gram351 : Tree 12 := .close 44 0x9264928342b1b47194718271b721b460946074ba71ba97b8a197a16461b260b2b732a6b091b0b690b460b7207120b310321097b8a087738598b385b390838053a8b2a0b260b27052b7327532b351b251b051325021505310
private theorem box21995_13_gram351_checked : box21995_13_gram351.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram349_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram351_run (by decide +kernel)

def box21995_13_gram349 : Tree 12 := .split 20 0x73857532b690738560b27532b690738560b27532b690738598b385b382b360b2b690b310b251b051 0 5 (179422830177986) box21995_13_gram350 box21995_13_gram351
private theorem box21995_13_gram349_checked : box21995_13_gram349.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram348_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram349_run box21995_13_gram349_left_eq box21995_13_gram349_right_eq box21995_13_gram350_checked box21995_13_gram351_checked

private def box21995_13_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram348_right.bind (run row21995Orientation.signs 32 0xa164a6b0a0b1a197a164a064a6b0b46097b8a097a064b732a6b0b69097b8a0977385a06461b260b2b7327532a6b0b69097b8a0977385a064b7327532a091a6b097b8a0977385a16460b2b7327532a091a6b0b69097b8a0977385a16461b260b2b7327532a6b0b69097b8a097738560b2b7327532b69097b8738560b2b73275329781b69097b8a087738598b385b3a8b260b291b0b690b720b31082b3a0b290b1b351b251b051))).map Grid.toRows)
private def box21995_13_gram352_run0 : Option (Grid 12) := box21995_13_gram352_run0Rows.map Grid.ofRows
private theorem box21995_13_gram352_run0_eq : (box21995_13_gram348_right.bind (run row21995Orientation.signs 32 0xa164a6b0a0b1a197a164a064a6b0b46097b8a097a064b732a6b0b69097b8a0977385a06461b260b2b7327532a6b0b69097b8a0977385a064b7327532a091a6b097b8a0977385a16460b2b7327532a091a6b0b69097b8a0977385a16461b260b2b7327532a6b0b69097b8a097738560b2b7327532b69097b8738560b2b73275329781b69097b8a087738598b385b3a8b260b291b0b690b720b31082b3a0b290b1b351b251b051)) = box21995_13_gram352_run0 := by decide +kernel

private def box21995_13_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram352_run0.bind (run row21995Orientation.signs 32 0xa164a6b0a0b1a197a164a064a6b0b46097b8a097a064b732a6b0b69097b8a0977385a06461b260b2b7327532a6b0b69097b8a0977385a064b7327532a091a6b097b8a0977385a16460b2b7327532a091a6b0b69097b8a0977385a16461b260b2b7327532a6b0))).map Grid.toRows)
private def box21995_13_gram352_run32 : Option (Grid 12) := box21995_13_gram352_run32Rows.map Grid.ofRows
private theorem box21995_13_gram352_run32_eq : (box21995_13_gram352_run0.bind (run row21995Orientation.signs 32 0xa164a6b0a0b1a197a164a064a6b0b46097b8a097a064b732a6b0b69097b8a0977385a06461b260b2b7327532a6b0b69097b8a0977385a064b7327532a091a6b097b8a0977385a16460b2b7327532a091a6b0b69097b8a0977385a16461b260b2b7327532a6b0)) = box21995_13_gram352_run32 := by decide +kernel

private def box21995_13_gram352_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram352_run32.bind (run row21995Orientation.signs 19 0xa164a6b0a0b1a197a164a064a6b0b46097b8a097a064b732a6b0b69097b8a0977385a06461b2))).map Grid.toRows)
private def box21995_13_gram352_run64 : Option (Grid 12) := box21995_13_gram352_run64Rows.map Grid.ofRows
private theorem box21995_13_gram352_run64_eq : (box21995_13_gram352_run32.bind (run row21995Orientation.signs 19 0xa164a6b0a0b1a197a164a064a6b0b46097b8a097a064b732a6b0b69097b8a0977385a06461b2)) = box21995_13_gram352_run64 := by decide +kernel

private theorem box21995_13_gram352_run : box21995_13_gram348_right.bind (run row21995Orientation.signs 83 0xa164a6b0a0b1a197a164a064a6b0b46097b8a097a064b732a6b0b69097b8a0977385a06461b260b2b7327532a6b0b69097b8a0977385a064b7327532a091a6b097b8a0977385a16460b2b7327532a091a6b0b69097b8a0977385a16461b260b2b7327532a6b0b69097b8a097738560b2b7327532b69097b8738560b2b73275329781b69097b8a087738598b385b3a8b260b291b0b690b720b31082b3a0b290b1b351b251b051) = box21995_13_gram352_run64 :=
  run_from_eq row21995Orientation.signs 32 51 0xa164a6b0a0b1a197a164a064a6b0b46097b8a097a064b732a6b0b69097b8a0977385a06461b260b2b7327532a6b0b69097b8a0977385a064b7327532a091a6b097b8a0977385a16460b2b7327532a091a6b0b69097b8a0977385a16461b260b2b7327532a6b0b69097b8a097738560b2b7327532b69097b8738560b2b73275329781b69097b8a087738598b385b3a8b260b291b0b690b720b31082b3a0b290b1b351b251b051 box21995_13_gram352_run0_eq (run_from_eq row21995Orientation.signs 32 19 0xa164a6b0a0b1a197a164a064a6b0b46097b8a097a064b732a6b0b69097b8a0977385a06461b260b2b7327532a6b0b69097b8a0977385a064b7327532a091a6b097b8a0977385a16460b2b7327532a091a6b0b69097b8a0977385a16461b260b2b7327532a6b0 box21995_13_gram352_run32_eq (box21995_13_gram352_run64_eq))

private def box21995_13_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram352_run64 0 0 0 5 (179422830177986) false).map Grid.toRows)
private def box21995_13_gram352_left : Option (Grid 12) := box21995_13_gram352_leftRows.map Grid.ofRows
private theorem box21995_13_gram352_left_eq : splitChild? row21995Orientation.signs box21995_13_gram352_run64 0 0 0 5 (179422830177986) false = box21995_13_gram352_left := by decide +kernel

private def box21995_13_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram352_run64 0 0 0 5 (179422830177986) true).map Grid.toRows)
private def box21995_13_gram352_right : Option (Grid 12) := box21995_13_gram352_rightRows.map Grid.ofRows
private theorem box21995_13_gram352_right_eq : splitChild? row21995Orientation.signs box21995_13_gram352_run64 0 0 0 5 (179422830177986) true = box21995_13_gram352_right := by decide +kernel

private def box21995_13_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram352_left.bind (run row21995Orientation.signs 32 0xb1a7a19771a4a16461b2749197819741b721a6b0b69094608130b720712074ba71baa087a16480b39083805361b260b27052b7327532a0b1a891b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_13_gram353_run0 : Option (Grid 12) := box21995_13_gram353_run0Rows.map Grid.ofRows
private theorem box21995_13_gram353_run0_eq : (box21995_13_gram352_left.bind (run row21995Orientation.signs 32 0xb1a7a19771a4a16461b2749197819741b721a6b0b69094608130b720712074ba71baa087a16480b39083805361b260b27052b7327532a0b1a891b351b251b0517321325021505310)) = box21995_13_gram353_run0 := by decide +kernel

private def box21995_13_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram353_run0.bind (run row21995Orientation.signs 4 0xb1a7a19771a4a164))).map Grid.toRows)
private def box21995_13_gram353_run32 : Option (Grid 12) := box21995_13_gram353_run32Rows.map Grid.ofRows
private theorem box21995_13_gram353_run32_eq : (box21995_13_gram353_run0.bind (run row21995Orientation.signs 4 0xb1a7a19771a4a164)) = box21995_13_gram353_run32 := by decide +kernel

private theorem box21995_13_gram353_run : box21995_13_gram352_left.bind (run row21995Orientation.signs 36 0xb1a7a19771a4a16461b2749197819741b721a6b0b69094608130b720712074ba71baa087a16480b39083805361b260b27052b7327532a0b1a891b351b251b0517321325021505310) = box21995_13_gram353_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0xb1a7a19771a4a16461b2749197819741b721a6b0b69094608130b720712074ba71baa087a16480b39083805361b260b27052b7327532a0b1a891b351b251b0517321325021505310 box21995_13_gram353_run0_eq (box21995_13_gram353_run32_eq)

def box21995_13_gram353 : Tree 12 := .close 36 0xb1a7a19771a4a16461b2749197819741b721a6b0b69094608130b720712074ba71baa087a16480b39083805361b260b27052b7327532a0b1a891b351b251b0517321325021505310
private theorem box21995_13_gram353_checked : box21995_13_gram353.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram352_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram353_run (by decide +kernel)

private def box21995_13_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram352_right.bind (run row21995Orientation.signs 32 0xb1a7a197a16461b29741b721a6b091b0b6909460b720712074ba71baa087a16480b39083805361b260b27052b7327532a0b1a891b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram354_run0 : Option (Grid 12) := box21995_13_gram354_run0Rows.map Grid.ofRows
private theorem box21995_13_gram354_run0_eq : (box21995_13_gram352_right.bind (run row21995Orientation.signs 32 0xb1a7a197a16461b29741b721a6b091b0b6909460b720712074ba71baa087a16480b39083805361b260b27052b7327532a0b1a891b351b251b051325021505310)) = box21995_13_gram354_run0 := by decide +kernel

private theorem box21995_13_gram354_run : box21995_13_gram352_right.bind (run row21995Orientation.signs 32 0xb1a7a197a16461b29741b721a6b091b0b6909460b720712074ba71baa087a16480b39083805361b260b27052b7327532a0b1a891b351b251b051325021505310) = box21995_13_gram354_run0 :=
  box21995_13_gram354_run0_eq

def box21995_13_gram354 : Tree 12 := .close 32 0xb1a7a197a16461b29741b721a6b091b0b6909460b720712074ba71baa087a16480b39083805361b260b27052b7327532a0b1a891b351b251b051325021505310
private theorem box21995_13_gram354_checked : box21995_13_gram354.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram352_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram354_run (by decide +kernel)

def box21995_13_gram352 : Tree 12 := .split 83 0xa164a6b0a0b1a197a164a064a6b0b46097b8a097a064b732a6b0b69097b8a0977385a06461b260b2b7327532a6b0b69097b8a0977385a064b7327532a091a6b097b8a0977385a16460b2b7327532a091a6b0b69097b8a0977385a16461b260b2b7327532a6b0b69097b8a097738560b2b7327532b69097b8738560b2b73275329781b69097b8a087738598b385b3a8b260b291b0b690b720b31082b3a0b290b1b351b251b051 0 5 (179422830177986) box21995_13_gram353 box21995_13_gram354
private theorem box21995_13_gram352_checked : box21995_13_gram352.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram348_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram352_run box21995_13_gram352_left_eq box21995_13_gram352_right_eq box21995_13_gram353_checked box21995_13_gram354_checked

def box21995_13_gram348 : Tree 12 := .split 12 0x705275327132703273217120321073857032325021505310 1 11 (117945430268443) box21995_13_gram349 box21995_13_gram352
private theorem box21995_13_gram348_checked : box21995_13_gram348.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram347_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram348_run box21995_13_gram348_left_eq box21995_13_gram348_right_eq box21995_13_gram349_checked box21995_13_gram352_checked

private def box21995_13_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram347_right.bind (run row21995Orientation.signs 10 0x7532703271203210738580537032325021505310))).map Grid.toRows)
private def box21995_13_gram355_run0 : Option (Grid 12) := box21995_13_gram355_run0Rows.map Grid.ofRows
private theorem box21995_13_gram355_run0_eq : (box21995_13_gram347_right.bind (run row21995Orientation.signs 10 0x7532703271203210738580537032325021505310)) = box21995_13_gram355_run0 := by decide +kernel

private theorem box21995_13_gram355_run : box21995_13_gram347_right.bind (run row21995Orientation.signs 10 0x7532703271203210738580537032325021505310) = box21995_13_gram355_run0 :=
  box21995_13_gram355_run0_eq

private def box21995_13_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram355_run0 0 0 1 11 (117945430268443) false).map Grid.toRows)
private def box21995_13_gram355_left : Option (Grid 12) := box21995_13_gram355_leftRows.map Grid.ofRows
private theorem box21995_13_gram355_left_eq : splitChild? row21995Orientation.signs box21995_13_gram355_run0 0 0 1 11 (117945430268443) false = box21995_13_gram355_left := by decide +kernel

private def box21995_13_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram355_run0 0 0 1 11 (117945430268443) true).map Grid.toRows)
private def box21995_13_gram355_right : Option (Grid 12) := box21995_13_gram355_rightRows.map Grid.ofRows
private theorem box21995_13_gram355_right_eq : splitChild? row21995Orientation.signs box21995_13_gram355_run0 0 0 1 11 (117945430268443) true = box21995_13_gram355_right := by decide +kernel

private def box21995_13_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram355_left.bind (run row21995Orientation.signs 25 0x60b240b1b690b46060b2b69060b2b690908360b2b690738598b385b382b380b3908360b2b690b720b31098b3b351b251b051))).map Grid.toRows)
private def box21995_13_gram356_run0 : Option (Grid 12) := box21995_13_gram356_run0Rows.map Grid.ofRows
private theorem box21995_13_gram356_run0_eq : (box21995_13_gram355_left.bind (run row21995Orientation.signs 25 0x60b240b1b690b46060b2b69060b2b690908360b2b690738598b385b382b380b3908360b2b690b720b31098b3b351b251b051)) = box21995_13_gram356_run0 := by decide +kernel

private theorem box21995_13_gram356_run : box21995_13_gram355_left.bind (run row21995Orientation.signs 25 0x60b240b1b690b46060b2b69060b2b690908360b2b690738598b385b382b380b3908360b2b690b720b31098b3b351b251b051) = box21995_13_gram356_run0 :=
  box21995_13_gram356_run0_eq

private def box21995_13_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram356_run0 0 0 0 5 (184793222115729) false).map Grid.toRows)
private def box21995_13_gram356_left : Option (Grid 12) := box21995_13_gram356_leftRows.map Grid.ofRows
private theorem box21995_13_gram356_left_eq : splitChild? row21995Orientation.signs box21995_13_gram356_run0 0 0 0 5 (184793222115729) false = box21995_13_gram356_left := by decide +kernel

private def box21995_13_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram356_run0 0 0 0 5 (184793222115729) true).map Grid.toRows)
private def box21995_13_gram356_right : Option (Grid 12) := box21995_13_gram356_rightRows.map Grid.ofRows
private theorem box21995_13_gram356_right_eq : splitChild? row21995Orientation.signs box21995_13_gram356_run0 0 0 0 5 (184793222115729) true = box21995_13_gram356_right := by decide +kernel

private def box21995_13_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram356_left.bind (run row21995Orientation.signs 32 0x90649083607240727642803274b142b140b17691b7819781b47194718271705161b0b46074ba71ba97b8a197a16498b361b260b2b732753281327132a6b091b0b690b460b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b27052b732753240b1b351b251b0517321b460325021505310))).map Grid.toRows)
private def box21995_13_gram357_run0 : Option (Grid 12) := box21995_13_gram357_run0Rows.map Grid.ofRows
private theorem box21995_13_gram357_run0_eq : (box21995_13_gram356_left.bind (run row21995Orientation.signs 32 0x90649083607240727642803274b142b140b17691b7819781b47194718271705161b0b46074ba71ba97b8a197a16498b361b260b2b732753281327132a6b091b0b690b460b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b27052b732753240b1b351b251b0517321b460325021505310)) = box21995_13_gram357_run0 := by decide +kernel

private def box21995_13_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram357_run0.bind (run row21995Orientation.signs 31 0x90649083607240727642803274b142b140b17691b7819781b47194718271705161b0b46074ba71ba97b8a197a16498b361b260b2b732753281327132a6b0))).map Grid.toRows)
private def box21995_13_gram357_run32 : Option (Grid 12) := box21995_13_gram357_run32Rows.map Grid.ofRows
private theorem box21995_13_gram357_run32_eq : (box21995_13_gram357_run0.bind (run row21995Orientation.signs 31 0x90649083607240727642803274b142b140b17691b7819781b47194718271705161b0b46074ba71ba97b8a197a16498b361b260b2b732753281327132a6b0)) = box21995_13_gram357_run32 := by decide +kernel

private theorem box21995_13_gram357_run : box21995_13_gram356_left.bind (run row21995Orientation.signs 63 0x90649083607240727642803274b142b140b17691b7819781b47194718271705161b0b46074ba71ba97b8a197a16498b361b260b2b732753281327132a6b091b0b690b460b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b27052b732753240b1b351b251b0517321b460325021505310) = box21995_13_gram357_run32 :=
  run_from_eq row21995Orientation.signs 32 31 0x90649083607240727642803274b142b140b17691b7819781b47194718271705161b0b46074ba71ba97b8a197a16498b361b260b2b732753281327132a6b091b0b690b460b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b27052b732753240b1b351b251b0517321b460325021505310 box21995_13_gram357_run0_eq (box21995_13_gram357_run32_eq)

def box21995_13_gram357 : Tree 12 := .close 63 0x90649083607240727642803274b142b140b17691b7819781b47194718271705161b0b46074ba71ba97b8a197a16498b361b260b2b732753281327132a6b091b0b690b460b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b27052b732753240b1b351b251b0517321b460325021505310
private theorem box21995_13_gram357_checked : box21995_13_gram357.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram356_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram357_run (by decide +kernel)

private def box21995_13_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram356_right.bind (run row21995Orientation.signs 32 0x978397417321946074ba71baa1977385a16485b361b260b2b7327532713240b1a6b091b0b690b460b7207120b310321097b8a087738598b385b380b390838053a8b2a0b260b27052b732753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram358_run0 : Option (Grid 12) := box21995_13_gram358_run0Rows.map Grid.ofRows
private theorem box21995_13_gram358_run0_eq : (box21995_13_gram356_right.bind (run row21995Orientation.signs 32 0x978397417321946074ba71baa1977385a16485b361b260b2b7327532713240b1a6b091b0b690b460b7207120b310321097b8a087738598b385b380b390838053a8b2a0b260b27052b732753240b1b351b251b051b460325021505310)) = box21995_13_gram358_run0 := by decide +kernel

private def box21995_13_gram358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram358_run0.bind (run row21995Orientation.signs 14 0x978397417321946074ba71baa1977385a16485b361b260b2b7327532))).map Grid.toRows)
private def box21995_13_gram358_run32 : Option (Grid 12) := box21995_13_gram358_run32Rows.map Grid.ofRows
private theorem box21995_13_gram358_run32_eq : (box21995_13_gram358_run0.bind (run row21995Orientation.signs 14 0x978397417321946074ba71baa1977385a16485b361b260b2b7327532)) = box21995_13_gram358_run32 := by decide +kernel

private theorem box21995_13_gram358_run : box21995_13_gram356_right.bind (run row21995Orientation.signs 46 0x978397417321946074ba71baa1977385a16485b361b260b2b7327532713240b1a6b091b0b690b460b7207120b310321097b8a087738598b385b380b390838053a8b2a0b260b27052b732753240b1b351b251b051b460325021505310) = box21995_13_gram358_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0x978397417321946074ba71baa1977385a16485b361b260b2b7327532713240b1a6b091b0b690b460b7207120b310321097b8a087738598b385b380b390838053a8b2a0b260b27052b732753240b1b351b251b051b460325021505310 box21995_13_gram358_run0_eq (box21995_13_gram358_run32_eq)

def box21995_13_gram358 : Tree 12 := .close 46 0x978397417321946074ba71baa1977385a16485b361b260b2b7327532713240b1a6b091b0b690b460b7207120b310321097b8a087738598b385b380b390838053a8b2a0b260b27052b732753240b1b351b251b051b460325021505310
private theorem box21995_13_gram358_checked : box21995_13_gram358.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram356_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram358_run (by decide +kernel)

def box21995_13_gram356 : Tree 12 := .split 25 0x60b240b1b690b46060b2b69060b2b690908360b2b690738598b385b382b380b3908360b2b690b720b31098b3b351b251b051 0 5 (184793222115729) box21995_13_gram357 box21995_13_gram358
private theorem box21995_13_gram356_checked : box21995_13_gram356.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram355_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram356_run box21995_13_gram356_left_eq box21995_13_gram356_right_eq box21995_13_gram357_checked box21995_13_gram358_checked

private def box21995_13_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram355_right.bind (run row21995Orientation.signs 23 0x40b1b690b46060b2b69060b2b690908360b2b690738598b385b380b3908360b2b690b720b31098b3b351b251b051))).map Grid.toRows)
private def box21995_13_gram359_run0 : Option (Grid 12) := box21995_13_gram359_run0Rows.map Grid.ofRows
private theorem box21995_13_gram359_run0_eq : (box21995_13_gram355_right.bind (run row21995Orientation.signs 23 0x40b1b690b46060b2b69060b2b690908360b2b690738598b385b380b3908360b2b690b720b31098b3b351b251b051)) = box21995_13_gram359_run0 := by decide +kernel

private theorem box21995_13_gram359_run : box21995_13_gram355_right.bind (run row21995Orientation.signs 23 0x40b1b690b46060b2b69060b2b690908360b2b690738598b385b380b3908360b2b690b720b31098b3b351b251b051) = box21995_13_gram359_run0 :=
  box21995_13_gram359_run0_eq

private def box21995_13_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram359_run0 0 0 0 5 (184793222115729) false).map Grid.toRows)
private def box21995_13_gram359_left : Option (Grid 12) := box21995_13_gram359_leftRows.map Grid.ofRows
private theorem box21995_13_gram359_left_eq : splitChild? row21995Orientation.signs box21995_13_gram359_run0 0 0 0 5 (184793222115729) false = box21995_13_gram359_left := by decide +kernel

private def box21995_13_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram359_run0 0 0 0 5 (184793222115729) true).map Grid.toRows)
private def box21995_13_gram359_right : Option (Grid 12) := box21995_13_gram359_rightRows.map Grid.ofRows
private theorem box21995_13_gram359_right_eq : splitChild? row21995Orientation.signs box21995_13_gram359_run0 0 0 0 5 (184793222115729) true = box21995_13_gram359_right := by decide +kernel

private def box21995_13_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram359_left.bind (run row21995Orientation.signs 32 0x9761764161b0b69074ba71ba97b8a197a1947194a16498b3908361b260b27642b73274919741a6b091b0b690b4609460b7207120b310321074ba97b8a087738598b385b380b390838053a8b2a0b260b2b7327532713242b140b1b351b251b0517321b460325021505310))).map Grid.toRows)
private def box21995_13_gram360_run0 : Option (Grid 12) := box21995_13_gram360_run0Rows.map Grid.ofRows
private theorem box21995_13_gram360_run0_eq : (box21995_13_gram359_left.bind (run row21995Orientation.signs 32 0x9761764161b0b69074ba71ba97b8a197a1947194a16498b3908361b260b27642b73274919741a6b091b0b690b4609460b7207120b310321074ba97b8a087738598b385b380b390838053a8b2a0b260b2b7327532713242b140b1b351b251b0517321b460325021505310)) = box21995_13_gram360_run0 := by decide +kernel

private def box21995_13_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram360_run0.bind (run row21995Orientation.signs 21 0x9761764161b0b69074ba71ba97b8a197a1947194a16498b3908361b260b27642b73274919741a6b091b0))).map Grid.toRows)
private def box21995_13_gram360_run32 : Option (Grid 12) := box21995_13_gram360_run32Rows.map Grid.ofRows
private theorem box21995_13_gram360_run32_eq : (box21995_13_gram360_run0.bind (run row21995Orientation.signs 21 0x9761764161b0b69074ba71ba97b8a197a1947194a16498b3908361b260b27642b73274919741a6b091b0)) = box21995_13_gram360_run32 := by decide +kernel

private theorem box21995_13_gram360_run : box21995_13_gram359_left.bind (run row21995Orientation.signs 53 0x9761764161b0b69074ba71ba97b8a197a1947194a16498b3908361b260b27642b73274919741a6b091b0b690b4609460b7207120b310321074ba97b8a087738598b385b380b390838053a8b2a0b260b2b7327532713242b140b1b351b251b0517321b460325021505310) = box21995_13_gram360_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0x9761764161b0b69074ba71ba97b8a197a1947194a16498b3908361b260b27642b73274919741a6b091b0b690b4609460b7207120b310321074ba97b8a087738598b385b380b390838053a8b2a0b260b2b7327532713242b140b1b351b251b0517321b460325021505310 box21995_13_gram360_run0_eq (box21995_13_gram360_run32_eq)

def box21995_13_gram360 : Tree 12 := .close 53 0x9761764161b0b69074ba71ba97b8a197a1947194a16498b3908361b260b27642b73274919741a6b091b0b690b4609460b7207120b310321074ba97b8a087738598b385b380b390838053a8b2a0b260b2b7327532713242b140b1b351b251b0517321b460325021505310
private theorem box21995_13_gram360_checked : box21995_13_gram360.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram359_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram360_run (by decide +kernel)

private def box21995_13_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram359_right.bind (run row21995Orientation.signs 32 0x9761764174ba71ba97b8a197a194a16461b27642b73274919741a6b091b061b0b690b4609460b7207120b310321074ba97b8a087738598b385b390838053a8b2a0b260b2b7327532713242b140b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram361_run0 : Option (Grid 12) := box21995_13_gram361_run0Rows.map Grid.ofRows
private theorem box21995_13_gram361_run0_eq : (box21995_13_gram359_right.bind (run row21995Orientation.signs 32 0x9761764174ba71ba97b8a197a194a16461b27642b73274919741a6b091b061b0b690b4609460b7207120b310321074ba97b8a087738598b385b390838053a8b2a0b260b2b7327532713242b140b1b351b251b051325021505310)) = box21995_13_gram361_run0 := by decide +kernel

private def box21995_13_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram361_run0.bind (run row21995Orientation.signs 13 0x9761764174ba71ba97b8a197a194a16461b27642b73274919741))).map Grid.toRows)
private def box21995_13_gram361_run32 : Option (Grid 12) := box21995_13_gram361_run32Rows.map Grid.ofRows
private theorem box21995_13_gram361_run32_eq : (box21995_13_gram361_run0.bind (run row21995Orientation.signs 13 0x9761764174ba71ba97b8a197a194a16461b27642b73274919741)) = box21995_13_gram361_run32 := by decide +kernel

private theorem box21995_13_gram361_run : box21995_13_gram359_right.bind (run row21995Orientation.signs 45 0x9761764174ba71ba97b8a197a194a16461b27642b73274919741a6b091b061b0b690b4609460b7207120b310321074ba97b8a087738598b385b390838053a8b2a0b260b2b7327532713242b140b1b351b251b051325021505310) = box21995_13_gram361_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0x9761764174ba71ba97b8a197a194a16461b27642b73274919741a6b091b061b0b690b4609460b7207120b310321074ba97b8a087738598b385b390838053a8b2a0b260b2b7327532713242b140b1b351b251b051325021505310 box21995_13_gram361_run0_eq (box21995_13_gram361_run32_eq)

def box21995_13_gram361 : Tree 12 := .close 45 0x9761764174ba71ba97b8a197a194a16461b27642b73274919741a6b091b061b0b690b4609460b7207120b310321074ba97b8a087738598b385b390838053a8b2a0b260b2b7327532713242b140b1b351b251b051325021505310
private theorem box21995_13_gram361_checked : box21995_13_gram361.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram359_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram361_run (by decide +kernel)

def box21995_13_gram359 : Tree 12 := .split 23 0x40b1b690b46060b2b69060b2b690908360b2b690738598b385b380b3908360b2b690b720b31098b3b351b251b051 0 5 (184793222115729) box21995_13_gram360 box21995_13_gram361
private theorem box21995_13_gram359_checked : box21995_13_gram359.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram355_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram359_run box21995_13_gram359_left_eq box21995_13_gram359_right_eq box21995_13_gram360_checked box21995_13_gram361_checked

def box21995_13_gram355 : Tree 12 := .split 10 0x7532703271203210738580537032325021505310 1 11 (117945430268443) box21995_13_gram356 box21995_13_gram359
private theorem box21995_13_gram355_checked : box21995_13_gram355.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram347_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram355_run box21995_13_gram355_left_eq box21995_13_gram355_right_eq box21995_13_gram356_checked box21995_13_gram359_checked

def box21995_13_gram347 : Tree 12 := .split 0 0x0 0 5 (182108026146858) box21995_13_gram348 box21995_13_gram355
theorem box21995_13_gram347_checked : box21995_13_gram347.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram346_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram347_run box21995_13_gram347_left_eq box21995_13_gram347_right_eq box21995_13_gram348_checked box21995_13_gram355_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
