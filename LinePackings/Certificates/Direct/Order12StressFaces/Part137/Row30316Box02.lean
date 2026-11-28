module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30316 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30316_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30316Pattern row30316Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box30316_2_start : Option (Grid 12) := box30316_2_startRows.map Grid.ofRows
private theorem box30316_2_start_eq : (some (angleStart row30316Pattern row30316Cuts (204526754952379, 204896190859312))) = box30316_2_start := by decide +kernel

private def box30316_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_start.bind (run row30316Orientation.signs 9 0x65ba85a682a686b585a686b561a5ba6565a2))).map Grid.toRows)
private def box30316_2_gram0_run0 : Option (Grid 12) := box30316_2_gram0_run0Rows.map Grid.ofRows
private theorem box30316_2_gram0_run0_eq : (box30316_2_start.bind (run row30316Orientation.signs 9 0x65ba85a682a686b585a686b561a5ba6565a2)) = box30316_2_gram0_run0 := by decide +kernel

private theorem box30316_2_gram0_run : box30316_2_start.bind (run row30316Orientation.signs 9 0x65ba85a682a686b585a686b561a5ba6565a2) = box30316_2_gram0_run0 :=
  box30316_2_gram0_run0_eq

private def box30316_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_2_gram0_run0 0 0 8 9 (110324860391599) false).map Grid.toRows)
private def box30316_2_gram0_left : Option (Grid 12) := box30316_2_gram0_leftRows.map Grid.ofRows
private theorem box30316_2_gram0_left_eq : splitChild? row30316Orientation.signs box30316_2_gram0_run0 0 0 8 9 (110324860391599) false = box30316_2_gram0_left := by decide +kernel

private def box30316_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_2_gram0_run0 0 0 8 9 (110324860391599) true).map Grid.toRows)
private def box30316_2_gram0_right : Option (Grid 12) := box30316_2_gram0_rightRows.map Grid.ofRows
private theorem box30316_2_gram0_right_eq : splitChild? row30316Orientation.signs box30316_2_gram0_run0 0 0 8 9 (110324860391599) true = box30316_2_gram0_right := by decide +kernel

private def box30316_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram0_left.bind (run row30316Orientation.signs 4 0xa952b498a2656152))).map Grid.toRows)
private def box30316_2_gram1_run0 : Option (Grid 12) := box30316_2_gram1_run0Rows.map Grid.ofRows
private theorem box30316_2_gram1_run0_eq : (box30316_2_gram0_left.bind (run row30316Orientation.signs 4 0xa952b498a2656152)) = box30316_2_gram1_run0 := by decide +kernel

private theorem box30316_2_gram1_run : box30316_2_gram0_left.bind (run row30316Orientation.signs 4 0xa952b498a2656152) = box30316_2_gram1_run0 :=
  box30316_2_gram1_run0_eq

private def box30316_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_2_gram1_run0 0 0 9 10 (114061522909660) false).map Grid.toRows)
private def box30316_2_gram1_left : Option (Grid 12) := box30316_2_gram1_leftRows.map Grid.ofRows
private theorem box30316_2_gram1_left_eq : splitChild? row30316Orientation.signs box30316_2_gram1_run0 0 0 9 10 (114061522909660) false = box30316_2_gram1_left := by decide +kernel

private def box30316_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_2_gram1_run0 0 0 9 10 (114061522909660) true).map Grid.toRows)
private def box30316_2_gram1_right : Option (Grid 12) := box30316_2_gram1_rightRows.map Grid.ofRows
private theorem box30316_2_gram1_right_eq : splitChild? row30316Orientation.signs box30316_2_gram1_run0 0 0 9 10 (114061522909660) true = box30316_2_gram1_right := by decide +kernel

private def box30316_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram1_left.bind (run row30316Orientation.signs 32 0xa65265b1612061a4b194a293b1a291a2a392a9726032b2a1a291321031ba64a963a921a9b2a592a5ba65a265b19465a291a2a392a97264a13120321064b961a931a921a996a796a592a5a29591a491a2))).map Grid.toRows)
private def box30316_2_gram2_run0 : Option (Grid 12) := box30316_2_gram2_run0Rows.map Grid.ofRows
private theorem box30316_2_gram2_run0_eq : (box30316_2_gram1_left.bind (run row30316Orientation.signs 32 0xa65265b1612061a4b194a293b1a291a2a392a9726032b2a1a291321031ba64a963a921a9b2a592a5ba65a265b19465a291a2a392a97264a13120321064b961a931a921a996a796a592a5a29591a491a2)) = box30316_2_gram2_run0 := by decide +kernel

private def box30316_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram2_run0.bind (run row30316Orientation.signs 8 0xa65265b1612061a4b194a293b1a291a2))).map Grid.toRows)
private def box30316_2_gram2_run32 : Option (Grid 12) := box30316_2_gram2_run32Rows.map Grid.ofRows
private theorem box30316_2_gram2_run32_eq : (box30316_2_gram2_run0.bind (run row30316Orientation.signs 8 0xa65265b1612061a4b194a293b1a291a2)) = box30316_2_gram2_run32 := by decide +kernel

private theorem box30316_2_gram2_run : box30316_2_gram1_left.bind (run row30316Orientation.signs 40 0xa65265b1612061a4b194a293b1a291a2a392a9726032b2a1a291321031ba64a963a921a9b2a592a5ba65a265b19465a291a2a392a97264a13120321064b961a931a921a996a796a592a5a29591a491a2) = box30316_2_gram2_run32 :=
  run_from_eq row30316Orientation.signs 32 8 0xa65265b1612061a4b194a293b1a291a2a392a9726032b2a1a291321031ba64a963a921a9b2a592a5ba65a265b19465a291a2a392a97264a13120321064b961a931a921a996a796a592a5a29591a491a2 box30316_2_gram2_run0_eq (box30316_2_gram2_run32_eq)

def box30316_2_gram2 : Tree 12 := .close 40 0xa65265b1612061a4b194a293b1a291a2a392a9726032b2a1a291321031ba64a963a921a9b2a592a5ba65a265b19465a291a2a392a97264a13120321064b961a931a921a996a796a592a5a29591a491a2
private theorem box30316_2_gram2_checked : box30316_2_gram2.checkToFrom row30316Orientation.signs (fun _ => false) box30316_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box30316_2_gram2_run (by decide +kernel)

private def box30316_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram1_right.bind (run row30316Orientation.signs 2 0x96ba91a4))).map Grid.toRows)
private def box30316_2_gram3_run0 : Option (Grid 12) := box30316_2_gram3_run0Rows.map Grid.ofRows
private theorem box30316_2_gram3_run0_eq : (box30316_2_gram1_right.bind (run row30316Orientation.signs 2 0x96ba91a4)) = box30316_2_gram3_run0 := by decide +kernel

private theorem box30316_2_gram3_run : box30316_2_gram1_right.bind (run row30316Orientation.signs 2 0x96ba91a4) = box30316_2_gram3_run0 :=
  box30316_2_gram3_run0_eq

private def box30316_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_2_gram3_run0 0 0 8 9 (63039195157742) false).map Grid.toRows)
private def box30316_2_gram3_left : Option (Grid 12) := box30316_2_gram3_leftRows.map Grid.ofRows
private theorem box30316_2_gram3_left_eq : splitChild? row30316Orientation.signs box30316_2_gram3_run0 0 0 8 9 (63039195157742) false = box30316_2_gram3_left := by decide +kernel

private def box30316_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_2_gram3_run0 0 0 8 9 (63039195157742) true).map Grid.toRows)
private def box30316_2_gram3_right : Option (Grid 12) := box30316_2_gram3_rightRows.map Grid.ofRows
private theorem box30316_2_gram3_right_eq : splitChild? row30316Orientation.signs box30316_2_gram3_run0 0 0 8 9 (63039195157742) true = box30316_2_gram3_right := by decide +kernel

private def box30316_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram3_left.bind (run row30316Orientation.signs 32 0x53baa392321031ba21baba98b39893a7b265a265a9b498b4b1a4a2b3b29353b1321065ba31ba21baba98b498b39893a7b265a265a9b498b4b1a4b194a2b3b293a392321065ba31ba21baba98b498a9b498b4b1a4a2b3b293321031ba21baba98b498b39893a7b265a265a9b498b4b1a465baba98b49898b4b194b498a39898b44293b49898b4b498439898b464b943b9b498))).map Grid.toRows)
private def box30316_2_gram4_run0 : Option (Grid 12) := box30316_2_gram4_run0Rows.map Grid.ofRows
private theorem box30316_2_gram4_run0_eq : (box30316_2_gram3_left.bind (run row30316Orientation.signs 32 0x53baa392321031ba21baba98b39893a7b265a265a9b498b4b1a4a2b3b29353b1321065ba31ba21baba98b498b39893a7b265a265a9b498b4b1a4b194a2b3b293a392321065ba31ba21baba98b498a9b498b4b1a4a2b3b293321031ba21baba98b498b39893a7b265a265a9b498b4b1a465baba98b49898b4b194b498a39898b44293b49898b4b498439898b464b943b9b498)) = box30316_2_gram4_run0 := by decide +kernel

private def box30316_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram4_run0.bind (run row30316Orientation.signs 32 0x53baa392321031ba21baba98b39893a7b265a265a9b498b4b1a4a2b3b29353b1321065ba31ba21baba98b498b39893a7b265a265a9b498b4b1a4b194a2b3b293a392321065ba31ba21baba98b498a9b498b4))).map Grid.toRows)
private def box30316_2_gram4_run32 : Option (Grid 12) := box30316_2_gram4_run32Rows.map Grid.ofRows
private theorem box30316_2_gram4_run32_eq : (box30316_2_gram4_run0.bind (run row30316Orientation.signs 32 0x53baa392321031ba21baba98b39893a7b265a265a9b498b4b1a4a2b3b29353b1321065ba31ba21baba98b498b39893a7b265a265a9b498b4b1a4b194a2b3b293a392321065ba31ba21baba98b498a9b498b4)) = box30316_2_gram4_run32 := by decide +kernel

private def box30316_2_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram4_run32.bind (run row30316Orientation.signs 9 0x53baa392321031ba21baba98b39893a7b265))).map Grid.toRows)
private def box30316_2_gram4_run64 : Option (Grid 12) := box30316_2_gram4_run64Rows.map Grid.ofRows
private theorem box30316_2_gram4_run64_eq : (box30316_2_gram4_run32.bind (run row30316Orientation.signs 9 0x53baa392321031ba21baba98b39893a7b265)) = box30316_2_gram4_run64 := by decide +kernel

private theorem box30316_2_gram4_run : box30316_2_gram3_left.bind (run row30316Orientation.signs 73 0x53baa392321031ba21baba98b39893a7b265a265a9b498b4b1a4a2b3b29353b1321065ba31ba21baba98b498b39893a7b265a265a9b498b4b1a4b194a2b3b293a392321065ba31ba21baba98b498a9b498b4b1a4a2b3b293321031ba21baba98b498b39893a7b265a265a9b498b4b1a465baba98b49898b4b194b498a39898b44293b49898b4b498439898b464b943b9b498) = box30316_2_gram4_run64 :=
  run_from_eq row30316Orientation.signs 32 41 0x53baa392321031ba21baba98b39893a7b265a265a9b498b4b1a4a2b3b29353b1321065ba31ba21baba98b498b39893a7b265a265a9b498b4b1a4b194a2b3b293a392321065ba31ba21baba98b498a9b498b4b1a4a2b3b293321031ba21baba98b498b39893a7b265a265a9b498b4b1a465baba98b49898b4b194b498a39898b44293b49898b4b498439898b464b943b9b498 box30316_2_gram4_run0_eq (run_from_eq row30316Orientation.signs 32 9 0x53baa392321031ba21baba98b39893a7b265a265a9b498b4b1a4a2b3b29353b1321065ba31ba21baba98b498b39893a7b265a265a9b498b4b1a4b194a2b3b293a392321065ba31ba21baba98b498a9b498b4 box30316_2_gram4_run32_eq (box30316_2_gram4_run64_eq))

private def box30316_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_2_gram4_run64 0 0 9 10 (146792224505348) false).map Grid.toRows)
private def box30316_2_gram4_left : Option (Grid 12) := box30316_2_gram4_leftRows.map Grid.ofRows
private theorem box30316_2_gram4_left_eq : splitChild? row30316Orientation.signs box30316_2_gram4_run64 0 0 9 10 (146792224505348) false = box30316_2_gram4_left := by decide +kernel

private def box30316_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_2_gram4_run64 0 0 9 10 (146792224505348) true).map Grid.toRows)
private def box30316_2_gram4_right : Option (Grid 12) := box30316_2_gram4_rightRows.map Grid.ofRows
private theorem box30316_2_gram4_right_eq : splitChild? row30316Orientation.signs box30316_2_gram4_run64 0 0 9 10 (146792224505348) true = box30316_2_gram4_right := by decide +kernel

private def box30316_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram4_left.bind (run row30316Orientation.signs 32 0xa431a1b031b0a41040ba31b5a195b1a4b0a4b194a0b3b083804391a2b0624062a04242a160a140a140512130429831b592a5a195b265a26561a4b19454b321b3a0b350b3b593b293a2938293b0834083a073804365a291a2a3925362b062703260322130321064ba63ba21ba53a9b398439893a731b592a5b265b194b593b293a2937293408391a2a3925362321063ba42ba31ba21ba53a9b398439893a7b293a293a392))).map Grid.toRows)
private def box30316_2_gram5_run0 : Option (Grid 12) := box30316_2_gram5_run0Rows.map Grid.ofRows
private theorem box30316_2_gram5_run0_eq : (box30316_2_gram4_left.bind (run row30316Orientation.signs 32 0xa431a1b031b0a41040ba31b5a195b1a4b0a4b194a0b3b083804391a2b0624062a04242a160a140a140512130429831b592a5a195b265a26561a4b19454b321b3a0b350b3b593b293a2938293b0834083a073804365a291a2a3925362b062703260322130321064ba63ba21ba53a9b398439893a731b592a5b265b194b593b293a2937293408391a2a3925362321063ba42ba31ba21ba53a9b398439893a7b293a293a392)) = box30316_2_gram5_run0 := by decide +kernel

private def box30316_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram5_run0.bind (run row30316Orientation.signs 32 0xa431a1b031b0a41040ba31b5a195b1a4b0a4b194a0b3b083804391a2b0624062a04242a160a140a140512130429831b592a5a195b265a26561a4b19454b321b3a0b350b3b593b293a2938293b0834083a073804365a291a2a3925362b062703260322130))).map Grid.toRows)
private def box30316_2_gram5_run32 : Option (Grid 12) := box30316_2_gram5_run32Rows.map Grid.ofRows
private theorem box30316_2_gram5_run32_eq : (box30316_2_gram5_run0.bind (run row30316Orientation.signs 32 0xa431a1b031b0a41040ba31b5a195b1a4b0a4b194a0b3b083804391a2b0624062a04242a160a140a140512130429831b592a5a195b265a26561a4b19454b321b3a0b350b3b593b293a2938293b0834083a073804365a291a2a3925362b062703260322130)) = box30316_2_gram5_run32 := by decide +kernel

private def box30316_2_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram5_run32.bind (run row30316Orientation.signs 18 0xa431a1b031b0a41040ba31b5a195b1a4b0a4b194a0b3b083804391a2b0624062a04242a1))).map Grid.toRows)
private def box30316_2_gram5_run64 : Option (Grid 12) := box30316_2_gram5_run64Rows.map Grid.ofRows
private theorem box30316_2_gram5_run64_eq : (box30316_2_gram5_run32.bind (run row30316Orientation.signs 18 0xa431a1b031b0a41040ba31b5a195b1a4b0a4b194a0b3b083804391a2b0624062a04242a1)) = box30316_2_gram5_run64 := by decide +kernel

private theorem box30316_2_gram5_run : box30316_2_gram4_left.bind (run row30316Orientation.signs 82 0xa431a1b031b0a41040ba31b5a195b1a4b0a4b194a0b3b083804391a2b0624062a04242a160a140a140512130429831b592a5a195b265a26561a4b19454b321b3a0b350b3b593b293a2938293b0834083a073804365a291a2a3925362b062703260322130321064ba63ba21ba53a9b398439893a731b592a5b265b194b593b293a2937293408391a2a3925362321063ba42ba31ba21ba53a9b398439893a7b293a293a392) = box30316_2_gram5_run64 :=
  run_from_eq row30316Orientation.signs 32 50 0xa431a1b031b0a41040ba31b5a195b1a4b0a4b194a0b3b083804391a2b0624062a04242a160a140a140512130429831b592a5a195b265a26561a4b19454b321b3a0b350b3b593b293a2938293b0834083a073804365a291a2a3925362b062703260322130321064ba63ba21ba53a9b398439893a731b592a5b265b194b593b293a2937293408391a2a3925362321063ba42ba31ba21ba53a9b398439893a7b293a293a392 box30316_2_gram5_run0_eq (run_from_eq row30316Orientation.signs 32 18 0xa431a1b031b0a41040ba31b5a195b1a4b0a4b194a0b3b083804391a2b0624062a04242a160a140a140512130429831b592a5a195b265a26561a4b19454b321b3a0b350b3b593b293a2938293b0834083a073804365a291a2a3925362b062703260322130 box30316_2_gram5_run32_eq (box30316_2_gram5_run64_eq))

def box30316_2_gram5 : Tree 12 := .close 82 0xa431a1b031b0a41040ba31b5a195b1a4b0a4b194a0b3b083804391a2b0624062a04242a160a140a140512130429831b592a5a195b265a26561a4b19454b321b3a0b350b3b593b293a2938293b0834083a073804365a291a2a3925362b062703260322130321064ba63ba21ba53a9b398439893a731b592a5b265b194b593b293a2937293408391a2a3925362321063ba42ba31ba21ba53a9b398439893a7b293a293a392
private theorem box30316_2_gram5_checked : box30316_2_gram5.checkToFrom row30316Orientation.signs (fun _ => false) box30316_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box30316_2_gram5_run (by decide +kernel)

private def box30316_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram4_right.bind (run row30316Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30316_2_gram6_run0 : Option (Grid 12) := box30316_2_gram6_run0Rows.map Grid.ofRows
private theorem box30316_2_gram6_run0_eq : (box30316_2_gram4_right.bind (run row30316Orientation.signs 1 0xa098)) = box30316_2_gram6_run0 := by decide +kernel

private theorem box30316_2_gram6_run : box30316_2_gram4_right.bind (run row30316Orientation.signs 1 0xa098) = box30316_2_gram6_run0 :=
  box30316_2_gram6_run0_eq

def box30316_2_gram6 : Tree 12 := .close 1 0xa098
private theorem box30316_2_gram6_checked : box30316_2_gram6.checkToFrom row30316Orientation.signs (fun _ => false) box30316_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box30316_2_gram6_run (by decide +kernel)

def box30316_2_gram4 : Tree 12 := .split 73 0x53baa392321031ba21baba98b39893a7b265a265a9b498b4b1a4a2b3b29353b1321065ba31ba21baba98b498b39893a7b265a265a9b498b4b1a4b194a2b3b293a392321065ba31ba21baba98b498a9b498b4b1a4a2b3b293321031ba21baba98b498b39893a7b265a265a9b498b4b1a465baba98b49898b4b194b498a39898b44293b49898b4b498439898b464b943b9b498 9 10 (146792224505348) box30316_2_gram5 box30316_2_gram6
private theorem box30316_2_gram4_checked : box30316_2_gram4.checkToFrom row30316Orientation.signs (fun _ => false) box30316_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box30316_2_gram4_run box30316_2_gram4_left_eq box30316_2_gram4_right_eq box30316_2_gram5_checked box30316_2_gram6_checked

private theorem box30316_2_gram7_run : box30316_2_gram3_right.bind (run row30316Orientation.signs 0 0x0) = box30316_2_gram3_right :=
  run_from_zero row30316Orientation.signs 0 box30316_2_gram3_right

private def box30316_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_2_gram3_right 0 0 9 10 (148637748783104) false).map Grid.toRows)
private def box30316_2_gram7_left : Option (Grid 12) := box30316_2_gram7_leftRows.map Grid.ofRows
private theorem box30316_2_gram7_left_eq : splitChild? row30316Orientation.signs box30316_2_gram3_right 0 0 9 10 (148637748783104) false = box30316_2_gram7_left := by decide +kernel

private def box30316_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_2_gram3_right 0 0 9 10 (148637748783104) true).map Grid.toRows)
private def box30316_2_gram7_right : Option (Grid 12) := box30316_2_gram7_rightRows.map Grid.ofRows
private theorem box30316_2_gram7_right_eq : splitChild? row30316Orientation.signs box30316_2_gram3_right 0 0 9 10 (148637748783104) true = box30316_2_gram7_right := by decide +kernel

private def box30316_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram7_left.bind (run row30316Orientation.signs 1 0xa295))).map Grid.toRows)
private def box30316_2_gram8_run0 : Option (Grid 12) := box30316_2_gram8_run0Rows.map Grid.ofRows
private theorem box30316_2_gram8_run0_eq : (box30316_2_gram7_left.bind (run row30316Orientation.signs 1 0xa295)) = box30316_2_gram8_run0 := by decide +kernel

private theorem box30316_2_gram8_run : box30316_2_gram7_left.bind (run row30316Orientation.signs 1 0xa295) = box30316_2_gram8_run0 :=
  box30316_2_gram8_run0_eq

private def box30316_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_2_gram8_run0 0 0 8 9 (86682027774670) false).map Grid.toRows)
private def box30316_2_gram8_left : Option (Grid 12) := box30316_2_gram8_leftRows.map Grid.ofRows
private theorem box30316_2_gram8_left_eq : splitChild? row30316Orientation.signs box30316_2_gram8_run0 0 0 8 9 (86682027774670) false = box30316_2_gram8_left := by decide +kernel

private def box30316_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_2_gram8_run0 0 0 8 9 (86682027774670) true).map Grid.toRows)
private def box30316_2_gram8_right : Option (Grid 12) := box30316_2_gram8_rightRows.map Grid.ofRows
private theorem box30316_2_gram8_right_eq : splitChild? row30316Orientation.signs box30316_2_gram8_run0 0 0 8 9 (86682027774670) true = box30316_2_gram8_right := by decide +kernel

private def box30316_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram8_left.bind (run row30316Orientation.signs 15 0x321021a991a231ba21a993a796a5b2a5a265b1a4b19465baba98b498a398))).map Grid.toRows)
private def box30316_2_gram9_run0 : Option (Grid 12) := box30316_2_gram9_run0Rows.map Grid.ofRows
private theorem box30316_2_gram9_run0_eq : (box30316_2_gram8_left.bind (run row30316Orientation.signs 15 0x321021a991a231ba21a993a796a5b2a5a265b1a4b19465baba98b498a398)) = box30316_2_gram9_run0 := by decide +kernel

private theorem box30316_2_gram9_run : box30316_2_gram8_left.bind (run row30316Orientation.signs 15 0x321021a991a231ba21a993a796a5b2a5a265b1a4b19465baba98b498a398) = box30316_2_gram9_run0 :=
  box30316_2_gram9_run0_eq

private def box30316_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_2_gram9_run0 0 0 9 10 (131349635846382) false).map Grid.toRows)
private def box30316_2_gram9_left : Option (Grid 12) := box30316_2_gram9_leftRows.map Grid.ofRows
private theorem box30316_2_gram9_left_eq : splitChild? row30316Orientation.signs box30316_2_gram9_run0 0 0 9 10 (131349635846382) false = box30316_2_gram9_left := by decide +kernel

private def box30316_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_2_gram9_run0 0 0 9 10 (131349635846382) true).map Grid.toRows)
private def box30316_2_gram9_right : Option (Grid 12) := box30316_2_gram9_rightRows.map Grid.ofRows
private theorem box30316_2_gram9_right_eq : splitChild? row30316Orientation.signs box30316_2_gram9_run0 0 0 9 10 (131349635846382) true = box30316_2_gram9_right := by decide +kernel

private def box30316_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram9_left.bind (run row30316Orientation.signs 32 0xb321b13021303120b31032a993a731b592a5b265a265b1a421b3b593a29365a2b1a2a3925362b062b0326032b2a121303120321032a921a9b39893a792a5a1953195b265a265b1a4a29365a2b1a291a2a3923120321032a921a993a753a792a5a195b293a29391a2a392321031ba75a963a932a921a993a796a592a5a295a19591a2a392))).map Grid.toRows)
private def box30316_2_gram10_run0 : Option (Grid 12) := box30316_2_gram10_run0Rows.map Grid.ofRows
private theorem box30316_2_gram10_run0_eq : (box30316_2_gram9_left.bind (run row30316Orientation.signs 32 0xb321b13021303120b31032a993a731b592a5b265a265b1a421b3b593a29365a2b1a2a3925362b062b0326032b2a121303120321032a921a9b39893a792a5a1953195b265a265b1a4a29365a2b1a291a2a3923120321032a921a993a753a792a5a195b293a29391a2a392321031ba75a963a932a921a993a796a592a5a295a19591a2a392)) = box30316_2_gram10_run0 := by decide +kernel

private def box30316_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram10_run0.bind (run row30316Orientation.signs 32 0xb321b13021303120b31032a993a731b592a5b265a265b1a421b3b593a29365a2b1a2a3925362b062b0326032b2a121303120321032a921a9b39893a792a5a1953195b265))).map Grid.toRows)
private def box30316_2_gram10_run32 : Option (Grid 12) := box30316_2_gram10_run32Rows.map Grid.ofRows
private theorem box30316_2_gram10_run32_eq : (box30316_2_gram10_run0.bind (run row30316Orientation.signs 32 0xb321b13021303120b31032a993a731b592a5b265a265b1a421b3b593a29365a2b1a2a3925362b062b0326032b2a121303120321032a921a9b39893a792a5a1953195b265)) = box30316_2_gram10_run32 := by decide +kernel

private def box30316_2_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram10_run32.bind (run row30316Orientation.signs 2 0xb321b130))).map Grid.toRows)
private def box30316_2_gram10_run64 : Option (Grid 12) := box30316_2_gram10_run64Rows.map Grid.ofRows
private theorem box30316_2_gram10_run64_eq : (box30316_2_gram10_run32.bind (run row30316Orientation.signs 2 0xb321b130)) = box30316_2_gram10_run64 := by decide +kernel

private theorem box30316_2_gram10_run : box30316_2_gram9_left.bind (run row30316Orientation.signs 66 0xb321b13021303120b31032a993a731b592a5b265a265b1a421b3b593a29365a2b1a2a3925362b062b0326032b2a121303120321032a921a9b39893a792a5a1953195b265a265b1a4a29365a2b1a291a2a3923120321032a921a993a753a792a5a195b293a29391a2a392321031ba75a963a932a921a993a796a592a5a295a19591a2a392) = box30316_2_gram10_run64 :=
  run_from_eq row30316Orientation.signs 32 34 0xb321b13021303120b31032a993a731b592a5b265a265b1a421b3b593a29365a2b1a2a3925362b062b0326032b2a121303120321032a921a9b39893a792a5a1953195b265a265b1a4a29365a2b1a291a2a3923120321032a921a993a753a792a5a195b293a29391a2a392321031ba75a963a932a921a993a796a592a5a295a19591a2a392 box30316_2_gram10_run0_eq (run_from_eq row30316Orientation.signs 32 2 0xb321b13021303120b31032a993a731b592a5b265a265b1a421b3b593a29365a2b1a2a3925362b062b0326032b2a121303120321032a921a9b39893a792a5a1953195b265 box30316_2_gram10_run32_eq (box30316_2_gram10_run64_eq))

def box30316_2_gram10 : Tree 12 := .close 66 0xb321b13021303120b31032a993a731b592a5b265a265b1a421b3b593a29365a2b1a2a3925362b062b0326032b2a121303120321032a921a9b39893a792a5a1953195b265a265b1a4a29365a2b1a291a2a3923120321032a921a993a753a792a5a195b293a29391a2a392321031ba75a963a932a921a993a796a592a5a295a19591a2a392
private theorem box30316_2_gram10_checked : box30316_2_gram10.checkToFrom row30316Orientation.signs (fun _ => false) box30316_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box30316_2_gram10_run (by decide +kernel)

private def box30316_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram9_right.bind (run row30316Orientation.signs 32 0xb310b1a631b5b562b062b0326032b2a121303120321063ba31ba21bab39893a753a7a697b1a6a195b265a265b1a4b293a293b1a291a2a39261522130321096ba65ba31ba21ba75a961a9ba98b398a39893a7a69761a5a19591a4))).map Grid.toRows)
private def box30316_2_gram11_run0 : Option (Grid 12) := box30316_2_gram11_run0Rows.map Grid.ofRows
private theorem box30316_2_gram11_run0_eq : (box30316_2_gram9_right.bind (run row30316Orientation.signs 32 0xb310b1a631b5b562b062b0326032b2a121303120321063ba31ba21bab39893a753a7a697b1a6a195b265a265b1a4b293a293b1a291a2a39261522130321096ba65ba31ba21ba75a961a9ba98b398a39893a7a69761a5a19591a4)) = box30316_2_gram11_run0 := by decide +kernel

private def box30316_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram11_run0.bind (run row30316Orientation.signs 13 0xb310b1a631b5b562b062b0326032b2a121303120321063ba31ba))).map Grid.toRows)
private def box30316_2_gram11_run32 : Option (Grid 12) := box30316_2_gram11_run32Rows.map Grid.ofRows
private theorem box30316_2_gram11_run32_eq : (box30316_2_gram11_run0.bind (run row30316Orientation.signs 13 0xb310b1a631b5b562b062b0326032b2a121303120321063ba31ba)) = box30316_2_gram11_run32 := by decide +kernel

private theorem box30316_2_gram11_run : box30316_2_gram9_right.bind (run row30316Orientation.signs 45 0xb310b1a631b5b562b062b0326032b2a121303120321063ba31ba21bab39893a753a7a697b1a6a195b265a265b1a4b293a293b1a291a2a39261522130321096ba65ba31ba21ba75a961a9ba98b398a39893a7a69761a5a19591a4) = box30316_2_gram11_run32 :=
  run_from_eq row30316Orientation.signs 32 13 0xb310b1a631b5b562b062b0326032b2a121303120321063ba31ba21bab39893a753a7a697b1a6a195b265a265b1a4b293a293b1a291a2a39261522130321096ba65ba31ba21ba75a961a9ba98b398a39893a7a69761a5a19591a4 box30316_2_gram11_run0_eq (box30316_2_gram11_run32_eq)

def box30316_2_gram11 : Tree 12 := .close 45 0xb310b1a631b5b562b062b0326032b2a121303120321063ba31ba21bab39893a753a7a697b1a6a195b265a265b1a4b293a293b1a291a2a39261522130321096ba65ba31ba21ba75a961a9ba98b398a39893a7a69761a5a19591a4
private theorem box30316_2_gram11_checked : box30316_2_gram11.checkToFrom row30316Orientation.signs (fun _ => false) box30316_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box30316_2_gram11_run (by decide +kernel)

def box30316_2_gram9 : Tree 12 := .split 15 0x321021a991a231ba21a993a796a5b2a5a265b1a4b19465baba98b498a398 9 10 (131349635846382) box30316_2_gram10 box30316_2_gram11
private theorem box30316_2_gram9_checked : box30316_2_gram9.checkToFrom row30316Orientation.signs (fun _ => false) box30316_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box30316_2_gram9_run box30316_2_gram9_left_eq box30316_2_gram9_right_eq box30316_2_gram10_checked box30316_2_gram11_checked

private def box30316_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram8_right.bind (run row30316Orientation.signs 30 0xb31031baa195b1a291a2b062b0326032b2a121303120321063ba31ba21bab39893a7b1a2b152b2a1312021bab265a265b1a4b19465baba98b498a398))).map Grid.toRows)
private def box30316_2_gram12_run0 : Option (Grid 12) := box30316_2_gram12_run0Rows.map Grid.ofRows
private theorem box30316_2_gram12_run0_eq : (box30316_2_gram8_right.bind (run row30316Orientation.signs 30 0xb31031baa195b1a291a2b062b0326032b2a121303120321063ba31ba21bab39893a7b1a2b152b2a1312021bab265a265b1a4b19465baba98b498a398)) = box30316_2_gram12_run0 := by decide +kernel

private theorem box30316_2_gram12_run : box30316_2_gram8_right.bind (run row30316Orientation.signs 30 0xb31031baa195b1a291a2b062b0326032b2a121303120321063ba31ba21bab39893a7b1a2b152b2a1312021bab265a265b1a4b19465baba98b498a398) = box30316_2_gram12_run0 :=
  box30316_2_gram12_run0_eq

def box30316_2_gram12 : Tree 12 := .close 30 0xb31031baa195b1a291a2b062b0326032b2a121303120321063ba31ba21bab39893a7b1a2b152b2a1312021bab265a265b1a4b19465baba98b498a398
private theorem box30316_2_gram12_checked : box30316_2_gram12.checkToFrom row30316Orientation.signs (fun _ => false) box30316_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box30316_2_gram12_run (by decide +kernel)

def box30316_2_gram8 : Tree 12 := .split 1 0xa295 8 9 (86682027774670) box30316_2_gram9 box30316_2_gram12
private theorem box30316_2_gram8_checked : box30316_2_gram8.checkToFrom row30316Orientation.signs (fun _ => false) box30316_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box30316_2_gram8_run box30316_2_gram8_left_eq box30316_2_gram8_right_eq box30316_2_gram9_checked box30316_2_gram12_checked

private def box30316_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram7_right.bind (run row30316Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30316_2_gram13_run0 : Option (Grid 12) := box30316_2_gram13_run0Rows.map Grid.ofRows
private theorem box30316_2_gram13_run0_eq : (box30316_2_gram7_right.bind (run row30316Orientation.signs 1 0xa098)) = box30316_2_gram13_run0 := by decide +kernel

private theorem box30316_2_gram13_run : box30316_2_gram7_right.bind (run row30316Orientation.signs 1 0xa098) = box30316_2_gram13_run0 :=
  box30316_2_gram13_run0_eq

def box30316_2_gram13 : Tree 12 := .close 1 0xa098
private theorem box30316_2_gram13_checked : box30316_2_gram13.checkToFrom row30316Orientation.signs (fun _ => false) box30316_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box30316_2_gram13_run (by decide +kernel)

def box30316_2_gram7 : Tree 12 := .split 0 0x0 9 10 (148637748783104) box30316_2_gram8 box30316_2_gram13
private theorem box30316_2_gram7_checked : box30316_2_gram7.checkToFrom row30316Orientation.signs (fun _ => false) box30316_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box30316_2_gram7_run box30316_2_gram7_left_eq box30316_2_gram7_right_eq box30316_2_gram8_checked box30316_2_gram13_checked

def box30316_2_gram3 : Tree 12 := .split 2 0x96ba91a4 8 9 (63039195157742) box30316_2_gram4 box30316_2_gram7
private theorem box30316_2_gram3_checked : box30316_2_gram3.checkToFrom row30316Orientation.signs (fun _ => false) box30316_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box30316_2_gram3_run box30316_2_gram3_left_eq box30316_2_gram3_right_eq box30316_2_gram4_checked box30316_2_gram7_checked

def box30316_2_gram1 : Tree 12 := .split 4 0xa952b498a2656152 9 10 (114061522909660) box30316_2_gram2 box30316_2_gram3
private theorem box30316_2_gram1_checked : box30316_2_gram1.checkToFrom row30316Orientation.signs (fun _ => false) box30316_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30316_2_gram1_run box30316_2_gram1_left_eq box30316_2_gram1_right_eq box30316_2_gram2_checked box30316_2_gram3_checked

private def box30316_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram0_right.bind (run row30316Orientation.signs 27 0x21a931a88194a29391a2a972a293a392321021a931a88194985391a2a97253a7a387879221a9759891a5a2958295a26591848293a983))).map Grid.toRows)
private def box30316_2_gram14_run0 : Option (Grid 12) := box30316_2_gram14_run0Rows.map Grid.ofRows
private theorem box30316_2_gram14_run0_eq : (box30316_2_gram0_right.bind (run row30316Orientation.signs 27 0x21a931a88194a29391a2a972a293a392321021a931a88194985391a2a97253a7a387879221a9759891a5a2958295a26591848293a983)) = box30316_2_gram14_run0 := by decide +kernel

private theorem box30316_2_gram14_run : box30316_2_gram0_right.bind (run row30316Orientation.signs 27 0x21a931a88194a29391a2a972a293a392321021a931a88194985391a2a97253a7a387879221a9759891a5a2958295a26591848293a983) = box30316_2_gram14_run0 :=
  box30316_2_gram14_run0_eq

private def box30316_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_2_gram14_run0 0 0 9 10 (88232287216138) false).map Grid.toRows)
private def box30316_2_gram14_left : Option (Grid 12) := box30316_2_gram14_leftRows.map Grid.ofRows
private theorem box30316_2_gram14_left_eq : splitChild? row30316Orientation.signs box30316_2_gram14_run0 0 0 9 10 (88232287216138) false = box30316_2_gram14_left := by decide +kernel

private def box30316_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_2_gram14_run0 0 0 9 10 (88232287216138) true).map Grid.toRows)
private def box30316_2_gram14_right : Option (Grid 12) := box30316_2_gram14_rightRows.map Grid.ofRows
private theorem box30316_2_gram14_right_eq : splitChild? row30316Orientation.signs box30316_2_gram14_run0 0 0 9 10 (88232287216138) true = box30316_2_gram14_right := by decide +kernel

private def box30316_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram14_left.bind (run row30316Orientation.signs 9 0x21a8a29792a521a5a295a19591a4819491a2))).map Grid.toRows)
private def box30316_2_gram15_run0 : Option (Grid 12) := box30316_2_gram15_run0Rows.map Grid.ofRows
private theorem box30316_2_gram15_run0_eq : (box30316_2_gram14_left.bind (run row30316Orientation.signs 9 0x21a8a29792a521a5a295a19591a4819491a2)) = box30316_2_gram15_run0 := by decide +kernel

private theorem box30316_2_gram15_run : box30316_2_gram14_left.bind (run row30316Orientation.signs 9 0x21a8a29792a521a5a295a19591a4819491a2) = box30316_2_gram15_run0 :=
  box30316_2_gram15_run0_eq

def box30316_2_gram15 : Tree 12 := .close 9 0x21a8a29792a521a5a295a19591a4819491a2
private theorem box30316_2_gram15_checked : box30316_2_gram15.checkToFrom row30316Orientation.signs (fun _ => false) box30316_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box30316_2_gram15_run (by decide +kernel)

private def box30316_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram14_right.bind (run row30316Orientation.signs 32 0x312032a931a82185a26581948593a983825365a291a2321053a921a931a893a792a5a26591a481948593a2938293a98365a291a2321021a9a398539893a798a4a293a3923210))).map Grid.toRows)
private def box30316_2_gram16_run0 : Option (Grid 12) := box30316_2_gram16_run0Rows.map Grid.ofRows
private theorem box30316_2_gram16_run0_eq : (box30316_2_gram14_right.bind (run row30316Orientation.signs 32 0x312032a931a82185a26581948593a983825365a291a2321053a921a931a893a792a5a26591a481948593a2938293a98365a291a2321021a9a398539893a798a4a293a3923210)) = box30316_2_gram16_run0 := by decide +kernel

private def box30316_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_2_gram16_run0.bind (run row30316Orientation.signs 3 0x312032a931a8))).map Grid.toRows)
private def box30316_2_gram16_run32 : Option (Grid 12) := box30316_2_gram16_run32Rows.map Grid.ofRows
private theorem box30316_2_gram16_run32_eq : (box30316_2_gram16_run0.bind (run row30316Orientation.signs 3 0x312032a931a8)) = box30316_2_gram16_run32 := by decide +kernel

private theorem box30316_2_gram16_run : box30316_2_gram14_right.bind (run row30316Orientation.signs 35 0x312032a931a82185a26581948593a983825365a291a2321053a921a931a893a792a5a26591a481948593a2938293a98365a291a2321021a9a398539893a798a4a293a3923210) = box30316_2_gram16_run32 :=
  run_from_eq row30316Orientation.signs 32 3 0x312032a931a82185a26581948593a983825365a291a2321053a921a931a893a792a5a26591a481948593a2938293a98365a291a2321021a9a398539893a798a4a293a3923210 box30316_2_gram16_run0_eq (box30316_2_gram16_run32_eq)

def box30316_2_gram16 : Tree 12 := .close 35 0x312032a931a82185a26581948593a983825365a291a2321053a921a931a893a792a5a26591a481948593a2938293a98365a291a2321021a9a398539893a798a4a293a3923210
private theorem box30316_2_gram16_checked : box30316_2_gram16.checkToFrom row30316Orientation.signs (fun _ => false) box30316_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box30316_2_gram16_run (by decide +kernel)

def box30316_2_gram14 : Tree 12 := .split 27 0x21a931a88194a29391a2a972a293a392321021a931a88194985391a2a97253a7a387879221a9759891a5a2958295a26591848293a983 9 10 (88232287216138) box30316_2_gram15 box30316_2_gram16
private theorem box30316_2_gram14_checked : box30316_2_gram14.checkToFrom row30316Orientation.signs (fun _ => false) box30316_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30316_2_gram14_run box30316_2_gram14_left_eq box30316_2_gram14_right_eq box30316_2_gram15_checked box30316_2_gram16_checked

def box30316_2_gram0 : Tree 12 := .split 9 0x65ba85a682a686b585a686b561a5ba6565a2 8 9 (110324860391599) box30316_2_gram1 box30316_2_gram14
private theorem box30316_2_gram0_checked : box30316_2_gram0.checkToFrom row30316Orientation.signs (fun _ => false) box30316_2_start = true :=
  Tree.checkToFrom_split_eq box30316_2_gram0_run box30316_2_gram0_left_eq box30316_2_gram0_right_eq box30316_2_gram1_checked box30316_2_gram14_checked

def box30316_2 : CoherenceTree 12 := .box box30316_2_gram0

theorem box30316_2_checked : box30316_2.withAngles row30316Pattern row30316Orientation.signs row30316Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30316Pattern) (s := row30316Orientation.signs) (cuts := row30316Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box30316_2_gram0)
    box30316_2_start_eq box30316_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
