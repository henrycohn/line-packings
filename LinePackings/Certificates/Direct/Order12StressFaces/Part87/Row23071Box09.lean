module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23071 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23071_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23071Pattern row23071Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box23071_9_start : Option (Grid 12) := box23071_9_startRows.map Grid.ofRows
private theorem box23071_9_start_eq : (some (angleStart row23071Pattern row23071Cuts (208590549928640, 208959985835573))) = box23071_9_start := by decide +kernel

private def box23071_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_start.bind (run row23071Orientation.signs 15 0x8051502121303210a064215364902130321064a9a5b7a587b2752153a062))).map Grid.toRows)
private def box23071_9_gram0_run0 : Option (Grid 12) := box23071_9_gram0_run0Rows.map Grid.ofRows
private theorem box23071_9_gram0_run0_eq : (box23071_9_start.bind (run row23071Orientation.signs 15 0x8051502121303210a064215364902130321064a9a5b7a587b2752153a062)) = box23071_9_gram0_run0 := by decide +kernel

private theorem box23071_9_gram0_run : box23071_9_start.bind (run row23071Orientation.signs 15 0x8051502121303210a064215364902130321064a9a5b7a587b2752153a062) = box23071_9_gram0_run0 :=
  box23071_9_gram0_run0_eq

private def box23071_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram0_run0 0 0 2 11 (97791840338740) false).map Grid.toRows)
private def box23071_9_gram0_left : Option (Grid 12) := box23071_9_gram0_leftRows.map Grid.ofRows
private theorem box23071_9_gram0_left_eq : splitChild? row23071Orientation.signs box23071_9_gram0_run0 0 0 2 11 (97791840338740) false = box23071_9_gram0_left := by decide +kernel

private def box23071_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram0_run0 0 0 2 11 (97791840338740) true).map Grid.toRows)
private def box23071_9_gram0_right : Option (Grid 12) := box23071_9_gram0_rightRows.map Grid.ofRows
private theorem box23071_9_gram0_right_eq : splitChild? row23071Orientation.signs box23071_9_gram0_run0 0 0 2 11 (97791840338740) true = box23071_9_gram0_right := by decide +kernel

private def box23071_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram0_left.bind (run row23071Orientation.signs 13 0xb1a57062a132502121303210a253215376a221303210a2532153))).map Grid.toRows)
private def box23071_9_gram1_run0 : Option (Grid 12) := box23071_9_gram1_run0Rows.map Grid.ofRows
private theorem box23071_9_gram1_run0_eq : (box23071_9_gram0_left.bind (run row23071Orientation.signs 13 0xb1a57062a132502121303210a253215376a221303210a2532153)) = box23071_9_gram1_run0 := by decide +kernel

private theorem box23071_9_gram1_run : box23071_9_gram0_left.bind (run row23071Orientation.signs 13 0xb1a57062a132502121303210a253215376a221303210a2532153) = box23071_9_gram1_run0 :=
  box23071_9_gram1_run0_eq

private def box23071_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram1_run0 0 0 0 7 (139468393281072) false).map Grid.toRows)
private def box23071_9_gram1_left : Option (Grid 12) := box23071_9_gram1_leftRows.map Grid.ofRows
private theorem box23071_9_gram1_left_eq : splitChild? row23071Orientation.signs box23071_9_gram1_run0 0 0 0 7 (139468393281072) false = box23071_9_gram1_left := by decide +kernel

private def box23071_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram1_run0 0 0 0 7 (139468393281072) true).map Grid.toRows)
private def box23071_9_gram1_right : Option (Grid 12) := box23071_9_gram1_rightRows.map Grid.ofRows
private theorem box23071_9_gram1_right_eq : splitChild? row23071Orientation.signs box23071_9_gram1_run0 0 0 0 7 (139468393281072) true = box23071_9_gram1_right := by decide +kernel

private def box23071_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram1_left.bind (run row23071Orientation.signs 2 0xb4877460))).map Grid.toRows)
private def box23071_9_gram2_run0 : Option (Grid 12) := box23071_9_gram2_run0Rows.map Grid.ofRows
private theorem box23071_9_gram2_run0_eq : (box23071_9_gram1_left.bind (run row23071Orientation.signs 2 0xb4877460)) = box23071_9_gram2_run0 := by decide +kernel

private theorem box23071_9_gram2_run : box23071_9_gram1_left.bind (run row23071Orientation.signs 2 0xb4877460) = box23071_9_gram2_run0 :=
  box23071_9_gram2_run0_eq

private def box23071_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram2_run0 0 0 2 11 (62737066220534) false).map Grid.toRows)
private def box23071_9_gram2_left : Option (Grid 12) := box23071_9_gram2_leftRows.map Grid.ofRows
private theorem box23071_9_gram2_left_eq : splitChild? row23071Orientation.signs box23071_9_gram2_run0 0 0 2 11 (62737066220534) false = box23071_9_gram2_left := by decide +kernel

private def box23071_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram2_run0 0 0 2 11 (62737066220534) true).map Grid.toRows)
private def box23071_9_gram2_right : Option (Grid 12) := box23071_9_gram2_rightRows.map Grid.ofRows
private theorem box23071_9_gram2_right_eq : splitChild? row23071Orientation.signs box23071_9_gram2_run0 0 0 2 11 (62737066220534) true = box23071_9_gram2_right := by decide +kernel

private def box23071_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram2_left.bind (run row23071Orientation.signs 1 0x65b2))).map Grid.toRows)
private def box23071_9_gram3_run0 : Option (Grid 12) := box23071_9_gram3_run0Rows.map Grid.ofRows
private theorem box23071_9_gram3_run0_eq : (box23071_9_gram2_left.bind (run row23071Orientation.signs 1 0x65b2)) = box23071_9_gram3_run0 := by decide +kernel

private theorem box23071_9_gram3_run : box23071_9_gram2_left.bind (run row23071Orientation.signs 1 0x65b2) = box23071_9_gram3_run0 :=
  box23071_9_gram3_run0_eq

def box23071_9_gram3 : Tree 12 := .close 1 0x65b2
private theorem box23071_9_gram3_checked : box23071_9_gram3.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box23071_9_gram3_run (by decide +kernel)

private def box23071_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram2_right.bind (run row23071Orientation.signs 32 0xa3b873b843b840a670a4a064b3a2a072b34143b8a2b740b7b4a7a2737351b34174a064a06490b3707130321073b821b7a0b740b7b4a7b187b37071302130321073b821b7b0a7b187b17570b4a06474a064a06490b3707130a0b740b7b4a7b0a770b4a06474a064a06490a0b740b7b4a7b0a770b4b064a06474a06490a0b740b7b4a770b4b064a06474a064a0a0b7b4a770b4b064a06474a06490a0b7b4a770a4a064607274a064a0a0b776a2a0724351a2b5738571855481a5b785b775b2b072b052))).map Grid.toRows)
private def box23071_9_gram4_run0 : Option (Grid 12) := box23071_9_gram4_run0Rows.map Grid.ofRows
private theorem box23071_9_gram4_run0_eq : (box23071_9_gram2_right.bind (run row23071Orientation.signs 32 0xa3b873b843b840a670a4a064b3a2a072b34143b8a2b740b7b4a7a2737351b34174a064a06490b3707130321073b821b7a0b740b7b4a7b187b37071302130321073b821b7b0a7b187b17570b4a06474a064a06490b3707130a0b740b7b4a7b0a770b4a06474a064a06490a0b740b7b4a7b0a770b4b064a06474a06490a0b740b7b4a770b4b064a06474a064a0a0b7b4a770b4b064a06474a06490a0b7b4a770a4a064607274a064a0a0b776a2a0724351a2b5738571855481a5b785b775b2b072b052)) = box23071_9_gram4_run0 := by decide +kernel

private def box23071_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram4_run0.bind (run row23071Orientation.signs 32 0xa3b873b843b840a670a4a064b3a2a072b34143b8a2b740b7b4a7a2737351b34174a064a06490b3707130321073b821b7a0b740b7b4a7b187b37071302130321073b821b7b0a7b187b17570b4a06474a064a06490b3707130a0b740b7b4a7b0a770b4a06474a064a06490a0b740b7b4a7b0a770b4b064a06474a06490a0b740b7b4a7))).map Grid.toRows)
private def box23071_9_gram4_run32 : Option (Grid 12) := box23071_9_gram4_run32Rows.map Grid.ofRows
private theorem box23071_9_gram4_run32_eq : (box23071_9_gram4_run0.bind (run row23071Orientation.signs 32 0xa3b873b843b840a670a4a064b3a2a072b34143b8a2b740b7b4a7a2737351b34174a064a06490b3707130321073b821b7a0b740b7b4a7b187b37071302130321073b821b7b0a7b187b17570b4a06474a064a06490b3707130a0b740b7b4a7b0a770b4a06474a064a06490a0b740b7b4a7b0a770b4b064a06474a06490a0b740b7b4a7)) = box23071_9_gram4_run32 := by decide +kernel

private def box23071_9_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram4_run32.bind (run row23071Orientation.signs 32 0xa3b873b843b840a670a4a064b3a2a072b34143b8a2b740b7b4a7a2737351b34174a064a06490b3707130321073b821b7a0b740b7b4a7b187b37071302130321073b8))).map Grid.toRows)
private def box23071_9_gram4_run64 : Option (Grid 12) := box23071_9_gram4_run64Rows.map Grid.ofRows
private theorem box23071_9_gram4_run64_eq : (box23071_9_gram4_run32.bind (run row23071Orientation.signs 32 0xa3b873b843b840a670a4a064b3a2a072b34143b8a2b740b7b4a7a2737351b34174a064a06490b3707130321073b821b7a0b740b7b4a7b187b37071302130321073b8)) = box23071_9_gram4_run64 := by decide +kernel

private def box23071_9_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram4_run64.bind (run row23071Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box23071_9_gram4_run96 : Option (Grid 12) := box23071_9_gram4_run96Rows.map Grid.ofRows
private theorem box23071_9_gram4_run96_eq : (box23071_9_gram4_run64.bind (run row23071Orientation.signs 1 0xa3b8)) = box23071_9_gram4_run96 := by decide +kernel

private theorem box23071_9_gram4_run : box23071_9_gram2_right.bind (run row23071Orientation.signs 97 0xa3b873b843b840a670a4a064b3a2a072b34143b8a2b740b7b4a7a2737351b34174a064a06490b3707130321073b821b7a0b740b7b4a7b187b37071302130321073b821b7b0a7b187b17570b4a06474a064a06490b3707130a0b740b7b4a7b0a770b4a06474a064a06490a0b740b7b4a7b0a770b4b064a06474a06490a0b740b7b4a770b4b064a06474a064a0a0b7b4a770b4b064a06474a06490a0b7b4a770a4a064607274a064a0a0b776a2a0724351a2b5738571855481a5b785b775b2b072b052) = box23071_9_gram4_run96 :=
  run_from_eq row23071Orientation.signs 32 65 0xa3b873b843b840a670a4a064b3a2a072b34143b8a2b740b7b4a7a2737351b34174a064a06490b3707130321073b821b7a0b740b7b4a7b187b37071302130321073b821b7b0a7b187b17570b4a06474a064a06490b3707130a0b740b7b4a7b0a770b4a06474a064a06490a0b740b7b4a7b0a770b4b064a06474a06490a0b740b7b4a770b4b064a06474a064a0a0b7b4a770b4b064a06474a06490a0b7b4a770a4a064607274a064a0a0b776a2a0724351a2b5738571855481a5b785b775b2b072b052 box23071_9_gram4_run0_eq (run_from_eq row23071Orientation.signs 32 33 0xa3b873b843b840a670a4a064b3a2a072b34143b8a2b740b7b4a7a2737351b34174a064a06490b3707130321073b821b7a0b740b7b4a7b187b37071302130321073b821b7b0a7b187b17570b4a06474a064a06490b3707130a0b740b7b4a7b0a770b4a06474a064a06490a0b740b7b4a7b0a770b4b064a06474a06490a0b740b7b4a7 box23071_9_gram4_run32_eq (run_from_eq row23071Orientation.signs 32 1 0xa3b873b843b840a670a4a064b3a2a072b34143b8a2b740b7b4a7a2737351b34174a064a06490b3707130321073b821b7a0b740b7b4a7b187b37071302130321073b8 box23071_9_gram4_run64_eq (box23071_9_gram4_run96_eq)))

private def box23071_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram4_run96 0 0 0 7 (119736969644470) false).map Grid.toRows)
private def box23071_9_gram4_left : Option (Grid 12) := box23071_9_gram4_leftRows.map Grid.ofRows
private theorem box23071_9_gram4_left_eq : splitChild? row23071Orientation.signs box23071_9_gram4_run96 0 0 0 7 (119736969644470) false = box23071_9_gram4_left := by decide +kernel

private def box23071_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram4_run96 0 0 0 7 (119736969644470) true).map Grid.toRows)
private def box23071_9_gram4_right : Option (Grid 12) := box23071_9_gram4_rightRows.map Grid.ofRows
private theorem box23071_9_gram4_right_eq : splitChild? row23071Orientation.signs box23071_9_gram4_run96 0 0 0 7 (119736969644470) true = box23071_9_gram4_right := by decide +kernel

private def box23071_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram4_left.bind (run row23071Orientation.signs 2 0xa7307310))).map Grid.toRows)
private def box23071_9_gram5_run0 : Option (Grid 12) := box23071_9_gram5_run0Rows.map Grid.ofRows
private theorem box23071_9_gram5_run0_eq : (box23071_9_gram4_left.bind (run row23071Orientation.signs 2 0xa7307310)) = box23071_9_gram5_run0 := by decide +kernel

private theorem box23071_9_gram5_run : box23071_9_gram4_left.bind (run row23071Orientation.signs 2 0xa7307310) = box23071_9_gram5_run0 :=
  box23071_9_gram5_run0_eq

def box23071_9_gram5 : Tree 12 := .close 2 0xa7307310
private theorem box23071_9_gram5_checked : box23071_9_gram5.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box23071_9_gram5_run (by decide +kernel)

private def box23071_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram4_right.bind (run row23071Orientation.signs 4 0xa043403143a04310))).map Grid.toRows)
private def box23071_9_gram6_run0 : Option (Grid 12) := box23071_9_gram6_run0Rows.map Grid.ofRows
private theorem box23071_9_gram6_run0_eq : (box23071_9_gram4_right.bind (run row23071Orientation.signs 4 0xa043403143a04310)) = box23071_9_gram6_run0 := by decide +kernel

private theorem box23071_9_gram6_run : box23071_9_gram4_right.bind (run row23071Orientation.signs 4 0xa043403143a04310) = box23071_9_gram6_run0 :=
  box23071_9_gram6_run0_eq

def box23071_9_gram6 : Tree 12 := .close 4 0xa043403143a04310
private theorem box23071_9_gram6_checked : box23071_9_gram6.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box23071_9_gram6_run (by decide +kernel)

def box23071_9_gram4 : Tree 12 := .split 97 0xa3b873b843b840a670a4a064b3a2a072b34143b8a2b740b7b4a7a2737351b34174a064a06490b3707130321073b821b7a0b740b7b4a7b187b37071302130321073b821b7b0a7b187b17570b4a06474a064a06490b3707130a0b740b7b4a7b0a770b4a06474a064a06490a0b740b7b4a7b0a770b4b064a06474a06490a0b740b7b4a770b4b064a06474a064a0a0b7b4a770b4b064a06474a06490a0b7b4a770a4a064607274a064a0a0b776a2a0724351a2b5738571855481a5b785b775b2b072b052 0 7 (119736969644470) box23071_9_gram5 box23071_9_gram6
private theorem box23071_9_gram4_checked : box23071_9_gram4.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box23071_9_gram4_run box23071_9_gram4_left_eq box23071_9_gram4_right_eq box23071_9_gram5_checked box23071_9_gram6_checked

def box23071_9_gram2 : Tree 12 := .split 2 0xb4877460 2 11 (62737066220534) box23071_9_gram3 box23071_9_gram4
private theorem box23071_9_gram2_checked : box23071_9_gram2.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box23071_9_gram2_run box23071_9_gram2_left_eq box23071_9_gram2_right_eq box23071_9_gram3_checked box23071_9_gram4_checked

private theorem box23071_9_gram7_run : box23071_9_gram1_right.bind (run row23071Orientation.signs 0 0x0) = box23071_9_gram1_right :=
  run_from_zero row23071Orientation.signs 0 box23071_9_gram1_right

private def box23071_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram1_right 0 0 2 11 (62737066220534) false).map Grid.toRows)
private def box23071_9_gram7_left : Option (Grid 12) := box23071_9_gram7_leftRows.map Grid.ofRows
private theorem box23071_9_gram7_left_eq : splitChild? row23071Orientation.signs box23071_9_gram1_right 0 0 2 11 (62737066220534) false = box23071_9_gram7_left := by decide +kernel

private def box23071_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram1_right 0 0 2 11 (62737066220534) true).map Grid.toRows)
private def box23071_9_gram7_right : Option (Grid 12) := box23071_9_gram7_rightRows.map Grid.ofRows
private theorem box23071_9_gram7_right_eq : splitChild? row23071Orientation.signs box23071_9_gram1_right 0 0 2 11 (62737066220534) true = box23071_9_gram7_right := by decide +kernel

private def box23071_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram7_left.bind (run row23071Orientation.signs 1 0x65b2))).map Grid.toRows)
private def box23071_9_gram8_run0 : Option (Grid 12) := box23071_9_gram8_run0Rows.map Grid.ofRows
private theorem box23071_9_gram8_run0_eq : (box23071_9_gram7_left.bind (run row23071Orientation.signs 1 0x65b2)) = box23071_9_gram8_run0 := by decide +kernel

private theorem box23071_9_gram8_run : box23071_9_gram7_left.bind (run row23071Orientation.signs 1 0x65b2) = box23071_9_gram8_run0 :=
  box23071_9_gram8_run0_eq

def box23071_9_gram8 : Tree 12 := .close 1 0x65b2
private theorem box23071_9_gram8_checked : box23071_9_gram8.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box23071_9_gram8_run (by decide +kernel)

private def box23071_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram7_right.bind (run row23071Orientation.signs 5 0x738575b265b2b072b052))).map Grid.toRows)
private def box23071_9_gram9_run0 : Option (Grid 12) := box23071_9_gram9_run0Rows.map Grid.ofRows
private theorem box23071_9_gram9_run0_eq : (box23071_9_gram7_right.bind (run row23071Orientation.signs 5 0x738575b265b2b072b052)) = box23071_9_gram9_run0 := by decide +kernel

private theorem box23071_9_gram9_run : box23071_9_gram7_right.bind (run row23071Orientation.signs 5 0x738575b265b2b072b052) = box23071_9_gram9_run0 :=
  box23071_9_gram9_run0_eq

private def box23071_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram9_run0 0 0 0 7 (174214189558322) false).map Grid.toRows)
private def box23071_9_gram9_left : Option (Grid 12) := box23071_9_gram9_leftRows.map Grid.ofRows
private theorem box23071_9_gram9_left_eq : splitChild? row23071Orientation.signs box23071_9_gram9_run0 0 0 0 7 (174214189558322) false = box23071_9_gram9_left := by decide +kernel

private def box23071_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram9_run0 0 0 0 7 (174214189558322) true).map Grid.toRows)
private def box23071_9_gram9_right : Option (Grid 12) := box23071_9_gram9_rightRows.map Grid.ofRows
private theorem box23071_9_gram9_right_eq : splitChild? row23071Orientation.signs box23071_9_gram9_run0 0 0 0 7 (174214189558322) true = box23071_9_gram9_right := by decide +kernel

private def box23071_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram9_left.bind (run row23071Orientation.signs 21 0xa164a6b2a1b261b2b1a2b1526152a13221303210b2a882a7a287218582b782a782baa2b7a27373b8b370))).map Grid.toRows)
private def box23071_9_gram10_run0 : Option (Grid 12) := box23071_9_gram10_run0Rows.map Grid.ofRows
private theorem box23071_9_gram10_run0_eq : (box23071_9_gram9_left.bind (run row23071Orientation.signs 21 0xa164a6b2a1b261b2b1a2b1526152a13221303210b2a882a7a287218582b782a782baa2b7a27373b8b370)) = box23071_9_gram10_run0 := by decide +kernel

private theorem box23071_9_gram10_run : box23071_9_gram9_left.bind (run row23071Orientation.signs 21 0xa164a6b2a1b261b2b1a2b1526152a13221303210b2a882a7a287218582b782a782baa2b7a27373b8b370) = box23071_9_gram10_run0 :=
  box23071_9_gram10_run0_eq

def box23071_9_gram10 : Tree 12 := .close 21 0xa164a6b2a1b261b2b1a2b1526152a13221303210b2a882a7a287218582b782a782baa2b7a27373b8b370
private theorem box23071_9_gram10_checked : box23071_9_gram10.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box23071_9_gram10_run (by decide +kernel)

private def box23071_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram9_right.bind (run row23071Orientation.signs 32 0xb4a2b46242b1b4a02130b1203210b2a8a0b782a7a287b087a08742a62185b17571b27082807221303210a2b782b721b782a7a2877185b17571b26490823081302130b1207120321080b782a7b08721b5a253b052605250212130b120321080baa0b7a08721b5b17550b2b072713073207120))).map Grid.toRows)
private def box23071_9_gram11_run0 : Option (Grid 12) := box23071_9_gram11_run0Rows.map Grid.ofRows
private theorem box23071_9_gram11_run0_eq : (box23071_9_gram9_right.bind (run row23071Orientation.signs 32 0xb4a2b46242b1b4a02130b1203210b2a8a0b782a7a287b087a08742a62185b17571b27082807221303210a2b782b721b782a7a2877185b17571b26490823081302130b1207120321080b782a7b08721b5a253b052605250212130b120321080baa0b7a08721b5b17550b2b072713073207120)) = box23071_9_gram11_run0 := by decide +kernel

private def box23071_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram11_run0.bind (run row23071Orientation.signs 25 0xb4a2b46242b1b4a02130b1203210b2a8a0b782a7a287b087a08742a62185b17571b27082807221303210a2b782b721b782a7))).map Grid.toRows)
private def box23071_9_gram11_run32 : Option (Grid 12) := box23071_9_gram11_run32Rows.map Grid.ofRows
private theorem box23071_9_gram11_run32_eq : (box23071_9_gram11_run0.bind (run row23071Orientation.signs 25 0xb4a2b46242b1b4a02130b1203210b2a8a0b782a7a287b087a08742a62185b17571b27082807221303210a2b782b721b782a7)) = box23071_9_gram11_run32 := by decide +kernel

private theorem box23071_9_gram11_run : box23071_9_gram9_right.bind (run row23071Orientation.signs 57 0xb4a2b46242b1b4a02130b1203210b2a8a0b782a7a287b087a08742a62185b17571b27082807221303210a2b782b721b782a7a2877185b17571b26490823081302130b1207120321080b782a7b08721b5a253b052605250212130b120321080baa0b7a08721b5b17550b2b072713073207120) = box23071_9_gram11_run32 :=
  run_from_eq row23071Orientation.signs 32 25 0xb4a2b46242b1b4a02130b1203210b2a8a0b782a7a287b087a08742a62185b17571b27082807221303210a2b782b721b782a7a2877185b17571b26490823081302130b1207120321080b782a7b08721b5a253b052605250212130b120321080baa0b7a08721b5b17550b2b072713073207120 box23071_9_gram11_run0_eq (box23071_9_gram11_run32_eq)

def box23071_9_gram11 : Tree 12 := .close 57 0xb4a2b46242b1b4a02130b1203210b2a8a0b782a7a287b087a08742a62185b17571b27082807221303210a2b782b721b782a7a2877185b17571b26490823081302130b1207120321080b782a7b08721b5a253b052605250212130b120321080baa0b7a08721b5b17550b2b072713073207120
private theorem box23071_9_gram11_checked : box23071_9_gram11.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box23071_9_gram11_run (by decide +kernel)

def box23071_9_gram9 : Tree 12 := .split 5 0x738575b265b2b072b052 0 7 (174214189558322) box23071_9_gram10 box23071_9_gram11
private theorem box23071_9_gram9_checked : box23071_9_gram9.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box23071_9_gram9_run box23071_9_gram9_left_eq box23071_9_gram9_right_eq box23071_9_gram10_checked box23071_9_gram11_checked

def box23071_9_gram7 : Tree 12 := .split 0 0x0 2 11 (62737066220534) box23071_9_gram8 box23071_9_gram9
private theorem box23071_9_gram7_checked : box23071_9_gram7.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box23071_9_gram7_run box23071_9_gram7_left_eq box23071_9_gram7_right_eq box23071_9_gram8_checked box23071_9_gram9_checked

def box23071_9_gram1 : Tree 12 := .split 13 0xb1a57062a132502121303210a253215376a221303210a2532153 0 7 (139468393281072) box23071_9_gram2 box23071_9_gram7
private theorem box23071_9_gram1_checked : box23071_9_gram1.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box23071_9_gram1_run box23071_9_gram1_left_eq box23071_9_gram1_right_eq box23071_9_gram2_checked box23071_9_gram7_checked

private def box23071_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram0_right.bind (run row23071Orientation.signs 21 0x5021213032102153213032102153b05221303210215321303210215376a221303210a2b5215321303210))).map Grid.toRows)
private def box23071_9_gram12_run0 : Option (Grid 12) := box23071_9_gram12_run0Rows.map Grid.ofRows
private theorem box23071_9_gram12_run0_eq : (box23071_9_gram0_right.bind (run row23071Orientation.signs 21 0x5021213032102153213032102153b05221303210215321303210215376a221303210a2b5215321303210)) = box23071_9_gram12_run0 := by decide +kernel

private theorem box23071_9_gram12_run : box23071_9_gram0_right.bind (run row23071Orientation.signs 21 0x5021213032102153213032102153b05221303210215321303210215376a221303210a2b5215321303210) = box23071_9_gram12_run0 :=
  box23071_9_gram12_run0_eq

private def box23071_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram12_run0 0 0 0 7 (140446269605234) false).map Grid.toRows)
private def box23071_9_gram12_left : Option (Grid 12) := box23071_9_gram12_leftRows.map Grid.ofRows
private theorem box23071_9_gram12_left_eq : splitChild? row23071Orientation.signs box23071_9_gram12_run0 0 0 0 7 (140446269605234) false = box23071_9_gram12_left := by decide +kernel

private def box23071_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram12_run0 0 0 0 7 (140446269605234) true).map Grid.toRows)
private def box23071_9_gram12_right : Option (Grid 12) := box23071_9_gram12_rightRows.map Grid.ofRows
private theorem box23071_9_gram12_right_eq : splitChild? row23071Orientation.signs box23071_9_gram12_run0 0 0 0 7 (140446269605234) true = box23071_9_gram12_right := by decide +kernel

private def box23071_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram12_left.bind (run row23071Orientation.signs 10 0xa69464a0a690a960a940a0b770a4b072a0727460))).map Grid.toRows)
private def box23071_9_gram13_run0 : Option (Grid 12) := box23071_9_gram13_run0Rows.map Grid.ofRows
private theorem box23071_9_gram13_run0_eq : (box23071_9_gram12_left.bind (run row23071Orientation.signs 10 0xa69464a0a690a960a940a0b770a4b072a0727460)) = box23071_9_gram13_run0 := by decide +kernel

private theorem box23071_9_gram13_run : box23071_9_gram12_left.bind (run row23071Orientation.signs 10 0xa69464a0a690a960a940a0b770a4b072a0727460) = box23071_9_gram13_run0 :=
  box23071_9_gram13_run0_eq

def box23071_9_gram13 : Tree 12 := .close 10 0xa69464a0a690a960a940a0b770a4b072a0727460
private theorem box23071_9_gram13_checked : box23071_9_gram13.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box23071_9_gram13_run (by decide +kernel)

private theorem box23071_9_gram14_run : box23071_9_gram12_right.bind (run row23071Orientation.signs 0 0x0) = box23071_9_gram12_right :=
  run_from_zero row23071Orientation.signs 0 box23071_9_gram12_right

private def box23071_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram12_right 0 0 2 11 (132846614456946) false).map Grid.toRows)
private def box23071_9_gram14_left : Option (Grid 12) := box23071_9_gram14_leftRows.map Grid.ofRows
private theorem box23071_9_gram14_left_eq : splitChild? row23071Orientation.signs box23071_9_gram12_right 0 0 2 11 (132846614456946) false = box23071_9_gram14_left := by decide +kernel

private def box23071_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram12_right 0 0 2 11 (132846614456946) true).map Grid.toRows)
private def box23071_9_gram14_right : Option (Grid 12) := box23071_9_gram14_rightRows.map Grid.ofRows
private theorem box23071_9_gram14_right_eq : splitChild? row23071Orientation.signs box23071_9_gram12_right 0 0 2 11 (132846614456946) true = box23071_9_gram14_right := by decide +kernel

private def box23071_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram14_left.bind (run row23071Orientation.signs 3 0x6490605265b2))).map Grid.toRows)
private def box23071_9_gram15_run0 : Option (Grid 12) := box23071_9_gram15_run0Rows.map Grid.ofRows
private theorem box23071_9_gram15_run0_eq : (box23071_9_gram14_left.bind (run row23071Orientation.signs 3 0x6490605265b2)) = box23071_9_gram15_run0 := by decide +kernel

private theorem box23071_9_gram15_run : box23071_9_gram14_left.bind (run row23071Orientation.signs 3 0x6490605265b2) = box23071_9_gram15_run0 :=
  box23071_9_gram15_run0_eq

private def box23071_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram15_run0 0 0 0 7 (174703127720403) false).map Grid.toRows)
private def box23071_9_gram15_left : Option (Grid 12) := box23071_9_gram15_leftRows.map Grid.ofRows
private theorem box23071_9_gram15_left_eq : splitChild? row23071Orientation.signs box23071_9_gram15_run0 0 0 0 7 (174703127720403) false = box23071_9_gram15_left := by decide +kernel

private def box23071_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram15_run0 0 0 0 7 (174703127720403) true).map Grid.toRows)
private def box23071_9_gram15_right : Option (Grid 12) := box23071_9_gram15_rightRows.map Grid.ofRows
private theorem box23071_9_gram15_right_eq : splitChild? row23071Orientation.signs box23071_9_gram15_run0 0 0 0 7 (174703127720403) true = box23071_9_gram15_right := by decide +kernel

private def box23071_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram15_left.bind (run row23071Orientation.signs 1 0xa087))).map Grid.toRows)
private def box23071_9_gram16_run0 : Option (Grid 12) := box23071_9_gram16_run0Rows.map Grid.ofRows
private theorem box23071_9_gram16_run0_eq : (box23071_9_gram15_left.bind (run row23071Orientation.signs 1 0xa087)) = box23071_9_gram16_run0 := by decide +kernel

private theorem box23071_9_gram16_run : box23071_9_gram15_left.bind (run row23071Orientation.signs 1 0xa087) = box23071_9_gram16_run0 :=
  box23071_9_gram16_run0_eq

private def box23071_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram16_run0 0 0 2 11 (115319227397843) false).map Grid.toRows)
private def box23071_9_gram16_left : Option (Grid 12) := box23071_9_gram16_leftRows.map Grid.ofRows
private theorem box23071_9_gram16_left_eq : splitChild? row23071Orientation.signs box23071_9_gram16_run0 0 0 2 11 (115319227397843) false = box23071_9_gram16_left := by decide +kernel

private def box23071_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram16_run0 0 0 2 11 (115319227397843) true).map Grid.toRows)
private def box23071_9_gram16_right : Option (Grid 12) := box23071_9_gram16_rightRows.map Grid.ofRows
private theorem box23071_9_gram16_right_eq : splitChild? row23071Orientation.signs box23071_9_gram16_run0 0 0 2 11 (115319227397843) true = box23071_9_gram16_right := by decide +kernel

private def box23071_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram16_left.bind (run row23071Orientation.signs 23 0x4321431042a640a6a6b243a2a382a0726072428132a0649082baa2b742a6a2b5a06476b26052a5b776b575b265b2))).map Grid.toRows)
private def box23071_9_gram17_run0 : Option (Grid 12) := box23071_9_gram17_run0Rows.map Grid.ofRows
private theorem box23071_9_gram17_run0_eq : (box23071_9_gram16_left.bind (run row23071Orientation.signs 23 0x4321431042a640a6a6b243a2a382a0726072428132a0649082baa2b742a6a2b5a06476b26052a5b776b575b265b2)) = box23071_9_gram17_run0 := by decide +kernel

private theorem box23071_9_gram17_run : box23071_9_gram16_left.bind (run row23071Orientation.signs 23 0x4321431042a640a6a6b243a2a382a0726072428132a0649082baa2b742a6a2b5a06476b26052a5b776b575b265b2) = box23071_9_gram17_run0 :=
  box23071_9_gram17_run0_eq

def box23071_9_gram17 : Tree 12 := .close 23 0x4321431042a640a6a6b243a2a382a0726072428132a0649082baa2b742a6a2b5a06476b26052a5b776b575b265b2
private theorem box23071_9_gram17_checked : box23071_9_gram17.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box23071_9_gram17_run (by decide +kernel)

private def box23071_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram16_right.bind (run row23071Orientation.signs 11 0xa09490646052a9b064b0b4a0b960a0b765b2b072b052))).map Grid.toRows)
private def box23071_9_gram18_run0 : Option (Grid 12) := box23071_9_gram18_run0Rows.map Grid.ofRows
private theorem box23071_9_gram18_run0_eq : (box23071_9_gram16_right.bind (run row23071Orientation.signs 11 0xa09490646052a9b064b0b4a0b960a0b765b2b072b052)) = box23071_9_gram18_run0 := by decide +kernel

private theorem box23071_9_gram18_run : box23071_9_gram16_right.bind (run row23071Orientation.signs 11 0xa09490646052a9b064b0b4a0b960a0b765b2b072b052) = box23071_9_gram18_run0 :=
  box23071_9_gram18_run0_eq

def box23071_9_gram18 : Tree 12 := .close 11 0xa09490646052a9b064b0b4a0b960a0b765b2b072b052
private theorem box23071_9_gram18_checked : box23071_9_gram18.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box23071_9_gram18_run (by decide +kernel)

def box23071_9_gram16 : Tree 12 := .split 1 0xa087 2 11 (115319227397843) box23071_9_gram17 box23071_9_gram18
private theorem box23071_9_gram16_checked : box23071_9_gram16.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box23071_9_gram16_run box23071_9_gram16_left_eq box23071_9_gram16_right_eq box23071_9_gram17_checked box23071_9_gram18_checked

private def box23071_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram15_right.bind (run row23071Orientation.signs 2 0xa0877120))).map Grid.toRows)
private def box23071_9_gram19_run0 : Option (Grid 12) := box23071_9_gram19_run0Rows.map Grid.ofRows
private theorem box23071_9_gram19_run0_eq : (box23071_9_gram15_right.bind (run row23071Orientation.signs 2 0xa0877120)) = box23071_9_gram19_run0 := by decide +kernel

private theorem box23071_9_gram19_run : box23071_9_gram15_right.bind (run row23071Orientation.signs 2 0xa0877120) = box23071_9_gram19_run0 :=
  box23071_9_gram19_run0_eq

private def box23071_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram19_run0 0 0 2 11 (115319227397843) false).map Grid.toRows)
private def box23071_9_gram19_left : Option (Grid 12) := box23071_9_gram19_leftRows.map Grid.ofRows
private theorem box23071_9_gram19_left_eq : splitChild? row23071Orientation.signs box23071_9_gram19_run0 0 0 2 11 (115319227397843) false = box23071_9_gram19_left := by decide +kernel

private def box23071_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_9_gram19_run0 0 0 2 11 (115319227397843) true).map Grid.toRows)
private def box23071_9_gram19_right : Option (Grid 12) := box23071_9_gram19_rightRows.map Grid.ofRows
private theorem box23071_9_gram19_right_eq : splitChild? row23071Orientation.signs box23071_9_gram19_run0 0 0 2 11 (115319227397843) true = box23071_9_gram19_right := by decide +kernel

private def box23071_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram19_left.bind (run row23071Orientation.signs 26 0x82412130321082b742a621a66184a164a6b261b2a1324281649082ba86b7a2b742a6a2b576b261526052a5b776b5b17575b265b2))).map Grid.toRows)
private def box23071_9_gram20_run0 : Option (Grid 12) := box23071_9_gram20_run0Rows.map Grid.ofRows
private theorem box23071_9_gram20_run0_eq : (box23071_9_gram19_left.bind (run row23071Orientation.signs 26 0x82412130321082b742a621a66184a164a6b261b2a1324281649082ba86b7a2b742a6a2b576b261526052a5b776b5b17575b265b2)) = box23071_9_gram20_run0 := by decide +kernel

private theorem box23071_9_gram20_run : box23071_9_gram19_left.bind (run row23071Orientation.signs 26 0x82412130321082b742a621a66184a164a6b261b2a1324281649082ba86b7a2b742a6a2b576b261526052a5b776b5b17575b265b2) = box23071_9_gram20_run0 :=
  box23071_9_gram20_run0_eq

def box23071_9_gram20 : Tree 12 := .close 26 0x82412130321082b742a621a66184a164a6b261b2a1324281649082ba86b7a2b742a6a2b576b261526052a5b776b5b17575b265b2
private theorem box23071_9_gram20_checked : box23071_9_gram20.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box23071_9_gram20_run (by decide +kernel)

private def box23071_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram19_right.bind (run row23071Orientation.signs 32 0x421040b7b4a7b0a7a08774b642b621b642a6b476b076b4756475b17571a461a47564a164b064a064706476547652753254814281406132a0649074607160213084ba74ba54ba81ba73b8b1a885b7b4a7a187a087b175617571a461a4a164a0642153b3527642753280324281406132a06490b46074607160213084ba74ba81ba73b8b1a8b4a7a187a08742a6b175617561a4a1647164a064b3527642a13280324281406132a06490b46074607160213084ba74bab4a7a08742a6617571a461a4a164a064a3827642a13280324281406132a06490b46074607160213084bab4a7a087617561a47164a0642153a38261526052a1328032502132a07160213074ba74b8a0876175215380a2a382803232a0b4607460716071ba42a6b1a56184a164a0646490a13086b761a4a064a382a18276526152605282b7a2b576b265b2b072b052))).map Grid.toRows)
private def box23071_9_gram21_run0 : Option (Grid 12) := box23071_9_gram21_run0Rows.map Grid.ofRows
private theorem box23071_9_gram21_run0_eq : (box23071_9_gram19_right.bind (run row23071Orientation.signs 32 0x421040b7b4a7b0a7a08774b642b621b642a6b476b076b4756475b17571a461a47564a164b064a064706476547652753254814281406132a0649074607160213084ba74ba54ba81ba73b8b1a885b7b4a7a187a087b175617571a461a4a164a0642153b3527642753280324281406132a06490b46074607160213084ba74ba81ba73b8b1a8b4a7a187a08742a6b175617561a4a1647164a064b3527642a13280324281406132a06490b46074607160213084ba74bab4a7a08742a6617571a461a4a164a064a3827642a13280324281406132a06490b46074607160213084bab4a7a087617561a47164a0642153a38261526052a1328032502132a07160213074ba74b8a0876175215380a2a382803232a0b4607460716071ba42a6b1a56184a164a0646490a13086b761a4a064a382a18276526152605282b7a2b576b265b2b072b052)) = box23071_9_gram21_run0 := by decide +kernel

private def box23071_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram21_run0.bind (run row23071Orientation.signs 32 0x421040b7b4a7b0a7a08774b642b621b642a6b476b076b4756475b17571a461a47564a164b064a064706476547652753254814281406132a0649074607160213084ba74ba54ba81ba73b8b1a885b7b4a7a187a087b175617571a461a4a164a0642153b3527642753280324281406132a06490b46074607160213084ba74ba81ba73b8b1a8b4a7a187a08742a6b175617561a4a1647164a064b3527642a13280324281406132a06490b46074607160213084ba74bab4a7a08742a6617571a461a4a164a064a3827642a13280324281406132a06490b46074607160213084bab4a7a087617561a47164a0642153a38261526052a1328032502132a07160213074ba74b8))).map Grid.toRows)
private def box23071_9_gram21_run32 : Option (Grid 12) := box23071_9_gram21_run32Rows.map Grid.ofRows
private theorem box23071_9_gram21_run32_eq : (box23071_9_gram21_run0.bind (run row23071Orientation.signs 32 0x421040b7b4a7b0a7a08774b642b621b642a6b476b076b4756475b17571a461a47564a164b064a064706476547652753254814281406132a0649074607160213084ba74ba54ba81ba73b8b1a885b7b4a7a187a087b175617571a461a4a164a0642153b3527642753280324281406132a06490b46074607160213084ba74ba81ba73b8b1a8b4a7a187a08742a6b175617561a4a1647164a064b3527642a13280324281406132a06490b46074607160213084ba74bab4a7a08742a6617571a461a4a164a064a3827642a13280324281406132a06490b46074607160213084bab4a7a087617561a47164a0642153a38261526052a1328032502132a07160213074ba74b8)) = box23071_9_gram21_run32 := by decide +kernel

private def box23071_9_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram21_run32.bind (run row23071Orientation.signs 32 0x421040b7b4a7b0a7a08774b642b621b642a6b476b076b4756475b17571a461a47564a164b064a064706476547652753254814281406132a0649074607160213084ba74ba54ba81ba73b8b1a885b7b4a7a187a087b175617571a461a4a164a0642153b3527642753280324281406132a06490b46074607160213084ba74ba81ba73b8b1a8b4a7a187a08742a6b175617561a4a1647164a064b3527642a13280324281406132a06490b46074607160213084ba74bab4a7a08742a6617571a461a4a164))).map Grid.toRows)
private def box23071_9_gram21_run64 : Option (Grid 12) := box23071_9_gram21_run64Rows.map Grid.ofRows
private theorem box23071_9_gram21_run64_eq : (box23071_9_gram21_run32.bind (run row23071Orientation.signs 32 0x421040b7b4a7b0a7a08774b642b621b642a6b476b076b4756475b17571a461a47564a164b064a064706476547652753254814281406132a0649074607160213084ba74ba54ba81ba73b8b1a885b7b4a7a187a087b175617571a461a4a164a0642153b3527642753280324281406132a06490b46074607160213084ba74ba81ba73b8b1a8b4a7a187a08742a6b175617561a4a1647164a064b3527642a13280324281406132a06490b46074607160213084ba74bab4a7a08742a6617571a461a4a164)) = box23071_9_gram21_run64 := by decide +kernel

private def box23071_9_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram21_run64.bind (run row23071Orientation.signs 32 0x421040b7b4a7b0a7a08774b642b621b642a6b476b076b4756475b17571a461a47564a164b064a064706476547652753254814281406132a0649074607160213084ba74ba54ba81ba73b8b1a885b7b4a7a187a087b175617571a461a4a164a0642153b3527642753280324281406132a06490b46074607160213084ba74ba81ba73b8))).map Grid.toRows)
private def box23071_9_gram21_run96 : Option (Grid 12) := box23071_9_gram21_run96Rows.map Grid.ofRows
private theorem box23071_9_gram21_run96_eq : (box23071_9_gram21_run64.bind (run row23071Orientation.signs 32 0x421040b7b4a7b0a7a08774b642b621b642a6b476b076b4756475b17571a461a47564a164b064a064706476547652753254814281406132a0649074607160213084ba74ba54ba81ba73b8b1a885b7b4a7a187a087b175617571a461a4a164a0642153b3527642753280324281406132a06490b46074607160213084ba74ba81ba73b8)) = box23071_9_gram21_run96 := by decide +kernel

private def box23071_9_gram21_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram21_run96.bind (run row23071Orientation.signs 32 0x421040b7b4a7b0a7a08774b642b621b642a6b476b076b4756475b17571a461a47564a164b064a064706476547652753254814281406132a0649074607160213084ba))).map Grid.toRows)
private def box23071_9_gram21_run128 : Option (Grid 12) := box23071_9_gram21_run128Rows.map Grid.ofRows
private theorem box23071_9_gram21_run128_eq : (box23071_9_gram21_run96.bind (run row23071Orientation.signs 32 0x421040b7b4a7b0a7a08774b642b621b642a6b476b076b4756475b17571a461a47564a164b064a064706476547652753254814281406132a0649074607160213084ba)) = box23071_9_gram21_run128 := by decide +kernel

private def box23071_9_gram21_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram21_run128.bind (run row23071Orientation.signs 1 0x4210))).map Grid.toRows)
private def box23071_9_gram21_run160 : Option (Grid 12) := box23071_9_gram21_run160Rows.map Grid.ofRows
private theorem box23071_9_gram21_run160_eq : (box23071_9_gram21_run128.bind (run row23071Orientation.signs 1 0x4210)) = box23071_9_gram21_run160 := by decide +kernel

private theorem box23071_9_gram21_run : box23071_9_gram19_right.bind (run row23071Orientation.signs 161 0x421040b7b4a7b0a7a08774b642b621b642a6b476b076b4756475b17571a461a47564a164b064a064706476547652753254814281406132a0649074607160213084ba74ba54ba81ba73b8b1a885b7b4a7a187a087b175617571a461a4a164a0642153b3527642753280324281406132a06490b46074607160213084ba74ba81ba73b8b1a8b4a7a187a08742a6b175617561a4a1647164a064b3527642a13280324281406132a06490b46074607160213084ba74bab4a7a08742a6617571a461a4a164a064a3827642a13280324281406132a06490b46074607160213084bab4a7a087617561a47164a0642153a38261526052a1328032502132a07160213074ba74b8a0876175215380a2a382803232a0b4607460716071ba42a6b1a56184a164a0646490a13086b761a4a064a382a18276526152605282b7a2b576b265b2b072b052) = box23071_9_gram21_run160 :=
  run_from_eq row23071Orientation.signs 32 129 0x421040b7b4a7b0a7a08774b642b621b642a6b476b076b4756475b17571a461a47564a164b064a064706476547652753254814281406132a0649074607160213084ba74ba54ba81ba73b8b1a885b7b4a7a187a087b175617571a461a4a164a0642153b3527642753280324281406132a06490b46074607160213084ba74ba81ba73b8b1a8b4a7a187a08742a6b175617561a4a1647164a064b3527642a13280324281406132a06490b46074607160213084ba74bab4a7a08742a6617571a461a4a164a064a3827642a13280324281406132a06490b46074607160213084bab4a7a087617561a47164a0642153a38261526052a1328032502132a07160213074ba74b8a0876175215380a2a382803232a0b4607460716071ba42a6b1a56184a164a0646490a13086b761a4a064a382a18276526152605282b7a2b576b265b2b072b052 box23071_9_gram21_run0_eq (run_from_eq row23071Orientation.signs 32 97 0x421040b7b4a7b0a7a08774b642b621b642a6b476b076b4756475b17571a461a47564a164b064a064706476547652753254814281406132a0649074607160213084ba74ba54ba81ba73b8b1a885b7b4a7a187a087b175617571a461a4a164a0642153b3527642753280324281406132a06490b46074607160213084ba74ba81ba73b8b1a8b4a7a187a08742a6b175617561a4a1647164a064b3527642a13280324281406132a06490b46074607160213084ba74bab4a7a08742a6617571a461a4a164a064a3827642a13280324281406132a06490b46074607160213084bab4a7a087617561a47164a0642153a38261526052a1328032502132a07160213074ba74b8 box23071_9_gram21_run32_eq (run_from_eq row23071Orientation.signs 32 65 0x421040b7b4a7b0a7a08774b642b621b642a6b476b076b4756475b17571a461a47564a164b064a064706476547652753254814281406132a0649074607160213084ba74ba54ba81ba73b8b1a885b7b4a7a187a087b175617571a461a4a164a0642153b3527642753280324281406132a06490b46074607160213084ba74ba81ba73b8b1a8b4a7a187a08742a6b175617561a4a1647164a064b3527642a13280324281406132a06490b46074607160213084ba74bab4a7a08742a6617571a461a4a164 box23071_9_gram21_run64_eq (run_from_eq row23071Orientation.signs 32 33 0x421040b7b4a7b0a7a08774b642b621b642a6b476b076b4756475b17571a461a47564a164b064a064706476547652753254814281406132a0649074607160213084ba74ba54ba81ba73b8b1a885b7b4a7a187a087b175617571a461a4a164a0642153b3527642753280324281406132a06490b46074607160213084ba74ba81ba73b8 box23071_9_gram21_run96_eq (run_from_eq row23071Orientation.signs 32 1 0x421040b7b4a7b0a7a08774b642b621b642a6b476b076b4756475b17571a461a47564a164b064a064706476547652753254814281406132a0649074607160213084ba box23071_9_gram21_run128_eq (box23071_9_gram21_run160_eq)))))

def box23071_9_gram21 : Tree 12 := .close 161 0x421040b7b4a7b0a7a08774b642b621b642a6b476b076b4756475b17571a461a47564a164b064a064706476547652753254814281406132a0649074607160213084ba74ba54ba81ba73b8b1a885b7b4a7a187a087b175617571a461a4a164a0642153b3527642753280324281406132a06490b46074607160213084ba74ba81ba73b8b1a8b4a7a187a08742a6b175617561a4a1647164a064b3527642a13280324281406132a06490b46074607160213084ba74bab4a7a08742a6617571a461a4a164a064a3827642a13280324281406132a06490b46074607160213084bab4a7a087617561a47164a0642153a38261526052a1328032502132a07160213074ba74b8a0876175215380a2a382803232a0b4607460716071ba42a6b1a56184a164a0646490a13086b761a4a064a382a18276526152605282b7a2b576b265b2b072b052
private theorem box23071_9_gram21_checked : box23071_9_gram21.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box23071_9_gram21_run (by decide +kernel)

def box23071_9_gram19 : Tree 12 := .split 2 0xa0877120 2 11 (115319227397843) box23071_9_gram20 box23071_9_gram21
private theorem box23071_9_gram19_checked : box23071_9_gram19.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box23071_9_gram19_run box23071_9_gram19_left_eq box23071_9_gram19_right_eq box23071_9_gram20_checked box23071_9_gram21_checked

def box23071_9_gram15 : Tree 12 := .split 3 0x6490605265b2 0 7 (174703127720403) box23071_9_gram16 box23071_9_gram19
private theorem box23071_9_gram15_checked : box23071_9_gram15.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box23071_9_gram15_run box23071_9_gram15_left_eq box23071_9_gram15_right_eq box23071_9_gram16_checked box23071_9_gram19_checked

private def box23071_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_9_gram14_right.bind (run row23071Orientation.signs 1 0xb072))).map Grid.toRows)
private def box23071_9_gram22_run0 : Option (Grid 12) := box23071_9_gram22_run0Rows.map Grid.ofRows
private theorem box23071_9_gram22_run0_eq : (box23071_9_gram14_right.bind (run row23071Orientation.signs 1 0xb072)) = box23071_9_gram22_run0 := by decide +kernel

private theorem box23071_9_gram22_run : box23071_9_gram14_right.bind (run row23071Orientation.signs 1 0xb072) = box23071_9_gram22_run0 :=
  box23071_9_gram22_run0_eq

def box23071_9_gram22 : Tree 12 := .close 1 0xb072
private theorem box23071_9_gram22_checked : box23071_9_gram22.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box23071_9_gram22_run (by decide +kernel)

def box23071_9_gram14 : Tree 12 := .split 0 0x0 2 11 (132846614456946) box23071_9_gram15 box23071_9_gram22
private theorem box23071_9_gram14_checked : box23071_9_gram14.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box23071_9_gram14_run box23071_9_gram14_left_eq box23071_9_gram14_right_eq box23071_9_gram15_checked box23071_9_gram22_checked

def box23071_9_gram12 : Tree 12 := .split 21 0x5021213032102153213032102153b05221303210215321303210215376a221303210a2b5215321303210 0 7 (140446269605234) box23071_9_gram13 box23071_9_gram14
private theorem box23071_9_gram12_checked : box23071_9_gram12.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box23071_9_gram12_run box23071_9_gram12_left_eq box23071_9_gram12_right_eq box23071_9_gram13_checked box23071_9_gram14_checked

def box23071_9_gram0 : Tree 12 := .split 15 0x8051502121303210a064215364902130321064a9a5b7a587b2752153a062 2 11 (97791840338740) box23071_9_gram1 box23071_9_gram12
private theorem box23071_9_gram0_checked : box23071_9_gram0.checkToFrom row23071Orientation.signs (fun _ => false) box23071_9_start = true :=
  Tree.checkToFrom_split_eq box23071_9_gram0_run box23071_9_gram0_left_eq box23071_9_gram0_right_eq box23071_9_gram1_checked box23071_9_gram12_checked

def box23071_9 : CoherenceTree 12 := .box box23071_9_gram0

theorem box23071_9_checked : box23071_9.withAngles row23071Pattern row23071Orientation.signs row23071Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23071Pattern) (s := row23071Orientation.signs) (cuts := row23071Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box23071_9_gram0)
    box23071_9_start_eq box23071_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
