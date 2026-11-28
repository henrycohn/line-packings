module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box10.Bounds

/-! # Gram checks for row 27136 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram51_right.bind (run row27136Orientation.signs 3 0x607280737043))).map Grid.toRows)
private def box27136_10_gram59_run0 : Option (Grid 12) := box27136_10_gram59_run0Rows.map Grid.ofRows
private theorem box27136_10_gram59_run0_eq : (box27136_10_gram51_right.bind (run row27136Orientation.signs 3 0x607280737043)) = box27136_10_gram59_run0 := by decide +kernel

private theorem box27136_10_gram59_run : box27136_10_gram51_right.bind (run row27136Orientation.signs 3 0x607280737043) = box27136_10_gram59_run0 :=
  box27136_10_gram59_run0_eq

private def box27136_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram59_run0 0 0 4 7 (-38996430243057) false).map Grid.toRows)
private def box27136_10_gram59_left : Option (Grid 12) := box27136_10_gram59_leftRows.map Grid.ofRows
private theorem box27136_10_gram59_left_eq : splitChild? row27136Orientation.signs box27136_10_gram59_run0 0 0 4 7 (-38996430243057) false = box27136_10_gram59_left := by decide +kernel

private def box27136_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram59_run0 0 0 4 7 (-38996430243057) true).map Grid.toRows)
private def box27136_10_gram59_right : Option (Grid 12) := box27136_10_gram59_rightRows.map Grid.ofRows
private theorem box27136_10_gram59_right_eq : splitChild? row27136Orientation.signs box27136_10_gram59_run0 0 0 4 7 (-38996430243057) true = box27136_10_gram59_right := by decide +kernel

private def box27136_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram59_left.bind (run row27136Orientation.signs 8 0x6394a674607264977194a97493747043))).map Grid.toRows)
private def box27136_10_gram60_run0 : Option (Grid 12) := box27136_10_gram60_run0Rows.map Grid.ofRows
private theorem box27136_10_gram60_run0_eq : (box27136_10_gram59_left.bind (run row27136Orientation.signs 8 0x6394a674607264977194a97493747043)) = box27136_10_gram60_run0 := by decide +kernel

private theorem box27136_10_gram60_run : box27136_10_gram59_left.bind (run row27136Orientation.signs 8 0x6394a674607264977194a97493747043) = box27136_10_gram60_run0 :=
  box27136_10_gram60_run0_eq

private def box27136_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram60_run0 0 0 3 7 (151834960079014) false).map Grid.toRows)
private def box27136_10_gram60_left : Option (Grid 12) := box27136_10_gram60_leftRows.map Grid.ofRows
private theorem box27136_10_gram60_left_eq : splitChild? row27136Orientation.signs box27136_10_gram60_run0 0 0 3 7 (151834960079014) false = box27136_10_gram60_left := by decide +kernel

private def box27136_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram60_run0 0 0 3 7 (151834960079014) true).map Grid.toRows)
private def box27136_10_gram60_right : Option (Grid 12) := box27136_10_gram60_rightRows.map Grid.ofRows
private theorem box27136_10_gram60_right_eq : splitChild? row27136Orientation.signs box27136_10_gram60_run0 0 0 3 7 (151834960079014) true = box27136_10_gram60_right := by decide +kernel

private def box27136_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram60_left.bind (run row27136Orientation.signs 3 0x218082738073))).map Grid.toRows)
private def box27136_10_gram61_run0 : Option (Grid 12) := box27136_10_gram61_run0Rows.map Grid.ofRows
private theorem box27136_10_gram61_run0_eq : (box27136_10_gram60_left.bind (run row27136Orientation.signs 3 0x218082738073)) = box27136_10_gram61_run0 := by decide +kernel

private theorem box27136_10_gram61_run : box27136_10_gram60_left.bind (run row27136Orientation.signs 3 0x218082738073) = box27136_10_gram61_run0 :=
  box27136_10_gram61_run0_eq

private def box27136_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram61_run0 0 0 4 7 (-46291785932460) false).map Grid.toRows)
private def box27136_10_gram61_left : Option (Grid 12) := box27136_10_gram61_leftRows.map Grid.ofRows
private theorem box27136_10_gram61_left_eq : splitChild? row27136Orientation.signs box27136_10_gram61_run0 0 0 4 7 (-46291785932460) false = box27136_10_gram61_left := by decide +kernel

private def box27136_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram61_run0 0 0 4 7 (-46291785932460) true).map Grid.toRows)
private def box27136_10_gram61_right : Option (Grid 12) := box27136_10_gram61_rightRows.map Grid.ofRows
private theorem box27136_10_gram61_right_eq : splitChild? row27136Orientation.signs box27136_10_gram61_run0 0 0 4 7 (-46291785932460) true = box27136_10_gram61_right := by decide +kernel

private def box27136_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram61_left.bind (run row27136Orientation.signs 24 0x7692b2969271a04121806394a174b9a3b0a3ba538043607282716497a194a094a974a374937490748473714370437140))).map Grid.toRows)
private def box27136_10_gram62_run0 : Option (Grid 12) := box27136_10_gram62_run0Rows.map Grid.ofRows
private theorem box27136_10_gram62_run0_eq : (box27136_10_gram61_left.bind (run row27136Orientation.signs 24 0x7692b2969271a04121806394a174b9a3b0a3ba538043607282716497a194a094a974a374937490748473714370437140)) = box27136_10_gram62_run0 := by decide +kernel

private theorem box27136_10_gram62_run : box27136_10_gram61_left.bind (run row27136Orientation.signs 24 0x7692b2969271a04121806394a174b9a3b0a3ba538043607282716497a194a094a974a374937490748473714370437140) = box27136_10_gram62_run0 :=
  box27136_10_gram62_run0_eq

private def box27136_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram62_run0 0 0 3 7 (146233288275438) false).map Grid.toRows)
private def box27136_10_gram62_left : Option (Grid 12) := box27136_10_gram62_leftRows.map Grid.ofRows
private theorem box27136_10_gram62_left_eq : splitChild? row27136Orientation.signs box27136_10_gram62_run0 0 0 3 7 (146233288275438) false = box27136_10_gram62_left := by decide +kernel

private def box27136_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram62_run0 0 0 3 7 (146233288275438) true).map Grid.toRows)
private def box27136_10_gram62_right : Option (Grid 12) := box27136_10_gram62_rightRows.map Grid.ofRows
private theorem box27136_10_gram62_right_eq : splitChild? row27136Orientation.signs box27136_10_gram62_run0 0 0 3 7 (146233288275438) true = box27136_10_gram62_right := by decide +kernel

private def box27136_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram62_left.bind (run row27136Orientation.signs 32 0xa960a6406497a0749074a064a6b3607270627642978164a063a076a960a942a7a69764974297a2969276a974a6b3814376929062978192818471827163a063a960a9a6979276a974a6b381437692978192818471827121806370927681437143804360b276926372928182712180327071408430b0a99174a0748473807371437043))).map Grid.toRows)
private def box27136_10_gram63_run0 : Option (Grid 12) := box27136_10_gram63_run0Rows.map Grid.ofRows
private theorem box27136_10_gram63_run0_eq : (box27136_10_gram62_left.bind (run row27136Orientation.signs 32 0xa960a6406497a0749074a064a6b3607270627642978164a063a076a960a942a7a69764974297a2969276a974a6b3814376929062978192818471827163a063a960a9a6979276a974a6b381437692978192818471827121806370927681437143804360b276926372928182712180327071408430b0a99174a0748473807371437043)) = box27136_10_gram63_run0 := by decide +kernel

private def box27136_10_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram63_run0.bind (run row27136Orientation.signs 32 0xa960a6406497a0749074a064a6b3607270627642978164a063a076a960a942a7a69764974297a2969276a974a6b3814376929062978192818471827163a063a960a9))).map Grid.toRows)
private def box27136_10_gram63_run32 : Option (Grid 12) := box27136_10_gram63_run32Rows.map Grid.ofRows
private theorem box27136_10_gram63_run32_eq : (box27136_10_gram63_run0.bind (run row27136Orientation.signs 32 0xa960a6406497a0749074a064a6b3607270627642978164a063a076a960a942a7a69764974297a2969276a974a6b3814376929062978192818471827163a063a960a9)) = box27136_10_gram63_run32 := by decide +kernel

private def box27136_10_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram63_run32.bind (run row27136Orientation.signs 1 0xa960))).map Grid.toRows)
private def box27136_10_gram63_run64 : Option (Grid 12) := box27136_10_gram63_run64Rows.map Grid.ofRows
private theorem box27136_10_gram63_run64_eq : (box27136_10_gram63_run32.bind (run row27136Orientation.signs 1 0xa960)) = box27136_10_gram63_run64 := by decide +kernel

private theorem box27136_10_gram63_run : box27136_10_gram62_left.bind (run row27136Orientation.signs 65 0xa960a6406497a0749074a064a6b3607270627642978164a063a076a960a942a7a69764974297a2969276a974a6b3814376929062978192818471827163a063a960a9a6979276a974a6b381437692978192818471827121806370927681437143804360b276926372928182712180327071408430b0a99174a0748473807371437043) = box27136_10_gram63_run64 :=
  run_from_eq row27136Orientation.signs 32 33 0xa960a6406497a0749074a064a6b3607270627642978164a063a076a960a942a7a69764974297a2969276a974a6b3814376929062978192818471827163a063a960a9a6979276a974a6b381437692978192818471827121806370927681437143804360b276926372928182712180327071408430b0a99174a0748473807371437043 box27136_10_gram63_run0_eq (run_from_eq row27136Orientation.signs 32 1 0xa960a6406497a0749074a064a6b3607270627642978164a063a076a960a942a7a69764974297a2969276a974a6b3814376929062978192818471827163a063a960a9 box27136_10_gram63_run32_eq (box27136_10_gram63_run64_eq))

def box27136_10_gram63 : Tree 12 := .close 65 0xa960a6406497a0749074a064a6b3607270627642978164a063a076a960a942a7a69764974297a2969276a974a6b3814376929062978192818471827163a063a960a9a6979276a974a6b381437692978192818471827121806370927681437143804360b276926372928182712180327071408430b0a99174a0748473807371437043
private theorem box27136_10_gram63_checked : box27136_10_gram63.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram62_left = true :=
  Tree.checkToFrom_close_eq box27136_10_gram63_run (by decide +kernel)

private def box27136_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram62_right.bind (run row27136Orientation.signs 32 0x60a4a074a6b36072706263a0a640762063a960a9a6976497a974a6b3ba53769260729781928182712180714063a9a37493749174a07490748173807371437043))).map Grid.toRows)
private def box27136_10_gram64_run0 : Option (Grid 12) := box27136_10_gram64_run0Rows.map Grid.ofRows
private theorem box27136_10_gram64_run0_eq : (box27136_10_gram62_right.bind (run row27136Orientation.signs 32 0x60a4a074a6b36072706263a0a640762063a960a9a6976497a974a6b3ba53769260729781928182712180714063a9a37493749174a07490748173807371437043)) = box27136_10_gram64_run0 := by decide +kernel

private theorem box27136_10_gram64_run : box27136_10_gram62_right.bind (run row27136Orientation.signs 32 0x60a4a074a6b36072706263a0a640762063a960a9a6976497a974a6b3ba53769260729781928182712180714063a9a37493749174a07490748173807371437043) = box27136_10_gram64_run0 :=
  box27136_10_gram64_run0_eq

def box27136_10_gram64 : Tree 12 := .close 32 0x60a4a074a6b36072706263a0a640762063a960a9a6976497a974a6b3ba53769260729781928182712180714063a9a37493749174a07490748173807371437043
private theorem box27136_10_gram64_checked : box27136_10_gram64.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram62_right = true :=
  Tree.checkToFrom_close_eq box27136_10_gram64_run (by decide +kernel)

def box27136_10_gram62 : Tree 12 := .split 24 0x7692b2969271a04121806394a174b9a3b0a3ba538043607282716497a194a094a974a374937490748473714370437140 3 7 (146233288275438) box27136_10_gram63 box27136_10_gram64
private theorem box27136_10_gram62_checked : box27136_10_gram62.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram61_left = true :=
  Tree.checkToFrom_split_eq box27136_10_gram62_run box27136_10_gram62_left_eq box27136_10_gram62_right_eq box27136_10_gram63_checked box27136_10_gram64_checked

private def box27136_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram61_right.bind (run row27136Orientation.signs 10 0x218082712180a094a674a3748073714370437140))).map Grid.toRows)
private def box27136_10_gram65_run0 : Option (Grid 12) := box27136_10_gram65_run0Rows.map Grid.ofRows
private theorem box27136_10_gram65_run0_eq : (box27136_10_gram61_right.bind (run row27136Orientation.signs 10 0x218082712180a094a674a3748073714370437140)) = box27136_10_gram65_run0 := by decide +kernel

private theorem box27136_10_gram65_run : box27136_10_gram61_right.bind (run row27136Orientation.signs 10 0x218082712180a094a674a3748073714370437140) = box27136_10_gram65_run0 :=
  box27136_10_gram65_run0_eq

private def box27136_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram65_run0 0 0 3 7 (146233288275438) false).map Grid.toRows)
private def box27136_10_gram65_left : Option (Grid 12) := box27136_10_gram65_leftRows.map Grid.ofRows
private theorem box27136_10_gram65_left_eq : splitChild? row27136Orientation.signs box27136_10_gram65_run0 0 0 3 7 (146233288275438) false = box27136_10_gram65_left := by decide +kernel

private def box27136_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram65_run0 0 0 3 7 (146233288275438) true).map Grid.toRows)
private def box27136_10_gram65_right : Option (Grid 12) := box27136_10_gram65_rightRows.map Grid.ofRows
private theorem box27136_10_gram65_right_eq : splitChild? row27136Orientation.signs box27136_10_gram65_run0 0 0 3 7 (146233288275438) true = box27136_10_gram65_right := by decide +kernel

private def box27136_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram65_left.bind (run row27136Orientation.signs 32 0x642042ba60a9a2b8b498a6976497a297b2969276a974a0749074a6b3b9a3ba537692a0729781928182714271a28021808140b398927663949384a974a8749174b9a384738073714370437692928184718271))).map Grid.toRows)
private def box27136_10_gram66_run0 : Option (Grid 12) := box27136_10_gram66_run0Rows.map Grid.ofRows
private theorem box27136_10_gram66_run0_eq : (box27136_10_gram65_left.bind (run row27136Orientation.signs 32 0x642042ba60a9a2b8b498a6976497a297b2969276a974a0749074a6b3b9a3ba537692a0729781928182714271a28021808140b398927663949384a974a8749174b9a384738073714370437692928184718271)) = box27136_10_gram66_run0 := by decide +kernel

private def box27136_10_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram66_run0.bind (run row27136Orientation.signs 9 0x642042ba60a9a2b8b498a6976497a297b296))).map Grid.toRows)
private def box27136_10_gram66_run32 : Option (Grid 12) := box27136_10_gram66_run32Rows.map Grid.ofRows
private theorem box27136_10_gram66_run32_eq : (box27136_10_gram66_run0.bind (run row27136Orientation.signs 9 0x642042ba60a9a2b8b498a6976497a297b296)) = box27136_10_gram66_run32 := by decide +kernel

private theorem box27136_10_gram66_run : box27136_10_gram65_left.bind (run row27136Orientation.signs 41 0x642042ba60a9a2b8b498a6976497a297b2969276a974a0749074a6b3b9a3ba537692a0729781928182714271a28021808140b398927663949384a974a8749174b9a384738073714370437692928184718271) = box27136_10_gram66_run32 :=
  run_from_eq row27136Orientation.signs 32 9 0x642042ba60a9a2b8b498a6976497a297b2969276a974a0749074a6b3b9a3ba537692a0729781928182714271a28021808140b398927663949384a974a8749174b9a384738073714370437692928184718271 box27136_10_gram66_run0_eq (box27136_10_gram66_run32_eq)

def box27136_10_gram66 : Tree 12 := .close 41 0x642042ba60a9a2b8b498a6976497a297b2969276a974a0749074a6b3b9a3ba537692a0729781928182714271a28021808140b398927663949384a974a8749174b9a384738073714370437692928184718271
private theorem box27136_10_gram66_checked : box27136_10_gram66.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram65_left = true :=
  Tree.checkToFrom_close_eq box27136_10_gram66_run (by decide +kernel)

private def box27136_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram65_right.bind (run row27136Orientation.signs 32 0x706276a960a9a6977094a9749074a6b37692a07290629781928182716370764063a960a9a69764979276a9749074a6b3a2b3ba538143769263726072978192818471827121803270b2969276a37493749174a074b9a384738173807371437043769292818271))).map Grid.toRows)
private def box27136_10_gram67_run0 : Option (Grid 12) := box27136_10_gram67_run0Rows.map Grid.ofRows
private theorem box27136_10_gram67_run0_eq : (box27136_10_gram65_right.bind (run row27136Orientation.signs 32 0x706276a960a9a6977094a9749074a6b37692a07290629781928182716370764063a960a9a69764979276a9749074a6b3a2b3ba538143769263726072978192818471827121803270b2969276a37493749174a074b9a384738173807371437043769292818271)) = box27136_10_gram67_run0 := by decide +kernel

private def box27136_10_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram67_run0.bind (run row27136Orientation.signs 19 0x706276a960a9a6977094a9749074a6b37692a07290629781928182716370764063a960a9a697))).map Grid.toRows)
private def box27136_10_gram67_run32 : Option (Grid 12) := box27136_10_gram67_run32Rows.map Grid.ofRows
private theorem box27136_10_gram67_run32_eq : (box27136_10_gram67_run0.bind (run row27136Orientation.signs 19 0x706276a960a9a6977094a9749074a6b37692a07290629781928182716370764063a960a9a697)) = box27136_10_gram67_run32 := by decide +kernel

private theorem box27136_10_gram67_run : box27136_10_gram65_right.bind (run row27136Orientation.signs 51 0x706276a960a9a6977094a9749074a6b37692a07290629781928182716370764063a960a9a69764979276a9749074a6b3a2b3ba538143769263726072978192818471827121803270b2969276a37493749174a074b9a384738173807371437043769292818271) = box27136_10_gram67_run32 :=
  run_from_eq row27136Orientation.signs 32 19 0x706276a960a9a6977094a9749074a6b37692a07290629781928182716370764063a960a9a69764979276a9749074a6b3a2b3ba538143769263726072978192818471827121803270b2969276a37493749174a074b9a384738173807371437043769292818271 box27136_10_gram67_run0_eq (box27136_10_gram67_run32_eq)

def box27136_10_gram67 : Tree 12 := .close 51 0x706276a960a9a6977094a9749074a6b37692a07290629781928182716370764063a960a9a69764979276a9749074a6b3a2b3ba538143769263726072978192818471827121803270b2969276a37493749174a074b9a384738173807371437043769292818271
private theorem box27136_10_gram67_checked : box27136_10_gram67.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram65_right = true :=
  Tree.checkToFrom_close_eq box27136_10_gram67_run (by decide +kernel)

def box27136_10_gram65 : Tree 12 := .split 10 0x218082712180a094a674a3748073714370437140 3 7 (146233288275438) box27136_10_gram66 box27136_10_gram67
private theorem box27136_10_gram65_checked : box27136_10_gram65.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram61_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram65_run box27136_10_gram65_left_eq box27136_10_gram65_right_eq box27136_10_gram66_checked box27136_10_gram67_checked

def box27136_10_gram61 : Tree 12 := .split 3 0x218082738073 4 7 (-46291785932460) box27136_10_gram62 box27136_10_gram65
private theorem box27136_10_gram61_checked : box27136_10_gram61.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram60_left = true :=
  Tree.checkToFrom_split_eq box27136_10_gram61_run box27136_10_gram61_left_eq box27136_10_gram61_right_eq box27136_10_gram62_checked box27136_10_gram65_checked

private def box27136_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram60_right.bind (run row27136Orientation.signs 32 0x76a4a694a6b3764264906340631063a960a964a742a7a6976497429761979276a974a6b3a2b37692a072607290629781927163707640612063a960a9a6976497b2969276a094a974a6b3a2b3814361b27692607297819281827121806370843060a9a697b2969276a094a974a6b3b9a3ba538143904380437692637260729781928182712180327071408430a37493749174a07484738273807371437043))).map Grid.toRows)
private def box27136_10_gram68_run0 : Option (Grid 12) := box27136_10_gram68_run0Rows.map Grid.ofRows
private theorem box27136_10_gram68_run0_eq : (box27136_10_gram60_right.bind (run row27136Orientation.signs 32 0x76a4a694a6b3764264906340631063a960a964a742a7a6976497429761979276a974a6b3a2b37692a072607290629781927163707640612063a960a9a6976497b2969276a094a974a6b3a2b3814361b27692607297819281827121806370843060a9a697b2969276a094a974a6b3b9a3ba538143904380437692637260729781928182712180327071408430a37493749174a07484738273807371437043)) = box27136_10_gram68_run0 := by decide +kernel

private def box27136_10_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram68_run0.bind (run row27136Orientation.signs 32 0x76a4a694a6b3764264906340631063a960a964a742a7a6976497429761979276a974a6b3a2b37692a072607290629781927163707640612063a960a9a6976497b2969276a094a974a6b3a2b3814361b27692607297819281827121806370))).map Grid.toRows)
private def box27136_10_gram68_run32 : Option (Grid 12) := box27136_10_gram68_run32Rows.map Grid.ofRows
private theorem box27136_10_gram68_run32_eq : (box27136_10_gram68_run0.bind (run row27136Orientation.signs 32 0x76a4a694a6b3764264906340631063a960a964a742a7a6976497429761979276a974a6b3a2b37692a072607290629781927163707640612063a960a9a6976497b2969276a094a974a6b3a2b3814361b27692607297819281827121806370)) = box27136_10_gram68_run32 := by decide +kernel

private def box27136_10_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram68_run32.bind (run row27136Orientation.signs 15 0x76a4a694a6b3764264906340631063a960a964a742a7a697649742976197))).map Grid.toRows)
private def box27136_10_gram68_run64 : Option (Grid 12) := box27136_10_gram68_run64Rows.map Grid.ofRows
private theorem box27136_10_gram68_run64_eq : (box27136_10_gram68_run32.bind (run row27136Orientation.signs 15 0x76a4a694a6b3764264906340631063a960a964a742a7a697649742976197)) = box27136_10_gram68_run64 := by decide +kernel

private theorem box27136_10_gram68_run : box27136_10_gram60_right.bind (run row27136Orientation.signs 79 0x76a4a694a6b3764264906340631063a960a964a742a7a6976497429761979276a974a6b3a2b37692a072607290629781927163707640612063a960a9a6976497b2969276a094a974a6b3a2b3814361b27692607297819281827121806370843060a9a697b2969276a094a974a6b3b9a3ba538143904380437692637260729781928182712180327071408430a37493749174a07484738273807371437043) = box27136_10_gram68_run64 :=
  run_from_eq row27136Orientation.signs 32 47 0x76a4a694a6b3764264906340631063a960a964a742a7a6976497429761979276a974a6b3a2b37692a072607290629781927163707640612063a960a9a6976497b2969276a094a974a6b3a2b3814361b27692607297819281827121806370843060a9a697b2969276a094a974a6b3b9a3ba538143904380437692637260729781928182712180327071408430a37493749174a07484738273807371437043 box27136_10_gram68_run0_eq (run_from_eq row27136Orientation.signs 32 15 0x76a4a694a6b3764264906340631063a960a964a742a7a6976497429761979276a974a6b3a2b37692a072607290629781927163707640612063a960a9a6976497b2969276a094a974a6b3a2b3814361b27692607297819281827121806370 box27136_10_gram68_run32_eq (box27136_10_gram68_run64_eq))

def box27136_10_gram68 : Tree 12 := .close 79 0x76a4a694a6b3764264906340631063a960a964a742a7a6976497429761979276a974a6b3a2b37692a072607290629781927163707640612063a960a9a6976497b2969276a094a974a6b3a2b3814361b27692607297819281827121806370843060a9a697b2969276a094a974a6b3b9a3ba538143904380437692637260729781928182712180327071408430a37493749174a07484738273807371437043
private theorem box27136_10_gram68_checked : box27136_10_gram68.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box27136_10_gram68_run (by decide +kernel)

def box27136_10_gram60 : Tree 12 := .split 8 0x6394a674607264977194a97493747043 3 7 (151834960079014) box27136_10_gram61 box27136_10_gram68
private theorem box27136_10_gram60_checked : box27136_10_gram60.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram59_left = true :=
  Tree.checkToFrom_split_eq box27136_10_gram60_run box27136_10_gram60_left_eq box27136_10_gram60_right_eq box27136_10_gram61_checked box27136_10_gram68_checked

private def box27136_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram59_right.bind (run row27136Orientation.signs 3 0x321021808273))).map Grid.toRows)
private def box27136_10_gram69_run0 : Option (Grid 12) := box27136_10_gram69_run0Rows.map Grid.ofRows
private theorem box27136_10_gram69_run0_eq : (box27136_10_gram59_right.bind (run row27136Orientation.signs 3 0x321021808273)) = box27136_10_gram69_run0 := by decide +kernel

private theorem box27136_10_gram69_run : box27136_10_gram59_right.bind (run row27136Orientation.signs 3 0x321021808273) = box27136_10_gram69_run0 :=
  box27136_10_gram69_run0_eq

private def box27136_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram69_run0 0 0 3 7 (151834960079014) false).map Grid.toRows)
private def box27136_10_gram69_left : Option (Grid 12) := box27136_10_gram69_leftRows.map Grid.ofRows
private theorem box27136_10_gram69_left_eq : splitChild? row27136Orientation.signs box27136_10_gram69_run0 0 0 3 7 (151834960079014) false = box27136_10_gram69_left := by decide +kernel

private def box27136_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram69_run0 0 0 3 7 (151834960079014) true).map Grid.toRows)
private def box27136_10_gram69_right : Option (Grid 12) := box27136_10_gram69_rightRows.map Grid.ofRows
private theorem box27136_10_gram69_right_eq : splitChild? row27136Orientation.signs box27136_10_gram69_run0 0 0 3 7 (151834960079014) true = box27136_10_gram69_right := by decide +kernel

private def box27136_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram69_left.bind (run row27136Orientation.signs 32 0x90747082976290628291928182712130321032879276917460747642829197814231218032106497429792769174769264728291978192818271423121803210927691748273814380437692829197819281827121803210847381438043218084309174847382738073714370437130))).map Grid.toRows)
private def box27136_10_gram70_run0 : Option (Grid 12) := box27136_10_gram70_run0Rows.map Grid.ofRows
private theorem box27136_10_gram70_run0_eq : (box27136_10_gram69_left.bind (run row27136Orientation.signs 32 0x90747082976290628291928182712130321032879276917460747642829197814231218032106497429792769174769264728291978192818271423121803210927691748273814380437692829197819281827121803210847381438043218084309174847382738073714370437130)) = box27136_10_gram70_run0 := by decide +kernel

private def box27136_10_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram70_run0.bind (run row27136Orientation.signs 24 0x907470829762906282919281827121303210328792769174607476428291978142312180321064974297927691747692))).map Grid.toRows)
private def box27136_10_gram70_run32 : Option (Grid 12) := box27136_10_gram70_run32Rows.map Grid.ofRows
private theorem box27136_10_gram70_run32_eq : (box27136_10_gram70_run0.bind (run row27136Orientation.signs 24 0x907470829762906282919281827121303210328792769174607476428291978142312180321064974297927691747692)) = box27136_10_gram70_run32 := by decide +kernel

private theorem box27136_10_gram70_run : box27136_10_gram69_left.bind (run row27136Orientation.signs 56 0x90747082976290628291928182712130321032879276917460747642829197814231218032106497429792769174769264728291978192818271423121803210927691748273814380437692829197819281827121803210847381438043218084309174847382738073714370437130) = box27136_10_gram70_run32 :=
  run_from_eq row27136Orientation.signs 32 24 0x90747082976290628291928182712130321032879276917460747642829197814231218032106497429792769174769264728291978192818271423121803210927691748273814380437692829197819281827121803210847381438043218084309174847382738073714370437130 box27136_10_gram70_run0_eq (box27136_10_gram70_run32_eq)

def box27136_10_gram70 : Tree 12 := .close 56 0x90747082976290628291928182712130321032879276917460747642829197814231218032106497429792769174769264728291978192818271423121803210927691748273814380437692829197819281827121803210847381438043218084309174847382738073714370437130
private theorem box27136_10_gram70_checked : box27136_10_gram70.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram69_left = true :=
  Tree.checkToFrom_close_eq box27136_10_gram70_run (by decide +kernel)

private def box27136_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram69_right.bind (run row27136Orientation.signs 14 0x92762180804376926072927182712180714084738273807371437043))).map Grid.toRows)
private def box27136_10_gram71_run0 : Option (Grid 12) := box27136_10_gram71_run0Rows.map Grid.ofRows
private theorem box27136_10_gram71_run0_eq : (box27136_10_gram69_right.bind (run row27136Orientation.signs 14 0x92762180804376926072927182712180714084738273807371437043)) = box27136_10_gram71_run0 := by decide +kernel

private theorem box27136_10_gram71_run : box27136_10_gram69_right.bind (run row27136Orientation.signs 14 0x92762180804376926072927182712180714084738273807371437043) = box27136_10_gram71_run0 :=
  box27136_10_gram71_run0_eq

private def box27136_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram71_run0 0 0 4 7 (-31701074553654) false).map Grid.toRows)
private def box27136_10_gram71_left : Option (Grid 12) := box27136_10_gram71_leftRows.map Grid.ofRows
private theorem box27136_10_gram71_left_eq : splitChild? row27136Orientation.signs box27136_10_gram71_run0 0 0 4 7 (-31701074553654) false = box27136_10_gram71_left := by decide +kernel

private def box27136_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram71_run0 0 0 4 7 (-31701074553654) true).map Grid.toRows)
private def box27136_10_gram71_right : Option (Grid 12) := box27136_10_gram71_rightRows.map Grid.ofRows
private theorem box27136_10_gram71_right_eq : splitChild? row27136Orientation.signs box27136_10_gram71_run0 0 0 4 7 (-31701074553654) true = box27136_10_gram71_right := by decide +kernel

private def box27136_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram71_left.bind (run row27136Orientation.signs 14 0x64979276769292712180927676926072978192818271714071437043))).map Grid.toRows)
private def box27136_10_gram72_run0 : Option (Grid 12) := box27136_10_gram72_run0Rows.map Grid.ofRows
private theorem box27136_10_gram72_run0_eq : (box27136_10_gram71_left.bind (run row27136Orientation.signs 14 0x64979276769292712180927676926072978192818271714071437043)) = box27136_10_gram72_run0 := by decide +kernel

private theorem box27136_10_gram72_run : box27136_10_gram71_left.bind (run row27136Orientation.signs 14 0x64979276769292712180927676926072978192818271714071437043) = box27136_10_gram72_run0 :=
  box27136_10_gram72_run0_eq

private def box27136_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram72_run0 0 0 3 7 (157436631882590) false).map Grid.toRows)
private def box27136_10_gram72_left : Option (Grid 12) := box27136_10_gram72_leftRows.map Grid.ofRows
private theorem box27136_10_gram72_left_eq : splitChild? row27136Orientation.signs box27136_10_gram72_run0 0 0 3 7 (157436631882590) false = box27136_10_gram72_left := by decide +kernel

private def box27136_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram72_run0 0 0 3 7 (157436631882590) true).map Grid.toRows)
private def box27136_10_gram72_right : Option (Grid 12) := box27136_10_gram72_rightRows.map Grid.ofRows
private theorem box27136_10_gram72_right_eq : splitChild? row27136Orientation.signs box27136_10_gram72_run0 0 0 3 7 (157436631882590) true = box27136_10_gram72_right := by decide +kernel

private def box27136_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram72_left.bind (run row27136Orientation.signs 23 0x74626490428084306497609780949074847376929062829197819281847182712180917460748173807371437043))).map Grid.toRows)
private def box27136_10_gram73_run0 : Option (Grid 12) := box27136_10_gram73_run0Rows.map Grid.ofRows
private theorem box27136_10_gram73_run0_eq : (box27136_10_gram72_left.bind (run row27136Orientation.signs 23 0x74626490428084306497609780949074847376929062829197819281847182712180917460748173807371437043)) = box27136_10_gram73_run0 := by decide +kernel

private theorem box27136_10_gram73_run : box27136_10_gram72_left.bind (run row27136Orientation.signs 23 0x74626490428084306497609780949074847376929062829197819281847182712180917460748173807371437043) = box27136_10_gram73_run0 :=
  box27136_10_gram73_run0_eq

def box27136_10_gram73 : Tree 12 := .close 23 0x74626490428084306497609780949074847376929062829197819281847182712180917460748173807371437043
private theorem box27136_10_gram73_checked : box27136_10_gram73.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram72_left = true :=
  Tree.checkToFrom_close_eq box27136_10_gram73_run (by decide +kernel)

private def box27136_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram72_right.bind (run row27136Orientation.signs 27 0x609260729062704242807640649742976097927676926072906282919781928190818271218071409174607484738173807371437043))).map Grid.toRows)
private def box27136_10_gram74_run0 : Option (Grid 12) := box27136_10_gram74_run0Rows.map Grid.ofRows
private theorem box27136_10_gram74_run0_eq : (box27136_10_gram72_right.bind (run row27136Orientation.signs 27 0x609260729062704242807640649742976097927676926072906282919781928190818271218071409174607484738173807371437043)) = box27136_10_gram74_run0 := by decide +kernel

private theorem box27136_10_gram74_run : box27136_10_gram72_right.bind (run row27136Orientation.signs 27 0x609260729062704242807640649742976097927676926072906282919781928190818271218071409174607484738173807371437043) = box27136_10_gram74_run0 :=
  box27136_10_gram74_run0_eq

def box27136_10_gram74 : Tree 12 := .close 27 0x609260729062704242807640649742976097927676926072906282919781928190818271218071409174607484738173807371437043
private theorem box27136_10_gram74_checked : box27136_10_gram74.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram72_right = true :=
  Tree.checkToFrom_close_eq box27136_10_gram74_run (by decide +kernel)

def box27136_10_gram72 : Tree 12 := .split 14 0x64979276769292712180927676926072978192818271714071437043 3 7 (157436631882590) box27136_10_gram73 box27136_10_gram74
private theorem box27136_10_gram72_checked : box27136_10_gram72.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram71_left = true :=
  Tree.checkToFrom_split_eq box27136_10_gram72_run box27136_10_gram72_left_eq box27136_10_gram72_right_eq box27136_10_gram73_checked box27136_10_gram74_checked

private def box27136_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram71_right.bind (run row27136Orientation.signs 32 0x8291827121809140714082308130328792768094709491749074804370929062829197819281827121807640649792769174907460748473814376926472829197819281847182714271218064979276917481437692978192818471827142312180927691748073714370437692927182717140))).map Grid.toRows)
private def box27136_10_gram75_run0 : Option (Grid 12) := box27136_10_gram75_run0Rows.map Grid.ofRows
private theorem box27136_10_gram75_run0_eq : (box27136_10_gram71_right.bind (run row27136Orientation.signs 32 0x8291827121809140714082308130328792768094709491749074804370929062829197819281827121807640649792769174907460748473814376926472829197819281847182714271218064979276917481437692978192818471827142312180927691748073714370437692927182717140)) = box27136_10_gram75_run0 := by decide +kernel

private def box27136_10_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram75_run0.bind (run row27136Orientation.signs 26 0x82918271218091407140823081303287927680947094917490748043709290628291978192818271218076406497927691749074))).map Grid.toRows)
private def box27136_10_gram75_run32 : Option (Grid 12) := box27136_10_gram75_run32Rows.map Grid.ofRows
private theorem box27136_10_gram75_run32_eq : (box27136_10_gram75_run0.bind (run row27136Orientation.signs 26 0x82918271218091407140823081303287927680947094917490748043709290628291978192818271218076406497927691749074)) = box27136_10_gram75_run32 := by decide +kernel

private theorem box27136_10_gram75_run : box27136_10_gram71_right.bind (run row27136Orientation.signs 58 0x8291827121809140714082308130328792768094709491749074804370929062829197819281827121807640649792769174907460748473814376926472829197819281847182714271218064979276917481437692978192818471827142312180927691748073714370437692927182717140) = box27136_10_gram75_run32 :=
  run_from_eq row27136Orientation.signs 32 26 0x8291827121809140714082308130328792768094709491749074804370929062829197819281827121807640649792769174907460748473814376926472829197819281847182714271218064979276917481437692978192818471827142312180927691748073714370437692927182717140 box27136_10_gram75_run0_eq (box27136_10_gram75_run32_eq)

def box27136_10_gram75 : Tree 12 := .close 58 0x8291827121809140714082308130328792768094709491749074804370929062829197819281827121807640649792769174907460748473814376926472829197819281847182714271218064979276917481437692978192818471827142312180927691748073714370437692927182717140
private theorem box27136_10_gram75_checked : box27136_10_gram75.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram71_right = true :=
  Tree.checkToFrom_close_eq box27136_10_gram75_run (by decide +kernel)

def box27136_10_gram71 : Tree 12 := .split 14 0x92762180804376926072927182712180714084738273807371437043 4 7 (-31701074553654) box27136_10_gram72 box27136_10_gram75
private theorem box27136_10_gram71_checked : box27136_10_gram71.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram69_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram71_run box27136_10_gram71_left_eq box27136_10_gram71_right_eq box27136_10_gram72_checked box27136_10_gram75_checked

def box27136_10_gram69 : Tree 12 := .split 3 0x321021808273 3 7 (151834960079014) box27136_10_gram70 box27136_10_gram71
private theorem box27136_10_gram69_checked : box27136_10_gram69.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram59_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram69_run box27136_10_gram69_left_eq box27136_10_gram69_right_eq box27136_10_gram70_checked box27136_10_gram71_checked

def box27136_10_gram59 : Tree 12 := .split 3 0x607280737043 4 7 (-38996430243057) box27136_10_gram60 box27136_10_gram69
theorem box27136_10_gram59_checked : box27136_10_gram59.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram51_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram59_run box27136_10_gram59_left_eq box27136_10_gram59_right_eq box27136_10_gram60_checked box27136_10_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
