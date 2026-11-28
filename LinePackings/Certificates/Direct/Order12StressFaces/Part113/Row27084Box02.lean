module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27084 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27084_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27084Pattern row27084Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27084_2_start : Option (Grid 12) := box27084_2_startRows.map Grid.ofRows
private theorem box27084_2_start_eq : (some (angleStart row27084Pattern row27084Cuts (204526754952379, 204896190859312))) = box27084_2_start := by decide +kernel

private def box27084_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_2_start.bind (run row27084Orientation.signs 13 0xa253b9828291215032104297a5b3a04395629041903150212150))).map Grid.toRows)
private def box27084_2_gram0_run0 : Option (Grid 12) := box27084_2_gram0_run0Rows.map Grid.ofRows
private theorem box27084_2_gram0_run0_eq : (box27084_2_start.bind (run row27084Orientation.signs 13 0xa253b9828291215032104297a5b3a04395629041903150212150)) = box27084_2_gram0_run0 := by decide +kernel

private theorem box27084_2_gram0_run : box27084_2_start.bind (run row27084Orientation.signs 13 0xa253b9828291215032104297a5b3a04395629041903150212150) = box27084_2_gram0_run0 :=
  box27084_2_gram0_run0_eq

private def box27084_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_2_gram0_run0 0 0 0 6 (111077265083803) false).map Grid.toRows)
private def box27084_2_gram0_left : Option (Grid 12) := box27084_2_gram0_leftRows.map Grid.ofRows
private theorem box27084_2_gram0_left_eq : splitChild? row27084Orientation.signs box27084_2_gram0_run0 0 0 0 6 (111077265083803) false = box27084_2_gram0_left := by decide +kernel

private def box27084_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_2_gram0_run0 0 0 0 6 (111077265083803) true).map Grid.toRows)
private def box27084_2_gram0_right : Option (Grid 12) := box27084_2_gram0_rightRows.map Grid.ofRows
private theorem box27084_2_gram0_right_eq : splitChild? row27084Orientation.signs box27084_2_gram0_run0 0 0 0 6 (111077265083803) true = box27084_2_gram0_right := by decide +kernel

private def box27084_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_2_gram0_left.bind (run row27084Orientation.signs 32 0x957252919271972195212130321032ba95b8859771b5a2b3b283b9828291b78195212130321032bab198b2837192b9828291213032bab283a2533210829121909062))).map Grid.toRows)
private def box27084_2_gram1_run0 : Option (Grid 12) := box27084_2_gram1_run0Rows.map Grid.ofRows
private theorem box27084_2_gram1_run0_eq : (box27084_2_gram0_left.bind (run row27084Orientation.signs 32 0x957252919271972195212130321032ba95b8859771b5a2b3b283b9828291b78195212130321032bab198b2837192b9828291213032bab283a2533210829121909062)) = box27084_2_gram1_run0 := by decide +kernel

private def box27084_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_2_gram1_run0.bind (run row27084Orientation.signs 1 0x9572))).map Grid.toRows)
private def box27084_2_gram1_run32 : Option (Grid 12) := box27084_2_gram1_run32Rows.map Grid.ofRows
private theorem box27084_2_gram1_run32_eq : (box27084_2_gram1_run0.bind (run row27084Orientation.signs 1 0x9572)) = box27084_2_gram1_run32 := by decide +kernel

private theorem box27084_2_gram1_run : box27084_2_gram0_left.bind (run row27084Orientation.signs 33 0x957252919271972195212130321032ba95b8859771b5a2b3b283b9828291b78195212130321032bab198b2837192b9828291213032bab283a2533210829121909062) = box27084_2_gram1_run32 :=
  run_from_eq row27084Orientation.signs 32 1 0x957252919271972195212130321032ba95b8859771b5a2b3b283b9828291b78195212130321032bab198b2837192b9828291213032bab283a2533210829121909062 box27084_2_gram1_run0_eq (box27084_2_gram1_run32_eq)

def box27084_2_gram1 : Tree 12 := .close 33 0x957252919271972195212130321032ba95b8859771b5a2b3b283b9828291b78195212130321032bab198b2837192b9828291213032bab283a2533210829121909062
private theorem box27084_2_gram1_checked : box27084_2_gram1.checkToFrom row27084Orientation.signs (fun _ => false) box27084_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box27084_2_gram1_run (by decide +kernel)

private def box27084_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_2_gram0_right.bind (run row27084Orientation.signs 3 0xb0a3b062a062))).map Grid.toRows)
private def box27084_2_gram2_run0 : Option (Grid 12) := box27084_2_gram2_run0Rows.map Grid.ofRows
private theorem box27084_2_gram2_run0_eq : (box27084_2_gram0_right.bind (run row27084Orientation.signs 3 0xb0a3b062a062)) = box27084_2_gram2_run0 := by decide +kernel

private theorem box27084_2_gram2_run : box27084_2_gram0_right.bind (run row27084Orientation.signs 3 0xb0a3b062a062) = box27084_2_gram2_run0 :=
  box27084_2_gram2_run0_eq

private def box27084_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_2_gram2_run0 0 0 4 6 (-116184976641594) false).map Grid.toRows)
private def box27084_2_gram2_left : Option (Grid 12) := box27084_2_gram2_leftRows.map Grid.ofRows
private theorem box27084_2_gram2_left_eq : splitChild? row27084Orientation.signs box27084_2_gram2_run0 0 0 4 6 (-116184976641594) false = box27084_2_gram2_left := by decide +kernel

private def box27084_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_2_gram2_run0 0 0 4 6 (-116184976641594) true).map Grid.toRows)
private def box27084_2_gram2_right : Option (Grid 12) := box27084_2_gram2_rightRows.map Grid.ofRows
private theorem box27084_2_gram2_right_eq : splitChild? row27084Orientation.signs box27084_2_gram2_run0 0 0 4 6 (-116184976641594) true = box27084_2_gram2_right := by decide +kernel

private theorem box27084_2_gram3_run : box27084_2_gram2_left.bind (run row27084Orientation.signs 0 0x0) = box27084_2_gram2_left :=
  run_from_zero row27084Orientation.signs 0 box27084_2_gram2_left

private def box27084_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_2_gram2_left 0 0 0 6 (157986727971557) false).map Grid.toRows)
private def box27084_2_gram3_left : Option (Grid 12) := box27084_2_gram3_leftRows.map Grid.ofRows
private theorem box27084_2_gram3_left_eq : splitChild? row27084Orientation.signs box27084_2_gram2_left 0 0 0 6 (157986727971557) false = box27084_2_gram3_left := by decide +kernel

private def box27084_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_2_gram2_left 0 0 0 6 (157986727971557) true).map Grid.toRows)
private def box27084_2_gram3_right : Option (Grid 12) := box27084_2_gram3_rightRows.map Grid.ofRows
private theorem box27084_2_gram3_right_eq : splitChild? row27084Orientation.signs box27084_2_gram2_left 0 0 0 6 (157986727971557) true = box27084_2_gram3_right := by decide +kernel

private def box27084_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_2_gram3_left.bind (run row27084Orientation.signs 16 0xa940a9b8a09790b6b096b9a37092908193212190a940b0a890b6b0a380a3a062))).map Grid.toRows)
private def box27084_2_gram4_run0 : Option (Grid 12) := box27084_2_gram4_run0Rows.map Grid.ofRows
private theorem box27084_2_gram4_run0_eq : (box27084_2_gram3_left.bind (run row27084Orientation.signs 16 0xa940a9b8a09790b6b096b9a37092908193212190a940b0a890b6b0a380a3a062)) = box27084_2_gram4_run0 := by decide +kernel

private theorem box27084_2_gram4_run : box27084_2_gram3_left.bind (run row27084Orientation.signs 16 0xa940a9b8a09790b6b096b9a37092908193212190a940b0a890b6b0a380a3a062) = box27084_2_gram4_run0 :=
  box27084_2_gram4_run0_eq

def box27084_2_gram4 : Tree 12 := .close 16 0xa940a9b8a09790b6b096b9a37092908193212190a940b0a890b6b0a380a3a062
private theorem box27084_2_gram4_checked : box27084_2_gram4.checkToFrom row27084Orientation.signs (fun _ => false) box27084_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box27084_2_gram4_run (by decide +kernel)

private def box27084_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_2_gram3_right.bind (run row27084Orientation.signs 2 0x70626120))).map Grid.toRows)
private def box27084_2_gram5_run0 : Option (Grid 12) := box27084_2_gram5_run0Rows.map Grid.ofRows
private theorem box27084_2_gram5_run0_eq : (box27084_2_gram3_right.bind (run row27084Orientation.signs 2 0x70626120)) = box27084_2_gram5_run0 := by decide +kernel

private theorem box27084_2_gram5_run : box27084_2_gram3_right.bind (run row27084Orientation.signs 2 0x70626120) = box27084_2_gram5_run0 :=
  box27084_2_gram5_run0_eq

private def box27084_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_2_gram5_run0 0 0 4 6 (-160540583750453) false).map Grid.toRows)
private def box27084_2_gram5_left : Option (Grid 12) := box27084_2_gram5_leftRows.map Grid.ofRows
private theorem box27084_2_gram5_left_eq : splitChild? row27084Orientation.signs box27084_2_gram5_run0 0 0 4 6 (-160540583750453) false = box27084_2_gram5_left := by decide +kernel

private def box27084_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_2_gram5_run0 0 0 4 6 (-160540583750453) true).map Grid.toRows)
private def box27084_2_gram5_right : Option (Grid 12) := box27084_2_gram5_rightRows.map Grid.ofRows
private theorem box27084_2_gram5_right_eq : splitChild? row27084Orientation.signs box27084_2_gram5_run0 0 0 4 6 (-160540583750453) true = box27084_2_gram5_right := by decide +kernel

private def box27084_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_2_gram5_left.bind (run row27084Orientation.signs 25 0xa097a094a96490437092a0629042a29142312130321093ba64a9a9b890b642a632a6a196b986a96486916341216063406140))).map Grid.toRows)
private def box27084_2_gram6_run0 : Option (Grid 12) := box27084_2_gram6_run0Rows.map Grid.ofRows
private theorem box27084_2_gram6_run0_eq : (box27084_2_gram5_left.bind (run row27084Orientation.signs 25 0xa097a094a96490437092a0629042a29142312130321093ba64a9a9b890b642a632a6a196b986a96486916341216063406140)) = box27084_2_gram6_run0 := by decide +kernel

private theorem box27084_2_gram6_run : box27084_2_gram5_left.bind (run row27084Orientation.signs 25 0xa097a094a96490437092a0629042a29142312130321093ba64a9a9b890b642a632a6a196b986a96486916341216063406140) = box27084_2_gram6_run0 :=
  box27084_2_gram6_run0_eq

def box27084_2_gram6 : Tree 12 := .close 25 0xa097a094a96490437092a0629042a29142312130321093ba64a9a9b890b642a632a6a196b986a96486916341216063406140
private theorem box27084_2_gram6_checked : box27084_2_gram6.checkToFrom row27084Orientation.signs (fun _ => false) box27084_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box27084_2_gram6_run (by decide +kernel)

private def box27084_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_2_gram5_right.bind (run row27084Orientation.signs 8 0x904393429042423193213240214042a6))).map Grid.toRows)
private def box27084_2_gram7_run0 : Option (Grid 12) := box27084_2_gram7_run0Rows.map Grid.ofRows
private theorem box27084_2_gram7_run0_eq : (box27084_2_gram5_right.bind (run row27084Orientation.signs 8 0x904393429042423193213240214042a6)) = box27084_2_gram7_run0 := by decide +kernel

private theorem box27084_2_gram7_run : box27084_2_gram5_right.bind (run row27084Orientation.signs 8 0x904393429042423193213240214042a6) = box27084_2_gram7_run0 :=
  box27084_2_gram7_run0_eq

def box27084_2_gram7 : Tree 12 := .close 8 0x904393429042423193213240214042a6
private theorem box27084_2_gram7_checked : box27084_2_gram7.checkToFrom row27084Orientation.signs (fun _ => false) box27084_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box27084_2_gram7_run (by decide +kernel)

def box27084_2_gram5 : Tree 12 := .split 2 0x70626120 4 6 (-160540583750453) box27084_2_gram6 box27084_2_gram7
private theorem box27084_2_gram5_checked : box27084_2_gram5.checkToFrom row27084Orientation.signs (fun _ => false) box27084_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box27084_2_gram5_run box27084_2_gram5_left_eq box27084_2_gram5_right_eq box27084_2_gram6_checked box27084_2_gram7_checked

def box27084_2_gram3 : Tree 12 := .split 0 0x0 0 6 (157986727971557) box27084_2_gram4 box27084_2_gram5
private theorem box27084_2_gram3_checked : box27084_2_gram3.checkToFrom row27084Orientation.signs (fun _ => false) box27084_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box27084_2_gram3_run box27084_2_gram3_left_eq box27084_2_gram3_right_eq box27084_2_gram4_checked box27084_2_gram5_checked

private def box27084_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_2_gram2_right.bind (run row27084Orientation.signs 7 0xb9a890a4a96464a8b043b4a64296))).map Grid.toRows)
private def box27084_2_gram8_run0 : Option (Grid 12) := box27084_2_gram8_run0Rows.map Grid.ofRows
private theorem box27084_2_gram8_run0_eq : (box27084_2_gram2_right.bind (run row27084Orientation.signs 7 0xb9a890a4a96464a8b043b4a64296)) = box27084_2_gram8_run0 := by decide +kernel

private theorem box27084_2_gram8_run : box27084_2_gram2_right.bind (run row27084Orientation.signs 7 0xb9a890a4a96464a8b043b4a64296) = box27084_2_gram8_run0 :=
  box27084_2_gram8_run0_eq

private def box27084_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_2_gram8_run0 0 0 0 6 (157986727971557) false).map Grid.toRows)
private def box27084_2_gram8_left : Option (Grid 12) := box27084_2_gram8_leftRows.map Grid.ofRows
private theorem box27084_2_gram8_left_eq : splitChild? row27084Orientation.signs box27084_2_gram8_run0 0 0 0 6 (157986727971557) false = box27084_2_gram8_left := by decide +kernel

private def box27084_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_2_gram8_run0 0 0 0 6 (157986727971557) true).map Grid.toRows)
private def box27084_2_gram8_right : Option (Grid 12) := box27084_2_gram8_rightRows.map Grid.ofRows
private theorem box27084_2_gram8_right_eq : splitChild? row27084Orientation.signs box27084_2_gram8_run0 0 0 0 6 (157986727971557) true = box27084_2_gram8_right := by decide +kernel

private def box27084_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_2_gram8_left.bind (run row27084Orientation.signs 5 0xa94090b6a096b0a3a062))).map Grid.toRows)
private def box27084_2_gram9_run0 : Option (Grid 12) := box27084_2_gram9_run0Rows.map Grid.ofRows
private theorem box27084_2_gram9_run0_eq : (box27084_2_gram8_left.bind (run row27084Orientation.signs 5 0xa94090b6a096b0a3a062)) = box27084_2_gram9_run0 := by decide +kernel

private theorem box27084_2_gram9_run : box27084_2_gram8_left.bind (run row27084Orientation.signs 5 0xa94090b6a096b0a3a062) = box27084_2_gram9_run0 :=
  box27084_2_gram9_run0_eq

def box27084_2_gram9 : Tree 12 := .close 5 0xa94090b6a096b0a3a062
private theorem box27084_2_gram9_checked : box27084_2_gram9.checkToFrom row27084Orientation.signs (fun _ => false) box27084_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box27084_2_gram9_run (by decide +kernel)

private def box27084_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_2_gram8_right.bind (run row27084Orientation.signs 13 0x642042a6426064204231213032103270215050a7709290b67062))).map Grid.toRows)
private def box27084_2_gram10_run0 : Option (Grid 12) := box27084_2_gram10_run0Rows.map Grid.ofRows
private theorem box27084_2_gram10_run0_eq : (box27084_2_gram8_right.bind (run row27084Orientation.signs 13 0x642042a6426064204231213032103270215050a7709290b67062)) = box27084_2_gram10_run0 := by decide +kernel

private theorem box27084_2_gram10_run : box27084_2_gram8_right.bind (run row27084Orientation.signs 13 0x642042a6426064204231213032103270215050a7709290b67062) = box27084_2_gram10_run0 :=
  box27084_2_gram10_run0_eq

def box27084_2_gram10 : Tree 12 := .close 13 0x642042a6426064204231213032103270215050a7709290b67062
private theorem box27084_2_gram10_checked : box27084_2_gram10.checkToFrom row27084Orientation.signs (fun _ => false) box27084_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box27084_2_gram10_run (by decide +kernel)

def box27084_2_gram8 : Tree 12 := .split 7 0xb9a890a4a96464a8b043b4a64296 0 6 (157986727971557) box27084_2_gram9 box27084_2_gram10
private theorem box27084_2_gram8_checked : box27084_2_gram8.checkToFrom row27084Orientation.signs (fun _ => false) box27084_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27084_2_gram8_run box27084_2_gram8_left_eq box27084_2_gram8_right_eq box27084_2_gram9_checked box27084_2_gram10_checked

def box27084_2_gram2 : Tree 12 := .split 3 0xb0a3b062a062 4 6 (-116184976641594) box27084_2_gram3 box27084_2_gram8
private theorem box27084_2_gram2_checked : box27084_2_gram2.checkToFrom row27084Orientation.signs (fun _ => false) box27084_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27084_2_gram2_run box27084_2_gram2_left_eq box27084_2_gram2_right_eq box27084_2_gram3_checked box27084_2_gram8_checked

def box27084_2_gram0 : Tree 12 := .split 13 0xa253b9828291215032104297a5b3a04395629041903150212150 0 6 (111077265083803) box27084_2_gram1 box27084_2_gram2
private theorem box27084_2_gram0_checked : box27084_2_gram0.checkToFrom row27084Orientation.signs (fun _ => false) box27084_2_start = true :=
  Tree.checkToFrom_split_eq box27084_2_gram0_run box27084_2_gram0_left_eq box27084_2_gram0_right_eq box27084_2_gram1_checked box27084_2_gram2_checked

def box27084_2 : CoherenceTree 12 := .box box27084_2_gram0

theorem box27084_2_checked : box27084_2.withAngles row27084Pattern row27084Orientation.signs row27084Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27084Pattern) (s := row27084Orientation.signs) (cuts := row27084Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27084_2_gram0)
    box27084_2_start_eq box27084_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
