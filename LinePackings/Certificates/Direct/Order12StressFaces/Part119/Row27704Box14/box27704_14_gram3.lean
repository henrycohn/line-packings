module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box14.Bounds

/-! # Gram checks for row 27704 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27704_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram2_left.bind (run row27704Orientation.signs 1 0xb083))).map Grid.toRows)
private def box27704_14_gram3_run0 : Option (Grid 12) := box27704_14_gram3_run0Rows.map Grid.ofRows
private theorem box27704_14_gram3_run0_eq : (box27704_14_gram2_left.bind (run row27704Orientation.signs 1 0xb083)) = box27704_14_gram3_run0 := by decide +kernel

private theorem box27704_14_gram3_run : box27704_14_gram2_left.bind (run row27704Orientation.signs 1 0xb083) = box27704_14_gram3_run0 :=
  box27704_14_gram3_run0_eq

private def box27704_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram3_run0 0 0 2 3 (60606597705365) false).map Grid.toRows)
private def box27704_14_gram3_left : Option (Grid 12) := box27704_14_gram3_leftRows.map Grid.ofRows
private theorem box27704_14_gram3_left_eq : splitChild? row27704Orientation.signs box27704_14_gram3_run0 0 0 2 3 (60606597705365) false = box27704_14_gram3_left := by decide +kernel

private def box27704_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram3_run0 0 0 2 3 (60606597705365) true).map Grid.toRows)
private def box27704_14_gram3_right : Option (Grid 12) := box27704_14_gram3_rightRows.map Grid.ofRows
private theorem box27704_14_gram3_right_eq : splitChild? row27704Orientation.signs box27704_14_gram3_run0 0 0 2 3 (60606597705365) true = box27704_14_gram3_right := by decide +kernel

private def box27704_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram3_left.bind (run row27704Orientation.signs 5 0xba81b13282b6b2632130))).map Grid.toRows)
private def box27704_14_gram4_run0 : Option (Grid 12) := box27704_14_gram4_run0Rows.map Grid.ofRows
private theorem box27704_14_gram4_run0_eq : (box27704_14_gram3_left.bind (run row27704Orientation.signs 5 0xba81b13282b6b2632130)) = box27704_14_gram4_run0 := by decide +kernel

private theorem box27704_14_gram4_run : box27704_14_gram3_left.bind (run row27704Orientation.signs 5 0xba81b13282b6b2632130) = box27704_14_gram4_run0 :=
  box27704_14_gram4_run0_eq

private def box27704_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram4_run0 0 0 0 8 (54794006694653) false).map Grid.toRows)
private def box27704_14_gram4_left : Option (Grid 12) := box27704_14_gram4_leftRows.map Grid.ofRows
private theorem box27704_14_gram4_left_eq : splitChild? row27704Orientation.signs box27704_14_gram4_run0 0 0 0 8 (54794006694653) false = box27704_14_gram4_left := by decide +kernel

private def box27704_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram4_run0 0 0 0 8 (54794006694653) true).map Grid.toRows)
private def box27704_14_gram4_right : Option (Grid 12) := box27704_14_gram4_rightRows.map Grid.ofRows
private theorem box27704_14_gram4_right_eq : splitChild? row27704Orientation.signs box27704_14_gram4_run0 0 0 0 8 (54794006694653) true = box27704_14_gram4_right := by decide +kernel

private def box27704_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram4_left.bind (run row27704Orientation.signs 23 0xb4519541543184904380b481a081408184909180b098a287a1b56193908361b2a382408187218490918021808230))).map Grid.toRows)
private def box27704_14_gram5_run0 : Option (Grid 12) := box27704_14_gram5_run0Rows.map Grid.ofRows
private theorem box27704_14_gram5_run0_eq : (box27704_14_gram4_left.bind (run row27704Orientation.signs 23 0xb4519541543184904380b481a081408184909180b098a287a1b56193908361b2a382408187218490918021808230)) = box27704_14_gram5_run0 := by decide +kernel

private theorem box27704_14_gram5_run : box27704_14_gram4_left.bind (run row27704Orientation.signs 23 0xb4519541543184904380b481a081408184909180b098a287a1b56193908361b2a382408187218490918021808230) = box27704_14_gram5_run0 :=
  box27704_14_gram5_run0_eq

private def box27704_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram5_run0 0 0 2 3 (44692479982037) false).map Grid.toRows)
private def box27704_14_gram5_left : Option (Grid 12) := box27704_14_gram5_leftRows.map Grid.ofRows
private theorem box27704_14_gram5_left_eq : splitChild? row27704Orientation.signs box27704_14_gram5_run0 0 0 2 3 (44692479982037) false = box27704_14_gram5_left := by decide +kernel

private def box27704_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram5_run0 0 0 2 3 (44692479982037) true).map Grid.toRows)
private def box27704_14_gram5_right : Option (Grid 12) := box27704_14_gram5_rightRows.map Grid.ofRows
private theorem box27704_14_gram5_right_eq : splitChild? row27704Orientation.signs box27704_14_gram5_run0 0 0 2 3 (44692479982037) true = box27704_14_gram5_right := by decide +kernel

private def box27704_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram5_left.bind (run row27704Orientation.signs 32 0x635465b354b343b26482638286326432b45164b054b0b480428050a9a0b8b398b0988296b19392838642ba32b03254a1a081b45164b042b0b980b480a48092b8b09882b6a1b5b9849283b263b482ba32b432b132b032a0326032a2814231a32182302130))).map Grid.toRows)
private def box27704_14_gram6_run0 : Option (Grid 12) := box27704_14_gram6_run0Rows.map Grid.ofRows
private theorem box27704_14_gram6_run0_eq : (box27704_14_gram5_left.bind (run row27704Orientation.signs 32 0x635465b354b343b26482638286326432b45164b054b0b480428050a9a0b8b398b0988296b19392838642ba32b03254a1a081b45164b042b0b980b480a48092b8b09882b6a1b5b9849283b263b482ba32b432b132b032a0326032a2814231a32182302130)) = box27704_14_gram6_run0 := by decide +kernel

private def box27704_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram6_run0.bind (run row27704Orientation.signs 18 0x635465b354b343b26482638286326432b45164b054b0b480428050a9a0b8b398b0988296))).map Grid.toRows)
private def box27704_14_gram6_run32 : Option (Grid 12) := box27704_14_gram6_run32Rows.map Grid.ofRows
private theorem box27704_14_gram6_run32_eq : (box27704_14_gram6_run0.bind (run row27704Orientation.signs 18 0x635465b354b343b26482638286326432b45164b054b0b480428050a9a0b8b398b0988296)) = box27704_14_gram6_run32 := by decide +kernel

private theorem box27704_14_gram6_run : box27704_14_gram5_left.bind (run row27704Orientation.signs 50 0x635465b354b343b26482638286326432b45164b054b0b480428050a9a0b8b398b0988296b19392838642ba32b03254a1a081b45164b042b0b980b480a48092b8b09882b6a1b5b9849283b263b482ba32b432b132b032a0326032a2814231a32182302130) = box27704_14_gram6_run32 :=
  run_from_eq row27704Orientation.signs 32 18 0x635465b354b343b26482638286326432b45164b054b0b480428050a9a0b8b398b0988296b19392838642ba32b03254a1a081b45164b042b0b980b480a48092b8b09882b6a1b5b9849283b263b482ba32b432b132b032a0326032a2814231a32182302130 box27704_14_gram6_run0_eq (box27704_14_gram6_run32_eq)

def box27704_14_gram6 : Tree 12 := .close 50 0x635465b354b343b26482638286326432b45164b054b0b480428050a9a0b8b398b0988296b19392838642ba32b03254a1a081b45164b042b0b980b480a48092b8b09882b6a1b5b9849283b263b482ba32b432b132b032a0326032a2814231a32182302130
private theorem box27704_14_gram6_checked : box27704_14_gram6.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram6_run (by decide +kernel)

private def box27704_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram5_right.bind (run row27704Orientation.signs 32 0x40a8a4b554b3b482a47254a1a081b451ba2154b08490a4804280a2b842a78296a1b5b08481939283b48291628632b132b03250b154a1a0814081b4519231ba218621a4804280a2b8a2878296a1b58193b2639163ba32b1326132b032a032923187218621a3212130))).map Grid.toRows)
private def box27704_14_gram7_run0 : Option (Grid 12) := box27704_14_gram7_run0Rows.map Grid.ofRows
private theorem box27704_14_gram7_run0_eq : (box27704_14_gram5_right.bind (run row27704Orientation.signs 32 0x40a8a4b554b3b482a47254a1a081b451ba2154b08490a4804280a2b842a78296a1b5b08481939283b48291628632b132b03250b154a1a0814081b4519231ba218621a4804280a2b8a2878296a1b58193b2639163ba32b1326132b032a032923187218621a3212130)) = box27704_14_gram7_run0 := by decide +kernel

private def box27704_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram7_run0.bind (run row27704Orientation.signs 20 0x40a8a4b554b3b482a47254a1a081b451ba2154b08490a4804280a2b842a78296a1b5b08481939283))).map Grid.toRows)
private def box27704_14_gram7_run32 : Option (Grid 12) := box27704_14_gram7_run32Rows.map Grid.ofRows
private theorem box27704_14_gram7_run32_eq : (box27704_14_gram7_run0.bind (run row27704Orientation.signs 20 0x40a8a4b554b3b482a47254a1a081b451ba2154b08490a4804280a2b842a78296a1b5b08481939283)) = box27704_14_gram7_run32 := by decide +kernel

private theorem box27704_14_gram7_run : box27704_14_gram5_right.bind (run row27704Orientation.signs 52 0x40a8a4b554b3b482a47254a1a081b451ba2154b08490a4804280a2b842a78296a1b5b08481939283b48291628632b132b03250b154a1a0814081b4519231ba218621a4804280a2b8a2878296a1b58193b2639163ba32b1326132b032a032923187218621a3212130) = box27704_14_gram7_run32 :=
  run_from_eq row27704Orientation.signs 32 20 0x40a8a4b554b3b482a47254a1a081b451ba2154b08490a4804280a2b842a78296a1b5b08481939283b48291628632b132b03250b154a1a0814081b4519231ba218621a4804280a2b8a2878296a1b58193b2639163ba32b1326132b032a032923187218621a3212130 box27704_14_gram7_run0_eq (box27704_14_gram7_run32_eq)

def box27704_14_gram7 : Tree 12 := .close 52 0x40a8a4b554b3b482a47254a1a081b451ba2154b08490a4804280a2b842a78296a1b5b08481939283b48291628632b132b03250b154a1a0814081b4519231ba218621a4804280a2b8a2878296a1b58193b2639163ba32b1326132b032a032923187218621a3212130
private theorem box27704_14_gram7_checked : box27704_14_gram7.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram7_run (by decide +kernel)

def box27704_14_gram5 : Tree 12 := .split 23 0xb4519541543184904380b481a081408184909180b098a287a1b56193908361b2a382408187218490918021808230 2 3 (44692479982037) box27704_14_gram6 box27704_14_gram7
private theorem box27704_14_gram5_checked : box27704_14_gram5.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram5_run box27704_14_gram5_left_eq box27704_14_gram5_right_eq box27704_14_gram6_checked box27704_14_gram7_checked

private def box27704_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram4_right.bind (run row27704Orientation.signs 11 0x84904380b4814081849040818490b098908340818130))).map Grid.toRows)
private def box27704_14_gram8_run0 : Option (Grid 12) := box27704_14_gram8_run0Rows.map Grid.ofRows
private theorem box27704_14_gram8_run0_eq : (box27704_14_gram4_right.bind (run row27704Orientation.signs 11 0x84904380b4814081849040818490b098908340818130)) = box27704_14_gram8_run0 := by decide +kernel

private theorem box27704_14_gram8_run : box27704_14_gram4_right.bind (run row27704Orientation.signs 11 0x84904380b4814081849040818490b098908340818130) = box27704_14_gram8_run0 :=
  box27704_14_gram8_run0_eq

private def box27704_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram8_run0 0 0 2 3 (44692479982037) false).map Grid.toRows)
private def box27704_14_gram8_left : Option (Grid 12) := box27704_14_gram8_leftRows.map Grid.ofRows
private theorem box27704_14_gram8_left_eq : splitChild? row27704Orientation.signs box27704_14_gram8_run0 0 0 2 3 (44692479982037) false = box27704_14_gram8_left := by decide +kernel

private def box27704_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram8_run0 0 0 2 3 (44692479982037) true).map Grid.toRows)
private def box27704_14_gram8_right : Option (Grid 12) := box27704_14_gram8_rightRows.map Grid.ofRows
private theorem box27704_14_gram8_right_eq : splitChild? row27704Orientation.signs box27704_14_gram8_run0 0 0 2 3 (44692479982037) true = box27704_14_gram8_right := by decide +kernel

private def box27704_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram8_left.bind (run row27704Orientation.signs 32 0x53425481428185215321218052b842a782b552b3a4815281854154b052b0a2b850a88296a1b5b0849283b4518541ba90b980b480a0b8b0a8829654a1a48186b9a0b9a1b592b3a081ba90b980b940a1b5b482ba32b132b032a032a081a321a28782b6b2634231923082302130))).map Grid.toRows)
private def box27704_14_gram9_run0 : Option (Grid 12) := box27704_14_gram9_run0Rows.map Grid.ofRows
private theorem box27704_14_gram9_run0_eq : (box27704_14_gram8_left.bind (run row27704Orientation.signs 32 0x53425481428185215321218052b842a782b552b3a4815281854154b052b0a2b850a88296a1b5b0849283b4518541ba90b980b480a0b8b0a8829654a1a48186b9a0b9a1b592b3a081ba90b980b940a1b5b482ba32b132b032a032a081a321a28782b6b2634231923082302130)) = box27704_14_gram9_run0 := by decide +kernel

private def box27704_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram9_run0.bind (run row27704Orientation.signs 22 0x53425481428185215321218052b842a782b552b3a4815281854154b052b0a2b850a88296a1b5b0849283b451))).map Grid.toRows)
private def box27704_14_gram9_run32 : Option (Grid 12) := box27704_14_gram9_run32Rows.map Grid.ofRows
private theorem box27704_14_gram9_run32_eq : (box27704_14_gram9_run0.bind (run row27704Orientation.signs 22 0x53425481428185215321218052b842a782b552b3a4815281854154b052b0a2b850a88296a1b5b0849283b451)) = box27704_14_gram9_run32 := by decide +kernel

private theorem box27704_14_gram9_run : box27704_14_gram8_left.bind (run row27704Orientation.signs 54 0x53425481428185215321218052b842a782b552b3a4815281854154b052b0a2b850a88296a1b5b0849283b4518541ba90b980b480a0b8b0a8829654a1a48186b9a0b9a1b592b3a081ba90b980b940a1b5b482ba32b132b032a032a081a321a28782b6b2634231923082302130) = box27704_14_gram9_run32 :=
  run_from_eq row27704Orientation.signs 32 22 0x53425481428185215321218052b842a782b552b3a4815281854154b052b0a2b850a88296a1b5b0849283b4518541ba90b980b480a0b8b0a8829654a1a48186b9a0b9a1b592b3a081ba90b980b940a1b5b482ba32b132b032a032a081a321a28782b6b2634231923082302130 box27704_14_gram9_run0_eq (box27704_14_gram9_run32_eq)

def box27704_14_gram9 : Tree 12 := .close 54 0x53425481428185215321218052b842a782b552b3a4815281854154b052b0a2b850a88296a1b5b0849283b4518541ba90b980b480a0b8b0a8829654a1a48186b9a0b9a1b592b3a081ba90b980b940a1b5b482ba32b132b032a032a081a321a28782b6b2634231923082302130
private theorem box27704_14_gram9_checked : box27704_14_gram9.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram9_run (by decide +kernel)

private def box27704_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram8_right.bind (run row27704Orientation.signs 32 0xb042b24042a7b4a5b084b482a472a4814281b451ba2154b0a2b8a1b582b4b084a274b482a472a481b451ba21502154b842a7a1b5a27452b3b482a47252a1a481b4518541ba21a2b842a7a1b554a1a481ba21a2b8a1b5ba21a1b5b132ba21a287a1b5b263b132b0324281872182302130))).map Grid.toRows)
private def box27704_14_gram10_run0 : Option (Grid 12) := box27704_14_gram10_run0Rows.map Grid.ofRows
private theorem box27704_14_gram10_run0_eq : (box27704_14_gram8_right.bind (run row27704Orientation.signs 32 0xb042b24042a7b4a5b084b482a472a4814281b451ba2154b0a2b8a1b582b4b084a274b482a472a481b451ba21502154b842a7a1b5a27452b3b482a47252a1a481b4518541ba21a2b842a7a1b554a1a481ba21a2b8a1b5ba21a1b5b132ba21a287a1b5b263b132b0324281872182302130)) = box27704_14_gram10_run0 := by decide +kernel

private def box27704_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram10_run0.bind (run row27704Orientation.signs 24 0xb042b24042a7b4a5b084b482a472a4814281b451ba2154b0a2b8a1b582b4b084a274b482a472a481b451ba21502154b8))).map Grid.toRows)
private def box27704_14_gram10_run32 : Option (Grid 12) := box27704_14_gram10_run32Rows.map Grid.ofRows
private theorem box27704_14_gram10_run32_eq : (box27704_14_gram10_run0.bind (run row27704Orientation.signs 24 0xb042b24042a7b4a5b084b482a472a4814281b451ba2154b0a2b8a1b582b4b084a274b482a472a481b451ba21502154b8)) = box27704_14_gram10_run32 := by decide +kernel

private theorem box27704_14_gram10_run : box27704_14_gram8_right.bind (run row27704Orientation.signs 56 0xb042b24042a7b4a5b084b482a472a4814281b451ba2154b0a2b8a1b582b4b084a274b482a472a481b451ba21502154b842a7a1b5a27452b3b482a47252a1a481b4518541ba21a2b842a7a1b554a1a481ba21a2b8a1b5ba21a1b5b132ba21a287a1b5b263b132b0324281872182302130) = box27704_14_gram10_run32 :=
  run_from_eq row27704Orientation.signs 32 24 0xb042b24042a7b4a5b084b482a472a4814281b451ba2154b0a2b8a1b582b4b084a274b482a472a481b451ba21502154b842a7a1b5a27452b3b482a47252a1a481b4518541ba21a2b842a7a1b554a1a481ba21a2b8a1b5ba21a1b5b132ba21a287a1b5b263b132b0324281872182302130 box27704_14_gram10_run0_eq (box27704_14_gram10_run32_eq)

def box27704_14_gram10 : Tree 12 := .close 56 0xb042b24042a7b4a5b084b482a472a4814281b451ba2154b0a2b8a1b582b4b084a274b482a472a481b451ba21502154b842a7a1b5a27452b3b482a47252a1a481b4518541ba21a2b842a7a1b554a1a481ba21a2b8a1b5ba21a1b5b132ba21a287a1b5b263b132b0324281872182302130
private theorem box27704_14_gram10_checked : box27704_14_gram10.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram10_run (by decide +kernel)

def box27704_14_gram8 : Tree 12 := .split 11 0x84904380b4814081849040818490b098908340818130 2 3 (44692479982037) box27704_14_gram9 box27704_14_gram10
private theorem box27704_14_gram8_checked : box27704_14_gram8.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram8_run box27704_14_gram8_left_eq box27704_14_gram8_right_eq box27704_14_gram9_checked box27704_14_gram10_checked

def box27704_14_gram4 : Tree 12 := .split 5 0xba81b13282b6b2632130 0 8 (54794006694653) box27704_14_gram5 box27704_14_gram8
private theorem box27704_14_gram4_checked : box27704_14_gram4.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram4_run box27704_14_gram4_left_eq box27704_14_gram4_right_eq box27704_14_gram5_checked box27704_14_gram8_checked

private def box27704_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram3_right.bind (run row27704Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27704_14_gram11_run0 : Option (Grid 12) := box27704_14_gram11_run0Rows.map Grid.ofRows
private theorem box27704_14_gram11_run0_eq : (box27704_14_gram3_right.bind (run row27704Orientation.signs 1 0x2130)) = box27704_14_gram11_run0 := by decide +kernel

private theorem box27704_14_gram11_run : box27704_14_gram3_right.bind (run row27704Orientation.signs 1 0x2130) = box27704_14_gram11_run0 :=
  box27704_14_gram11_run0_eq

private def box27704_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram11_run0 0 0 0 8 (54794006694653) false).map Grid.toRows)
private def box27704_14_gram11_left : Option (Grid 12) := box27704_14_gram11_leftRows.map Grid.ofRows
private theorem box27704_14_gram11_left_eq : splitChild? row27704Orientation.signs box27704_14_gram11_run0 0 0 0 8 (54794006694653) false = box27704_14_gram11_left := by decide +kernel

private def box27704_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram11_run0 0 0 0 8 (54794006694653) true).map Grid.toRows)
private def box27704_14_gram11_right : Option (Grid 12) := box27704_14_gram11_rightRows.map Grid.ofRows
private theorem box27704_14_gram11_right_eq : splitChild? row27704Orientation.signs box27704_14_gram11_run0 0 0 0 8 (54794006694653) true = box27704_14_gram11_right := by decide +kernel

private def box27704_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram11_left.bind (run row27704Orientation.signs 7 0x4081849040818490918090834081))).map Grid.toRows)
private def box27704_14_gram12_run0 : Option (Grid 12) := box27704_14_gram12_run0Rows.map Grid.ofRows
private theorem box27704_14_gram12_run0_eq : (box27704_14_gram11_left.bind (run row27704Orientation.signs 7 0x4081849040818490918090834081)) = box27704_14_gram12_run0 := by decide +kernel

private theorem box27704_14_gram12_run : box27704_14_gram11_left.bind (run row27704Orientation.signs 7 0x4081849040818490918090834081) = box27704_14_gram12_run0 :=
  box27704_14_gram12_run0_eq

private def box27704_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram12_run0 0 0 2 3 (76520715428693) false).map Grid.toRows)
private def box27704_14_gram12_left : Option (Grid 12) := box27704_14_gram12_leftRows.map Grid.ofRows
private theorem box27704_14_gram12_left_eq : splitChild? row27704Orientation.signs box27704_14_gram12_run0 0 0 2 3 (76520715428693) false = box27704_14_gram12_left := by decide +kernel

private def box27704_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram12_run0 0 0 2 3 (76520715428693) true).map Grid.toRows)
private def box27704_14_gram12_right : Option (Grid 12) := box27704_14_gram12_rightRows.map Grid.ofRows
private theorem box27704_14_gram12_right_eq : splitChild? row27704Orientation.signs box27704_14_gram12_run0 0 0 2 3 (76520715428693) true = box27704_14_gram12_right := by decide +kernel

private def box27704_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram12_left.bind (run row27704Orientation.signs 32 0xa2b842a78296a1b59283a081ba21a480a2b88296a1b59283a032a081ba21a321a2b88296a1b59283ba218296a1b59283ba218296a1b59283ba218296a1b59283ba2186218296a1b59283ba218296a1b5ba218621a1b56132ba81b48161b2b132b263a287b2969231872182302130))).map Grid.toRows)
private def box27704_14_gram13_run0 : Option (Grid 12) := box27704_14_gram13_run0Rows.map Grid.ofRows
private theorem box27704_14_gram13_run0_eq : (box27704_14_gram12_left.bind (run row27704Orientation.signs 32 0xa2b842a78296a1b59283a081ba21a480a2b88296a1b59283a032a081ba21a321a2b88296a1b59283ba218296a1b59283ba218296a1b59283ba218296a1b59283ba2186218296a1b59283ba218296a1b5ba218621a1b56132ba81b48161b2b132b263a287b2969231872182302130)) = box27704_14_gram13_run0 := by decide +kernel

private def box27704_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram13_run0.bind (run row27704Orientation.signs 23 0xa2b842a78296a1b59283a081ba21a480a2b88296a1b59283a032a081ba21a321a2b88296a1b59283ba218296a1b5))).map Grid.toRows)
private def box27704_14_gram13_run32 : Option (Grid 12) := box27704_14_gram13_run32Rows.map Grid.ofRows
private theorem box27704_14_gram13_run32_eq : (box27704_14_gram13_run0.bind (run row27704Orientation.signs 23 0xa2b842a78296a1b59283a081ba21a480a2b88296a1b59283a032a081ba21a321a2b88296a1b59283ba218296a1b5)) = box27704_14_gram13_run32 := by decide +kernel

private theorem box27704_14_gram13_run : box27704_14_gram12_left.bind (run row27704Orientation.signs 55 0xa2b842a78296a1b59283a081ba21a480a2b88296a1b59283a032a081ba21a321a2b88296a1b59283ba218296a1b59283ba218296a1b59283ba218296a1b59283ba2186218296a1b59283ba218296a1b5ba218621a1b56132ba81b48161b2b132b263a287b2969231872182302130) = box27704_14_gram13_run32 :=
  run_from_eq row27704Orientation.signs 32 23 0xa2b842a78296a1b59283a081ba21a480a2b88296a1b59283a032a081ba21a321a2b88296a1b59283ba218296a1b59283ba218296a1b59283ba218296a1b59283ba2186218296a1b59283ba218296a1b5ba218621a1b56132ba81b48161b2b132b263a287b2969231872182302130 box27704_14_gram13_run0_eq (box27704_14_gram13_run32_eq)

private def box27704_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram13_run32 0 0 0 8 (43755762762663) false).map Grid.toRows)
private def box27704_14_gram13_left : Option (Grid 12) := box27704_14_gram13_leftRows.map Grid.ofRows
private theorem box27704_14_gram13_left_eq : splitChild? row27704Orientation.signs box27704_14_gram13_run32 0 0 0 8 (43755762762663) false = box27704_14_gram13_left := by decide +kernel

private def box27704_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram13_run32 0 0 0 8 (43755762762663) true).map Grid.toRows)
private def box27704_14_gram13_right : Option (Grid 12) := box27704_14_gram13_rightRows.map Grid.ofRows
private theorem box27704_14_gram13_right_eq : splitChild? row27704Orientation.signs box27704_14_gram13_run32 0 0 0 8 (43755762762663) true = box27704_14_gram13_right := by decide +kernel

private def box27704_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram13_left.bind (run row27704Orientation.signs 17 0xa274a472a4804280a2b842a7a28782969283a0814081872186218490a48082308130))).map Grid.toRows)
private def box27704_14_gram14_run0 : Option (Grid 12) := box27704_14_gram14_run0Rows.map Grid.ofRows
private theorem box27704_14_gram14_run0_eq : (box27704_14_gram13_left.bind (run row27704Orientation.signs 17 0xa274a472a4804280a2b842a7a28782969283a0814081872186218490a48082308130)) = box27704_14_gram14_run0 := by decide +kernel

private theorem box27704_14_gram14_run : box27704_14_gram13_left.bind (run row27704Orientation.signs 17 0xa274a472a4804280a2b842a7a28782969283a0814081872186218490a48082308130) = box27704_14_gram14_run0 :=
  box27704_14_gram14_run0_eq

def box27704_14_gram14 : Tree 12 := .close 17 0xa274a472a4804280a2b842a7a28782969283a0814081872186218490a48082308130
private theorem box27704_14_gram14_checked : box27704_14_gram14.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram14_run (by decide +kernel)

private def box27704_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram13_right.bind (run row27704Orientation.signs 32 0x82b6b2a582a452a4ba84a284a27454b352b3b482a47254a152a14281b45154318490a48082404320a2b852a742a7a1b5a2749083b182a4724281a0814081ba218490a480438082308130))).map Grid.toRows)
private def box27704_14_gram15_run0 : Option (Grid 12) := box27704_14_gram15_run0Rows.map Grid.ofRows
private theorem box27704_14_gram15_run0_eq : (box27704_14_gram13_right.bind (run row27704Orientation.signs 32 0x82b6b2a582a452a4ba84a284a27454b352b3b482a47254a152a14281b45154318490a48082404320a2b852a742a7a1b5a2749083b182a4724281a0814081ba218490a480438082308130)) = box27704_14_gram15_run0 := by decide +kernel

private def box27704_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram15_run0.bind (run row27704Orientation.signs 5 0x82b6b2a582a452a4ba84))).map Grid.toRows)
private def box27704_14_gram15_run32 : Option (Grid 12) := box27704_14_gram15_run32Rows.map Grid.ofRows
private theorem box27704_14_gram15_run32_eq : (box27704_14_gram15_run0.bind (run row27704Orientation.signs 5 0x82b6b2a582a452a4ba84)) = box27704_14_gram15_run32 := by decide +kernel

private theorem box27704_14_gram15_run : box27704_14_gram13_right.bind (run row27704Orientation.signs 37 0x82b6b2a582a452a4ba84a284a27454b352b3b482a47254a152a14281b45154318490a48082404320a2b852a742a7a1b5a2749083b182a4724281a0814081ba218490a480438082308130) = box27704_14_gram15_run32 :=
  run_from_eq row27704Orientation.signs 32 5 0x82b6b2a582a452a4ba84a284a27454b352b3b482a47254a152a14281b45154318490a48082404320a2b852a742a7a1b5a2749083b182a4724281a0814081ba218490a480438082308130 box27704_14_gram15_run0_eq (box27704_14_gram15_run32_eq)

def box27704_14_gram15 : Tree 12 := .close 37 0x82b6b2a582a452a4ba84a284a27454b352b3b482a47254a152a14281b45154318490a48082404320a2b852a742a7a1b5a2749083b182a4724281a0814081ba218490a480438082308130
private theorem box27704_14_gram15_checked : box27704_14_gram15.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram15_run (by decide +kernel)

def box27704_14_gram13 : Tree 12 := .split 55 0xa2b842a78296a1b59283a081ba21a480a2b88296a1b59283a032a081ba21a321a2b88296a1b59283ba218296a1b59283ba218296a1b59283ba218296a1b59283ba2186218296a1b59283ba218296a1b5ba218621a1b56132ba81b48161b2b132b263a287b2969231872182302130 0 8 (43755762762663) box27704_14_gram14 box27704_14_gram15
private theorem box27704_14_gram13_checked : box27704_14_gram13.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram13_run box27704_14_gram13_left_eq box27704_14_gram13_right_eq box27704_14_gram14_checked box27704_14_gram15_checked

private def box27704_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram12_right.bind (run row27704Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27704_14_gram16_run0 : Option (Grid 12) := box27704_14_gram16_run0Rows.map Grid.ofRows
private theorem box27704_14_gram16_run0_eq : (box27704_14_gram12_right.bind (run row27704Orientation.signs 1 0x2130)) = box27704_14_gram16_run0 := by decide +kernel

private theorem box27704_14_gram16_run : box27704_14_gram12_right.bind (run row27704Orientation.signs 1 0x2130) = box27704_14_gram16_run0 :=
  box27704_14_gram16_run0_eq

private def box27704_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram16_run0 0 0 0 8 (43755762762663) false).map Grid.toRows)
private def box27704_14_gram16_left : Option (Grid 12) := box27704_14_gram16_leftRows.map Grid.ofRows
private theorem box27704_14_gram16_left_eq : splitChild? row27704Orientation.signs box27704_14_gram16_run0 0 0 0 8 (43755762762663) false = box27704_14_gram16_left := by decide +kernel

private def box27704_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram16_run0 0 0 0 8 (43755762762663) true).map Grid.toRows)
private def box27704_14_gram16_right : Option (Grid 12) := box27704_14_gram16_rightRows.map Grid.ofRows
private theorem box27704_14_gram16_right_eq : splitChild? row27704Orientation.signs box27704_14_gram16_run0 0 0 0 8 (43755762762663) true = box27704_14_gram16_right := by decide +kernel

private def box27704_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram16_left.bind (run row27704Orientation.signs 32 0x842142a7a261a480a6b8a165a082ba21a6218621a6b8a2b8a1b5a27465b3b18261324281ba218620612065b860988296a1b5ba818621a27461b2b18285415431a4804380b2634281a08192318490b296b193619391839083a0824081928082308130))).map Grid.toRows)
private def box27704_14_gram17_run0 : Option (Grid 12) := box27704_14_gram17_run0Rows.map Grid.ofRows
private theorem box27704_14_gram17_run0_eq : (box27704_14_gram16_left.bind (run row27704Orientation.signs 32 0x842142a7a261a480a6b8a165a082ba21a6218621a6b8a2b8a1b5a27465b3b18261324281ba218620612065b860988296a1b5ba818621a27461b2b18285415431a4804380b2634281a08192318490b296b193619391839083a0824081928082308130)) = box27704_14_gram17_run0 := by decide +kernel

private def box27704_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram17_run0.bind (run row27704Orientation.signs 17 0x842142a7a261a480a6b8a165a082ba21a6218621a6b8a2b8a1b5a27465b3b1826132))).map Grid.toRows)
private def box27704_14_gram17_run32 : Option (Grid 12) := box27704_14_gram17_run32Rows.map Grid.ofRows
private theorem box27704_14_gram17_run32_eq : (box27704_14_gram17_run0.bind (run row27704Orientation.signs 17 0x842142a7a261a480a6b8a165a082ba21a6218621a6b8a2b8a1b5a27465b3b1826132)) = box27704_14_gram17_run32 := by decide +kernel

private theorem box27704_14_gram17_run : box27704_14_gram16_left.bind (run row27704Orientation.signs 49 0x842142a7a261a480a6b8a165a082ba21a6218621a6b8a2b8a1b5a27465b3b18261324281ba218620612065b860988296a1b5ba818621a27461b2b18285415431a4804380b2634281a08192318490b296b193619391839083a0824081928082308130) = box27704_14_gram17_run32 :=
  run_from_eq row27704Orientation.signs 32 17 0x842142a7a261a480a6b8a165a082ba21a6218621a6b8a2b8a1b5a27465b3b18261324281ba218620612065b860988296a1b5ba818621a27461b2b18285415431a4804380b2634281a08192318490b296b193619391839083a0824081928082308130 box27704_14_gram17_run0_eq (box27704_14_gram17_run32_eq)

def box27704_14_gram17 : Tree 12 := .close 49 0x842142a7a261a480a6b8a165a082ba21a6218621a6b8a2b8a1b5a27465b3b18261324281ba218620612065b860988296a1b5ba818621a27461b2b18285415431a4804380b2634281a08192318490b296b193619391839083a0824081928082308130
private theorem box27704_14_gram17_checked : box27704_14_gram17.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram17_run (by decide +kernel)

private def box27704_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram16_right.bind (run row27704Orientation.signs 32 0x42a7a2814281a480a16565b38193a0824081a6219180a6b865b8a2b8a1b5a2748193ba2186218490a4809180a1b5a0826132ba81a27461b38193b182b13242814081854154318490a480438091808193b263a082a081408184909180a287b2969283908382308130))).map Grid.toRows)
private def box27704_14_gram18_run0 : Option (Grid 12) := box27704_14_gram18_run0Rows.map Grid.ofRows
private theorem box27704_14_gram18_run0_eq : (box27704_14_gram16_right.bind (run row27704Orientation.signs 32 0x42a7a2814281a480a16565b38193a0824081a6219180a6b865b8a2b8a1b5a2748193ba2186218490a4809180a1b5a0826132ba81a27461b38193b182b13242814081854154318490a480438091808193b263a082a081408184909180a287b2969283908382308130)) = box27704_14_gram18_run0 := by decide +kernel

private def box27704_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram18_run0.bind (run row27704Orientation.signs 20 0x42a7a2814281a480a16565b38193a0824081a6219180a6b865b8a2b8a1b5a2748193ba2186218490))).map Grid.toRows)
private def box27704_14_gram18_run32 : Option (Grid 12) := box27704_14_gram18_run32Rows.map Grid.ofRows
private theorem box27704_14_gram18_run32_eq : (box27704_14_gram18_run0.bind (run row27704Orientation.signs 20 0x42a7a2814281a480a16565b38193a0824081a6219180a6b865b8a2b8a1b5a2748193ba2186218490)) = box27704_14_gram18_run32 := by decide +kernel

private theorem box27704_14_gram18_run : box27704_14_gram16_right.bind (run row27704Orientation.signs 52 0x42a7a2814281a480a16565b38193a0824081a6219180a6b865b8a2b8a1b5a2748193ba2186218490a4809180a1b5a0826132ba81a27461b38193b182b13242814081854154318490a480438091808193b263a082a081408184909180a287b2969283908382308130) = box27704_14_gram18_run32 :=
  run_from_eq row27704Orientation.signs 32 20 0x42a7a2814281a480a16565b38193a0824081a6219180a6b865b8a2b8a1b5a2748193ba2186218490a4809180a1b5a0826132ba81a27461b38193b182b13242814081854154318490a480438091808193b263a082a081408184909180a287b2969283908382308130 box27704_14_gram18_run0_eq (box27704_14_gram18_run32_eq)

def box27704_14_gram18 : Tree 12 := .close 52 0x42a7a2814281a480a16565b38193a0824081a6219180a6b865b8a2b8a1b5a2748193ba2186218490a4809180a1b5a0826132ba81a27461b38193b182b13242814081854154318490a480438091808193b263a082a081408184909180a287b2969283908382308130
private theorem box27704_14_gram18_checked : box27704_14_gram18.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram18_run (by decide +kernel)

def box27704_14_gram16 : Tree 12 := .split 1 0x2130 0 8 (43755762762663) box27704_14_gram17 box27704_14_gram18
private theorem box27704_14_gram16_checked : box27704_14_gram16.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram16_run box27704_14_gram16_left_eq box27704_14_gram16_right_eq box27704_14_gram17_checked box27704_14_gram18_checked

def box27704_14_gram12 : Tree 12 := .split 7 0x4081849040818490918090834081 2 3 (76520715428693) box27704_14_gram13 box27704_14_gram16
private theorem box27704_14_gram12_checked : box27704_14_gram12.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram12_run box27704_14_gram12_left_eq box27704_14_gram12_right_eq box27704_14_gram13_checked box27704_14_gram16_checked

private def box27704_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram11_right.bind (run row27704Orientation.signs 10 0x40818490b2964081923184909180908340818130))).map Grid.toRows)
private def box27704_14_gram19_run0 : Option (Grid 12) := box27704_14_gram19_run0Rows.map Grid.ofRows
private theorem box27704_14_gram19_run0_eq : (box27704_14_gram11_right.bind (run row27704Orientation.signs 10 0x40818490b2964081923184909180908340818130)) = box27704_14_gram19_run0 := by decide +kernel

private theorem box27704_14_gram19_run : box27704_14_gram11_right.bind (run row27704Orientation.signs 10 0x40818490b2964081923184909180908340818130) = box27704_14_gram19_run0 :=
  box27704_14_gram19_run0_eq

private def box27704_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram19_run0 0 0 2 3 (76520715428693) false).map Grid.toRows)
private def box27704_14_gram19_left : Option (Grid 12) := box27704_14_gram19_leftRows.map Grid.ofRows
private theorem box27704_14_gram19_left_eq : splitChild? row27704Orientation.signs box27704_14_gram19_run0 0 0 2 3 (76520715428693) false = box27704_14_gram19_left := by decide +kernel

private def box27704_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram19_run0 0 0 2 3 (76520715428693) true).map Grid.toRows)
private def box27704_14_gram19_right : Option (Grid 12) := box27704_14_gram19_rightRows.map Grid.ofRows
private theorem box27704_14_gram19_right_eq : splitChild? row27704Orientation.signs box27704_14_gram19_run0 0 0 2 3 (76520715428693) true = box27704_14_gram19_right := by decide +kernel

private def box27704_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram19_left.bind (run row27704Orientation.signs 4 0xba81b132b2632130))).map Grid.toRows)
private def box27704_14_gram20_run0 : Option (Grid 12) := box27704_14_gram20_run0Rows.map Grid.ofRows
private theorem box27704_14_gram20_run0_eq : (box27704_14_gram19_left.bind (run row27704Orientation.signs 4 0xba81b132b2632130)) = box27704_14_gram20_run0 := by decide +kernel

private theorem box27704_14_gram20_run : box27704_14_gram19_left.bind (run row27704Orientation.signs 4 0xba81b132b2632130) = box27704_14_gram20_run0 :=
  box27704_14_gram20_run0_eq

private def box27704_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram20_run0 0 0 0 8 (65832250626642) false).map Grid.toRows)
private def box27704_14_gram20_left : Option (Grid 12) := box27704_14_gram20_leftRows.map Grid.ofRows
private theorem box27704_14_gram20_left_eq : splitChild? row27704Orientation.signs box27704_14_gram20_run0 0 0 0 8 (65832250626642) false = box27704_14_gram20_left := by decide +kernel

private def box27704_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram20_run0 0 0 0 8 (65832250626642) true).map Grid.toRows)
private def box27704_14_gram20_right : Option (Grid 12) := box27704_14_gram20_rightRows.map Grid.ofRows
private theorem box27704_14_gram20_right_eq : splitChild? row27704Orientation.signs box27704_14_gram20_run0 0 0 0 8 (65832250626642) true = box27704_14_gram20_right := by decide +kernel

private def box27704_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram20_left.bind (run row27704Orientation.signs 27 0xa274a472a281a48042a7a1b5a274a082a472a2814281a0814081ba218490a480a287a1b59083b182a08287424281a081408182308130))).map Grid.toRows)
private def box27704_14_gram21_run0 : Option (Grid 12) := box27704_14_gram21_run0Rows.map Grid.ofRows
private theorem box27704_14_gram21_run0_eq : (box27704_14_gram20_left.bind (run row27704Orientation.signs 27 0xa274a472a281a48042a7a1b5a274a082a472a2814281a0814081ba218490a480a287a1b59083b182a08287424281a081408182308130)) = box27704_14_gram21_run0 := by decide +kernel

private theorem box27704_14_gram21_run : box27704_14_gram20_left.bind (run row27704Orientation.signs 27 0xa274a472a281a48042a7a1b5a274a082a472a2814281a0814081ba218490a480a287a1b59083b182a08287424281a081408182308130) = box27704_14_gram21_run0 :=
  box27704_14_gram21_run0_eq

def box27704_14_gram21 : Tree 12 := .close 27 0xa274a472a281a48042a7a1b5a274a082a472a2814281a0814081ba218490a480a287a1b59083b182a08287424281a081408182308130
private theorem box27704_14_gram21_checked : box27704_14_gram21.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram21_run (by decide +kernel)

private def box27704_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram20_right.bind (run row27704Orientation.signs 18 0x82a4a284a274a472a481a28142818490a287a1b59083b182874242814081849082308130))).map Grid.toRows)
private def box27704_14_gram22_run0 : Option (Grid 12) := box27704_14_gram22_run0Rows.map Grid.ofRows
private theorem box27704_14_gram22_run0_eq : (box27704_14_gram20_right.bind (run row27704Orientation.signs 18 0x82a4a284a274a472a481a28142818490a287a1b59083b182874242814081849082308130)) = box27704_14_gram22_run0 := by decide +kernel

private theorem box27704_14_gram22_run : box27704_14_gram20_right.bind (run row27704Orientation.signs 18 0x82a4a284a274a472a481a28142818490a287a1b59083b182874242814081849082308130) = box27704_14_gram22_run0 :=
  box27704_14_gram22_run0_eq

def box27704_14_gram22 : Tree 12 := .close 18 0x82a4a284a274a472a481a28142818490a287a1b59083b182874242814081849082308130
private theorem box27704_14_gram22_checked : box27704_14_gram22.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram22_run (by decide +kernel)

def box27704_14_gram20 : Tree 12 := .split 4 0xba81b132b2632130 0 8 (65832250626642) box27704_14_gram21 box27704_14_gram22
private theorem box27704_14_gram20_checked : box27704_14_gram20.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram20_run box27704_14_gram20_left_eq box27704_14_gram20_right_eq box27704_14_gram21_checked box27704_14_gram22_checked

private def box27704_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram19_right.bind (run row27704Orientation.signs 8 0x61b2b132b263b2969283613282302130))).map Grid.toRows)
private def box27704_14_gram23_run0 : Option (Grid 12) := box27704_14_gram23_run0Rows.map Grid.ofRows
private theorem box27704_14_gram23_run0_eq : (box27704_14_gram19_right.bind (run row27704Orientation.signs 8 0x61b2b132b263b2969283613282302130)) = box27704_14_gram23_run0 := by decide +kernel

private theorem box27704_14_gram23_run : box27704_14_gram19_right.bind (run row27704Orientation.signs 8 0x61b2b132b263b2969283613282302130) = box27704_14_gram23_run0 :=
  box27704_14_gram23_run0_eq

private def box27704_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram23_run0 0 0 0 8 (65832250626642) false).map Grid.toRows)
private def box27704_14_gram23_left : Option (Grid 12) := box27704_14_gram23_leftRows.map Grid.ofRows
private theorem box27704_14_gram23_left_eq : splitChild? row27704Orientation.signs box27704_14_gram23_run0 0 0 0 8 (65832250626642) false = box27704_14_gram23_left := by decide +kernel

private def box27704_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram23_run0 0 0 0 8 (65832250626642) true).map Grid.toRows)
private def box27704_14_gram23_right : Option (Grid 12) := box27704_14_gram23_rightRows.map Grid.ofRows
private theorem box27704_14_gram23_right_eq : splitChild? row27704Orientation.signs box27704_14_gram23_run0 0 0 0 8 (65832250626642) true = box27704_14_gram23_right := by decide +kernel

private def box27704_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram23_left.bind (run row27704Orientation.signs 32 0xa084a082a472a281a165a274a621a490a6b8a1b5a27465b3a082ba32a681a49065b8a274a382a0824281854154318621a490a4804380a287a08287426132849061206098a2879083b18287428632428140818621849082308130))).map Grid.toRows)
private def box27704_14_gram24_run0 : Option (Grid 12) := box27704_14_gram24_run0Rows.map Grid.ofRows
private theorem box27704_14_gram24_run0_eq : (box27704_14_gram23_left.bind (run row27704Orientation.signs 32 0xa084a082a472a281a165a274a621a490a6b8a1b5a27465b3a082ba32a681a49065b8a274a382a0824281854154318621a490a4804380a287a08287426132849061206098a2879083b18287428632428140818621849082308130)) = box27704_14_gram24_run0 := by decide +kernel

private def box27704_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram24_run0.bind (run row27704Orientation.signs 13 0xa084a082a472a281a165a274a621a490a6b8a1b5a27465b3a082))).map Grid.toRows)
private def box27704_14_gram24_run32 : Option (Grid 12) := box27704_14_gram24_run32Rows.map Grid.ofRows
private theorem box27704_14_gram24_run32_eq : (box27704_14_gram24_run0.bind (run row27704Orientation.signs 13 0xa084a082a472a281a165a274a621a490a6b8a1b5a27465b3a082)) = box27704_14_gram24_run32 := by decide +kernel

private theorem box27704_14_gram24_run : box27704_14_gram23_left.bind (run row27704Orientation.signs 45 0xa084a082a472a281a165a274a621a490a6b8a1b5a27465b3a082ba32a681a49065b8a274a382a0824281854154318621a490a4804380a287a08287426132849061206098a2879083b18287428632428140818621849082308130) = box27704_14_gram24_run32 :=
  run_from_eq row27704Orientation.signs 32 13 0xa084a082a472a281a165a274a621a490a6b8a1b5a27465b3a082ba32a681a49065b8a274a382a0824281854154318621a490a4804380a287a08287426132849061206098a2879083b18287428632428140818621849082308130 box27704_14_gram24_run0_eq (box27704_14_gram24_run32_eq)

def box27704_14_gram24 : Tree 12 := .close 45 0xa084a082a472a281a165a274a621a490a6b8a1b5a27465b3a082ba32a681a49065b8a274a382a0824281854154318621a490a4804380a287a08287426132849061206098a2879083b18287428632428140818621849082308130
private theorem box27704_14_gram24_checked : box27704_14_gram24.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram24_run (by decide +kernel)

private def box27704_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram23_right.bind (run row27704Orientation.signs 32 0xa274a472a481a281a1b5a182ba32a274a382a490a4804280a274a082a490a480a274a0824081a4908490a4804280a287a0828742428140818490a287a0839083874242814081874182308130))).map Grid.toRows)
private def box27704_14_gram25_run0 : Option (Grid 12) := box27704_14_gram25_run0Rows.map Grid.ofRows
private theorem box27704_14_gram25_run0_eq : (box27704_14_gram23_right.bind (run row27704Orientation.signs 32 0xa274a472a481a281a1b5a182ba32a274a382a490a4804280a274a082a490a480a274a0824081a4908490a4804280a287a0828742428140818490a287a0839083874242814081874182308130)) = box27704_14_gram25_run0 := by decide +kernel

private def box27704_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram25_run0.bind (run row27704Orientation.signs 6 0xa274a472a481a281a1b5a182))).map Grid.toRows)
private def box27704_14_gram25_run32 : Option (Grid 12) := box27704_14_gram25_run32Rows.map Grid.ofRows
private theorem box27704_14_gram25_run32_eq : (box27704_14_gram25_run0.bind (run row27704Orientation.signs 6 0xa274a472a481a281a1b5a182)) = box27704_14_gram25_run32 := by decide +kernel

private theorem box27704_14_gram25_run : box27704_14_gram23_right.bind (run row27704Orientation.signs 38 0xa274a472a481a281a1b5a182ba32a274a382a490a4804280a274a082a490a480a274a0824081a4908490a4804280a287a0828742428140818490a287a0839083874242814081874182308130) = box27704_14_gram25_run32 :=
  run_from_eq row27704Orientation.signs 32 6 0xa274a472a481a281a1b5a182ba32a274a382a490a4804280a274a082a490a480a274a0824081a4908490a4804280a287a0828742428140818490a287a0839083874242814081874182308130 box27704_14_gram25_run0_eq (box27704_14_gram25_run32_eq)

def box27704_14_gram25 : Tree 12 := .close 38 0xa274a472a481a281a1b5a182ba32a274a382a490a4804280a274a082a490a480a274a0824081a4908490a4804280a287a0828742428140818490a287a0839083874242814081874182308130
private theorem box27704_14_gram25_checked : box27704_14_gram25.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram25_run (by decide +kernel)

def box27704_14_gram23 : Tree 12 := .split 8 0x61b2b132b263b2969283613282302130 0 8 (65832250626642) box27704_14_gram24 box27704_14_gram25
private theorem box27704_14_gram23_checked : box27704_14_gram23.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram23_run box27704_14_gram23_left_eq box27704_14_gram23_right_eq box27704_14_gram24_checked box27704_14_gram25_checked

def box27704_14_gram19 : Tree 12 := .split 10 0x40818490b2964081923184909180908340818130 2 3 (76520715428693) box27704_14_gram20 box27704_14_gram23
private theorem box27704_14_gram19_checked : box27704_14_gram19.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram19_run box27704_14_gram19_left_eq box27704_14_gram19_right_eq box27704_14_gram20_checked box27704_14_gram23_checked

def box27704_14_gram11 : Tree 12 := .split 1 0x2130 0 8 (54794006694653) box27704_14_gram12 box27704_14_gram19
private theorem box27704_14_gram11_checked : box27704_14_gram11.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram11_run box27704_14_gram11_left_eq box27704_14_gram11_right_eq box27704_14_gram12_checked box27704_14_gram19_checked

def box27704_14_gram3 : Tree 12 := .split 1 0xb083 2 3 (60606597705365) box27704_14_gram4 box27704_14_gram11
theorem box27704_14_gram3_checked : box27704_14_gram3.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram3_run box27704_14_gram3_left_eq box27704_14_gram3_right_eq box27704_14_gram4_checked box27704_14_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
