module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box12.Bounds

/-! # Gram checks for row 27704 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27704_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram2_left.bind (run row27704Orientation.signs 1 0xb083))).map Grid.toRows)
private def box27704_12_gram3_run0 : Option (Grid 12) := box27704_12_gram3_run0Rows.map Grid.ofRows
private theorem box27704_12_gram3_run0_eq : (box27704_12_gram2_left.bind (run row27704Orientation.signs 1 0xb083)) = box27704_12_gram3_run0 := by decide +kernel

private theorem box27704_12_gram3_run : box27704_12_gram2_left.bind (run row27704Orientation.signs 1 0xb083) = box27704_12_gram3_run0 :=
  box27704_12_gram3_run0_eq

private def box27704_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram3_run0 0 0 2 3 (58688933198765) false).map Grid.toRows)
private def box27704_12_gram3_left : Option (Grid 12) := box27704_12_gram3_leftRows.map Grid.ofRows
private theorem box27704_12_gram3_left_eq : splitChild? row27704Orientation.signs box27704_12_gram3_run0 0 0 2 3 (58688933198765) false = box27704_12_gram3_left := by decide +kernel

private def box27704_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram3_run0 0 0 2 3 (58688933198765) true).map Grid.toRows)
private def box27704_12_gram3_right : Option (Grid 12) := box27704_12_gram3_rightRows.map Grid.ofRows
private theorem box27704_12_gram3_right_eq : splitChild? row27704Orientation.signs box27704_12_gram3_run0 0 0 2 3 (58688933198765) true = box27704_12_gram3_right := by decide +kernel

private def box27704_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram3_left.bind (run row27704Orientation.signs 8 0xa1b5ba32b132a28782b6b26382302130))).map Grid.toRows)
private def box27704_12_gram4_run0 : Option (Grid 12) := box27704_12_gram4_run0Rows.map Grid.ofRows
private theorem box27704_12_gram4_run0_eq : (box27704_12_gram3_left.bind (run row27704Orientation.signs 8 0xa1b5ba32b132a28782b6b26382302130)) = box27704_12_gram4_run0 := by decide +kernel

private theorem box27704_12_gram4_run : box27704_12_gram3_left.bind (run row27704Orientation.signs 8 0xa1b5ba32b132a28782b6b26382302130) = box27704_12_gram4_run0 :=
  box27704_12_gram4_run0_eq

private def box27704_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram4_run0 0 0 0 8 (52894859058627) false).map Grid.toRows)
private def box27704_12_gram4_left : Option (Grid 12) := box27704_12_gram4_leftRows.map Grid.ofRows
private theorem box27704_12_gram4_left_eq : splitChild? row27704Orientation.signs box27704_12_gram4_run0 0 0 0 8 (52894859058627) false = box27704_12_gram4_left := by decide +kernel

private def box27704_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram4_run0 0 0 0 8 (52894859058627) true).map Grid.toRows)
private def box27704_12_gram4_right : Option (Grid 12) := box27704_12_gram4_rightRows.map Grid.ofRows
private theorem box27704_12_gram4_right_eq : splitChild? row27704Orientation.signs box27704_12_gram4_run0 0 0 0 8 (52894859058627) true = box27704_12_gram4_right := by decide +kernel

private def box27704_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram4_left.bind (run row27704Orientation.signs 18 0x8490a0814081543184904380b48140818490a2876193908361b2a3828721918021808230))).map Grid.toRows)
private def box27704_12_gram5_run0 : Option (Grid 12) := box27704_12_gram5_run0Rows.map Grid.ofRows
private theorem box27704_12_gram5_run0_eq : (box27704_12_gram4_left.bind (run row27704Orientation.signs 18 0x8490a0814081543184904380b48140818490a2876193908361b2a3828721918021808230)) = box27704_12_gram5_run0 := by decide +kernel

private theorem box27704_12_gram5_run : box27704_12_gram4_left.bind (run row27704Orientation.signs 18 0x8490a0814081543184904380b48140818490a2876193908361b2a3828721918021808230) = box27704_12_gram5_run0 :=
  box27704_12_gram5_run0_eq

private def box27704_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram5_run0 0 0 2 3 (42638547341611) false).map Grid.toRows)
private def box27704_12_gram5_left : Option (Grid 12) := box27704_12_gram5_leftRows.map Grid.ofRows
private theorem box27704_12_gram5_left_eq : splitChild? row27704Orientation.signs box27704_12_gram5_run0 0 0 2 3 (42638547341611) false = box27704_12_gram5_left := by decide +kernel

private def box27704_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram5_run0 0 0 2 3 (42638547341611) true).map Grid.toRows)
private def box27704_12_gram5_right : Option (Grid 12) := box27704_12_gram5_rightRows.map Grid.ofRows
private theorem box27704_12_gram5_right_eq : splitChild? row27704Orientation.signs box27704_12_gram5_run0 0 0 2 3 (42638547341611) true = box27704_12_gram5_right := by decide +kernel

private def box27704_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram5_left.bind (run row27704Orientation.signs 28 0xb05150b4b132b03254a1b451b480a4802180b120b09882b6a1b5b984b263b482a082ba32b432b132b032a281b4514231a321428082302130))).map Grid.toRows)
private def box27704_12_gram6_run0 : Option (Grid 12) := box27704_12_gram6_run0Rows.map Grid.ofRows
private theorem box27704_12_gram6_run0_eq : (box27704_12_gram5_left.bind (run row27704Orientation.signs 28 0xb05150b4b132b03254a1b451b480a4802180b120b09882b6a1b5b984b263b482a082ba32b432b132b032a281b4514231a321428082302130)) = box27704_12_gram6_run0 := by decide +kernel

private theorem box27704_12_gram6_run : box27704_12_gram5_left.bind (run row27704Orientation.signs 28 0xb05150b4b132b03254a1b451b480a4802180b120b09882b6a1b5b984b263b482a082ba32b432b132b032a281b4514231a321428082302130) = box27704_12_gram6_run0 :=
  box27704_12_gram6_run0_eq

def box27704_12_gram6 : Tree 12 := .close 28 0xb05150b4b132b03254a1b451b480a4802180b120b09882b6a1b5b984b263b482a082ba32b432b132b032a281b4514231a321428082302130
private theorem box27704_12_gram6_checked : box27704_12_gram6.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box27704_12_gram6_run (by decide +kernel)

private def box27704_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram5_right.bind (run row27704Orientation.signs 18 0x842042a7829692838632a481a2b88296a1b581939162ba32b132613292318621a3212130))).map Grid.toRows)
private def box27704_12_gram7_run0 : Option (Grid 12) := box27704_12_gram7_run0Rows.map Grid.ofRows
private theorem box27704_12_gram7_run0_eq : (box27704_12_gram5_right.bind (run row27704Orientation.signs 18 0x842042a7829692838632a481a2b88296a1b581939162ba32b132613292318621a3212130)) = box27704_12_gram7_run0 := by decide +kernel

private theorem box27704_12_gram7_run : box27704_12_gram5_right.bind (run row27704Orientation.signs 18 0x842042a7829692838632a481a2b88296a1b581939162ba32b132613292318621a3212130) = box27704_12_gram7_run0 :=
  box27704_12_gram7_run0_eq

def box27704_12_gram7 : Tree 12 := .close 18 0x842042a7829692838632a481a2b88296a1b581939162ba32b132613292318621a3212130
private theorem box27704_12_gram7_checked : box27704_12_gram7.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram7_run (by decide +kernel)

def box27704_12_gram5 : Tree 12 := .split 18 0x8490a0814081543184904380b48140818490a2876193908361b2a3828721918021808230 2 3 (42638547341611) box27704_12_gram6 box27704_12_gram7
private theorem box27704_12_gram5_checked : box27704_12_gram5.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram5_run box27704_12_gram5_left_eq box27704_12_gram5_right_eq box27704_12_gram6_checked box27704_12_gram7_checked

private def box27704_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram4_right.bind (run row27704Orientation.signs 11 0x8490438040818490b0989083b481a081408184908130))).map Grid.toRows)
private def box27704_12_gram8_run0 : Option (Grid 12) := box27704_12_gram8_run0Rows.map Grid.ofRows
private theorem box27704_12_gram8_run0_eq : (box27704_12_gram4_right.bind (run row27704Orientation.signs 11 0x8490438040818490b0989083b481a081408184908130)) = box27704_12_gram8_run0 := by decide +kernel

private theorem box27704_12_gram8_run : box27704_12_gram4_right.bind (run row27704Orientation.signs 11 0x8490438040818490b0989083b481a081408184908130) = box27704_12_gram8_run0 :=
  box27704_12_gram8_run0_eq

private def box27704_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram8_run0 0 0 2 3 (42638547341611) false).map Grid.toRows)
private def box27704_12_gram8_left : Option (Grid 12) := box27704_12_gram8_leftRows.map Grid.ofRows
private theorem box27704_12_gram8_left_eq : splitChild? row27704Orientation.signs box27704_12_gram8_run0 0 0 2 3 (42638547341611) false = box27704_12_gram8_left := by decide +kernel

private def box27704_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram8_run0 0 0 2 3 (42638547341611) true).map Grid.toRows)
private def box27704_12_gram8_right : Option (Grid 12) := box27704_12_gram8_rightRows.map Grid.ofRows
private theorem box27704_12_gram8_right_eq : splitChild? row27704Orientation.signs box27704_12_gram8_run0 0 0 2 3 (42638547341611) true = box27704_12_gram8_right := by decide +kernel

private def box27704_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram8_left.bind (run row27704Orientation.signs 32 0x42b842a7a2b582b5b28452b3b263a4815281b451854152b0b3988296a1b5b1a592b350b154a1a481ba90b98086b9a0b9a1b5b132b032a081ba90b980b940a1b5b263b482ba32b432b132b032a0324231a32182302130))).map Grid.toRows)
private def box27704_12_gram9_run0 : Option (Grid 12) := box27704_12_gram9_run0Rows.map Grid.ofRows
private theorem box27704_12_gram9_run0_eq : (box27704_12_gram8_left.bind (run row27704Orientation.signs 32 0x42b842a7a2b582b5b28452b3b263a4815281b451854152b0b3988296a1b5b1a592b350b154a1a481ba90b98086b9a0b9a1b5b132b032a081ba90b980b940a1b5b263b482ba32b432b132b032a0324231a32182302130)) = box27704_12_gram9_run0 := by decide +kernel

private def box27704_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram9_run0.bind (run row27704Orientation.signs 11 0x42b842a7a2b582b5b28452b3b263a4815281b4518541))).map Grid.toRows)
private def box27704_12_gram9_run32 : Option (Grid 12) := box27704_12_gram9_run32Rows.map Grid.ofRows
private theorem box27704_12_gram9_run32_eq : (box27704_12_gram9_run0.bind (run row27704Orientation.signs 11 0x42b842a7a2b582b5b28452b3b263a4815281b4518541)) = box27704_12_gram9_run32 := by decide +kernel

private theorem box27704_12_gram9_run : box27704_12_gram8_left.bind (run row27704Orientation.signs 43 0x42b842a7a2b582b5b28452b3b263a4815281b451854152b0b3988296a1b5b1a592b350b154a1a481ba90b98086b9a0b9a1b5b132b032a081ba90b980b940a1b5b263b482ba32b432b132b032a0324231a32182302130) = box27704_12_gram9_run32 :=
  run_from_eq row27704Orientation.signs 32 11 0x42b842a7a2b582b5b28452b3b263a4815281b451854152b0b3988296a1b5b1a592b350b154a1a481ba90b98086b9a0b9a1b5b132b032a081ba90b980b940a1b5b263b482ba32b432b132b032a0324231a32182302130 box27704_12_gram9_run0_eq (box27704_12_gram9_run32_eq)

def box27704_12_gram9 : Tree 12 := .close 43 0x42b842a7a2b582b5b28452b3b263a4815281b451854152b0b3988296a1b5b1a592b350b154a1a481ba90b98086b9a0b9a1b5b132b032a081ba90b980b940a1b5b263b482ba32b432b132b032a0324231a32182302130
private theorem box27704_12_gram9_checked : box27704_12_gram9.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box27704_12_gram9_run (by decide +kernel)

private def box27704_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram8_right.bind (run row27704Orientation.signs 19 0xb4824281b451824142a754a1a481a2b8a1b5ba21a287a1b5b263ba32b1328721a32182302130))).map Grid.toRows)
private def box27704_12_gram10_run0 : Option (Grid 12) := box27704_12_gram10_run0Rows.map Grid.ofRows
private theorem box27704_12_gram10_run0_eq : (box27704_12_gram8_right.bind (run row27704Orientation.signs 19 0xb4824281b451824142a754a1a481a2b8a1b5ba21a287a1b5b263ba32b1328721a32182302130)) = box27704_12_gram10_run0 := by decide +kernel

private theorem box27704_12_gram10_run : box27704_12_gram8_right.bind (run row27704Orientation.signs 19 0xb4824281b451824142a754a1a481a2b8a1b5ba21a287a1b5b263ba32b1328721a32182302130) = box27704_12_gram10_run0 :=
  box27704_12_gram10_run0_eq

def box27704_12_gram10 : Tree 12 := .close 19 0xb4824281b451824142a754a1a481a2b8a1b5ba21a287a1b5b263ba32b1328721a32182302130
private theorem box27704_12_gram10_checked : box27704_12_gram10.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram10_run (by decide +kernel)

def box27704_12_gram8 : Tree 12 := .split 11 0x8490438040818490b0989083b481a081408184908130 2 3 (42638547341611) box27704_12_gram9 box27704_12_gram10
private theorem box27704_12_gram8_checked : box27704_12_gram8.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box27704_12_gram8_run box27704_12_gram8_left_eq box27704_12_gram8_right_eq box27704_12_gram9_checked box27704_12_gram10_checked

def box27704_12_gram4 : Tree 12 := .split 8 0xa1b5ba32b132a28782b6b26382302130 0 8 (52894859058627) box27704_12_gram5 box27704_12_gram8
private theorem box27704_12_gram4_checked : box27704_12_gram4.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram4_run box27704_12_gram4_left_eq box27704_12_gram4_right_eq box27704_12_gram5_checked box27704_12_gram8_checked

private def box27704_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram3_right.bind (run row27704Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27704_12_gram11_run0 : Option (Grid 12) := box27704_12_gram11_run0Rows.map Grid.ofRows
private theorem box27704_12_gram11_run0_eq : (box27704_12_gram3_right.bind (run row27704Orientation.signs 1 0x2130)) = box27704_12_gram11_run0 := by decide +kernel

private theorem box27704_12_gram11_run : box27704_12_gram3_right.bind (run row27704Orientation.signs 1 0x2130) = box27704_12_gram11_run0 :=
  box27704_12_gram11_run0_eq

private def box27704_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram11_run0 0 0 0 8 (52894859058627) false).map Grid.toRows)
private def box27704_12_gram11_left : Option (Grid 12) := box27704_12_gram11_leftRows.map Grid.ofRows
private theorem box27704_12_gram11_left_eq : splitChild? row27704Orientation.signs box27704_12_gram11_run0 0 0 0 8 (52894859058627) false = box27704_12_gram11_left := by decide +kernel

private def box27704_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram11_run0 0 0 0 8 (52894859058627) true).map Grid.toRows)
private def box27704_12_gram11_right : Option (Grid 12) := box27704_12_gram11_rightRows.map Grid.ofRows
private theorem box27704_12_gram11_right_eq : splitChild? row27704Orientation.signs box27704_12_gram11_run0 0 0 0 8 (52894859058627) true = box27704_12_gram11_right := by decide +kernel

private def box27704_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram11_left.bind (run row27704Orientation.signs 9 0x408184909180b29690834081923184909180))).map Grid.toRows)
private def box27704_12_gram12_run0 : Option (Grid 12) := box27704_12_gram12_run0Rows.map Grid.ofRows
private theorem box27704_12_gram12_run0_eq : (box27704_12_gram11_left.bind (run row27704Orientation.signs 9 0x408184909180b29690834081923184909180)) = box27704_12_gram12_run0 := by decide +kernel

private theorem box27704_12_gram12_run : box27704_12_gram11_left.bind (run row27704Orientation.signs 9 0x408184909180b29690834081923184909180) = box27704_12_gram12_run0 :=
  box27704_12_gram12_run0_eq

private def box27704_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram12_run0 0 0 2 3 (74739319055918) false).map Grid.toRows)
private def box27704_12_gram12_left : Option (Grid 12) := box27704_12_gram12_leftRows.map Grid.ofRows
private theorem box27704_12_gram12_left_eq : splitChild? row27704Orientation.signs box27704_12_gram12_run0 0 0 2 3 (74739319055918) false = box27704_12_gram12_left := by decide +kernel

private def box27704_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram12_run0 0 0 2 3 (74739319055918) true).map Grid.toRows)
private def box27704_12_gram12_right : Option (Grid 12) := box27704_12_gram12_rightRows.map Grid.ofRows
private theorem box27704_12_gram12_right_eq : splitChild? row27704Orientation.signs box27704_12_gram12_run0 0 0 2 3 (74739319055918) true = box27704_12_gram12_right := by decide +kernel

private def box27704_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram12_left.bind (run row27704Orientation.signs 31 0x842142a782969283a480a2b882969283a032a081ba218621a321a2b88296a1b56132ba218621a1b561b2ba32b132a287b263a38261329231872182302130))).map Grid.toRows)
private def box27704_12_gram13_run0 : Option (Grid 12) := box27704_12_gram13_run0Rows.map Grid.ofRows
private theorem box27704_12_gram13_run0_eq : (box27704_12_gram12_left.bind (run row27704Orientation.signs 31 0x842142a782969283a480a2b882969283a032a081ba218621a321a2b88296a1b56132ba218621a1b561b2ba32b132a287b263a38261329231872182302130)) = box27704_12_gram13_run0 := by decide +kernel

private theorem box27704_12_gram13_run : box27704_12_gram12_left.bind (run row27704Orientation.signs 31 0x842142a782969283a480a2b882969283a032a081ba218621a321a2b88296a1b56132ba218621a1b561b2ba32b132a287b263a38261329231872182302130) = box27704_12_gram13_run0 :=
  box27704_12_gram13_run0_eq

def box27704_12_gram13 : Tree 12 := .close 31 0x842142a782969283a480a2b882969283a032a081ba218621a321a2b88296a1b56132ba218621a1b561b2ba32b132a287b263a38261329231872182302130
private theorem box27704_12_gram13_checked : box27704_12_gram13.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box27704_12_gram13_run (by decide +kernel)

private def box27704_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram12_right.bind (run row27704Orientation.signs 9 0x613261b2b132b263a287b296923182302130))).map Grid.toRows)
private def box27704_12_gram14_run0 : Option (Grid 12) := box27704_12_gram14_run0Rows.map Grid.ofRows
private theorem box27704_12_gram14_run0_eq : (box27704_12_gram12_right.bind (run row27704Orientation.signs 9 0x613261b2b132b263a287b296923182302130)) = box27704_12_gram14_run0 := by decide +kernel

private theorem box27704_12_gram14_run : box27704_12_gram12_right.bind (run row27704Orientation.signs 9 0x613261b2b132b263a287b296923182302130) = box27704_12_gram14_run0 :=
  box27704_12_gram14_run0_eq

private def box27704_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram14_run0 0 0 0 8 (41773738282197) false).map Grid.toRows)
private def box27704_12_gram14_left : Option (Grid 12) := box27704_12_gram14_leftRows.map Grid.ofRows
private theorem box27704_12_gram14_left_eq : splitChild? row27704Orientation.signs box27704_12_gram14_run0 0 0 0 8 (41773738282197) false = box27704_12_gram14_left := by decide +kernel

private def box27704_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram14_run0 0 0 0 8 (41773738282197) true).map Grid.toRows)
private def box27704_12_gram14_right : Option (Grid 12) := box27704_12_gram14_rightRows.map Grid.ofRows
private theorem box27704_12_gram14_right_eq : splitChild? row27704Orientation.signs box27704_12_gram14_run0 0 0 0 8 (41773738282197) true = box27704_12_gram14_right := by decide +kernel

private def box27704_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram14_left.bind (run row27704Orientation.signs 31 0x42a74281a261a480a6b88296a16565b3a082a0819231ba21a6218621a6b865b8a287a1b5b19361939183b182ba8185415431872186218490438082308130))).map Grid.toRows)
private def box27704_12_gram15_run0 : Option (Grid 12) := box27704_12_gram15_run0Rows.map Grid.ofRows
private theorem box27704_12_gram15_run0_eq : (box27704_12_gram14_left.bind (run row27704Orientation.signs 31 0x42a74281a261a480a6b88296a16565b3a082a0819231ba21a6218621a6b865b8a287a1b5b19361939183b182ba8185415431872186218490438082308130)) = box27704_12_gram15_run0 := by decide +kernel

private theorem box27704_12_gram15_run : box27704_12_gram14_left.bind (run row27704Orientation.signs 31 0x42a74281a261a480a6b88296a16565b3a082a0819231ba21a6218621a6b865b8a287a1b5b19361939183b182ba8185415431872186218490438082308130) = box27704_12_gram15_run0 :=
  box27704_12_gram15_run0_eq

def box27704_12_gram15 : Tree 12 := .close 31 0x42a74281a261a480a6b88296a16565b3a082a0819231ba21a6218621a6b865b8a287a1b5b19361939183b182ba8185415431872186218490438082308130
private theorem box27704_12_gram15_checked : box27704_12_gram15.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box27704_12_gram15_run (by decide +kernel)

private def box27704_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram14_right.bind (run row27704Orientation.signs 32 0x80a770a4a084a083a082a4727032a2814281a32173218490a480a2b8a165a27465b3819342814081ba21a6218490a4809180a6b865b8a287a1b590837382b1827182a0828742ba81a6814281a081408185415431872186218490438082308130))).map Grid.toRows)
private def box27704_12_gram16_run0 : Option (Grid 12) := box27704_12_gram16_run0Rows.map Grid.ofRows
private theorem box27704_12_gram16_run0_eq : (box27704_12_gram14_right.bind (run row27704Orientation.signs 32 0x80a770a4a084a083a082a4727032a2814281a32173218490a480a2b8a165a27465b3819342814081ba21a6218490a4809180a6b865b8a287a1b590837382b1827182a0828742ba81a6814281a081408185415431872186218490438082308130)) = box27704_12_gram16_run0 := by decide +kernel

private def box27704_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram16_run0.bind (run row27704Orientation.signs 16 0x80a770a4a084a083a082a4727032a2814281a32173218490a480a2b8a165a274))).map Grid.toRows)
private def box27704_12_gram16_run32 : Option (Grid 12) := box27704_12_gram16_run32Rows.map Grid.ofRows
private theorem box27704_12_gram16_run32_eq : (box27704_12_gram16_run0.bind (run row27704Orientation.signs 16 0x80a770a4a084a083a082a4727032a2814281a32173218490a480a2b8a165a274)) = box27704_12_gram16_run32 := by decide +kernel

private theorem box27704_12_gram16_run : box27704_12_gram14_right.bind (run row27704Orientation.signs 48 0x80a770a4a084a083a082a4727032a2814281a32173218490a480a2b8a165a27465b3819342814081ba21a6218490a4809180a6b865b8a287a1b590837382b1827182a0828742ba81a6814281a081408185415431872186218490438082308130) = box27704_12_gram16_run32 :=
  run_from_eq row27704Orientation.signs 32 16 0x80a770a4a084a083a082a4727032a2814281a32173218490a480a2b8a165a27465b3819342814081ba21a6218490a4809180a6b865b8a287a1b590837382b1827182a0828742ba81a6814281a081408185415431872186218490438082308130 box27704_12_gram16_run0_eq (box27704_12_gram16_run32_eq)

def box27704_12_gram16 : Tree 12 := .close 48 0x80a770a4a084a083a082a4727032a2814281a32173218490a480a2b8a165a27465b3819342814081ba21a6218490a4809180a6b865b8a287a1b590837382b1827182a0828742ba81a6814281a081408185415431872186218490438082308130
private theorem box27704_12_gram16_checked : box27704_12_gram16.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram16_run (by decide +kernel)

def box27704_12_gram14 : Tree 12 := .split 9 0x613261b2b132b263a287b296923182302130 0 8 (41773738282197) box27704_12_gram15 box27704_12_gram16
private theorem box27704_12_gram14_checked : box27704_12_gram14.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box27704_12_gram14_run box27704_12_gram14_left_eq box27704_12_gram14_right_eq box27704_12_gram15_checked box27704_12_gram16_checked

def box27704_12_gram12 : Tree 12 := .split 9 0x408184909180b29690834081923184909180 2 3 (74739319055918) box27704_12_gram13 box27704_12_gram14
private theorem box27704_12_gram12_checked : box27704_12_gram12.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram12_run box27704_12_gram12_left_eq box27704_12_gram12_right_eq box27704_12_gram13_checked box27704_12_gram14_checked

private def box27704_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram11_right.bind (run row27704Orientation.signs 11 0x4081b2638490b2964081923191839083849091808130))).map Grid.toRows)
private def box27704_12_gram17_run0 : Option (Grid 12) := box27704_12_gram17_run0Rows.map Grid.ofRows
private theorem box27704_12_gram17_run0_eq : (box27704_12_gram11_right.bind (run row27704Orientation.signs 11 0x4081b2638490b2964081923191839083849091808130)) = box27704_12_gram17_run0 := by decide +kernel

private theorem box27704_12_gram17_run : box27704_12_gram11_right.bind (run row27704Orientation.signs 11 0x4081b2638490b2964081923191839083849091808130) = box27704_12_gram17_run0 :=
  box27704_12_gram17_run0_eq

private def box27704_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram17_run0 0 0 2 3 (74739319055918) false).map Grid.toRows)
private def box27704_12_gram17_left : Option (Grid 12) := box27704_12_gram17_leftRows.map Grid.ofRows
private theorem box27704_12_gram17_left_eq : splitChild? row27704Orientation.signs box27704_12_gram17_run0 0 0 2 3 (74739319055918) false = box27704_12_gram17_left := by decide +kernel

private def box27704_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram17_run0 0 0 2 3 (74739319055918) true).map Grid.toRows)
private def box27704_12_gram17_right : Option (Grid 12) := box27704_12_gram17_rightRows.map Grid.ofRows
private theorem box27704_12_gram17_right_eq : splitChild? row27704Orientation.signs box27704_12_gram17_run0 0 0 2 3 (74739319055918) true = box27704_12_gram17_right := by decide +kernel

private def box27704_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram17_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130))).map Grid.toRows)
private def box27704_12_gram18_run0 : Option (Grid 12) := box27704_12_gram18_run0Rows.map Grid.ofRows
private theorem box27704_12_gram18_run0_eq : (box27704_12_gram17_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130)) = box27704_12_gram18_run0 := by decide +kernel

private theorem box27704_12_gram18_run : box27704_12_gram17_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130) = box27704_12_gram18_run0 :=
  box27704_12_gram18_run0_eq

private def box27704_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram18_run0 0 0 0 8 (64015979835056) false).map Grid.toRows)
private def box27704_12_gram18_left : Option (Grid 12) := box27704_12_gram18_leftRows.map Grid.ofRows
private theorem box27704_12_gram18_left_eq : splitChild? row27704Orientation.signs box27704_12_gram18_run0 0 0 0 8 (64015979835056) false = box27704_12_gram18_left := by decide +kernel

private def box27704_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram18_run0 0 0 0 8 (64015979835056) true).map Grid.toRows)
private def box27704_12_gram18_right : Option (Grid 12) := box27704_12_gram18_rightRows.map Grid.ofRows
private theorem box27704_12_gram18_right_eq : splitChild? row27704Orientation.signs box27704_12_gram18_run0 0 0 0 8 (64015979835056) true = box27704_12_gram18_right := by decide +kernel

private def box27704_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram18_left.bind (run row27704Orientation.signs 19 0xa284a274a472a2818490a480a287a1b59083b182a0828742a2814281a0814081849082308130))).map Grid.toRows)
private def box27704_12_gram19_run0 : Option (Grid 12) := box27704_12_gram19_run0Rows.map Grid.ofRows
private theorem box27704_12_gram19_run0_eq : (box27704_12_gram18_left.bind (run row27704Orientation.signs 19 0xa284a274a472a2818490a480a287a1b59083b182a0828742a2814281a0814081849082308130)) = box27704_12_gram19_run0 := by decide +kernel

private theorem box27704_12_gram19_run : box27704_12_gram18_left.bind (run row27704Orientation.signs 19 0xa284a274a472a2818490a480a287a1b59083b182a0828742a2814281a0814081849082308130) = box27704_12_gram19_run0 :=
  box27704_12_gram19_run0_eq

def box27704_12_gram19 : Tree 12 := .close 19 0xa284a274a472a2818490a480a287a1b59083b182a0828742a2814281a0814081849082308130
private theorem box27704_12_gram19_checked : box27704_12_gram19.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box27704_12_gram19_run (by decide +kernel)

private def box27704_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram18_right.bind (run row27704Orientation.signs 6 0x42a7a481a281428182308130))).map Grid.toRows)
private def box27704_12_gram20_run0 : Option (Grid 12) := box27704_12_gram20_run0Rows.map Grid.ofRows
private theorem box27704_12_gram20_run0_eq : (box27704_12_gram18_right.bind (run row27704Orientation.signs 6 0x42a7a481a281428182308130)) = box27704_12_gram20_run0 := by decide +kernel

private theorem box27704_12_gram20_run : box27704_12_gram18_right.bind (run row27704Orientation.signs 6 0x42a7a481a281428182308130) = box27704_12_gram20_run0 :=
  box27704_12_gram20_run0_eq

def box27704_12_gram20 : Tree 12 := .close 6 0x42a7a481a281428182308130
private theorem box27704_12_gram20_checked : box27704_12_gram20.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram20_run (by decide +kernel)

def box27704_12_gram18 : Tree 12 := .split 5 0xa1b5ba81b132b2632130 0 8 (64015979835056) box27704_12_gram19 box27704_12_gram20
private theorem box27704_12_gram18_checked : box27704_12_gram18.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram18_run box27704_12_gram18_left_eq box27704_12_gram18_right_eq box27704_12_gram19_checked box27704_12_gram20_checked

private def box27704_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram17_right.bind (run row27704Orientation.signs 8 0xa1b5ba81b1326132b26361b2b1322130))).map Grid.toRows)
private def box27704_12_gram21_run0 : Option (Grid 12) := box27704_12_gram21_run0Rows.map Grid.ofRows
private theorem box27704_12_gram21_run0_eq : (box27704_12_gram17_right.bind (run row27704Orientation.signs 8 0xa1b5ba81b1326132b26361b2b1322130)) = box27704_12_gram21_run0 := by decide +kernel

private theorem box27704_12_gram21_run : box27704_12_gram17_right.bind (run row27704Orientation.signs 8 0xa1b5ba81b1326132b26361b2b1322130) = box27704_12_gram21_run0 :=
  box27704_12_gram21_run0_eq

private def box27704_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram21_run0 0 0 0 8 (64015979835056) false).map Grid.toRows)
private def box27704_12_gram21_left : Option (Grid 12) := box27704_12_gram21_leftRows.map Grid.ofRows
private theorem box27704_12_gram21_left_eq : splitChild? row27704Orientation.signs box27704_12_gram21_run0 0 0 0 8 (64015979835056) false = box27704_12_gram21_left := by decide +kernel

private def box27704_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram21_run0 0 0 0 8 (64015979835056) true).map Grid.toRows)
private def box27704_12_gram21_right : Option (Grid 12) := box27704_12_gram21_rightRows.map Grid.ofRows
private theorem box27704_12_gram21_right_eq : splitChild? row27704Orientation.signs box27704_12_gram21_run0 0 0 0 8 (64015979835056) true = box27704_12_gram21_right := by decide +kernel

private def box27704_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram21_left.bind (run row27704Orientation.signs 32 0xa472a481a281a165a27465b3a182a472a2814281a621a4908490a6b865b8a287a1b5a0828742ba81a6814281a08140818541543143809083b1828621849082308130))).map Grid.toRows)
private def box27704_12_gram22_run0 : Option (Grid 12) := box27704_12_gram22_run0Rows.map Grid.ofRows
private theorem box27704_12_gram22_run0_eq : (box27704_12_gram21_left.bind (run row27704Orientation.signs 32 0xa472a481a281a165a27465b3a182a472a2814281a621a4908490a6b865b8a287a1b5a0828742ba81a6814281a08140818541543143809083b1828621849082308130)) = box27704_12_gram22_run0 := by decide +kernel

private def box27704_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram22_run0.bind (run row27704Orientation.signs 1 0xa472))).map Grid.toRows)
private def box27704_12_gram22_run32 : Option (Grid 12) := box27704_12_gram22_run32Rows.map Grid.ofRows
private theorem box27704_12_gram22_run32_eq : (box27704_12_gram22_run0.bind (run row27704Orientation.signs 1 0xa472)) = box27704_12_gram22_run32 := by decide +kernel

private theorem box27704_12_gram22_run : box27704_12_gram21_left.bind (run row27704Orientation.signs 33 0xa472a481a281a165a27465b3a182a472a2814281a621a4908490a6b865b8a287a1b5a0828742ba81a6814281a08140818541543143809083b1828621849082308130) = box27704_12_gram22_run32 :=
  run_from_eq row27704Orientation.signs 32 1 0xa472a481a281a165a27465b3a182a472a2814281a621a4908490a6b865b8a287a1b5a0828742ba81a6814281a08140818541543143809083b1828621849082308130 box27704_12_gram22_run0_eq (box27704_12_gram22_run32_eq)

def box27704_12_gram22 : Tree 12 := .close 33 0xa472a481a281a165a27465b3a182a472a2814281a621a4908490a6b865b8a287a1b5a0828742ba81a6814281a08140818541543143809083b1828621849082308130
private theorem box27704_12_gram22_checked : box27704_12_gram22.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box27704_12_gram22_run (by decide +kernel)

private def box27704_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram21_right.bind (run row27704Orientation.signs 32 0xb2a1b261ba51ba2161b8a1b5b1a5a274a182ba32a490a274a382a082a490a4804280a274a08242814081a4908490a480a287a083908387424281a081408187418621849082308130))).map Grid.toRows)
private def box27704_12_gram23_run0 : Option (Grid 12) := box27704_12_gram23_run0Rows.map Grid.ofRows
private theorem box27704_12_gram23_run0_eq : (box27704_12_gram21_right.bind (run row27704Orientation.signs 32 0xb2a1b261ba51ba2161b8a1b5b1a5a274a182ba32a490a274a382a082a490a4804280a274a08242814081a4908490a480a287a083908387424281a081408187418621849082308130)) = box27704_12_gram23_run0 := by decide +kernel

private def box27704_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram23_run0.bind (run row27704Orientation.signs 4 0xb2a1b261ba51ba21))).map Grid.toRows)
private def box27704_12_gram23_run32 : Option (Grid 12) := box27704_12_gram23_run32Rows.map Grid.ofRows
private theorem box27704_12_gram23_run32_eq : (box27704_12_gram23_run0.bind (run row27704Orientation.signs 4 0xb2a1b261ba51ba21)) = box27704_12_gram23_run32 := by decide +kernel

private theorem box27704_12_gram23_run : box27704_12_gram21_right.bind (run row27704Orientation.signs 36 0xb2a1b261ba51ba2161b8a1b5b1a5a274a182ba32a490a274a382a082a490a4804280a274a08242814081a4908490a480a287a083908387424281a081408187418621849082308130) = box27704_12_gram23_run32 :=
  run_from_eq row27704Orientation.signs 32 4 0xb2a1b261ba51ba2161b8a1b5b1a5a274a182ba32a490a274a382a082a490a4804280a274a08242814081a4908490a480a287a083908387424281a081408187418621849082308130 box27704_12_gram23_run0_eq (box27704_12_gram23_run32_eq)

def box27704_12_gram23 : Tree 12 := .close 36 0xb2a1b261ba51ba2161b8a1b5b1a5a274a182ba32a490a274a382a082a490a4804280a274a08242814081a4908490a480a287a083908387424281a081408187418621849082308130
private theorem box27704_12_gram23_checked : box27704_12_gram23.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram23_run (by decide +kernel)

def box27704_12_gram21 : Tree 12 := .split 8 0xa1b5ba81b1326132b26361b2b1322130 0 8 (64015979835056) box27704_12_gram22 box27704_12_gram23
private theorem box27704_12_gram21_checked : box27704_12_gram21.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box27704_12_gram21_run box27704_12_gram21_left_eq box27704_12_gram21_right_eq box27704_12_gram22_checked box27704_12_gram23_checked

def box27704_12_gram17 : Tree 12 := .split 11 0x4081b2638490b2964081923191839083849091808130 2 3 (74739319055918) box27704_12_gram18 box27704_12_gram21
private theorem box27704_12_gram17_checked : box27704_12_gram17.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box27704_12_gram17_run box27704_12_gram17_left_eq box27704_12_gram17_right_eq box27704_12_gram18_checked box27704_12_gram21_checked

def box27704_12_gram11 : Tree 12 := .split 1 0x2130 0 8 (52894859058627) box27704_12_gram12 box27704_12_gram17
private theorem box27704_12_gram11_checked : box27704_12_gram11.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box27704_12_gram11_run box27704_12_gram11_left_eq box27704_12_gram11_right_eq box27704_12_gram12_checked box27704_12_gram17_checked

def box27704_12_gram3 : Tree 12 := .split 1 0xb083 2 3 (58688933198765) box27704_12_gram4 box27704_12_gram11
theorem box27704_12_gram3_checked : box27704_12_gram3.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram3_run box27704_12_gram3_left_eq box27704_12_gram3_right_eq box27704_12_gram4_checked box27704_12_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
