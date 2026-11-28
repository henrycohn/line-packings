module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box10.Bounds

/-! # Gram checks for row 27704 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27704_10_gram2_run : box27704_10_gram1_left.bind (run row27704Orientation.signs 0 0x0) = box27704_10_gram1_left :=
  run_from_zero row27704Orientation.signs 0 box27704_10_gram1_left

private def box27704_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram1_left 0 0 0 8 (73411554828950) false).map Grid.toRows)
private def box27704_10_gram2_left : Option (Grid 12) := box27704_10_gram2_leftRows.map Grid.ofRows
private theorem box27704_10_gram2_left_eq : splitChild? row27704Orientation.signs box27704_10_gram1_left 0 0 0 8 (73411554828950) false = box27704_10_gram2_left := by decide +kernel

private def box27704_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram1_left 0 0 0 8 (73411554828950) true).map Grid.toRows)
private def box27704_10_gram2_right : Option (Grid 12) := box27704_10_gram2_rightRows.map Grid.ofRows
private theorem box27704_10_gram2_right_eq : splitChild? row27704Orientation.signs box27704_10_gram1_left 0 0 0 8 (73411554828950) true = box27704_10_gram2_right := by decide +kernel

private def box27704_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram2_left.bind (run row27704Orientation.signs 5 0x408184904081b0839180))).map Grid.toRows)
private def box27704_10_gram3_run0 : Option (Grid 12) := box27704_10_gram3_run0Rows.map Grid.ofRows
private theorem box27704_10_gram3_run0_eq : (box27704_10_gram2_left.bind (run row27704Orientation.signs 5 0x408184904081b0839180)) = box27704_10_gram3_run0 := by decide +kernel

private theorem box27704_10_gram3_run : box27704_10_gram2_left.bind (run row27704Orientation.signs 5 0x408184904081b0839180) = box27704_10_gram3_run0 :=
  box27704_10_gram3_run0_eq

private def box27704_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram3_run0 0 0 2 3 (56778060401653) false).map Grid.toRows)
private def box27704_10_gram3_left : Option (Grid 12) := box27704_10_gram3_leftRows.map Grid.ofRows
private theorem box27704_10_gram3_left_eq : splitChild? row27704Orientation.signs box27704_10_gram3_run0 0 0 2 3 (56778060401653) false = box27704_10_gram3_left := by decide +kernel

private def box27704_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram3_run0 0 0 2 3 (56778060401653) true).map Grid.toRows)
private def box27704_10_gram3_right : Option (Grid 12) := box27704_10_gram3_rightRows.map Grid.ofRows
private theorem box27704_10_gram3_right_eq : splitChild? row27704Orientation.signs box27704_10_gram3_run0 0 0 2 3 (56778060401653) true = box27704_10_gram3_right := by decide +kernel

private def box27704_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram3_left.bind (run row27704Orientation.signs 13 0x954154108532ba81502152b3b132b03282b652b6b26382302130))).map Grid.toRows)
private def box27704_10_gram4_run0 : Option (Grid 12) := box27704_10_gram4_run0Rows.map Grid.ofRows
private theorem box27704_10_gram4_run0_eq : (box27704_10_gram3_left.bind (run row27704Orientation.signs 13 0x954154108532ba81502152b3b132b03282b652b6b26382302130)) = box27704_10_gram4_run0 := by decide +kernel

private theorem box27704_10_gram4_run : box27704_10_gram3_left.bind (run row27704Orientation.signs 13 0x954154108532ba81502152b3b132b03282b652b6b26382302130) = box27704_10_gram4_run0 :=
  box27704_10_gram4_run0_eq

private def box27704_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram4_run0 0 0 0 8 (51004867614646) false).map Grid.toRows)
private def box27704_10_gram4_left : Option (Grid 12) := box27704_10_gram4_leftRows.map Grid.ofRows
private theorem box27704_10_gram4_left_eq : splitChild? row27704Orientation.signs box27704_10_gram4_run0 0 0 0 8 (51004867614646) false = box27704_10_gram4_left := by decide +kernel

private def box27704_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram4_run0 0 0 0 8 (51004867614646) true).map Grid.toRows)
private def box27704_10_gram4_right : Option (Grid 12) := box27704_10_gram4_rightRows.map Grid.ofRows
private theorem box27704_10_gram4_right_eq : splitChild? row27704Orientation.signs box27704_10_gram4_run0 0 0 0 8 (51004867614646) true = box27704_10_gram4_right := by decide +kernel

private def box27704_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram4_left.bind (run row27704Orientation.signs 32 0xb453b4825472754275325341b320432052b842b842a7b4a582b4b084b263b453a251ba2154b0b480a4807380438042802180b4504350b32052b842b8a28782b5a1b5a095b084b482ba32b132b4815281a0814081b45185415041872173215021849095805480428021809540a28782b5a1b5a0b5ba85b0849083a3828532b13252814081b451854187218490548021808230))).map Grid.toRows)
private def box27704_10_gram5_run0 : Option (Grid 12) := box27704_10_gram5_run0Rows.map Grid.ofRows
private theorem box27704_10_gram5_run0_eq : (box27704_10_gram4_left.bind (run row27704Orientation.signs 32 0xb453b4825472754275325341b320432052b842b842a7b4a582b4b084b263b453a251ba2154b0b480a4807380438042802180b4504350b32052b842b8a28782b5a1b5a095b084b482ba32b132b4815281a0814081b45185415041872173215021849095805480428021809540a28782b5a1b5a0b5ba85b0849083a3828532b13252814081b451854187218490548021808230)) = box27704_10_gram5_run0 := by decide +kernel

private def box27704_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram5_run0.bind (run row27704Orientation.signs 32 0xb453b4825472754275325341b320432052b842b842a7b4a582b4b084b263b453a251ba2154b0b480a4807380438042802180b4504350b32052b842b8a28782b5a1b5a095b084b482ba32b132b4815281a081))).map Grid.toRows)
private def box27704_10_gram5_run32 : Option (Grid 12) := box27704_10_gram5_run32Rows.map Grid.ofRows
private theorem box27704_10_gram5_run32_eq : (box27704_10_gram5_run0.bind (run row27704Orientation.signs 32 0xb453b4825472754275325341b320432052b842b842a7b4a582b4b084b263b453a251ba2154b0b480a4807380438042802180b4504350b32052b842b8a28782b5a1b5a095b084b482ba32b132b4815281a081)) = box27704_10_gram5_run32 := by decide +kernel

private def box27704_10_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram5_run32.bind (run row27704Orientation.signs 9 0xb453b4825472754275325341b320432052b8))).map Grid.toRows)
private def box27704_10_gram5_run64 : Option (Grid 12) := box27704_10_gram5_run64Rows.map Grid.ofRows
private theorem box27704_10_gram5_run64_eq : (box27704_10_gram5_run32.bind (run row27704Orientation.signs 9 0xb453b4825472754275325341b320432052b8)) = box27704_10_gram5_run64 := by decide +kernel

private theorem box27704_10_gram5_run : box27704_10_gram4_left.bind (run row27704Orientation.signs 73 0xb453b4825472754275325341b320432052b842b842a7b4a582b4b084b263b453a251ba2154b0b480a4807380438042802180b4504350b32052b842b8a28782b5a1b5a095b084b482ba32b132b4815281a0814081b45185415041872173215021849095805480428021809540a28782b5a1b5a0b5ba85b0849083a3828532b13252814081b451854187218490548021808230) = box27704_10_gram5_run64 :=
  run_from_eq row27704Orientation.signs 32 41 0xb453b4825472754275325341b320432052b842b842a7b4a582b4b084b263b453a251ba2154b0b480a4807380438042802180b4504350b32052b842b8a28782b5a1b5a095b084b482ba32b132b4815281a0814081b45185415041872173215021849095805480428021809540a28782b5a1b5a0b5ba85b0849083a3828532b13252814081b451854187218490548021808230 box27704_10_gram5_run0_eq (run_from_eq row27704Orientation.signs 32 9 0xb453b4825472754275325341b320432052b842b842a7b4a582b4b084b263b453a251ba2154b0b480a4807380438042802180b4504350b32052b842b8a28782b5a1b5a095b084b482ba32b132b4815281a081 box27704_10_gram5_run32_eq (box27704_10_gram5_run64_eq))

def box27704_10_gram5 : Tree 12 := .close 73 0xb453b4825472754275325341b320432052b842b842a7b4a582b4b084b263b453a251ba2154b0b480a4807380438042802180b4504350b32052b842b8a28782b5a1b5a095b084b482ba32b132b4815281a0814081b45185415041872173215021849095805480428021809540a28782b5a1b5a0b5ba85b0849083a3828532b13252814081b451854187218490548021808230
private theorem box27704_10_gram5_checked : box27704_10_gram5.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27704_10_gram5_run (by decide +kernel)

private def box27704_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram4_right.bind (run row27704Orientation.signs 17 0x8253b4518541504142b0849043805410b084b4814081b45184904081849090838130))).map Grid.toRows)
private def box27704_10_gram6_run0 : Option (Grid 12) := box27704_10_gram6_run0Rows.map Grid.ofRows
private theorem box27704_10_gram6_run0_eq : (box27704_10_gram4_right.bind (run row27704Orientation.signs 17 0x8253b4518541504142b0849043805410b084b4814081b45184904081849090838130)) = box27704_10_gram6_run0 := by decide +kernel

private theorem box27704_10_gram6_run : box27704_10_gram4_right.bind (run row27704Orientation.signs 17 0x8253b4518541504142b0849043805410b084b4814081b45184904081849090838130) = box27704_10_gram6_run0 :=
  box27704_10_gram6_run0_eq

private def box27704_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram6_run0 0 0 2 3 (40591889632951) false).map Grid.toRows)
private def box27704_10_gram6_left : Option (Grid 12) := box27704_10_gram6_leftRows.map Grid.ofRows
private theorem box27704_10_gram6_left_eq : splitChild? row27704Orientation.signs box27704_10_gram6_run0 0 0 2 3 (40591889632951) false = box27704_10_gram6_left := by decide +kernel

private def box27704_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram6_run0 0 0 2 3 (40591889632951) true).map Grid.toRows)
private def box27704_10_gram6_right : Option (Grid 12) := box27704_10_gram6_rightRows.map Grid.ofRows
private theorem box27704_10_gram6_right_eq : splitChild? row27704Orientation.signs box27704_10_gram6_run0 0 0 2 3 (40591889632951) true = box27704_10_gram6_right := by decide +kernel

private def box27704_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram6_left.bind (run row27704Orientation.signs 10 0x40b5b084b4825432b03250325281423182302130))).map Grid.toRows)
private def box27704_10_gram7_run0 : Option (Grid 12) := box27704_10_gram7_run0Rows.map Grid.ofRows
private theorem box27704_10_gram7_run0_eq : (box27704_10_gram6_left.bind (run row27704Orientation.signs 10 0x40b5b084b4825432b03250325281423182302130)) = box27704_10_gram7_run0 := by decide +kernel

private theorem box27704_10_gram7_run : box27704_10_gram6_left.bind (run row27704Orientation.signs 10 0x40b5b084b4825432b03250325281423182302130) = box27704_10_gram7_run0 :=
  box27704_10_gram7_run0_eq

def box27704_10_gram7 : Tree 12 := .close 10 0x40b5b084b4825432b03250325281423182302130
private theorem box27704_10_gram7_checked : box27704_10_gram7.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box27704_10_gram7_run (by decide +kernel)

private def box27704_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram6_right.bind (run row27704Orientation.signs 22 0xa274a472a4814281a2b8a1b5ba8582b44281b4518541ba2154b0a287a1b5b084b263b4828532b13282302130))).map Grid.toRows)
private def box27704_10_gram8_run0 : Option (Grid 12) := box27704_10_gram8_run0Rows.map Grid.ofRows
private theorem box27704_10_gram8_run0_eq : (box27704_10_gram6_right.bind (run row27704Orientation.signs 22 0xa274a472a4814281a2b8a1b5ba8582b44281b4518541ba2154b0a287a1b5b084b263b4828532b13282302130)) = box27704_10_gram8_run0 := by decide +kernel

private theorem box27704_10_gram8_run : box27704_10_gram6_right.bind (run row27704Orientation.signs 22 0xa274a472a4814281a2b8a1b5ba8582b44281b4518541ba2154b0a287a1b5b084b263b4828532b13282302130) = box27704_10_gram8_run0 :=
  box27704_10_gram8_run0_eq

def box27704_10_gram8 : Tree 12 := .close 22 0xa274a472a4814281a2b8a1b5ba8582b44281b4518541ba2154b0a287a1b5b084b263b4828532b13282302130
private theorem box27704_10_gram8_checked : box27704_10_gram8.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box27704_10_gram8_run (by decide +kernel)

def box27704_10_gram6 : Tree 12 := .split 17 0x8253b4518541504142b0849043805410b084b4814081b45184904081849090838130 2 3 (40591889632951) box27704_10_gram7 box27704_10_gram8
private theorem box27704_10_gram6_checked : box27704_10_gram6.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box27704_10_gram6_run box27704_10_gram6_left_eq box27704_10_gram6_right_eq box27704_10_gram7_checked box27704_10_gram8_checked

def box27704_10_gram4 : Tree 12 := .split 13 0x954154108532ba81502152b3b132b03282b652b6b26382302130 0 8 (51004867614646) box27704_10_gram5 box27704_10_gram6
private theorem box27704_10_gram4_checked : box27704_10_gram4.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box27704_10_gram4_run box27704_10_gram4_left_eq box27704_10_gram4_right_eq box27704_10_gram5_checked box27704_10_gram6_checked

private def box27704_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram3_right.bind (run row27704Orientation.signs 2 0x61322130))).map Grid.toRows)
private def box27704_10_gram9_run0 : Option (Grid 12) := box27704_10_gram9_run0Rows.map Grid.ofRows
private theorem box27704_10_gram9_run0_eq : (box27704_10_gram3_right.bind (run row27704Orientation.signs 2 0x61322130)) = box27704_10_gram9_run0 := by decide +kernel

private theorem box27704_10_gram9_run : box27704_10_gram3_right.bind (run row27704Orientation.signs 2 0x61322130) = box27704_10_gram9_run0 :=
  box27704_10_gram9_run0_eq

private def box27704_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram9_run0 0 0 0 8 (51004867614646) false).map Grid.toRows)
private def box27704_10_gram9_left : Option (Grid 12) := box27704_10_gram9_leftRows.map Grid.ofRows
private theorem box27704_10_gram9_left_eq : splitChild? row27704Orientation.signs box27704_10_gram9_run0 0 0 0 8 (51004867614646) false = box27704_10_gram9_left := by decide +kernel

private def box27704_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram9_run0 0 0 0 8 (51004867614646) true).map Grid.toRows)
private def box27704_10_gram9_right : Option (Grid 12) := box27704_10_gram9_rightRows.map Grid.ofRows
private theorem box27704_10_gram9_right_eq : splitChild? row27704Orientation.signs box27704_10_gram9_run0 0 0 0 8 (51004867614646) true = box27704_10_gram9_right := by decide +kernel

private def box27704_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram9_left.bind (run row27704Orientation.signs 14 0x8490ba8161b2b13252b6b2639180b098b29690834081923184909180))).map Grid.toRows)
private def box27704_10_gram10_run0 : Option (Grid 12) := box27704_10_gram10_run0Rows.map Grid.ofRows
private theorem box27704_10_gram10_run0_eq : (box27704_10_gram9_left.bind (run row27704Orientation.signs 14 0x8490ba8161b2b13252b6b2639180b098b29690834081923184909180)) = box27704_10_gram10_run0 := by decide +kernel

private theorem box27704_10_gram10_run : box27704_10_gram9_left.bind (run row27704Orientation.signs 14 0x8490ba8161b2b13252b6b2639180b098b29690834081923184909180) = box27704_10_gram10_run0 :=
  box27704_10_gram10_run0_eq

private def box27704_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram10_run0 0 0 2 3 (72964231170354) false).map Grid.toRows)
private def box27704_10_gram10_left : Option (Grid 12) := box27704_10_gram10_leftRows.map Grid.ofRows
private theorem box27704_10_gram10_left_eq : splitChild? row27704Orientation.signs box27704_10_gram10_run0 0 0 2 3 (72964231170354) false = box27704_10_gram10_left := by decide +kernel

private def box27704_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram10_run0 0 0 2 3 (72964231170354) true).map Grid.toRows)
private def box27704_10_gram10_right : Option (Grid 12) := box27704_10_gram10_rightRows.map Grid.ofRows
private theorem box27704_10_gram10_right_eq : splitChild? row27704Orientation.signs box27704_10_gram10_run0 0 0 2 3 (72964231170354) true = box27704_10_gram10_right := by decide +kernel

private def box27704_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram10_left.bind (run row27704Orientation.signs 30 0x42a74281a480a2b88296a0b5819392839162b032a08140819231ba2186215021a2878296a1b552b38193b2639162b132613292318721862182302130))).map Grid.toRows)
private def box27704_10_gram11_run0 : Option (Grid 12) := box27704_10_gram11_run0Rows.map Grid.ofRows
private theorem box27704_10_gram11_run0_eq : (box27704_10_gram10_left.bind (run row27704Orientation.signs 30 0x42a74281a480a2b88296a0b5819392839162b032a08140819231ba2186215021a2878296a1b552b38193b2639162b132613292318721862182302130)) = box27704_10_gram11_run0 := by decide +kernel

private theorem box27704_10_gram11_run : box27704_10_gram10_left.bind (run row27704Orientation.signs 30 0x42a74281a480a2b88296a0b5819392839162b032a08140819231ba2186215021a2878296a1b552b38193b2639162b132613292318721862182302130) = box27704_10_gram11_run0 :=
  box27704_10_gram11_run0_eq

def box27704_10_gram11 : Tree 12 := .close 30 0x42a74281a480a2b88296a0b5819392839162b032a08140819231ba2186215021a2878296a1b552b38193b2639162b132613292318721862182302130
private theorem box27704_10_gram11_checked : box27704_10_gram11.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box27704_10_gram11_run (by decide +kernel)

private def box27704_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram10_right.bind (run row27704Orientation.signs 32 0x842142a7a261a621a480a6b8a165a081a051ba218621a6b88296a165ba21a6215021a6b8a165a681ba218621a287a1b5b2635263b13261329231872182302130))).map Grid.toRows)
private def box27704_10_gram12_run0 : Option (Grid 12) := box27704_10_gram12_run0Rows.map Grid.ofRows
private theorem box27704_10_gram12_run0_eq : (box27704_10_gram10_right.bind (run row27704Orientation.signs 32 0x842142a7a261a621a480a6b8a165a081a051ba218621a6b88296a165ba21a6215021a6b8a165a681ba218621a287a1b5b2635263b13261329231872182302130)) = box27704_10_gram12_run0 := by decide +kernel

private theorem box27704_10_gram12_run : box27704_10_gram10_right.bind (run row27704Orientation.signs 32 0x842142a7a261a621a480a6b8a165a081a051ba218621a6b88296a165ba21a6215021a6b8a165a681ba218621a287a1b5b2635263b13261329231872182302130) = box27704_10_gram12_run0 :=
  box27704_10_gram12_run0_eq

def box27704_10_gram12 : Tree 12 := .close 32 0x842142a7a261a621a480a6b8a165a081a051ba218621a6b88296a165ba21a6215021a6b8a165a681ba218621a287a1b5b2635263b13261329231872182302130
private theorem box27704_10_gram12_checked : box27704_10_gram12.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box27704_10_gram12_run (by decide +kernel)

def box27704_10_gram10 : Tree 12 := .split 14 0x8490ba8161b2b13252b6b2639180b098b29690834081923184909180 2 3 (72964231170354) box27704_10_gram11 box27704_10_gram12
private theorem box27704_10_gram10_checked : box27704_10_gram10.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box27704_10_gram10_run box27704_10_gram10_left_eq box27704_10_gram10_right_eq box27704_10_gram11_checked box27704_10_gram12_checked

private def box27704_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram9_right.bind (run row27704Orientation.signs 20 0x4380ba81b4814081849061b2b1324081849052b6b263408184909180b098b2969083923191808130))).map Grid.toRows)
private def box27704_10_gram13_run0 : Option (Grid 12) := box27704_10_gram13_run0Rows.map Grid.ofRows
private theorem box27704_10_gram13_run0_eq : (box27704_10_gram9_right.bind (run row27704Orientation.signs 20 0x4380ba81b4814081849061b2b1324081849052b6b263408184909180b098b2969083923191808130)) = box27704_10_gram13_run0 := by decide +kernel

private theorem box27704_10_gram13_run : box27704_10_gram9_right.bind (run row27704Orientation.signs 20 0x4380ba81b4814081849061b2b1324081849052b6b263408184909180b098b2969083923191808130) = box27704_10_gram13_run0 :=
  box27704_10_gram13_run0_eq

private def box27704_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram13_run0 0 0 2 3 (72964231170354) false).map Grid.toRows)
private def box27704_10_gram13_left : Option (Grid 12) := box27704_10_gram13_leftRows.map Grid.ofRows
private theorem box27704_10_gram13_left_eq : splitChild? row27704Orientation.signs box27704_10_gram13_run0 0 0 2 3 (72964231170354) false = box27704_10_gram13_left := by decide +kernel

private def box27704_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram13_run0 0 0 2 3 (72964231170354) true).map Grid.toRows)
private def box27704_10_gram13_right : Option (Grid 12) := box27704_10_gram13_rightRows.map Grid.ofRows
private theorem box27704_10_gram13_right_eq : splitChild? row27704Orientation.signs box27704_10_gram13_run0 0 0 2 3 (72964231170354) true = box27704_10_gram13_right := by decide +kernel

private def box27704_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram13_left.bind (run row27704Orientation.signs 32 0x52b852a882a5a27452b3a472a28185415341a48054b852a842a7a1b5a274a281a081b4518541ba21a480a1b5a095b482b182b132ba81a081a0519541952154215021a287a1b552b3b2638742b1324281923182302130))).map Grid.toRows)
private def box27704_10_gram14_run0 : Option (Grid 12) := box27704_10_gram14_run0Rows.map Grid.ofRows
private theorem box27704_10_gram14_run0_eq : (box27704_10_gram13_left.bind (run row27704Orientation.signs 32 0x52b852a882a5a27452b3a472a28185415341a48054b852a842a7a1b5a274a281a081b4518541ba21a480a1b5a095b482b182b132ba81a081a0519541952154215021a287a1b552b3b2638742b1324281923182302130)) = box27704_10_gram14_run0 := by decide +kernel

private def box27704_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram14_run0.bind (run row27704Orientation.signs 11 0x52b852a882a5a27452b3a472a28185415341a48054b8))).map Grid.toRows)
private def box27704_10_gram14_run32 : Option (Grid 12) := box27704_10_gram14_run32Rows.map Grid.ofRows
private theorem box27704_10_gram14_run32_eq : (box27704_10_gram14_run0.bind (run row27704Orientation.signs 11 0x52b852a882a5a27452b3a472a28185415341a48054b8)) = box27704_10_gram14_run32 := by decide +kernel

private theorem box27704_10_gram14_run : box27704_10_gram13_left.bind (run row27704Orientation.signs 43 0x52b852a882a5a27452b3a472a28185415341a48054b852a842a7a1b5a274a281a081b4518541ba21a480a1b5a095b482b182b132ba81a081a0519541952154215021a287a1b552b3b2638742b1324281923182302130) = box27704_10_gram14_run32 :=
  run_from_eq row27704Orientation.signs 32 11 0x52b852a882a5a27452b3a472a28185415341a48054b852a842a7a1b5a274a281a081b4518541ba21a480a1b5a095b482b182b132ba81a081a0519541952154215021a287a1b552b3b2638742b1324281923182302130 box27704_10_gram14_run0_eq (box27704_10_gram14_run32_eq)

def box27704_10_gram14 : Tree 12 := .close 43 0x52b852a882a5a27452b3a472a28185415341a48054b852a842a7a1b5a274a281a081b4518541ba21a480a1b5a095b482b182b132ba81a081a0519541952154215021a287a1b552b3b2638742b1324281923182302130
private theorem box27704_10_gram14_checked : box27704_10_gram14.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box27704_10_gram14_run (by decide +kernel)

private def box27704_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram13_right.bind (run row27704Orientation.signs 18 0xa274a480a081a1b5a0b5b084ba81b45154215021b1325261b263b4826132428182302130))).map Grid.toRows)
private def box27704_10_gram15_run0 : Option (Grid 12) := box27704_10_gram15_run0Rows.map Grid.ofRows
private theorem box27704_10_gram15_run0_eq : (box27704_10_gram13_right.bind (run row27704Orientation.signs 18 0xa274a480a081a1b5a0b5b084ba81b45154215021b1325261b263b4826132428182302130)) = box27704_10_gram15_run0 := by decide +kernel

private theorem box27704_10_gram15_run : box27704_10_gram13_right.bind (run row27704Orientation.signs 18 0xa274a480a081a1b5a0b5b084ba81b45154215021b1325261b263b4826132428182302130) = box27704_10_gram15_run0 :=
  box27704_10_gram15_run0_eq

private def box27704_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram15_run0 0 0 0 8 (62208211221798) false).map Grid.toRows)
private def box27704_10_gram15_left : Option (Grid 12) := box27704_10_gram15_leftRows.map Grid.ofRows
private theorem box27704_10_gram15_left_eq : splitChild? row27704Orientation.signs box27704_10_gram15_run0 0 0 0 8 (62208211221798) false = box27704_10_gram15_left := by decide +kernel

private def box27704_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram15_run0 0 0 0 8 (62208211221798) true).map Grid.toRows)
private def box27704_10_gram15_right : Option (Grid 12) := box27704_10_gram15_rightRows.map Grid.ofRows
private theorem box27704_10_gram15_right_eq : splitChild? row27704Orientation.signs box27704_10_gram15_run0 0 0 0 8 (62208211221798) true = box27704_10_gram15_right := by decide +kernel

private def box27704_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram15_left.bind (run row27704Orientation.signs 17 0xa084a082a472a2818490a1b5a095a2749083b182428195419521a480918082308130))).map Grid.toRows)
private def box27704_10_gram16_run0 : Option (Grid 12) := box27704_10_gram16_run0Rows.map Grid.ofRows
private theorem box27704_10_gram16_run0_eq : (box27704_10_gram15_left.bind (run row27704Orientation.signs 17 0xa084a082a472a2818490a1b5a095a2749083b182428195419521a480918082308130)) = box27704_10_gram16_run0 := by decide +kernel

private theorem box27704_10_gram16_run : box27704_10_gram15_left.bind (run row27704Orientation.signs 17 0xa084a082a472a2818490a1b5a095a2749083b182428195419521a480918082308130) = box27704_10_gram16_run0 :=
  box27704_10_gram16_run0_eq

def box27704_10_gram16 : Tree 12 := .close 17 0xa084a082a472a2818490a1b5a095a2749083b182428195419521a480918082308130
private theorem box27704_10_gram16_checked : box27704_10_gram16.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box27704_10_gram16_run (by decide +kernel)

private def box27704_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram15_right.bind (run row27704Orientation.signs 32 0xa382a37273527342753252615321a280732075a852a870a8a095a27465b39083a4728742a28142818741954185415341952154218490a480438092804280918082308130))).map Grid.toRows)
private def box27704_10_gram17_run0 : Option (Grid 12) := box27704_10_gram17_run0Rows.map Grid.ofRows
private theorem box27704_10_gram17_run0_eq : (box27704_10_gram15_right.bind (run row27704Orientation.signs 32 0xa382a37273527342753252615321a280732075a852a870a8a095a27465b39083a4728742a28142818741954185415341952154218490a480438092804280918082308130)) = box27704_10_gram17_run0 := by decide +kernel

private def box27704_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram17_run0.bind (run row27704Orientation.signs 2 0xa382a372))).map Grid.toRows)
private def box27704_10_gram17_run32 : Option (Grid 12) := box27704_10_gram17_run32Rows.map Grid.ofRows
private theorem box27704_10_gram17_run32_eq : (box27704_10_gram17_run0.bind (run row27704Orientation.signs 2 0xa382a372)) = box27704_10_gram17_run32 := by decide +kernel

private theorem box27704_10_gram17_run : box27704_10_gram15_right.bind (run row27704Orientation.signs 34 0xa382a37273527342753252615321a280732075a852a870a8a095a27465b39083a4728742a28142818741954185415341952154218490a480438092804280918082308130) = box27704_10_gram17_run32 :=
  run_from_eq row27704Orientation.signs 32 2 0xa382a37273527342753252615321a280732075a852a870a8a095a27465b39083a4728742a28142818741954185415341952154218490a480438092804280918082308130 box27704_10_gram17_run0_eq (box27704_10_gram17_run32_eq)

def box27704_10_gram17 : Tree 12 := .close 34 0xa382a37273527342753252615321a280732075a852a870a8a095a27465b39083a4728742a28142818741954185415341952154218490a480438092804280918082308130
private theorem box27704_10_gram17_checked : box27704_10_gram17.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box27704_10_gram17_run (by decide +kernel)

def box27704_10_gram15 : Tree 12 := .split 18 0xa274a480a081a1b5a0b5b084ba81b45154215021b1325261b263b4826132428182302130 0 8 (62208211221798) box27704_10_gram16 box27704_10_gram17
private theorem box27704_10_gram15_checked : box27704_10_gram15.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box27704_10_gram15_run box27704_10_gram15_left_eq box27704_10_gram15_right_eq box27704_10_gram16_checked box27704_10_gram17_checked

def box27704_10_gram13 : Tree 12 := .split 20 0x4380ba81b4814081849061b2b1324081849052b6b263408184909180b098b2969083923191808130 2 3 (72964231170354) box27704_10_gram14 box27704_10_gram15
private theorem box27704_10_gram13_checked : box27704_10_gram13.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box27704_10_gram13_run box27704_10_gram13_left_eq box27704_10_gram13_right_eq box27704_10_gram14_checked box27704_10_gram15_checked

def box27704_10_gram9 : Tree 12 := .split 2 0x61322130 0 8 (51004867614646) box27704_10_gram10 box27704_10_gram13
private theorem box27704_10_gram9_checked : box27704_10_gram9.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box27704_10_gram9_run box27704_10_gram9_left_eq box27704_10_gram9_right_eq box27704_10_gram10_checked box27704_10_gram13_checked

def box27704_10_gram3 : Tree 12 := .split 5 0x408184904081b0839180 2 3 (56778060401653) box27704_10_gram4 box27704_10_gram9
private theorem box27704_10_gram3_checked : box27704_10_gram3.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box27704_10_gram3_run box27704_10_gram3_left_eq box27704_10_gram3_right_eq box27704_10_gram4_checked box27704_10_gram9_checked

private def box27704_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram2_right.bind (run row27704Orientation.signs 1 0xa083))).map Grid.toRows)
private def box27704_10_gram18_run0 : Option (Grid 12) := box27704_10_gram18_run0Rows.map Grid.ofRows
private theorem box27704_10_gram18_run0_eq : (box27704_10_gram2_right.bind (run row27704Orientation.signs 1 0xa083)) = box27704_10_gram18_run0 := by decide +kernel

private theorem box27704_10_gram18_run : box27704_10_gram2_right.bind (run row27704Orientation.signs 1 0xa083) = box27704_10_gram18_run0 :=
  box27704_10_gram18_run0_eq

private def box27704_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram18_run0 0 0 2 3 (56778060401653) false).map Grid.toRows)
private def box27704_10_gram18_left : Option (Grid 12) := box27704_10_gram18_leftRows.map Grid.ofRows
private theorem box27704_10_gram18_left_eq : splitChild? row27704Orientation.signs box27704_10_gram18_run0 0 0 2 3 (56778060401653) false = box27704_10_gram18_left := by decide +kernel

private def box27704_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram18_run0 0 0 2 3 (56778060401653) true).map Grid.toRows)
private def box27704_10_gram18_right : Option (Grid 12) := box27704_10_gram18_rightRows.map Grid.ofRows
private theorem box27704_10_gram18_right_eq : splitChild? row27704Orientation.signs box27704_10_gram18_run0 0 0 2 3 (56778060401653) true = box27704_10_gram18_right := by decide +kernel

private def box27704_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram18_left.bind (run row27704Orientation.signs 7 0xba8150215263b13252b6b2632130))).map Grid.toRows)
private def box27704_10_gram19_run0 : Option (Grid 12) := box27704_10_gram19_run0Rows.map Grid.ofRows
private theorem box27704_10_gram19_run0_eq : (box27704_10_gram18_left.bind (run row27704Orientation.signs 7 0xba8150215263b13252b6b2632130)) = box27704_10_gram19_run0 := by decide +kernel

private theorem box27704_10_gram19_run : box27704_10_gram18_left.bind (run row27704Orientation.signs 7 0xba8150215263b13252b6b2632130) = box27704_10_gram19_run0 :=
  box27704_10_gram19_run0_eq

private def box27704_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram19_run0 0 0 0 8 (95818242043254) false).map Grid.toRows)
private def box27704_10_gram19_left : Option (Grid 12) := box27704_10_gram19_leftRows.map Grid.ofRows
private theorem box27704_10_gram19_left_eq : splitChild? row27704Orientation.signs box27704_10_gram19_run0 0 0 0 8 (95818242043254) false = box27704_10_gram19_left := by decide +kernel

private def box27704_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram19_run0 0 0 0 8 (95818242043254) true).map Grid.toRows)
private def box27704_10_gram19_right : Option (Grid 12) := box27704_10_gram19_rightRows.map Grid.ofRows
private theorem box27704_10_gram19_right_eq : splitChild? row27704Orientation.signs box27704_10_gram19_run0 0 0 0 8 (95818242043254) true = box27704_10_gram19_right := by decide +kernel

private def box27704_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram19_left.bind (run row27704Orientation.signs 9 0x854184905410408184904081849090838130))).map Grid.toRows)
private def box27704_10_gram20_run0 : Option (Grid 12) := box27704_10_gram20_run0Rows.map Grid.ofRows
private theorem box27704_10_gram20_run0_eq : (box27704_10_gram19_left.bind (run row27704Orientation.signs 9 0x854184905410408184904081849090838130)) = box27704_10_gram20_run0 := by decide +kernel

private theorem box27704_10_gram20_run : box27704_10_gram19_left.bind (run row27704Orientation.signs 9 0x854184905410408184904081849090838130) = box27704_10_gram20_run0 :=
  box27704_10_gram20_run0_eq

private def box27704_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram20_run0 0 0 2 3 (40591889632951) false).map Grid.toRows)
private def box27704_10_gram20_left : Option (Grid 12) := box27704_10_gram20_leftRows.map Grid.ofRows
private theorem box27704_10_gram20_left_eq : splitChild? row27704Orientation.signs box27704_10_gram20_run0 0 0 2 3 (40591889632951) false = box27704_10_gram20_left := by decide +kernel

private def box27704_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram20_run0 0 0 2 3 (40591889632951) true).map Grid.toRows)
private def box27704_10_gram20_right : Option (Grid 12) := box27704_10_gram20_rightRows.map Grid.ofRows
private theorem box27704_10_gram20_right_eq : splitChild? row27704Orientation.signs box27704_10_gram20_run0 0 0 2 3 (40591889632951) true = box27704_10_gram20_right := by decide +kernel

private def box27704_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram20_left.bind (run row27704Orientation.signs 16 0xb2a5ba85a28585b28532528185415410a28782b552b3b2635032823052302130))).map Grid.toRows)
private def box27704_10_gram21_run0 : Option (Grid 12) := box27704_10_gram21_run0Rows.map Grid.ofRows
private theorem box27704_10_gram21_run0_eq : (box27704_10_gram20_left.bind (run row27704Orientation.signs 16 0xb2a5ba85a28585b28532528185415410a28782b552b3b2635032823052302130)) = box27704_10_gram21_run0 := by decide +kernel

private theorem box27704_10_gram21_run : box27704_10_gram20_left.bind (run row27704Orientation.signs 16 0xb2a5ba85a28585b28532528185415410a28782b552b3b2635032823052302130) = box27704_10_gram21_run0 :=
  box27704_10_gram21_run0_eq

def box27704_10_gram21 : Tree 12 := .close 16 0xb2a5ba85a28585b28532528185415410a28782b552b3b2635032823052302130
private theorem box27704_10_gram21_checked : box27704_10_gram21.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box27704_10_gram21_run (by decide +kernel)

private def box27704_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram20_right.bind (run row27704Orientation.signs 15 0xa274a472a481a28142a7a1b5a274ba81a481a281a1b5b132428182302130))).map Grid.toRows)
private def box27704_10_gram22_run0 : Option (Grid 12) := box27704_10_gram22_run0Rows.map Grid.ofRows
private theorem box27704_10_gram22_run0_eq : (box27704_10_gram20_right.bind (run row27704Orientation.signs 15 0xa274a472a481a28142a7a1b5a274ba81a481a281a1b5b132428182302130)) = box27704_10_gram22_run0 := by decide +kernel

private theorem box27704_10_gram22_run : box27704_10_gram20_right.bind (run row27704Orientation.signs 15 0xa274a472a481a28142a7a1b5a274ba81a481a281a1b5b132428182302130) = box27704_10_gram22_run0 :=
  box27704_10_gram22_run0_eq

def box27704_10_gram22 : Tree 12 := .close 15 0xa274a472a481a28142a7a1b5a274ba81a481a281a1b5b132428182302130
private theorem box27704_10_gram22_checked : box27704_10_gram22.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box27704_10_gram22_run (by decide +kernel)

def box27704_10_gram20 : Tree 12 := .split 9 0x854184905410408184904081849090838130 2 3 (40591889632951) box27704_10_gram21 box27704_10_gram22
private theorem box27704_10_gram20_checked : box27704_10_gram20.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box27704_10_gram20_run box27704_10_gram20_left_eq box27704_10_gram20_right_eq box27704_10_gram21_checked box27704_10_gram22_checked

private def box27704_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram19_right.bind (run row27704Orientation.signs 7 0x4081849043804081908391808130))).map Grid.toRows)
private def box27704_10_gram23_run0 : Option (Grid 12) := box27704_10_gram23_run0Rows.map Grid.ofRows
private theorem box27704_10_gram23_run0_eq : (box27704_10_gram19_right.bind (run row27704Orientation.signs 7 0x4081849043804081908391808130)) = box27704_10_gram23_run0 := by decide +kernel

private theorem box27704_10_gram23_run : box27704_10_gram19_right.bind (run row27704Orientation.signs 7 0x4081849043804081908391808130) = box27704_10_gram23_run0 :=
  box27704_10_gram23_run0_eq

private def box27704_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram23_run0 0 0 2 3 (40591889632951) false).map Grid.toRows)
private def box27704_10_gram23_left : Option (Grid 12) := box27704_10_gram23_leftRows.map Grid.ofRows
private theorem box27704_10_gram23_left_eq : splitChild? row27704Orientation.signs box27704_10_gram23_run0 0 0 2 3 (40591889632951) false = box27704_10_gram23_left := by decide +kernel

private def box27704_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram23_run0 0 0 2 3 (40591889632951) true).map Grid.toRows)
private def box27704_10_gram23_right : Option (Grid 12) := box27704_10_gram23_rightRows.map Grid.ofRows
private theorem box27704_10_gram23_right_eq : splitChild? row27704Orientation.signs box27704_10_gram23_run0 0 0 2 3 (40591889632951) true = box27704_10_gram23_right := by decide +kernel

private def box27704_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram23_left.bind (run row27704Orientation.signs 32 0xb09842a7b296a28582b452b3928385b2b482b382b032a481b950b450b9409540b09842a7b296a1b5ba85a28582b452b3928385b2b482b382b132b0325032a4818541952154b0b950b4509540b09842a7b296a1b582b452b39283b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251b950b45082509540b09842a7a1b552b3b263b382b132b0325032ba81a481a251952154b0b950b45082509540b098a1b552b39283b263b482b382b132b03250324281952154b0b950b450825052b39283b263b482b38282509540ba81854154b0b053b482b132b0325032b481b451b0519521542152b3b263b132428195419230823052302130))).map Grid.toRows)
private def box27704_10_gram24_run0 : Option (Grid 12) := box27704_10_gram24_run0Rows.map Grid.ofRows
private theorem box27704_10_gram24_run0_eq : (box27704_10_gram23_left.bind (run row27704Orientation.signs 32 0xb09842a7b296a28582b452b3928385b2b482b382b032a481b950b450b9409540b09842a7b296a1b5ba85a28582b452b3928385b2b482b382b132b0325032a4818541952154b0b950b4509540b09842a7b296a1b582b452b39283b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251b950b45082509540b09842a7a1b552b3b263b382b132b0325032ba81a481a251952154b0b950b45082509540b098a1b552b39283b263b482b382b132b03250324281952154b0b950b450825052b39283b263b482b38282509540ba81854154b0b053b482b132b0325032b481b451b0519521542152b3b263b132428195419230823052302130)) = box27704_10_gram24_run0 := by decide +kernel

private def box27704_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram24_run0.bind (run row27704Orientation.signs 32 0xb09842a7b296a28582b452b3928385b2b482b382b032a481b950b450b9409540b09842a7b296a1b5ba85a28582b452b3928385b2b482b382b132b0325032a4818541952154b0b950b4509540b09842a7b296a1b582b452b39283b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251b950b45082509540b09842a7a1b552b3b263b382b132b0325032ba81a481a251952154b0b950b45082509540b098a1b552b39283b263b482b382b132b03250324281952154b0))).map Grid.toRows)
private def box27704_10_gram24_run32 : Option (Grid 12) := box27704_10_gram24_run32Rows.map Grid.ofRows
private theorem box27704_10_gram24_run32_eq : (box27704_10_gram24_run0.bind (run row27704Orientation.signs 32 0xb09842a7b296a28582b452b3928385b2b482b382b032a481b950b450b9409540b09842a7b296a1b5ba85a28582b452b3928385b2b482b382b132b0325032a4818541952154b0b950b4509540b09842a7b296a1b582b452b39283b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251b950b45082509540b09842a7a1b552b3b263b382b132b0325032ba81a481a251952154b0b950b45082509540b098a1b552b39283b263b482b382b132b03250324281952154b0)) = box27704_10_gram24_run32 := by decide +kernel

private def box27704_10_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram24_run32.bind (run row27704Orientation.signs 32 0xb09842a7b296a28582b452b3928385b2b482b382b032a481b950b450b9409540b09842a7b296a1b5ba85a28582b452b3928385b2b482b382b132b0325032a4818541952154b0b950b4509540b09842a7b296a1b582b452b39283b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251b950b4508250))).map Grid.toRows)
private def box27704_10_gram24_run64 : Option (Grid 12) := box27704_10_gram24_run64Rows.map Grid.ofRows
private theorem box27704_10_gram24_run64_eq : (box27704_10_gram24_run32.bind (run row27704Orientation.signs 32 0xb09842a7b296a28582b452b3928385b2b482b382b032a481b950b450b9409540b09842a7b296a1b5ba85a28582b452b3928385b2b482b382b132b0325032a4818541952154b0b950b4509540b09842a7b296a1b582b452b39283b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251b950b4508250)) = box27704_10_gram24_run64 := by decide +kernel

private def box27704_10_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram24_run64.bind (run row27704Orientation.signs 32 0xb09842a7b296a28582b452b3928385b2b482b382b032a481b950b450b9409540b09842a7b296a1b5ba85a28582b452b3928385b2b482b382b132b0325032a4818541952154b0b950b4509540b09842a7b296a1b582b452b39283b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263))).map Grid.toRows)
private def box27704_10_gram24_run96 : Option (Grid 12) := box27704_10_gram24_run96Rows.map Grid.ofRows
private theorem box27704_10_gram24_run96_eq : (box27704_10_gram24_run64.bind (run row27704Orientation.signs 32 0xb09842a7b296a28582b452b3928385b2b482b382b032a481b950b450b9409540b09842a7b296a1b5ba85a28582b452b3928385b2b482b382b132b0325032a4818541952154b0b950b4509540b09842a7b296a1b582b452b39283b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263)) = box27704_10_gram24_run96 := by decide +kernel

private def box27704_10_gram24_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram24_run96.bind (run row27704Orientation.signs 32 0xb09842a7b296a28582b452b3928385b2b482b382b032a481b950b450b9409540b09842a7b296a1b5ba85a28582b452b3928385b2b482b382b132b0325032a4818541952154b0b950b4509540b09842a7b296a1b582b452b39283b382b132b0325032ba81a481a2519521))).map Grid.toRows)
private def box27704_10_gram24_run128 : Option (Grid 12) := box27704_10_gram24_run128Rows.map Grid.ofRows
private theorem box27704_10_gram24_run128_eq : (box27704_10_gram24_run96.bind (run row27704Orientation.signs 32 0xb09842a7b296a28582b452b3928385b2b482b382b032a481b950b450b9409540b09842a7b296a1b5ba85a28582b452b3928385b2b482b382b132b0325032a4818541952154b0b950b4509540b09842a7b296a1b582b452b39283b382b132b0325032ba81a481a2519521)) = box27704_10_gram24_run128 := by decide +kernel

private def box27704_10_gram24_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram24_run128.bind (run row27704Orientation.signs 21 0xb09842a7b296a28582b452b3928385b2b482b382b032a481b950b450b9409540b09842a7b296a1b5ba85))).map Grid.toRows)
private def box27704_10_gram24_run160 : Option (Grid 12) := box27704_10_gram24_run160Rows.map Grid.ofRows
private theorem box27704_10_gram24_run160_eq : (box27704_10_gram24_run128.bind (run row27704Orientation.signs 21 0xb09842a7b296a28582b452b3928385b2b482b382b032a481b950b450b9409540b09842a7b296a1b5ba85)) = box27704_10_gram24_run160 := by decide +kernel

private theorem box27704_10_gram24_run : box27704_10_gram23_left.bind (run row27704Orientation.signs 181 0xb09842a7b296a28582b452b3928385b2b482b382b032a481b950b450b9409540b09842a7b296a1b5ba85a28582b452b3928385b2b482b382b132b0325032a4818541952154b0b950b4509540b09842a7b296a1b582b452b39283b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251b950b45082509540b09842a7a1b552b3b263b382b132b0325032ba81a481a251952154b0b950b45082509540b098a1b552b39283b263b482b382b132b03250324281952154b0b950b450825052b39283b263b482b38282509540ba81854154b0b053b482b132b0325032b481b451b0519521542152b3b263b132428195419230823052302130) = box27704_10_gram24_run160 :=
  run_from_eq row27704Orientation.signs 32 149 0xb09842a7b296a28582b452b3928385b2b482b382b032a481b950b450b9409540b09842a7b296a1b5ba85a28582b452b3928385b2b482b382b132b0325032a4818541952154b0b950b4509540b09842a7b296a1b582b452b39283b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251b950b45082509540b09842a7a1b552b3b263b382b132b0325032ba81a481a251952154b0b950b45082509540b098a1b552b39283b263b482b382b132b03250324281952154b0b950b450825052b39283b263b482b38282509540ba81854154b0b053b482b132b0325032b481b451b0519521542152b3b263b132428195419230823052302130 box27704_10_gram24_run0_eq (run_from_eq row27704Orientation.signs 32 117 0xb09842a7b296a28582b452b3928385b2b482b382b032a481b950b450b9409540b09842a7b296a1b5ba85a28582b452b3928385b2b482b382b132b0325032a4818541952154b0b950b4509540b09842a7b296a1b582b452b39283b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251b950b45082509540b09842a7a1b552b3b263b382b132b0325032ba81a481a251952154b0b950b45082509540b098a1b552b39283b263b482b382b132b03250324281952154b0 box27704_10_gram24_run32_eq (run_from_eq row27704Orientation.signs 32 85 0xb09842a7b296a28582b452b3928385b2b482b382b032a481b950b450b9409540b09842a7b296a1b5ba85a28582b452b3928385b2b482b382b132b0325032a4818541952154b0b950b4509540b09842a7b296a1b582b452b39283b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251b950b4508250 box27704_10_gram24_run64_eq (run_from_eq row27704Orientation.signs 32 53 0xb09842a7b296a28582b452b3928385b2b482b382b032a481b950b450b9409540b09842a7b296a1b5ba85a28582b452b3928385b2b482b382b132b0325032a4818541952154b0b950b4509540b09842a7b296a1b582b452b39283b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263 box27704_10_gram24_run96_eq (run_from_eq row27704Orientation.signs 32 21 0xb09842a7b296a28582b452b3928385b2b482b382b032a481b950b450b9409540b09842a7b296a1b5ba85a28582b452b3928385b2b482b382b132b0325032a4818541952154b0b950b4509540b09842a7b296a1b582b452b39283b382b132b0325032ba81a481a2519521 box27704_10_gram24_run128_eq (box27704_10_gram24_run160_eq)))))

private def box27704_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram24_run160 0 0 0 8 (107021585650406) false).map Grid.toRows)
private def box27704_10_gram24_left : Option (Grid 12) := box27704_10_gram24_leftRows.map Grid.ofRows
private theorem box27704_10_gram24_left_eq : splitChild? row27704Orientation.signs box27704_10_gram24_run160 0 0 0 8 (107021585650406) false = box27704_10_gram24_left := by decide +kernel

private def box27704_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram24_run160 0 0 0 8 (107021585650406) true).map Grid.toRows)
private def box27704_10_gram24_right : Option (Grid 12) := box27704_10_gram24_rightRows.map Grid.ofRows
private theorem box27704_10_gram24_right_eq : splitChild? row27704Orientation.signs box27704_10_gram24_run160 0 0 0 8 (107021585650406) true = box27704_10_gram24_right := by decide +kernel

private def box27704_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram24_left.bind (run row27704Orientation.signs 1 0xb420))).map Grid.toRows)
private def box27704_10_gram25_run0 : Option (Grid 12) := box27704_10_gram25_run0Rows.map Grid.ofRows
private theorem box27704_10_gram25_run0_eq : (box27704_10_gram24_left.bind (run row27704Orientation.signs 1 0xb420)) = box27704_10_gram25_run0 := by decide +kernel

private theorem box27704_10_gram25_run : box27704_10_gram24_left.bind (run row27704Orientation.signs 1 0xb420) = box27704_10_gram25_run0 :=
  box27704_10_gram25_run0_eq

def box27704_10_gram25 : Tree 12 := .close 1 0xb420
private theorem box27704_10_gram25_checked : box27704_10_gram25.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box27704_10_gram25_run (by decide +kernel)

private def box27704_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram24_right.bind (run row27704Orientation.signs 1 0xb420))).map Grid.toRows)
private def box27704_10_gram26_run0 : Option (Grid 12) := box27704_10_gram26_run0Rows.map Grid.ofRows
private theorem box27704_10_gram26_run0_eq : (box27704_10_gram24_right.bind (run row27704Orientation.signs 1 0xb420)) = box27704_10_gram26_run0 := by decide +kernel

private theorem box27704_10_gram26_run : box27704_10_gram24_right.bind (run row27704Orientation.signs 1 0xb420) = box27704_10_gram26_run0 :=
  box27704_10_gram26_run0_eq

def box27704_10_gram26 : Tree 12 := .close 1 0xb420
private theorem box27704_10_gram26_checked : box27704_10_gram26.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box27704_10_gram26_run (by decide +kernel)

def box27704_10_gram24 : Tree 12 := .split 181 0xb09842a7b296a28582b452b3928385b2b482b382b032a481b950b450b9409540b09842a7b296a1b5ba85a28582b452b3928385b2b482b382b132b0325032a4818541952154b0b950b4509540b09842a7b296a1b582b452b39283b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251952154b0b950b4509540b09842a7b296a1b582b452b39283b263b482b382b132b0325032ba81a481a251b950b45082509540b09842a7a1b552b3b263b382b132b0325032ba81a481a251952154b0b950b45082509540b098a1b552b39283b263b482b382b132b03250324281952154b0b950b450825052b39283b263b482b38282509540ba81854154b0b053b482b132b0325032b481b451b0519521542152b3b263b132428195419230823052302130 0 8 (107021585650406) box27704_10_gram25 box27704_10_gram26
private theorem box27704_10_gram24_checked : box27704_10_gram24.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box27704_10_gram24_run box27704_10_gram24_left_eq box27704_10_gram24_right_eq box27704_10_gram25_checked box27704_10_gram26_checked

private def box27704_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram23_right.bind (run row27704Orientation.signs 13 0x80424281824140318421432142a7a481a281a1b5b13282302130))).map Grid.toRows)
private def box27704_10_gram27_run0 : Option (Grid 12) := box27704_10_gram27_run0Rows.map Grid.ofRows
private theorem box27704_10_gram27_run0_eq : (box27704_10_gram23_right.bind (run row27704Orientation.signs 13 0x80424281824140318421432142a7a481a281a1b5b13282302130)) = box27704_10_gram27_run0 := by decide +kernel

private theorem box27704_10_gram27_run : box27704_10_gram23_right.bind (run row27704Orientation.signs 13 0x80424281824140318421432142a7a481a281a1b5b13282302130) = box27704_10_gram27_run0 :=
  box27704_10_gram27_run0_eq

def box27704_10_gram27 : Tree 12 := .close 13 0x80424281824140318421432142a7a481a281a1b5b13282302130
private theorem box27704_10_gram27_checked : box27704_10_gram27.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box27704_10_gram27_run (by decide +kernel)

def box27704_10_gram23 : Tree 12 := .split 7 0x4081849043804081908391808130 2 3 (40591889632951) box27704_10_gram24 box27704_10_gram27
private theorem box27704_10_gram23_checked : box27704_10_gram23.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box27704_10_gram23_run box27704_10_gram23_left_eq box27704_10_gram23_right_eq box27704_10_gram24_checked box27704_10_gram27_checked

def box27704_10_gram19 : Tree 12 := .split 7 0xba8150215263b13252b6b2632130 0 8 (95818242043254) box27704_10_gram20 box27704_10_gram23
private theorem box27704_10_gram19_checked : box27704_10_gram19.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box27704_10_gram19_run box27704_10_gram19_left_eq box27704_10_gram19_right_eq box27704_10_gram20_checked box27704_10_gram23_checked

private theorem box27704_10_gram28_run : box27704_10_gram18_right.bind (run row27704Orientation.signs 0 0x0) = box27704_10_gram18_right :=
  run_from_zero row27704Orientation.signs 0 box27704_10_gram18_right

private def box27704_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram18_right 0 0 0 8 (95818242043254) false).map Grid.toRows)
private def box27704_10_gram28_left : Option (Grid 12) := box27704_10_gram28_leftRows.map Grid.ofRows
private theorem box27704_10_gram28_left_eq : splitChild? row27704Orientation.signs box27704_10_gram18_right 0 0 0 8 (95818242043254) false = box27704_10_gram28_left := by decide +kernel

private def box27704_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram18_right 0 0 0 8 (95818242043254) true).map Grid.toRows)
private def box27704_10_gram28_right : Option (Grid 12) := box27704_10_gram28_rightRows.map Grid.ofRows
private theorem box27704_10_gram28_right_eq : splitChild? row27704Orientation.signs box27704_10_gram18_right 0 0 0 8 (95818242043254) true = box27704_10_gram28_right := by decide +kernel

private def box27704_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram28_left.bind (run row27704Orientation.signs 12 0x4081849052b6b26340818490b29692839083408182308130))).map Grid.toRows)
private def box27704_10_gram29_run0 : Option (Grid 12) := box27704_10_gram29_run0Rows.map Grid.ofRows
private theorem box27704_10_gram29_run0_eq : (box27704_10_gram28_left.bind (run row27704Orientation.signs 12 0x4081849052b6b26340818490b29692839083408182308130)) = box27704_10_gram29_run0 := by decide +kernel

private theorem box27704_10_gram29_run : box27704_10_gram28_left.bind (run row27704Orientation.signs 12 0x4081849052b6b26340818490b29692839083408182308130) = box27704_10_gram29_run0 :=
  box27704_10_gram29_run0_eq

private def box27704_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram29_run0 0 0 2 3 (72964231170354) false).map Grid.toRows)
private def box27704_10_gram29_left : Option (Grid 12) := box27704_10_gram29_leftRows.map Grid.ofRows
private theorem box27704_10_gram29_left_eq : splitChild? row27704Orientation.signs box27704_10_gram29_run0 0 0 2 3 (72964231170354) false = box27704_10_gram29_left := by decide +kernel

private def box27704_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram29_run0 0 0 2 3 (72964231170354) true).map Grid.toRows)
private def box27704_10_gram29_right : Option (Grid 12) := box27704_10_gram29_rightRows.map Grid.ofRows
private theorem box27704_10_gram29_right_eq : splitChild? row27704Orientation.signs box27704_10_gram29_run0 0 0 2 3 (72964231170354) true = box27704_10_gram29_right := by decide +kernel

private def box27704_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram29_left.bind (run row27704Orientation.signs 11 0x42a7a481a281a1b5b132ba81b263b132428182302130))).map Grid.toRows)
private def box27704_10_gram30_run0 : Option (Grid 12) := box27704_10_gram30_run0Rows.map Grid.ofRows
private theorem box27704_10_gram30_run0_eq : (box27704_10_gram29_left.bind (run row27704Orientation.signs 11 0x42a7a481a281a1b5b132ba81b263b132428182302130)) = box27704_10_gram30_run0 := by decide +kernel

private theorem box27704_10_gram30_run : box27704_10_gram29_left.bind (run row27704Orientation.signs 11 0x42a7a481a281a1b5b132ba81b263b132428182302130) = box27704_10_gram30_run0 :=
  box27704_10_gram30_run0_eq

def box27704_10_gram30 : Tree 12 := .close 11 0x42a7a481a281a1b5b132ba81b263b132428182302130
private theorem box27704_10_gram30_checked : box27704_10_gram30.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box27704_10_gram30_run (by decide +kernel)

private def box27704_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram29_right.bind (run row27704Orientation.signs 11 0xa490a1b5ba81a081a1b5b132ba81b2635263b1322130))).map Grid.toRows)
private def box27704_10_gram31_run0 : Option (Grid 12) := box27704_10_gram31_run0Rows.map Grid.ofRows
private theorem box27704_10_gram31_run0_eq : (box27704_10_gram29_right.bind (run row27704Orientation.signs 11 0xa490a1b5ba81a081a1b5b132ba81b2635263b1322130)) = box27704_10_gram31_run0 := by decide +kernel

private theorem box27704_10_gram31_run : box27704_10_gram29_right.bind (run row27704Orientation.signs 11 0xa490a1b5ba81a081a1b5b132ba81b2635263b1322130) = box27704_10_gram31_run0 :=
  box27704_10_gram31_run0_eq

private def box27704_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram31_run0 0 0 0 8 (84614898436102) false).map Grid.toRows)
private def box27704_10_gram31_left : Option (Grid 12) := box27704_10_gram31_leftRows.map Grid.ofRows
private theorem box27704_10_gram31_left_eq : splitChild? row27704Orientation.signs box27704_10_gram31_run0 0 0 0 8 (84614898436102) false = box27704_10_gram31_left := by decide +kernel

private def box27704_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram31_run0 0 0 0 8 (84614898436102) true).map Grid.toRows)
private def box27704_10_gram31_right : Option (Grid 12) := box27704_10_gram31_rightRows.map Grid.ofRows
private theorem box27704_10_gram31_right_eq : splitChild? row27704Orientation.signs box27704_10_gram31_run0 0 0 0 8 (84614898436102) true = box27704_10_gram31_right := by decide +kernel

private def box27704_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram31_left.bind (run row27704Orientation.signs 20 0xa274a472a48042a7a095a274a472a2814281a0814081954195215421502184904280918082308130))).map Grid.toRows)
private def box27704_10_gram32_run0 : Option (Grid 12) := box27704_10_gram32_run0Rows.map Grid.ofRows
private theorem box27704_10_gram32_run0_eq : (box27704_10_gram31_left.bind (run row27704Orientation.signs 20 0xa274a472a48042a7a095a274a472a2814281a0814081954195215421502184904280918082308130)) = box27704_10_gram32_run0 := by decide +kernel

private theorem box27704_10_gram32_run : box27704_10_gram31_left.bind (run row27704Orientation.signs 20 0xa274a472a48042a7a095a274a472a2814281a0814081954195215421502184904280918082308130) = box27704_10_gram32_run0 :=
  box27704_10_gram32_run0_eq

def box27704_10_gram32 : Tree 12 := .close 20 0xa274a472a48042a7a095a274a472a2814281a0814081954195215421502184904280918082308130
private theorem box27704_10_gram32_checked : box27704_10_gram32.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box27704_10_gram32_run (by decide +kernel)

private def box27704_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram31_right.bind (run row27704Orientation.signs 11 0x91329180924042a79283a28142814081849082308130))).map Grid.toRows)
private def box27704_10_gram33_run0 : Option (Grid 12) := box27704_10_gram33_run0Rows.map Grid.ofRows
private theorem box27704_10_gram33_run0_eq : (box27704_10_gram31_right.bind (run row27704Orientation.signs 11 0x91329180924042a79283a28142814081849082308130)) = box27704_10_gram33_run0 := by decide +kernel

private theorem box27704_10_gram33_run : box27704_10_gram31_right.bind (run row27704Orientation.signs 11 0x91329180924042a79283a28142814081849082308130) = box27704_10_gram33_run0 :=
  box27704_10_gram33_run0_eq

def box27704_10_gram33 : Tree 12 := .close 11 0x91329180924042a79283a28142814081849082308130
private theorem box27704_10_gram33_checked : box27704_10_gram33.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box27704_10_gram33_run (by decide +kernel)

def box27704_10_gram31 : Tree 12 := .split 11 0xa490a1b5ba81a081a1b5b132ba81b2635263b1322130 0 8 (84614898436102) box27704_10_gram32 box27704_10_gram33
private theorem box27704_10_gram31_checked : box27704_10_gram31.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box27704_10_gram31_run box27704_10_gram31_left_eq box27704_10_gram31_right_eq box27704_10_gram32_checked box27704_10_gram33_checked

def box27704_10_gram29 : Tree 12 := .split 12 0x4081849052b6b26340818490b29692839083408182308130 2 3 (72964231170354) box27704_10_gram30 box27704_10_gram31
private theorem box27704_10_gram29_checked : box27704_10_gram29.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box27704_10_gram29_run box27704_10_gram29_left_eq box27704_10_gram29_right_eq box27704_10_gram30_checked box27704_10_gram31_checked

private def box27704_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram28_right.bind (run row27704Orientation.signs 7 0xb2634081b283a083908382308130))).map Grid.toRows)
private def box27704_10_gram34_run0 : Option (Grid 12) := box27704_10_gram34_run0Rows.map Grid.ofRows
private theorem box27704_10_gram34_run0_eq : (box27704_10_gram28_right.bind (run row27704Orientation.signs 7 0xb2634081b283a083908382308130)) = box27704_10_gram34_run0 := by decide +kernel

private theorem box27704_10_gram34_run : box27704_10_gram28_right.bind (run row27704Orientation.signs 7 0xb2634081b283a083908382308130) = box27704_10_gram34_run0 :=
  box27704_10_gram34_run0_eq

private def box27704_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram34_run0 0 0 2 3 (72964231170354) false).map Grid.toRows)
private def box27704_10_gram34_left : Option (Grid 12) := box27704_10_gram34_leftRows.map Grid.ofRows
private theorem box27704_10_gram34_left_eq : splitChild? row27704Orientation.signs box27704_10_gram34_run0 0 0 2 3 (72964231170354) false = box27704_10_gram34_left := by decide +kernel

private def box27704_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram34_run0 0 0 2 3 (72964231170354) true).map Grid.toRows)
private def box27704_10_gram34_right : Option (Grid 12) := box27704_10_gram34_rightRows.map Grid.ofRows
private theorem box27704_10_gram34_right_eq : splitChild? row27704Orientation.signs box27704_10_gram34_run0 0 0 2 3 (72964231170354) true = box27704_10_gram34_right := by decide +kernel

private def box27704_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram34_left.bind (run row27704Orientation.signs 13 0x42a7a274a472a481a281a1b5b132ba81b263b132428182302130))).map Grid.toRows)
private def box27704_10_gram35_run0 : Option (Grid 12) := box27704_10_gram35_run0Rows.map Grid.ofRows
private theorem box27704_10_gram35_run0_eq : (box27704_10_gram34_left.bind (run row27704Orientation.signs 13 0x42a7a274a472a481a281a1b5b132ba81b263b132428182302130)) = box27704_10_gram35_run0 := by decide +kernel

private theorem box27704_10_gram35_run : box27704_10_gram34_left.bind (run row27704Orientation.signs 13 0x42a7a274a472a481a281a1b5b132ba81b263b132428182302130) = box27704_10_gram35_run0 :=
  box27704_10_gram35_run0_eq

def box27704_10_gram35 : Tree 12 := .close 13 0x42a7a274a472a481a281a1b5b132ba81b263b132428182302130
private theorem box27704_10_gram35_checked : box27704_10_gram35.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box27704_10_gram35_run (by decide +kernel)

private def box27704_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram34_right.bind (run row27704Orientation.signs 11 0xa490a082a283a381a1b5b132ba81b263b13282302130))).map Grid.toRows)
private def box27704_10_gram36_run0 : Option (Grid 12) := box27704_10_gram36_run0Rows.map Grid.ofRows
private theorem box27704_10_gram36_run0_eq : (box27704_10_gram34_right.bind (run row27704Orientation.signs 11 0xa490a082a283a381a1b5b132ba81b263b13282302130)) = box27704_10_gram36_run0 := by decide +kernel

private theorem box27704_10_gram36_run : box27704_10_gram34_right.bind (run row27704Orientation.signs 11 0xa490a082a283a381a1b5b132ba81b263b13282302130) = box27704_10_gram36_run0 :=
  box27704_10_gram36_run0_eq

private def box27704_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram36_run0 0 0 0 8 (107021585650406) false).map Grid.toRows)
private def box27704_10_gram36_left : Option (Grid 12) := box27704_10_gram36_leftRows.map Grid.ofRows
private theorem box27704_10_gram36_left_eq : splitChild? row27704Orientation.signs box27704_10_gram36_run0 0 0 0 8 (107021585650406) false = box27704_10_gram36_left := by decide +kernel

private def box27704_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram36_run0 0 0 0 8 (107021585650406) true).map Grid.toRows)
private def box27704_10_gram36_right : Option (Grid 12) := box27704_10_gram36_rightRows.map Grid.ofRows
private theorem box27704_10_gram36_right_eq : splitChild? row27704Orientation.signs box27704_10_gram36_run0 0 0 0 8 (107021585650406) true = box27704_10_gram36_right := by decide +kernel

private def box27704_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram36_left.bind (run row27704Orientation.signs 17 0xa274a472a28142818241a490849042a7a274a082a472a28142814081849082308130))).map Grid.toRows)
private def box27704_10_gram37_run0 : Option (Grid 12) := box27704_10_gram37_run0Rows.map Grid.ofRows
private theorem box27704_10_gram37_run0_eq : (box27704_10_gram36_left.bind (run row27704Orientation.signs 17 0xa274a472a28142818241a490849042a7a274a082a472a28142814081849082308130)) = box27704_10_gram37_run0 := by decide +kernel

private theorem box27704_10_gram37_run : box27704_10_gram36_left.bind (run row27704Orientation.signs 17 0xa274a472a28142818241a490849042a7a274a082a472a28142814081849082308130) = box27704_10_gram37_run0 :=
  box27704_10_gram37_run0_eq

def box27704_10_gram37 : Tree 12 := .close 17 0xa274a472a28142818241a490849042a7a274a082a472a28142814081849082308130
private theorem box27704_10_gram37_checked : box27704_10_gram37.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box27704_10_gram37_run (by decide +kernel)

private def box27704_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram36_right.bind (run row27704Orientation.signs 20 0x80a4a094a082a472a2814281a490849042a7a2749083a182a082a472a28142814081849082308130))).map Grid.toRows)
private def box27704_10_gram38_run0 : Option (Grid 12) := box27704_10_gram38_run0Rows.map Grid.ofRows
private theorem box27704_10_gram38_run0_eq : (box27704_10_gram36_right.bind (run row27704Orientation.signs 20 0x80a4a094a082a472a2814281a490849042a7a2749083a182a082a472a28142814081849082308130)) = box27704_10_gram38_run0 := by decide +kernel

private theorem box27704_10_gram38_run : box27704_10_gram36_right.bind (run row27704Orientation.signs 20 0x80a4a094a082a472a2814281a490849042a7a2749083a182a082a472a28142814081849082308130) = box27704_10_gram38_run0 :=
  box27704_10_gram38_run0_eq

def box27704_10_gram38 : Tree 12 := .close 20 0x80a4a094a082a472a2814281a490849042a7a2749083a182a082a472a28142814081849082308130
private theorem box27704_10_gram38_checked : box27704_10_gram38.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box27704_10_gram38_run (by decide +kernel)

def box27704_10_gram36 : Tree 12 := .split 11 0xa490a082a283a381a1b5b132ba81b263b13282302130 0 8 (107021585650406) box27704_10_gram37 box27704_10_gram38
private theorem box27704_10_gram36_checked : box27704_10_gram36.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram34_right = true :=
  Tree.checkToFrom_split_eq box27704_10_gram36_run box27704_10_gram36_left_eq box27704_10_gram36_right_eq box27704_10_gram37_checked box27704_10_gram38_checked

def box27704_10_gram34 : Tree 12 := .split 7 0xb2634081b283a083908382308130 2 3 (72964231170354) box27704_10_gram35 box27704_10_gram36
private theorem box27704_10_gram34_checked : box27704_10_gram34.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box27704_10_gram34_run box27704_10_gram34_left_eq box27704_10_gram34_right_eq box27704_10_gram35_checked box27704_10_gram36_checked

def box27704_10_gram28 : Tree 12 := .split 0 0x0 0 8 (95818242043254) box27704_10_gram29 box27704_10_gram34
private theorem box27704_10_gram28_checked : box27704_10_gram28.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box27704_10_gram28_run box27704_10_gram28_left_eq box27704_10_gram28_right_eq box27704_10_gram29_checked box27704_10_gram34_checked

def box27704_10_gram18 : Tree 12 := .split 1 0xa083 2 3 (56778060401653) box27704_10_gram19 box27704_10_gram28
private theorem box27704_10_gram18_checked : box27704_10_gram18.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27704_10_gram18_run box27704_10_gram18_left_eq box27704_10_gram18_right_eq box27704_10_gram19_checked box27704_10_gram28_checked

def box27704_10_gram2 : Tree 12 := .split 0 0x0 0 8 (73411554828950) box27704_10_gram3 box27704_10_gram18
theorem box27704_10_gram2_checked : box27704_10_gram2.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27704_10_gram2_run box27704_10_gram2_left_eq box27704_10_gram2_right_eq box27704_10_gram3_checked box27704_10_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
