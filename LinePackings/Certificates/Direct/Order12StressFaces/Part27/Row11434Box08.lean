module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11434 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11434_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11434Pattern row11434Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11434_8_start : Option (Grid 12) := box11434_8_startRows.map Grid.ofRows
private theorem box11434_8_start_eq : (some (angleStart row11434Pattern row11434Cuts (206743370393976, 207112806300908))) = box11434_8_start := by decide +kernel

private def box11434_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_start.bind (run row11434Orientation.signs 8 0x21304031327086baa9b8b07260724371))).map Grid.toRows)
private def box11434_8_gram0_run0 : Option (Grid 12) := box11434_8_gram0_run0Rows.map Grid.ofRows
private theorem box11434_8_gram0_run0_eq : (box11434_8_start.bind (run row11434Orientation.signs 8 0x21304031327086baa9b8b07260724371)) = box11434_8_gram0_run0 := by decide +kernel

private theorem box11434_8_gram0_run : box11434_8_start.bind (run row11434Orientation.signs 8 0x21304031327086baa9b8b07260724371) = box11434_8_gram0_run0 :=
  box11434_8_gram0_run0_eq

private def box11434_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram0_run0 0 0 5 6 (114357906632088) false).map Grid.toRows)
private def box11434_8_gram0_left : Option (Grid 12) := box11434_8_gram0_leftRows.map Grid.ofRows
private theorem box11434_8_gram0_left_eq : splitChild? row11434Orientation.signs box11434_8_gram0_run0 0 0 5 6 (114357906632088) false = box11434_8_gram0_left := by decide +kernel

private def box11434_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram0_run0 0 0 5 6 (114357906632088) true).map Grid.toRows)
private def box11434_8_gram0_right : Option (Grid 12) := box11434_8_gram0_rightRows.map Grid.ofRows
private theorem box11434_8_gram0_right_eq : splitChild? row11434Orientation.signs box11434_8_gram0_run0 0 0 5 6 (114357906632088) true = box11434_8_gram0_right := by decide +kernel

private def box11434_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265))).map Grid.toRows)
private def box11434_8_gram1_run0 : Option (Grid 12) := box11434_8_gram1_run0Rows.map Grid.ofRows
private theorem box11434_8_gram1_run0_eq : (box11434_8_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265)) = box11434_8_gram1_run0 := by decide +kernel

private theorem box11434_8_gram1_run : box11434_8_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265) = box11434_8_gram1_run0 :=
  box11434_8_gram1_run0_eq

private def box11434_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram1_run0 0 0 5 9 (101860706032020) false).map Grid.toRows)
private def box11434_8_gram1_left : Option (Grid 12) := box11434_8_gram1_leftRows.map Grid.ofRows
private theorem box11434_8_gram1_left_eq : splitChild? row11434Orientation.signs box11434_8_gram1_run0 0 0 5 9 (101860706032020) false = box11434_8_gram1_left := by decide +kernel

private def box11434_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram1_run0 0 0 5 9 (101860706032020) true).map Grid.toRows)
private def box11434_8_gram1_right : Option (Grid 12) := box11434_8_gram1_rightRows.map Grid.ofRows
private theorem box11434_8_gram1_right_eq : splitChild? row11434Orientation.signs box11434_8_gram1_run0 0 0 5 9 (101860706032020) true = box11434_8_gram1_right := by decide +kernel

private theorem box11434_8_gram2_run : box11434_8_gram1_left.bind (run row11434Orientation.signs 0 0x0) = box11434_8_gram1_left :=
  run_from_zero row11434Orientation.signs 0 box11434_8_gram1_left

private def box11434_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram1_left 0 0 5 6 (68294470515090) false).map Grid.toRows)
private def box11434_8_gram2_left : Option (Grid 12) := box11434_8_gram2_leftRows.map Grid.ofRows
private theorem box11434_8_gram2_left_eq : splitChild? row11434Orientation.signs box11434_8_gram1_left 0 0 5 6 (68294470515090) false = box11434_8_gram2_left := by decide +kernel

private def box11434_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram1_left 0 0 5 6 (68294470515090) true).map Grid.toRows)
private def box11434_8_gram2_right : Option (Grid 12) := box11434_8_gram2_rightRows.map Grid.ofRows
private theorem box11434_8_gram2_right_eq : splitChild? row11434Orientation.signs box11434_8_gram1_left 0 0 5 6 (68294470515090) true = box11434_8_gram2_right := by decide +kernel

private def box11434_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram2_left.bind (run row11434Orientation.signs 32 0x52a885a682a6859686a28652823185a021303210218385928172a06260525042873232414031402121304320426565a2324140312130432082bab276a265426576a265a23241403121304320a0b8a265426565a2a06232414031432042a6a265))).map Grid.toRows)
private def box11434_8_gram3_run0 : Option (Grid 12) := box11434_8_gram3_run0Rows.map Grid.ofRows
private theorem box11434_8_gram3_run0_eq : (box11434_8_gram2_left.bind (run row11434Orientation.signs 32 0x52a885a682a6859686a28652823185a021303210218385928172a06260525042873232414031402121304320426565a2324140312130432082bab276a265426576a265a23241403121304320a0b8a265426565a2a06232414031432042a6a265)) = box11434_8_gram3_run0 := by decide +kernel

private def box11434_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram3_run0.bind (run row11434Orientation.signs 16 0x52a885a682a6859686a28652823185a021303210218385928172a06260525042))).map Grid.toRows)
private def box11434_8_gram3_run32 : Option (Grid 12) := box11434_8_gram3_run32Rows.map Grid.ofRows
private theorem box11434_8_gram3_run32_eq : (box11434_8_gram3_run0.bind (run row11434Orientation.signs 16 0x52a885a682a6859686a28652823185a021303210218385928172a06260525042)) = box11434_8_gram3_run32 := by decide +kernel

private theorem box11434_8_gram3_run : box11434_8_gram2_left.bind (run row11434Orientation.signs 48 0x52a885a682a6859686a28652823185a021303210218385928172a06260525042873232414031402121304320426565a2324140312130432082bab276a265426576a265a23241403121304320a0b8a265426565a2a06232414031432042a6a265) = box11434_8_gram3_run32 :=
  run_from_eq row11434Orientation.signs 32 16 0x52a885a682a6859686a28652823185a021303210218385928172a06260525042873232414031402121304320426565a2324140312130432082bab276a265426576a265a23241403121304320a0b8a265426565a2a06232414031432042a6a265 box11434_8_gram3_run0_eq (box11434_8_gram3_run32_eq)

def box11434_8_gram3 : Tree 12 := .close 48 0x52a885a682a6859686a28652823185a021303210218385928172a06260525042873232414031402121304320426565a2324140312130432082bab276a265426576a265a23241403121304320a0b8a265426565a2a06232414031432042a6a265
private theorem box11434_8_gram3_checked : box11434_8_gram3.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box11434_8_gram3_run (by decide +kernel)

private def box11434_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram2_right.bind (run row11434Orientation.signs 2 0xb2767654))).map Grid.toRows)
private def box11434_8_gram4_run0 : Option (Grid 12) := box11434_8_gram4_run0Rows.map Grid.ofRows
private theorem box11434_8_gram4_run0_eq : (box11434_8_gram2_right.bind (run row11434Orientation.signs 2 0xb2767654)) = box11434_8_gram4_run0 := by decide +kernel

private theorem box11434_8_gram4_run : box11434_8_gram2_right.bind (run row11434Orientation.signs 2 0xb2767654) = box11434_8_gram4_run0 :=
  box11434_8_gram4_run0_eq

private def box11434_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram4_run0 0 0 5 9 (62045870215056) false).map Grid.toRows)
private def box11434_8_gram4_left : Option (Grid 12) := box11434_8_gram4_leftRows.map Grid.ofRows
private theorem box11434_8_gram4_left_eq : splitChild? row11434Orientation.signs box11434_8_gram4_run0 0 0 5 9 (62045870215056) false = box11434_8_gram4_left := by decide +kernel

private def box11434_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram4_run0 0 0 5 9 (62045870215056) true).map Grid.toRows)
private def box11434_8_gram4_right : Option (Grid 12) := box11434_8_gram4_rightRows.map Grid.ofRows
private theorem box11434_8_gram4_right_eq : splitChild? row11434Orientation.signs box11434_8_gram4_run0 0 0 5 9 (62045870215056) true = box11434_8_gram4_right := by decide +kernel

private theorem box11434_8_gram5_run : box11434_8_gram4_left.bind (run row11434Orientation.signs 0 0x0) = box11434_8_gram4_left :=
  run_from_zero row11434Orientation.signs 0 box11434_8_gram4_left

private def box11434_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram4_left 0 0 5 6 (91326188573589) false).map Grid.toRows)
private def box11434_8_gram5_left : Option (Grid 12) := box11434_8_gram5_leftRows.map Grid.ofRows
private theorem box11434_8_gram5_left_eq : splitChild? row11434Orientation.signs box11434_8_gram4_left 0 0 5 6 (91326188573589) false = box11434_8_gram5_left := by decide +kernel

private def box11434_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram4_left 0 0 5 6 (91326188573589) true).map Grid.toRows)
private def box11434_8_gram5_right : Option (Grid 12) := box11434_8_gram5_rightRows.map Grid.ofRows
private theorem box11434_8_gram5_right_eq : splitChild? row11434Orientation.signs box11434_8_gram4_left 0 0 5 6 (91326188573589) true = box11434_8_gram5_right := by decide +kernel

private def box11434_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram5_left.bind (run row11434Orientation.signs 29 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432042654031432082ba42a6a265))).map Grid.toRows)
private def box11434_8_gram6_run0 : Option (Grid 12) := box11434_8_gram6_run0Rows.map Grid.ofRows
private theorem box11434_8_gram6_run0_eq : (box11434_8_gram5_left.bind (run row11434Orientation.signs 29 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432042654031432082ba42a6a265)) = box11434_8_gram6_run0 := by decide +kernel

private theorem box11434_8_gram6_run : box11434_8_gram5_left.bind (run row11434Orientation.signs 29 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432042654031432082ba42a6a265) = box11434_8_gram6_run0 :=
  box11434_8_gram6_run0_eq

private def box11434_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram6_run0 0 0 5 9 (42138452306574) false).map Grid.toRows)
private def box11434_8_gram6_left : Option (Grid 12) := box11434_8_gram6_leftRows.map Grid.ofRows
private theorem box11434_8_gram6_left_eq : splitChild? row11434Orientation.signs box11434_8_gram6_run0 0 0 5 9 (42138452306574) false = box11434_8_gram6_left := by decide +kernel

private def box11434_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram6_run0 0 0 5 9 (42138452306574) true).map Grid.toRows)
private def box11434_8_gram6_right : Option (Grid 12) := box11434_8_gram6_rightRows.map Grid.ofRows
private theorem box11434_8_gram6_right_eq : splitChild? row11434Orientation.signs box11434_8_gram6_run0 0 0 5 9 (42138452306574) true = box11434_8_gram6_right := by decide +kernel

private def box11434_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram6_left.bind (run row11434Orientation.signs 32 0x83212130321082baa298b28686a586952183859281328231213081203210218381723241823121402130432082bab2958172324182312130ba96b596a9658172a952))).map Grid.toRows)
private def box11434_8_gram7_run0 : Option (Grid 12) := box11434_8_gram7_run0Rows.map Grid.ofRows
private theorem box11434_8_gram7_run0_eq : (box11434_8_gram6_left.bind (run row11434Orientation.signs 32 0x83212130321082baa298b28686a586952183859281328231213081203210218381723241823121402130432082bab2958172324182312130ba96b596a9658172a952)) = box11434_8_gram7_run0 := by decide +kernel

private def box11434_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram7_run0.bind (run row11434Orientation.signs 1 0x8321))).map Grid.toRows)
private def box11434_8_gram7_run32 : Option (Grid 12) := box11434_8_gram7_run32Rows.map Grid.ofRows
private theorem box11434_8_gram7_run32_eq : (box11434_8_gram7_run0.bind (run row11434Orientation.signs 1 0x8321)) = box11434_8_gram7_run32 := by decide +kernel

private theorem box11434_8_gram7_run : box11434_8_gram6_left.bind (run row11434Orientation.signs 33 0x83212130321082baa298b28686a586952183859281328231213081203210218381723241823121402130432082bab2958172324182312130ba96b596a9658172a952) = box11434_8_gram7_run32 :=
  run_from_eq row11434Orientation.signs 32 1 0x83212130321082baa298b28686a586952183859281328231213081203210218381723241823121402130432082bab2958172324182312130ba96b596a9658172a952 box11434_8_gram7_run0_eq (box11434_8_gram7_run32_eq)

def box11434_8_gram7 : Tree 12 := .close 33 0x83212130321082baa298b28686a586952183859281328231213081203210218381723241823121402130432082bab2958172324182312130ba96b596a9658172a952
private theorem box11434_8_gram7_checked : box11434_8_gram7.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box11434_8_gram7_run (by decide +kernel)

private def box11434_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram6_right.bind (run row11434Orientation.signs 32 0x92a882a686a5869585928231213032102183817287323241823121304320321082bab29542952183817232418231403121402130432082ba92a6ba96b5964295a96592658172a95232414031402121304320))).map Grid.toRows)
private def box11434_8_gram8_run0 : Option (Grid 12) := box11434_8_gram8_run0Rows.map Grid.ofRows
private theorem box11434_8_gram8_run0_eq : (box11434_8_gram6_right.bind (run row11434Orientation.signs 32 0x92a882a686a5869585928231213032102183817287323241823121304320321082bab29542952183817232418231403121402130432082ba92a6ba96b5964295a96592658172a95232414031402121304320)) = box11434_8_gram8_run0 := by decide +kernel

private def box11434_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram8_run0.bind (run row11434Orientation.signs 9 0x92a882a686a5869585928231213032102183))).map Grid.toRows)
private def box11434_8_gram8_run32 : Option (Grid 12) := box11434_8_gram8_run32Rows.map Grid.ofRows
private theorem box11434_8_gram8_run32_eq : (box11434_8_gram8_run0.bind (run row11434Orientation.signs 9 0x92a882a686a5869585928231213032102183)) = box11434_8_gram8_run32 := by decide +kernel

private theorem box11434_8_gram8_run : box11434_8_gram6_right.bind (run row11434Orientation.signs 41 0x92a882a686a5869585928231213032102183817287323241823121304320321082bab29542952183817232418231403121402130432082ba92a6ba96b5964295a96592658172a95232414031402121304320) = box11434_8_gram8_run32 :=
  run_from_eq row11434Orientation.signs 32 9 0x92a882a686a5869585928231213032102183817287323241823121304320321082bab29542952183817232418231403121402130432082ba92a6ba96b5964295a96592658172a95232414031402121304320 box11434_8_gram8_run0_eq (box11434_8_gram8_run32_eq)

def box11434_8_gram8 : Tree 12 := .close 41 0x92a882a686a5869585928231213032102183817287323241823121304320321082bab29542952183817232418231403121402130432082ba92a6ba96b5964295a96592658172a95232414031402121304320
private theorem box11434_8_gram8_checked : box11434_8_gram8.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box11434_8_gram8_run (by decide +kernel)

def box11434_8_gram6 : Tree 12 := .split 29 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432042654031432082ba42a6a265 5 9 (42138452306574) box11434_8_gram7 box11434_8_gram8
private theorem box11434_8_gram6_checked : box11434_8_gram6.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box11434_8_gram6_run box11434_8_gram6_left_eq box11434_8_gram6_right_eq box11434_8_gram7_checked box11434_8_gram8_checked

private def box11434_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram5_right.bind (run row11434Orientation.signs 2 0x42a6a265))).map Grid.toRows)
private def box11434_8_gram9_run0 : Option (Grid 12) := box11434_8_gram9_run0Rows.map Grid.ofRows
private theorem box11434_8_gram9_run0_eq : (box11434_8_gram5_right.bind (run row11434Orientation.signs 2 0x42a6a265)) = box11434_8_gram9_run0 := by decide +kernel

private theorem box11434_8_gram9_run : box11434_8_gram5_right.bind (run row11434Orientation.signs 2 0x42a6a265) = box11434_8_gram9_run0 :=
  box11434_8_gram9_run0_eq

private def box11434_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram9_run0 0 0 5 9 (42138452306574) false).map Grid.toRows)
private def box11434_8_gram9_left : Option (Grid 12) := box11434_8_gram9_leftRows.map Grid.ofRows
private theorem box11434_8_gram9_left_eq : splitChild? row11434Orientation.signs box11434_8_gram9_run0 0 0 5 9 (42138452306574) false = box11434_8_gram9_left := by decide +kernel

private def box11434_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram9_run0 0 0 5 9 (42138452306574) true).map Grid.toRows)
private def box11434_8_gram9_right : Option (Grid 12) := box11434_8_gram9_rightRows.map Grid.ofRows
private theorem box11434_8_gram9_right_eq : splitChild? row11434Orientation.signs box11434_8_gram9_run0 0 0 5 9 (42138452306574) true = box11434_8_gram9_right := by decide +kernel

private def box11434_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram9_left.bind (run row11434Orientation.signs 3 0x92a6a95282ba))).map Grid.toRows)
private def box11434_8_gram10_run0 : Option (Grid 12) := box11434_8_gram10_run0Rows.map Grid.ofRows
private theorem box11434_8_gram10_run0_eq : (box11434_8_gram9_left.bind (run row11434Orientation.signs 3 0x92a6a95282ba)) = box11434_8_gram10_run0 := by decide +kernel

private theorem box11434_8_gram10_run : box11434_8_gram9_left.bind (run row11434Orientation.signs 3 0x92a6a95282ba) = box11434_8_gram10_run0 :=
  box11434_8_gram10_run0_eq

private def box11434_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram10_run0 0 0 5 6 (102842047602838) false).map Grid.toRows)
private def box11434_8_gram10_left : Option (Grid 12) := box11434_8_gram10_leftRows.map Grid.ofRows
private theorem box11434_8_gram10_left_eq : splitChild? row11434Orientation.signs box11434_8_gram10_run0 0 0 5 6 (102842047602838) false = box11434_8_gram10_left := by decide +kernel

private def box11434_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram10_run0 0 0 5 6 (102842047602838) true).map Grid.toRows)
private def box11434_8_gram10_right : Option (Grid 12) := box11434_8_gram10_rightRows.map Grid.ofRows
private theorem box11434_8_gram10_right_eq : splitChild? row11434Orientation.signs box11434_8_gram10_run0 0 0 5 6 (102842047602838) true = box11434_8_gram10_right := by decide +kernel

private def box11434_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram10_left.bind (run row11434Orientation.signs 13 0x823121303210218381723241432082bab2a6ba96a965a2654265))).map Grid.toRows)
private def box11434_8_gram11_run0 : Option (Grid 12) := box11434_8_gram11_run0Rows.map Grid.ofRows
private theorem box11434_8_gram11_run0_eq : (box11434_8_gram10_left.bind (run row11434Orientation.signs 13 0x823121303210218381723241432082bab2a6ba96a965a2654265)) = box11434_8_gram11_run0 := by decide +kernel

private theorem box11434_8_gram11_run : box11434_8_gram10_left.bind (run row11434Orientation.signs 13 0x823121303210218381723241432082bab2a6ba96a965a2654265) = box11434_8_gram11_run0 :=
  box11434_8_gram11_run0_eq

def box11434_8_gram11 : Tree 12 := .close 13 0x823121303210218381723241432082bab2a6ba96a965a2654265
private theorem box11434_8_gram11_checked : box11434_8_gram11.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box11434_8_gram11_run (by decide +kernel)

private def box11434_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram10_right.bind (run row11434Orientation.signs 14 0x823121303210218381723241432082bab2a6ba96a965a26542658792))).map Grid.toRows)
private def box11434_8_gram12_run0 : Option (Grid 12) := box11434_8_gram12_run0Rows.map Grid.ofRows
private theorem box11434_8_gram12_run0_eq : (box11434_8_gram10_right.bind (run row11434Orientation.signs 14 0x823121303210218381723241432082bab2a6ba96a965a26542658792)) = box11434_8_gram12_run0 := by decide +kernel

private theorem box11434_8_gram12_run : box11434_8_gram10_right.bind (run row11434Orientation.signs 14 0x823121303210218381723241432082bab2a6ba96a965a26542658792) = box11434_8_gram12_run0 :=
  box11434_8_gram12_run0_eq

def box11434_8_gram12 : Tree 12 := .close 14 0x823121303210218381723241432082bab2a6ba96a965a26542658792
private theorem box11434_8_gram12_checked : box11434_8_gram12.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box11434_8_gram12_run (by decide +kernel)

def box11434_8_gram10 : Tree 12 := .split 3 0x92a6a95282ba 5 6 (102842047602838) box11434_8_gram11 box11434_8_gram12
private theorem box11434_8_gram10_checked : box11434_8_gram10.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box11434_8_gram10_run box11434_8_gram10_left_eq box11434_8_gram10_right_eq box11434_8_gram11_checked box11434_8_gram12_checked

private def box11434_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram9_right.bind (run row11434Orientation.signs 1 0xa952))).map Grid.toRows)
private def box11434_8_gram13_run0 : Option (Grid 12) := box11434_8_gram13_run0Rows.map Grid.ofRows
private theorem box11434_8_gram13_run0_eq : (box11434_8_gram9_right.bind (run row11434Orientation.signs 1 0xa952)) = box11434_8_gram13_run0 := by decide +kernel

private theorem box11434_8_gram13_run : box11434_8_gram9_right.bind (run row11434Orientation.signs 1 0xa952) = box11434_8_gram13_run0 :=
  box11434_8_gram13_run0_eq

private def box11434_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram13_run0 0 0 5 6 (102842047602838) false).map Grid.toRows)
private def box11434_8_gram13_left : Option (Grid 12) := box11434_8_gram13_leftRows.map Grid.ofRows
private theorem box11434_8_gram13_left_eq : splitChild? row11434Orientation.signs box11434_8_gram13_run0 0 0 5 6 (102842047602838) false = box11434_8_gram13_left := by decide +kernel

private def box11434_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram13_run0 0 0 5 6 (102842047602838) true).map Grid.toRows)
private def box11434_8_gram13_right : Option (Grid 12) := box11434_8_gram13_rightRows.map Grid.ofRows
private theorem box11434_8_gram13_right_eq : splitChild? row11434Orientation.signs box11434_8_gram13_run0 0 0 5 6 (102842047602838) true = box11434_8_gram13_right := by decide +kernel

private def box11434_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram13_left.bind (run row11434Orientation.signs 22 0x31202183817232412130432082bab295429532414031432092a6ba96b5964295a965a2659265426540314320))).map Grid.toRows)
private def box11434_8_gram14_run0 : Option (Grid 12) := box11434_8_gram14_run0Rows.map Grid.ofRows
private theorem box11434_8_gram14_run0_eq : (box11434_8_gram13_left.bind (run row11434Orientation.signs 22 0x31202183817232412130432082bab295429532414031432092a6ba96b5964295a965a2659265426540314320)) = box11434_8_gram14_run0 := by decide +kernel

private theorem box11434_8_gram14_run : box11434_8_gram13_left.bind (run row11434Orientation.signs 22 0x31202183817232412130432082bab295429532414031432092a6ba96b5964295a965a2659265426540314320) = box11434_8_gram14_run0 :=
  box11434_8_gram14_run0_eq

def box11434_8_gram14 : Tree 12 := .close 22 0x31202183817232412130432082bab295429532414031432092a6ba96b5964295a965a2659265426540314320
private theorem box11434_8_gram14_checked : box11434_8_gram14.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box11434_8_gram14_run (by decide +kernel)

private def box11434_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram13_right.bind (run row11434Orientation.signs 18 0x823121303210218381723241432082baba96b2764295a965a26592654265765440314320))).map Grid.toRows)
private def box11434_8_gram15_run0 : Option (Grid 12) := box11434_8_gram15_run0Rows.map Grid.ofRows
private theorem box11434_8_gram15_run0_eq : (box11434_8_gram13_right.bind (run row11434Orientation.signs 18 0x823121303210218381723241432082baba96b2764295a965a26592654265765440314320)) = box11434_8_gram15_run0 := by decide +kernel

private theorem box11434_8_gram15_run : box11434_8_gram13_right.bind (run row11434Orientation.signs 18 0x823121303210218381723241432082baba96b2764295a965a26592654265765440314320) = box11434_8_gram15_run0 :=
  box11434_8_gram15_run0_eq

def box11434_8_gram15 : Tree 12 := .close 18 0x823121303210218381723241432082baba96b2764295a965a26592654265765440314320
private theorem box11434_8_gram15_checked : box11434_8_gram15.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box11434_8_gram15_run (by decide +kernel)

def box11434_8_gram13 : Tree 12 := .split 1 0xa952 5 6 (102842047602838) box11434_8_gram14 box11434_8_gram15
private theorem box11434_8_gram13_checked : box11434_8_gram13.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box11434_8_gram13_run box11434_8_gram13_left_eq box11434_8_gram13_right_eq box11434_8_gram14_checked box11434_8_gram15_checked

def box11434_8_gram9 : Tree 12 := .split 2 0x42a6a265 5 9 (42138452306574) box11434_8_gram10 box11434_8_gram13
private theorem box11434_8_gram9_checked : box11434_8_gram9.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box11434_8_gram9_run box11434_8_gram9_left_eq box11434_8_gram9_right_eq box11434_8_gram10_checked box11434_8_gram13_checked

def box11434_8_gram5 : Tree 12 := .split 0 0x0 5 6 (91326188573589) box11434_8_gram6 box11434_8_gram9
private theorem box11434_8_gram5_checked : box11434_8_gram5.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box11434_8_gram5_run box11434_8_gram5_left_eq box11434_8_gram5_right_eq box11434_8_gram6_checked box11434_8_gram9_checked

private theorem box11434_8_gram16_run : box11434_8_gram4_right.bind (run row11434Orientation.signs 0 0x0) = box11434_8_gram4_right :=
  run_from_zero row11434Orientation.signs 0 box11434_8_gram4_right

private def box11434_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram4_right 0 0 5 6 (91326188573589) false).map Grid.toRows)
private def box11434_8_gram16_left : Option (Grid 12) := box11434_8_gram16_leftRows.map Grid.ofRows
private theorem box11434_8_gram16_left_eq : splitChild? row11434Orientation.signs box11434_8_gram4_right 0 0 5 6 (91326188573589) false = box11434_8_gram16_left := by decide +kernel

private def box11434_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram4_right 0 0 5 6 (91326188573589) true).map Grid.toRows)
private def box11434_8_gram16_right : Option (Grid 12) := box11434_8_gram16_rightRows.map Grid.ofRows
private theorem box11434_8_gram16_right_eq : splitChild? row11434Orientation.signs box11434_8_gram4_right 0 0 5 6 (91326188573589) true = box11434_8_gram16_right := by decide +kernel

private def box11434_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram16_left.bind (run row11434Orientation.signs 32 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432042654031432082ba42a6a265))).map Grid.toRows)
private def box11434_8_gram17_run0 : Option (Grid 12) := box11434_8_gram17_run0Rows.map Grid.ofRows
private theorem box11434_8_gram17_run0_eq : (box11434_8_gram16_left.bind (run row11434Orientation.signs 32 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432042654031432082ba42a6a265)) = box11434_8_gram17_run0 := by decide +kernel

private def box11434_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram17_run0.bind (run row11434Orientation.signs 9 0x324140312130432032414031213043203241))).map Grid.toRows)
private def box11434_8_gram17_run32 : Option (Grid 12) := box11434_8_gram17_run32Rows.map Grid.ofRows
private theorem box11434_8_gram17_run32_eq : (box11434_8_gram17_run0.bind (run row11434Orientation.signs 9 0x324140312130432032414031213043203241)) = box11434_8_gram17_run32 := by decide +kernel

private theorem box11434_8_gram17_run : box11434_8_gram16_left.bind (run row11434Orientation.signs 41 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432042654031432082ba42a6a265) = box11434_8_gram17_run32 :=
  run_from_eq row11434Orientation.signs 32 9 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432042654031432082ba42a6a265 box11434_8_gram17_run0_eq (box11434_8_gram17_run32_eq)

private def box11434_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram17_run32 0 0 5 9 (81953288123538) false).map Grid.toRows)
private def box11434_8_gram17_left : Option (Grid 12) := box11434_8_gram17_leftRows.map Grid.ofRows
private theorem box11434_8_gram17_left_eq : splitChild? row11434Orientation.signs box11434_8_gram17_run32 0 0 5 9 (81953288123538) false = box11434_8_gram17_left := by decide +kernel

private def box11434_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram17_run32 0 0 5 9 (81953288123538) true).map Grid.toRows)
private def box11434_8_gram17_right : Option (Grid 12) := box11434_8_gram17_rightRows.map Grid.ofRows
private theorem box11434_8_gram17_right_eq : splitChild? row11434Orientation.signs box11434_8_gram17_run32 0 0 5 9 (81953288123538) true = box11434_8_gram17_right := by decide +kernel

private def box11434_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram17_left.bind (run row11434Orientation.signs 32 0x3182813282312130321082bab276765421832130321082bab276769574952183817287323241823121304320321082bab27697b57654218381723241823140312130432082bab596b276769574956495429592658172973232414031214021304320))).map Grid.toRows)
private def box11434_8_gram18_run0 : Option (Grid 12) := box11434_8_gram18_run0Rows.map Grid.ofRows
private theorem box11434_8_gram18_run0_eq : (box11434_8_gram17_left.bind (run row11434Orientation.signs 32 0x3182813282312130321082bab276765421832130321082bab276769574952183817287323241823121304320321082bab27697b57654218381723241823140312130432082bab596b276769574956495429592658172973232414031214021304320)) = box11434_8_gram18_run0 := by decide +kernel

private def box11434_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram18_run0.bind (run row11434Orientation.signs 17 0x3182813282312130321082bab276765421832130321082bab2767695749521838172))).map Grid.toRows)
private def box11434_8_gram18_run32 : Option (Grid 12) := box11434_8_gram18_run32Rows.map Grid.ofRows
private theorem box11434_8_gram18_run32_eq : (box11434_8_gram18_run0.bind (run row11434Orientation.signs 17 0x3182813282312130321082bab276765421832130321082bab2767695749521838172)) = box11434_8_gram18_run32 := by decide +kernel

private theorem box11434_8_gram18_run : box11434_8_gram17_left.bind (run row11434Orientation.signs 49 0x3182813282312130321082bab276765421832130321082bab276769574952183817287323241823121304320321082bab27697b57654218381723241823140312130432082bab596b276769574956495429592658172973232414031214021304320) = box11434_8_gram18_run32 :=
  run_from_eq row11434Orientation.signs 32 17 0x3182813282312130321082bab276765421832130321082bab276769574952183817287323241823121304320321082bab27697b57654218381723241823140312130432082bab596b276769574956495429592658172973232414031214021304320 box11434_8_gram18_run0_eq (box11434_8_gram18_run32_eq)

def box11434_8_gram18 : Tree 12 := .close 49 0x3182813282312130321082bab276765421832130321082bab276769574952183817287323241823121304320321082bab27697b57654218381723241823140312130432082bab596b276769574956495429592658172973232414031214021304320
private theorem box11434_8_gram18_checked : box11434_8_gram18.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box11434_8_gram18_run (by decide +kernel)

private def box11434_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram17_right.bind (run row11434Orientation.signs 32 0x83212130321082baa2b82183ba82813282312130321082bab2a8b27621837651823121303210519421836152913281328231213032105194218393828172873291323241823121402130432082bab27642658792937291728172324140212130432082ba76b9b2767695649597659732))).map Grid.toRows)
private def box11434_8_gram19_run0 : Option (Grid 12) := box11434_8_gram19_run0Rows.map Grid.ofRows
private theorem box11434_8_gram19_run0_eq : (box11434_8_gram17_right.bind (run row11434Orientation.signs 32 0x83212130321082baa2b82183ba82813282312130321082bab2a8b27621837651823121303210519421836152913281328231213032105194218393828172873291323241823121402130432082bab27642658792937291728172324140212130432082ba76b9b2767695649597659732)) = box11434_8_gram19_run0 := by decide +kernel

private def box11434_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram19_run0.bind (run row11434Orientation.signs 24 0x83212130321082baa2b82183ba82813282312130321082bab2a8b2762183765182312130321051942183615291328132))).map Grid.toRows)
private def box11434_8_gram19_run32 : Option (Grid 12) := box11434_8_gram19_run32Rows.map Grid.ofRows
private theorem box11434_8_gram19_run32_eq : (box11434_8_gram19_run0.bind (run row11434Orientation.signs 24 0x83212130321082baa2b82183ba82813282312130321082bab2a8b2762183765182312130321051942183615291328132)) = box11434_8_gram19_run32 := by decide +kernel

private theorem box11434_8_gram19_run : box11434_8_gram17_right.bind (run row11434Orientation.signs 56 0x83212130321082baa2b82183ba82813282312130321082bab2a8b27621837651823121303210519421836152913281328231213032105194218393828172873291323241823121402130432082bab27642658792937291728172324140212130432082ba76b9b2767695649597659732) = box11434_8_gram19_run32 :=
  run_from_eq row11434Orientation.signs 32 24 0x83212130321082baa2b82183ba82813282312130321082bab2a8b27621837651823121303210519421836152913281328231213032105194218393828172873291323241823121402130432082bab27642658792937291728172324140212130432082ba76b9b2767695649597659732 box11434_8_gram19_run0_eq (box11434_8_gram19_run32_eq)

def box11434_8_gram19 : Tree 12 := .close 56 0x83212130321082baa2b82183ba82813282312130321082bab2a8b27621837651823121303210519421836152913281328231213032105194218393828172873291323241823121402130432082bab27642658792937291728172324140212130432082ba76b9b2767695649597659732
private theorem box11434_8_gram19_checked : box11434_8_gram19.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box11434_8_gram19_run (by decide +kernel)

def box11434_8_gram17 : Tree 12 := .split 41 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432042654031432082ba42a6a265 5 9 (81953288123538) box11434_8_gram18 box11434_8_gram19
private theorem box11434_8_gram17_checked : box11434_8_gram17.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box11434_8_gram17_run box11434_8_gram17_left_eq box11434_8_gram17_right_eq box11434_8_gram18_checked box11434_8_gram19_checked

private def box11434_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram16_right.bind (run row11434Orientation.signs 3 0x42a69765a265))).map Grid.toRows)
private def box11434_8_gram20_run0 : Option (Grid 12) := box11434_8_gram20_run0Rows.map Grid.ofRows
private theorem box11434_8_gram20_run0_eq : (box11434_8_gram16_right.bind (run row11434Orientation.signs 3 0x42a69765a265)) = box11434_8_gram20_run0 := by decide +kernel

private theorem box11434_8_gram20_run : box11434_8_gram16_right.bind (run row11434Orientation.signs 3 0x42a69765a265) = box11434_8_gram20_run0 :=
  box11434_8_gram20_run0_eq

private def box11434_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram20_run0 0 0 5 9 (81953288123538) false).map Grid.toRows)
private def box11434_8_gram20_left : Option (Grid 12) := box11434_8_gram20_leftRows.map Grid.ofRows
private theorem box11434_8_gram20_left_eq : splitChild? row11434Orientation.signs box11434_8_gram20_run0 0 0 5 9 (81953288123538) false = box11434_8_gram20_left := by decide +kernel

private def box11434_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram20_run0 0 0 5 9 (81953288123538) true).map Grid.toRows)
private def box11434_8_gram20_right : Option (Grid 12) := box11434_8_gram20_rightRows.map Grid.ofRows
private theorem box11434_8_gram20_right_eq : splitChild? row11434Orientation.signs box11434_8_gram20_run0 0 0 5 9 (81953288123538) true = box11434_8_gram20_right := by decide +kernel

private def box11434_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram20_left.bind (run row11434Orientation.signs 5 0xb276879282ba76b98295))).map Grid.toRows)
private def box11434_8_gram21_run0 : Option (Grid 12) := box11434_8_gram21_run0Rows.map Grid.ofRows
private theorem box11434_8_gram21_run0_eq : (box11434_8_gram20_left.bind (run row11434Orientation.signs 5 0xb276879282ba76b98295)) = box11434_8_gram21_run0 := by decide +kernel

private theorem box11434_8_gram21_run : box11434_8_gram20_left.bind (run row11434Orientation.signs 5 0xb276879282ba76b98295) = box11434_8_gram21_run0 :=
  box11434_8_gram21_run0_eq

private def box11434_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram21_run0 0 0 5 6 (102842047602838) false).map Grid.toRows)
private def box11434_8_gram21_left : Option (Grid 12) := box11434_8_gram21_leftRows.map Grid.ofRows
private theorem box11434_8_gram21_left_eq : splitChild? row11434Orientation.signs box11434_8_gram21_run0 0 0 5 6 (102842047602838) false = box11434_8_gram21_left := by decide +kernel

private def box11434_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram21_run0 0 0 5 6 (102842047602838) true).map Grid.toRows)
private def box11434_8_gram21_right : Option (Grid 12) := box11434_8_gram21_rightRows.map Grid.ofRows
private theorem box11434_8_gram21_right_eq : splitChild? row11434Orientation.signs box11434_8_gram21_run0 0 0 5 6 (102842047602838) true = box11434_8_gram21_right := by decide +kernel

private def box11434_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram21_left.bind (run row11434Orientation.signs 18 0x31828132324182312130432032102183817232414031432082ba4295a265926540314320))).map Grid.toRows)
private def box11434_8_gram22_run0 : Option (Grid 12) := box11434_8_gram22_run0Rows.map Grid.ofRows
private theorem box11434_8_gram22_run0_eq : (box11434_8_gram21_left.bind (run row11434Orientation.signs 18 0x31828132324182312130432032102183817232414031432082ba4295a265926540314320)) = box11434_8_gram22_run0 := by decide +kernel

private theorem box11434_8_gram22_run : box11434_8_gram21_left.bind (run row11434Orientation.signs 18 0x31828132324182312130432032102183817232414031432082ba4295a265926540314320) = box11434_8_gram22_run0 :=
  box11434_8_gram22_run0_eq

def box11434_8_gram22 : Tree 12 := .close 18 0x31828132324182312130432032102183817232414031432082ba4295a265926540314320
private theorem box11434_8_gram22_checked : box11434_8_gram22.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box11434_8_gram22_run (by decide +kernel)

private def box11434_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram21_right.bind (run row11434Orientation.signs 10 0x823121303210218381723241432082baa2654265))).map Grid.toRows)
private def box11434_8_gram23_run0 : Option (Grid 12) := box11434_8_gram23_run0Rows.map Grid.ofRows
private theorem box11434_8_gram23_run0_eq : (box11434_8_gram21_right.bind (run row11434Orientation.signs 10 0x823121303210218381723241432082baa2654265)) = box11434_8_gram23_run0 := by decide +kernel

private theorem box11434_8_gram23_run : box11434_8_gram21_right.bind (run row11434Orientation.signs 10 0x823121303210218381723241432082baa2654265) = box11434_8_gram23_run0 :=
  box11434_8_gram23_run0_eq

def box11434_8_gram23 : Tree 12 := .close 10 0x823121303210218381723241432082baa2654265
private theorem box11434_8_gram23_checked : box11434_8_gram23.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box11434_8_gram23_run (by decide +kernel)

def box11434_8_gram21 : Tree 12 := .split 5 0xb276879282ba76b98295 5 6 (102842047602838) box11434_8_gram22 box11434_8_gram23
private theorem box11434_8_gram21_checked : box11434_8_gram21.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box11434_8_gram21_run box11434_8_gram21_left_eq box11434_8_gram21_right_eq box11434_8_gram22_checked box11434_8_gram23_checked

private def box11434_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram20_right.bind (run row11434Orientation.signs 24 0x8231213032102183324121304320321082ba2187b276879281724031432082ba76b997b6b27676958295429597658792))).map Grid.toRows)
private def box11434_8_gram24_run0 : Option (Grid 12) := box11434_8_gram24_run0Rows.map Grid.ofRows
private theorem box11434_8_gram24_run0_eq : (box11434_8_gram20_right.bind (run row11434Orientation.signs 24 0x8231213032102183324121304320321082ba2187b276879281724031432082ba76b997b6b27676958295429597658792)) = box11434_8_gram24_run0 := by decide +kernel

private theorem box11434_8_gram24_run : box11434_8_gram20_right.bind (run row11434Orientation.signs 24 0x8231213032102183324121304320321082ba2187b276879281724031432082ba76b997b6b27676958295429597658792) = box11434_8_gram24_run0 :=
  box11434_8_gram24_run0_eq

def box11434_8_gram24 : Tree 12 := .close 24 0x8231213032102183324121304320321082ba2187b276879281724031432082ba76b997b6b27676958295429597658792
private theorem box11434_8_gram24_checked : box11434_8_gram24.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box11434_8_gram24_run (by decide +kernel)

def box11434_8_gram20 : Tree 12 := .split 3 0x42a69765a265 5 9 (81953288123538) box11434_8_gram21 box11434_8_gram24
private theorem box11434_8_gram20_checked : box11434_8_gram20.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box11434_8_gram20_run box11434_8_gram20_left_eq box11434_8_gram20_right_eq box11434_8_gram21_checked box11434_8_gram24_checked

def box11434_8_gram16 : Tree 12 := .split 0 0x0 5 6 (91326188573589) box11434_8_gram17 box11434_8_gram20
private theorem box11434_8_gram16_checked : box11434_8_gram16.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box11434_8_gram16_run box11434_8_gram16_left_eq box11434_8_gram16_right_eq box11434_8_gram17_checked box11434_8_gram20_checked

def box11434_8_gram4 : Tree 12 := .split 2 0xb2767654 5 9 (62045870215056) box11434_8_gram5 box11434_8_gram16
private theorem box11434_8_gram4_checked : box11434_8_gram4.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box11434_8_gram4_run box11434_8_gram4_left_eq box11434_8_gram4_right_eq box11434_8_gram5_checked box11434_8_gram16_checked

def box11434_8_gram2 : Tree 12 := .split 0 0x0 5 6 (68294470515090) box11434_8_gram3 box11434_8_gram4
private theorem box11434_8_gram2_checked : box11434_8_gram2.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box11434_8_gram2_run box11434_8_gram2_left_eq box11434_8_gram2_right_eq box11434_8_gram3_checked box11434_8_gram4_checked

private def box11434_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram1_right.bind (run row11434Orientation.signs 1 0x5392))).map Grid.toRows)
private def box11434_8_gram25_run0 : Option (Grid 12) := box11434_8_gram25_run0Rows.map Grid.ofRows
private theorem box11434_8_gram25_run0_eq : (box11434_8_gram1_right.bind (run row11434Orientation.signs 1 0x5392)) = box11434_8_gram25_run0 := by decide +kernel

private theorem box11434_8_gram25_run : box11434_8_gram1_right.bind (run row11434Orientation.signs 1 0x5392) = box11434_8_gram25_run0 :=
  box11434_8_gram25_run0_eq

private def box11434_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram25_run0 0 0 5 6 (68294470515090) false).map Grid.toRows)
private def box11434_8_gram25_left : Option (Grid 12) := box11434_8_gram25_leftRows.map Grid.ofRows
private theorem box11434_8_gram25_left_eq : splitChild? row11434Orientation.signs box11434_8_gram25_run0 0 0 5 6 (68294470515090) false = box11434_8_gram25_left := by decide +kernel

private def box11434_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram25_run0 0 0 5 6 (68294470515090) true).map Grid.toRows)
private def box11434_8_gram25_right : Option (Grid 12) := box11434_8_gram25_rightRows.map Grid.ofRows
private theorem box11434_8_gram25_right_eq : splitChild? row11434Orientation.signs box11434_8_gram25_run0 0 0 5 6 (68294470515090) true = box11434_8_gram25_right := by decide +kernel

private def box11434_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram25_left.bind (run row11434Orientation.signs 32 0x318281323241823121304320321082baba96b276a965a2654265218365a2324140312130432082ba76b997b6ba96b276a9659765a265426595a265a281728732324140312130432076b99765a265426565a287929732324140312130432082bab2769765a265426565a232414031432042a6a265))).map Grid.toRows)
private def box11434_8_gram26_run0 : Option (Grid 12) := box11434_8_gram26_run0Rows.map Grid.ofRows
private theorem box11434_8_gram26_run0_eq : (box11434_8_gram25_left.bind (run row11434Orientation.signs 32 0x318281323241823121304320321082baba96b276a965a2654265218365a2324140312130432082ba76b997b6ba96b276a9659765a265426595a265a281728732324140312130432076b99765a265426565a287929732324140312130432082bab2769765a265426565a232414031432042a6a265)) = box11434_8_gram26_run0 := by decide +kernel

private def box11434_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram26_run0.bind (run row11434Orientation.signs 26 0x318281323241823121304320321082baba96b276a965a2654265218365a2324140312130432082ba76b997b6ba96b276a9659765))).map Grid.toRows)
private def box11434_8_gram26_run32 : Option (Grid 12) := box11434_8_gram26_run32Rows.map Grid.ofRows
private theorem box11434_8_gram26_run32_eq : (box11434_8_gram26_run0.bind (run row11434Orientation.signs 26 0x318281323241823121304320321082baba96b276a965a2654265218365a2324140312130432082ba76b997b6ba96b276a9659765)) = box11434_8_gram26_run32 := by decide +kernel

private theorem box11434_8_gram26_run : box11434_8_gram25_left.bind (run row11434Orientation.signs 58 0x318281323241823121304320321082baba96b276a965a2654265218365a2324140312130432082ba76b997b6ba96b276a9659765a265426595a265a281728732324140312130432076b99765a265426565a287929732324140312130432082bab2769765a265426565a232414031432042a6a265) = box11434_8_gram26_run32 :=
  run_from_eq row11434Orientation.signs 32 26 0x318281323241823121304320321082baba96b276a965a2654265218365a2324140312130432082ba76b997b6ba96b276a9659765a265426595a265a281728732324140312130432076b99765a265426565a287929732324140312130432082bab2769765a265426565a232414031432042a6a265 box11434_8_gram26_run0_eq (box11434_8_gram26_run32_eq)

def box11434_8_gram26 : Tree 12 := .close 58 0x318281323241823121304320321082baba96b276a965a2654265218365a2324140312130432082ba76b997b6ba96b276a9659765a265426595a265a281728732324140312130432076b99765a265426565a287929732324140312130432082bab2769765a265426565a232414031432042a6a265
private theorem box11434_8_gram26_checked : box11434_8_gram26.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box11434_8_gram26_run (by decide +kernel)

private def box11434_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram25_right.bind (run row11434Orientation.signs 11 0x82ba97b6b2768295879276b997b676b997b676b99765))).map Grid.toRows)
private def box11434_8_gram27_run0 : Option (Grid 12) := box11434_8_gram27_run0Rows.map Grid.ofRows
private theorem box11434_8_gram27_run0_eq : (box11434_8_gram25_right.bind (run row11434Orientation.signs 11 0x82ba97b6b2768295879276b997b676b997b676b99765)) = box11434_8_gram27_run0 := by decide +kernel

private theorem box11434_8_gram27_run : box11434_8_gram25_right.bind (run row11434Orientation.signs 11 0x82ba97b6b2768295879276b997b676b997b676b99765) = box11434_8_gram27_run0 :=
  box11434_8_gram27_run0_eq

private def box11434_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram27_run0 0 0 5 9 (131702363304886) false).map Grid.toRows)
private def box11434_8_gram27_left : Option (Grid 12) := box11434_8_gram27_leftRows.map Grid.ofRows
private theorem box11434_8_gram27_left_eq : splitChild? row11434Orientation.signs box11434_8_gram27_run0 0 0 5 9 (131702363304886) false = box11434_8_gram27_left := by decide +kernel

private def box11434_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram27_run0 0 0 5 9 (131702363304886) true).map Grid.toRows)
private def box11434_8_gram27_right : Option (Grid 12) := box11434_8_gram27_rightRows.map Grid.ofRows
private theorem box11434_8_gram27_right_eq : splitChild? row11434Orientation.signs box11434_8_gram27_run0 0 0 5 9 (131702363304886) true = box11434_8_gram27_right := by decide +kernel

private def box11434_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram27_left.bind (run row11434Orientation.signs 12 0x97b676b997b64031432076b997b6427576b997b676b97495))).map Grid.toRows)
private def box11434_8_gram28_run0 : Option (Grid 12) := box11434_8_gram28_run0Rows.map Grid.ofRows
private theorem box11434_8_gram28_run0_eq : (box11434_8_gram27_left.bind (run row11434Orientation.signs 12 0x97b676b997b64031432076b997b6427576b997b676b97495)) = box11434_8_gram28_run0 := by decide +kernel

private theorem box11434_8_gram28_run : box11434_8_gram27_left.bind (run row11434Orientation.signs 12 0x97b676b997b64031432076b997b6427576b997b676b97495) = box11434_8_gram28_run0 :=
  box11434_8_gram28_run0_eq

private def box11434_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram28_run0 0 0 5 6 (91326188573589) false).map Grid.toRows)
private def box11434_8_gram28_left : Option (Grid 12) := box11434_8_gram28_leftRows.map Grid.ofRows
private theorem box11434_8_gram28_left_eq : splitChild? row11434Orientation.signs box11434_8_gram28_run0 0 0 5 6 (91326188573589) false = box11434_8_gram28_left := by decide +kernel

private def box11434_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram28_run0 0 0 5 6 (91326188573589) true).map Grid.toRows)
private def box11434_8_gram28_right : Option (Grid 12) := box11434_8_gram28_rightRows.map Grid.ofRows
private theorem box11434_8_gram28_right_eq : splitChild? row11434Orientation.signs box11434_8_gram28_run0 0 0 5 6 (91326188573589) true = box11434_8_gram28_right := by decide +kernel

private def box11434_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram28_left.bind (run row11434Orientation.signs 32 0xa852853182312130321053945194915451832183859293828132823121303210917553945194218393823241213043203210917551942183324140312130432082ba97b6b2769175519481729132324140312130432076b997b6324140312130432076b997b642658792937232414031432076b942a69765a26540314320))).map Grid.toRows)
private def box11434_8_gram29_run0 : Option (Grid 12) := box11434_8_gram29_run0Rows.map Grid.ofRows
private theorem box11434_8_gram29_run0_eq : (box11434_8_gram28_left.bind (run row11434Orientation.signs 32 0xa852853182312130321053945194915451832183859293828132823121303210917553945194218393823241213043203210917551942183324140312130432082ba97b6b2769175519481729132324140312130432076b997b6324140312130432076b997b642658792937232414031432076b942a69765a26540314320)) = box11434_8_gram29_run0 := by decide +kernel

private def box11434_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram29_run0.bind (run row11434Orientation.signs 31 0xa852853182312130321053945194915451832183859293828132823121303210917553945194218393823241213043203210917551942183324140312130))).map Grid.toRows)
private def box11434_8_gram29_run32 : Option (Grid 12) := box11434_8_gram29_run32Rows.map Grid.ofRows
private theorem box11434_8_gram29_run32_eq : (box11434_8_gram29_run0.bind (run row11434Orientation.signs 31 0xa852853182312130321053945194915451832183859293828132823121303210917553945194218393823241213043203210917551942183324140312130)) = box11434_8_gram29_run32 := by decide +kernel

private theorem box11434_8_gram29_run : box11434_8_gram28_left.bind (run row11434Orientation.signs 63 0xa852853182312130321053945194915451832183859293828132823121303210917553945194218393823241213043203210917551942183324140312130432082ba97b6b2769175519481729132324140312130432076b997b6324140312130432076b997b642658792937232414031432076b942a69765a26540314320) = box11434_8_gram29_run32 :=
  run_from_eq row11434Orientation.signs 32 31 0xa852853182312130321053945194915451832183859293828132823121303210917553945194218393823241213043203210917551942183324140312130432082ba97b6b2769175519481729132324140312130432076b997b6324140312130432076b997b642658792937232414031432076b942a69765a26540314320 box11434_8_gram29_run0_eq (box11434_8_gram29_run32_eq)

def box11434_8_gram29 : Tree 12 := .close 63 0xa852853182312130321053945194915451832183859293828132823121303210917553945194218393823241213043203210917551942183324140312130432082ba97b6b2769175519481729132324140312130432076b997b6324140312130432076b997b642658792937232414031432076b942a69765a26540314320
private theorem box11434_8_gram29_checked : box11434_8_gram29.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box11434_8_gram29_run (by decide +kernel)

private def box11434_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram28_right.bind (run row11434Orientation.signs 4 0x96b797b676959765))).map Grid.toRows)
private def box11434_8_gram30_run0 : Option (Grid 12) := box11434_8_gram30_run0Rows.map Grid.ofRows
private theorem box11434_8_gram30_run0_eq : (box11434_8_gram28_right.bind (run row11434Orientation.signs 4 0x96b797b676959765)) = box11434_8_gram30_run0 := by decide +kernel

private theorem box11434_8_gram30_run : box11434_8_gram28_right.bind (run row11434Orientation.signs 4 0x96b797b676959765) = box11434_8_gram30_run0 :=
  box11434_8_gram30_run0_eq

def box11434_8_gram30 : Tree 12 := .close 4 0x96b797b676959765
private theorem box11434_8_gram30_checked : box11434_8_gram30.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box11434_8_gram30_run (by decide +kernel)

def box11434_8_gram28 : Tree 12 := .split 12 0x97b676b997b64031432076b997b6427576b997b676b97495 5 6 (91326188573589) box11434_8_gram29 box11434_8_gram30
private theorem box11434_8_gram28_checked : box11434_8_gram28.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box11434_8_gram28_run box11434_8_gram28_left_eq box11434_8_gram28_right_eq box11434_8_gram29_checked box11434_8_gram30_checked

private def box11434_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram27_right.bind (run row11434Orientation.signs 9 0x917551949154518385925392958291728172))).map Grid.toRows)
private def box11434_8_gram31_run0 : Option (Grid 12) := box11434_8_gram31_run0Rows.map Grid.ofRows
private theorem box11434_8_gram31_run0_eq : (box11434_8_gram27_right.bind (run row11434Orientation.signs 9 0x917551949154518385925392958291728172)) = box11434_8_gram31_run0 := by decide +kernel

private theorem box11434_8_gram31_run : box11434_8_gram27_right.bind (run row11434Orientation.signs 9 0x917551949154518385925392958291728172) = box11434_8_gram31_run0 :=
  box11434_8_gram31_run0_eq

def box11434_8_gram31 : Tree 12 := .close 9 0x917551949154518385925392958291728172
private theorem box11434_8_gram31_checked : box11434_8_gram31.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box11434_8_gram31_run (by decide +kernel)

def box11434_8_gram27 : Tree 12 := .split 11 0x82ba97b6b2768295879276b997b676b997b676b99765 5 9 (131702363304886) box11434_8_gram28 box11434_8_gram31
private theorem box11434_8_gram27_checked : box11434_8_gram27.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box11434_8_gram27_run box11434_8_gram27_left_eq box11434_8_gram27_right_eq box11434_8_gram28_checked box11434_8_gram31_checked

def box11434_8_gram25 : Tree 12 := .split 1 0x5392 5 6 (68294470515090) box11434_8_gram26 box11434_8_gram27
private theorem box11434_8_gram25_checked : box11434_8_gram25.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box11434_8_gram25_run box11434_8_gram25_left_eq box11434_8_gram25_right_eq box11434_8_gram26_checked box11434_8_gram27_checked

def box11434_8_gram1 : Tree 12 := .split 2 0x82a6a265 5 9 (101860706032020) box11434_8_gram2 box11434_8_gram25
private theorem box11434_8_gram1_checked : box11434_8_gram1.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11434_8_gram1_run box11434_8_gram1_left_eq box11434_8_gram1_right_eq box11434_8_gram2_checked box11434_8_gram25_checked

private def box11434_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram0_right.bind (run row11434Orientation.signs 5 0x97b6b276869597657654))).map Grid.toRows)
private def box11434_8_gram32_run0 : Option (Grid 12) := box11434_8_gram32_run0Rows.map Grid.ofRows
private theorem box11434_8_gram32_run0_eq : (box11434_8_gram0_right.bind (run row11434Orientation.signs 5 0x97b6b276869597657654)) = box11434_8_gram32_run0 := by decide +kernel

private theorem box11434_8_gram32_run : box11434_8_gram0_right.bind (run row11434Orientation.signs 5 0x97b6b276869597657654) = box11434_8_gram32_run0 :=
  box11434_8_gram32_run0_eq

private def box11434_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram32_run0 0 0 5 9 (78220819467974) false).map Grid.toRows)
private def box11434_8_gram32_left : Option (Grid 12) := box11434_8_gram32_leftRows.map Grid.ofRows
private theorem box11434_8_gram32_left_eq : splitChild? row11434Orientation.signs box11434_8_gram32_run0 0 0 5 9 (78220819467974) false = box11434_8_gram32_left := by decide +kernel

private def box11434_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram32_run0 0 0 5 9 (78220819467974) true).map Grid.toRows)
private def box11434_8_gram32_right : Option (Grid 12) := box11434_8_gram32_rightRows.map Grid.ofRows
private theorem box11434_8_gram32_right_eq : splitChild? row11434Orientation.signs box11434_8_gram32_run0 0 0 5 9 (78220819467974) true = box11434_8_gram32_right := by decide +kernel

private def box11434_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram32_left.bind (run row11434Orientation.signs 1 0x5062))).map Grid.toRows)
private def box11434_8_gram33_run0 : Option (Grid 12) := box11434_8_gram33_run0Rows.map Grid.ofRows
private theorem box11434_8_gram33_run0_eq : (box11434_8_gram32_left.bind (run row11434Orientation.signs 1 0x5062)) = box11434_8_gram33_run0 := by decide +kernel

private theorem box11434_8_gram33_run : box11434_8_gram32_left.bind (run row11434Orientation.signs 1 0x5062) = box11434_8_gram33_run0 :=
  box11434_8_gram33_run0_eq

private def box11434_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram33_run0 0 0 5 6 (143374668019202) false).map Grid.toRows)
private def box11434_8_gram33_left : Option (Grid 12) := box11434_8_gram33_leftRows.map Grid.ofRows
private theorem box11434_8_gram33_left_eq : splitChild? row11434Orientation.signs box11434_8_gram33_run0 0 0 5 6 (143374668019202) false = box11434_8_gram33_left := by decide +kernel

private def box11434_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram33_run0 0 0 5 6 (143374668019202) true).map Grid.toRows)
private def box11434_8_gram33_right : Option (Grid 12) := box11434_8_gram33_rightRows.map Grid.ofRows
private theorem box11434_8_gram33_right_eq : splitChild? row11434Orientation.signs box11434_8_gram33_run0 0 0 5 6 (143374668019202) true = box11434_8_gram33_right := by decide +kernel

private def box11434_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram33_left.bind (run row11434Orientation.signs 5 0x879282ba85a682a6a265))).map Grid.toRows)
private def box11434_8_gram34_run0 : Option (Grid 12) := box11434_8_gram34_run0Rows.map Grid.ofRows
private theorem box11434_8_gram34_run0_eq : (box11434_8_gram33_left.bind (run row11434Orientation.signs 5 0x879282ba85a682a6a265)) = box11434_8_gram34_run0 := by decide +kernel

private theorem box11434_8_gram34_run : box11434_8_gram33_left.bind (run row11434Orientation.signs 5 0x879282ba85a682a6a265) = box11434_8_gram34_run0 :=
  box11434_8_gram34_run0_eq

private def box11434_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram34_run0 0 0 5 9 (50225926933033) false).map Grid.toRows)
private def box11434_8_gram34_left : Option (Grid 12) := box11434_8_gram34_leftRows.map Grid.ofRows
private theorem box11434_8_gram34_left_eq : splitChild? row11434Orientation.signs box11434_8_gram34_run0 0 0 5 9 (50225926933033) false = box11434_8_gram34_left := by decide +kernel

private def box11434_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram34_run0 0 0 5 9 (50225926933033) true).map Grid.toRows)
private def box11434_8_gram34_right : Option (Grid 12) := box11434_8_gram34_rightRows.map Grid.ofRows
private theorem box11434_8_gram34_right_eq : splitChild? row11434Orientation.signs box11434_8_gram34_run0 0 0 5 9 (50225926933033) true = box11434_8_gram34_right := by decide +kernel

private def box11434_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram34_left.bind (run row11434Orientation.signs 4 0xb08585bab5968295))).map Grid.toRows)
private def box11434_8_gram35_run0 : Option (Grid 12) := box11434_8_gram35_run0Rows.map Grid.ofRows
private theorem box11434_8_gram35_run0_eq : (box11434_8_gram34_left.bind (run row11434Orientation.signs 4 0xb08585bab5968295)) = box11434_8_gram35_run0 := by decide +kernel

private theorem box11434_8_gram35_run : box11434_8_gram34_left.bind (run row11434Orientation.signs 4 0xb08585bab5968295) = box11434_8_gram35_run0 :=
  box11434_8_gram35_run0_eq

private def box11434_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram35_run0 0 0 5 6 (128866287325645) false).map Grid.toRows)
private def box11434_8_gram35_left : Option (Grid 12) := box11434_8_gram35_leftRows.map Grid.ofRows
private theorem box11434_8_gram35_left_eq : splitChild? row11434Orientation.signs box11434_8_gram35_run0 0 0 5 6 (128866287325645) false = box11434_8_gram35_left := by decide +kernel

private def box11434_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_8_gram35_run0 0 0 5 6 (128866287325645) true).map Grid.toRows)
private def box11434_8_gram35_right : Option (Grid 12) := box11434_8_gram35_rightRows.map Grid.ofRows
private theorem box11434_8_gram35_right_eq : splitChild? row11434Orientation.signs box11434_8_gram35_run0 0 0 5 6 (128866287325645) true = box11434_8_gram35_right := by decide +kernel

private def box11434_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram35_left.bind (run row11434Orientation.signs 21 0x8132823132802130321082ba2187729597b28792b28082ba92a6ba96a965b0828172a95282bab2a6a265))).map Grid.toRows)
private def box11434_8_gram36_run0 : Option (Grid 12) := box11434_8_gram36_run0Rows.map Grid.ofRows
private theorem box11434_8_gram36_run0_eq : (box11434_8_gram35_left.bind (run row11434Orientation.signs 21 0x8132823132802130321082ba2187729597b28792b28082ba92a6ba96a965b0828172a95282bab2a6a265)) = box11434_8_gram36_run0 := by decide +kernel

private theorem box11434_8_gram36_run : box11434_8_gram35_left.bind (run row11434Orientation.signs 21 0x8132823132802130321082ba2187729597b28792b28082ba92a6ba96a965b0828172a95282bab2a6a265) = box11434_8_gram36_run0 :=
  box11434_8_gram36_run0_eq

def box11434_8_gram36 : Tree 12 := .close 21 0x8132823132802130321082ba2187729597b28792b28082ba92a6ba96a965b0828172a95282bab2a6a265
private theorem box11434_8_gram36_checked : box11434_8_gram36.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box11434_8_gram36_run (by decide +kernel)

private def box11434_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram35_right.bind (run row11434Orientation.signs 7 0x312021878792328082ba9765a265))).map Grid.toRows)
private def box11434_8_gram37_run0 : Option (Grid 12) := box11434_8_gram37_run0Rows.map Grid.ofRows
private theorem box11434_8_gram37_run0_eq : (box11434_8_gram35_right.bind (run row11434Orientation.signs 7 0x312021878792328082ba9765a265)) = box11434_8_gram37_run0 := by decide +kernel

private theorem box11434_8_gram37_run : box11434_8_gram35_right.bind (run row11434Orientation.signs 7 0x312021878792328082ba9765a265) = box11434_8_gram37_run0 :=
  box11434_8_gram37_run0_eq

def box11434_8_gram37 : Tree 12 := .close 7 0x312021878792328082ba9765a265
private theorem box11434_8_gram37_checked : box11434_8_gram37.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box11434_8_gram37_run (by decide +kernel)

def box11434_8_gram35 : Tree 12 := .split 4 0xb08585bab5968295 5 6 (128866287325645) box11434_8_gram36 box11434_8_gram37
private theorem box11434_8_gram35_checked : box11434_8_gram35.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box11434_8_gram35_run box11434_8_gram35_left_eq box11434_8_gram35_right_eq box11434_8_gram36_checked box11434_8_gram37_checked

private def box11434_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram34_right.bind (run row11434Orientation.signs 14 0x82312130321082ba2187b2768792817282ba76b9b276769582959765))).map Grid.toRows)
private def box11434_8_gram38_run0 : Option (Grid 12) := box11434_8_gram38_run0Rows.map Grid.ofRows
private theorem box11434_8_gram38_run0_eq : (box11434_8_gram34_right.bind (run row11434Orientation.signs 14 0x82312130321082ba2187b2768792817282ba76b9b276769582959765)) = box11434_8_gram38_run0 := by decide +kernel

private theorem box11434_8_gram38_run : box11434_8_gram34_right.bind (run row11434Orientation.signs 14 0x82312130321082ba2187b2768792817282ba76b9b276769582959765) = box11434_8_gram38_run0 :=
  box11434_8_gram38_run0_eq

def box11434_8_gram38 : Tree 12 := .close 14 0x82312130321082ba2187b2768792817282ba76b9b276769582959765
private theorem box11434_8_gram38_checked : box11434_8_gram38.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box11434_8_gram38_run (by decide +kernel)

def box11434_8_gram34 : Tree 12 := .split 5 0x879282ba85a682a6a265 5 9 (50225926933033) box11434_8_gram35 box11434_8_gram38
private theorem box11434_8_gram34_checked : box11434_8_gram34.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box11434_8_gram34_run box11434_8_gram34_left_eq box11434_8_gram34_right_eq box11434_8_gram35_checked box11434_8_gram38_checked

private def box11434_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram33_right.bind (run row11434Orientation.signs 2 0x70417465))).map Grid.toRows)
private def box11434_8_gram39_run0 : Option (Grid 12) := box11434_8_gram39_run0Rows.map Grid.ofRows
private theorem box11434_8_gram39_run0_eq : (box11434_8_gram33_right.bind (run row11434Orientation.signs 2 0x70417465)) = box11434_8_gram39_run0 := by decide +kernel

private theorem box11434_8_gram39_run : box11434_8_gram33_right.bind (run row11434Orientation.signs 2 0x70417465) = box11434_8_gram39_run0 :=
  box11434_8_gram39_run0_eq

def box11434_8_gram39 : Tree 12 := .close 2 0x70417465
private theorem box11434_8_gram39_checked : box11434_8_gram39.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box11434_8_gram39_run (by decide +kernel)

def box11434_8_gram33 : Tree 12 := .split 1 0x5062 5 6 (143374668019202) box11434_8_gram34 box11434_8_gram39
private theorem box11434_8_gram33_checked : box11434_8_gram33.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box11434_8_gram33_run box11434_8_gram33_left_eq box11434_8_gram33_right_eq box11434_8_gram34_checked box11434_8_gram39_checked

private def box11434_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_8_gram32_right.bind (run row11434Orientation.signs 4 0x96b797b676b99765))).map Grid.toRows)
private def box11434_8_gram40_run0 : Option (Grid 12) := box11434_8_gram40_run0Rows.map Grid.ofRows
private theorem box11434_8_gram40_run0_eq : (box11434_8_gram32_right.bind (run row11434Orientation.signs 4 0x96b797b676b99765)) = box11434_8_gram40_run0 := by decide +kernel

private theorem box11434_8_gram40_run : box11434_8_gram32_right.bind (run row11434Orientation.signs 4 0x96b797b676b99765) = box11434_8_gram40_run0 :=
  box11434_8_gram40_run0_eq

def box11434_8_gram40 : Tree 12 := .close 4 0x96b797b676b99765
private theorem box11434_8_gram40_checked : box11434_8_gram40.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box11434_8_gram40_run (by decide +kernel)

def box11434_8_gram32 : Tree 12 := .split 5 0x97b6b276869597657654 5 9 (78220819467974) box11434_8_gram33 box11434_8_gram40
private theorem box11434_8_gram32_checked : box11434_8_gram32.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11434_8_gram32_run box11434_8_gram32_left_eq box11434_8_gram32_right_eq box11434_8_gram33_checked box11434_8_gram40_checked

def box11434_8_gram0 : Tree 12 := .split 8 0x21304031327086baa9b8b07260724371 5 6 (114357906632088) box11434_8_gram1 box11434_8_gram32
private theorem box11434_8_gram0_checked : box11434_8_gram0.checkToFrom row11434Orientation.signs (fun _ => false) box11434_8_start = true :=
  Tree.checkToFrom_split_eq box11434_8_gram0_run box11434_8_gram0_left_eq box11434_8_gram0_right_eq box11434_8_gram1_checked box11434_8_gram32_checked

def box11434_8 : CoherenceTree 12 := .box box11434_8_gram0

theorem box11434_8_checked : box11434_8.withAngles row11434Pattern row11434Orientation.signs row11434Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11434Pattern) (s := row11434Orientation.signs) (cuts := row11434Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11434_8_gram0)
    box11434_8_start_eq box11434_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
