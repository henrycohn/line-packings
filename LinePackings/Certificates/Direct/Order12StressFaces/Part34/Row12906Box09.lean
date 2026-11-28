module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12906 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12906_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12906Pattern row12906Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12906_9_start : Option (Grid 12) := box12906_9_startRows.map Grid.ofRows
private theorem box12906_9_start_eq : (some (angleStart row12906Pattern row12906Cuts (207112806300908, 207482242207841))) = box12906_9_start := by decide +kernel

private def box12906_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_start.bind (run row12906Orientation.signs 14 0x2130321042a992a6a29665922130321092a64031213061a4a5644371))).map Grid.toRows)
private def box12906_9_gram0_run0 : Option (Grid 12) := box12906_9_gram0_run0Rows.map Grid.ofRows
private theorem box12906_9_gram0_run0_eq : (box12906_9_start.bind (run row12906Orientation.signs 14 0x2130321042a992a6a29665922130321092a64031213061a4a5644371)) = box12906_9_gram0_run0 := by decide +kernel

private theorem box12906_9_gram0_run : box12906_9_start.bind (run row12906Orientation.signs 14 0x2130321042a992a6a29665922130321092a64031213061a4a5644371) = box12906_9_gram0_run0 :=
  box12906_9_gram0_run0_eq

private def box12906_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_9_gram0_run0 0 0 0 6 (115399824534877) false).map Grid.toRows)
private def box12906_9_gram0_left : Option (Grid 12) := box12906_9_gram0_leftRows.map Grid.ofRows
private theorem box12906_9_gram0_left_eq : splitChild? row12906Orientation.signs box12906_9_gram0_run0 0 0 0 6 (115399824534877) false = box12906_9_gram0_left := by decide +kernel

private def box12906_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_9_gram0_run0 0 0 0 6 (115399824534877) true).map Grid.toRows)
private def box12906_9_gram0_right : Option (Grid 12) := box12906_9_gram0_rightRows.map Grid.ofRows
private theorem box12906_9_gram0_right_eq : splitChild? row12906Orientation.signs box12906_9_gram0_run0 0 0 0 6 (115399824534877) true = box12906_9_gram0_right := by decide +kernel

private def box12906_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram0_left.bind (run row12906Orientation.signs 1 0x6120))).map Grid.toRows)
private def box12906_9_gram1_run0 : Option (Grid 12) := box12906_9_gram1_run0Rows.map Grid.ofRows
private theorem box12906_9_gram1_run0_eq : (box12906_9_gram0_left.bind (run row12906Orientation.signs 1 0x6120)) = box12906_9_gram1_run0 := by decide +kernel

private theorem box12906_9_gram1_run : box12906_9_gram0_left.bind (run row12906Orientation.signs 1 0x6120) = box12906_9_gram1_run0 :=
  box12906_9_gram1_run0_eq

private def box12906_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_9_gram1_run0 0 0 0 4 (99083280562880) false).map Grid.toRows)
private def box12906_9_gram1_left : Option (Grid 12) := box12906_9_gram1_leftRows.map Grid.ofRows
private theorem box12906_9_gram1_left_eq : splitChild? row12906Orientation.signs box12906_9_gram1_run0 0 0 0 4 (99083280562880) false = box12906_9_gram1_left := by decide +kernel

private def box12906_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_9_gram1_run0 0 0 0 4 (99083280562880) true).map Grid.toRows)
private def box12906_9_gram1_right : Option (Grid 12) := box12906_9_gram1_rightRows.map Grid.ofRows
private theorem box12906_9_gram1_right_eq : splitChild? row12906Orientation.signs box12906_9_gram1_run0 0 0 0 4 (99083280562880) true = box12906_9_gram1_right := by decide +kernel

private def box12906_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram1_left.bind (run row12906Orientation.signs 19 0x31606130632063106084406184606130631084966084638086408496864084a6864084a68640))).map Grid.toRows)
private def box12906_9_gram2_run0 : Option (Grid 12) := box12906_9_gram2_run0Rows.map Grid.ofRows
private theorem box12906_9_gram2_run0_eq : (box12906_9_gram1_left.bind (run row12906Orientation.signs 19 0x31606130632063106084406184606130631084966084638086408496864084a6864084a68640)) = box12906_9_gram2_run0 := by decide +kernel

private theorem box12906_9_gram2_run : box12906_9_gram1_left.bind (run row12906Orientation.signs 19 0x31606130632063106084406184606130631084966084638086408496864084a6864084a68640) = box12906_9_gram2_run0 :=
  box12906_9_gram2_run0_eq

def box12906_9_gram2 : Tree 12 := .close 19 0x31606130632063106084406184606130631084966084638086408496864084a6864084a68640
private theorem box12906_9_gram2_checked : box12906_9_gram2.checkToFrom row12906Orientation.signs (fun _ => false) box12906_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box12906_9_gram2_run (by decide +kernel)

private def box12906_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram1_right.bind (run row12906Orientation.signs 4 0x4061604140314310))).map Grid.toRows)
private def box12906_9_gram3_run0 : Option (Grid 12) := box12906_9_gram3_run0Rows.map Grid.ofRows
private theorem box12906_9_gram3_run0_eq : (box12906_9_gram1_right.bind (run row12906Orientation.signs 4 0x4061604140314310)) = box12906_9_gram3_run0 := by decide +kernel

private theorem box12906_9_gram3_run : box12906_9_gram1_right.bind (run row12906Orientation.signs 4 0x4061604140314310) = box12906_9_gram3_run0 :=
  box12906_9_gram3_run0_eq

def box12906_9_gram3 : Tree 12 := .close 4 0x4061604140314310
private theorem box12906_9_gram3_checked : box12906_9_gram3.checkToFrom row12906Orientation.signs (fun _ => false) box12906_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box12906_9_gram3_run (by decide +kernel)

def box12906_9_gram1 : Tree 12 := .split 1 0x6120 0 4 (99083280562880) box12906_9_gram2 box12906_9_gram3
private theorem box12906_9_gram1_checked : box12906_9_gram1.checkToFrom row12906Orientation.signs (fun _ => false) box12906_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12906_9_gram1_run box12906_9_gram1_left_eq box12906_9_gram1_right_eq box12906_9_gram2_checked box12906_9_gram3_checked

private def box12906_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram0_right.bind (run row12906Orientation.signs 1 0x6320))).map Grid.toRows)
private def box12906_9_gram4_run0 : Option (Grid 12) := box12906_9_gram4_run0Rows.map Grid.ofRows
private theorem box12906_9_gram4_run0_eq : (box12906_9_gram0_right.bind (run row12906Orientation.signs 1 0x6320)) = box12906_9_gram4_run0 := by decide +kernel

private theorem box12906_9_gram4_run : box12906_9_gram0_right.bind (run row12906Orientation.signs 1 0x6320) = box12906_9_gram4_run0 :=
  box12906_9_gram4_run0_eq

private def box12906_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_9_gram4_run0 0 0 0 4 (99083280562880) false).map Grid.toRows)
private def box12906_9_gram4_left : Option (Grid 12) := box12906_9_gram4_leftRows.map Grid.ofRows
private theorem box12906_9_gram4_left_eq : splitChild? row12906Orientation.signs box12906_9_gram4_run0 0 0 0 4 (99083280562880) false = box12906_9_gram4_left := by decide +kernel

private def box12906_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_9_gram4_run0 0 0 0 4 (99083280562880) true).map Grid.toRows)
private def box12906_9_gram4_right : Option (Grid 12) := box12906_9_gram4_rightRows.map Grid.ofRows
private theorem box12906_9_gram4_right_eq : splitChild? row12906Orientation.signs box12906_9_gram4_run0 0 0 0 4 (99083280562880) true = box12906_9_gram4_right := by decide +kernel

private theorem box12906_9_gram5_run : box12906_9_gram4_left.bind (run row12906Orientation.signs 0 0x0) = box12906_9_gram4_left :=
  run_from_zero row12906Orientation.signs 0 box12906_9_gram4_left

private def box12906_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_9_gram4_left 0 0 0 6 (161441033371359) false).map Grid.toRows)
private def box12906_9_gram5_left : Option (Grid 12) := box12906_9_gram5_leftRows.map Grid.ofRows
private theorem box12906_9_gram5_left_eq : splitChild? row12906Orientation.signs box12906_9_gram4_left 0 0 0 6 (161441033371359) false = box12906_9_gram5_left := by decide +kernel

private def box12906_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_9_gram4_left 0 0 0 6 (161441033371359) true).map Grid.toRows)
private def box12906_9_gram5_right : Option (Grid 12) := box12906_9_gram5_rightRows.map Grid.ofRows
private theorem box12906_9_gram5_right_eq : splitChild? row12906Orientation.signs box12906_9_gram4_left 0 0 0 6 (161441033371359) true = box12906_9_gram5_right := by decide +kernel

private def box12906_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram5_left.bind (run row12906Orientation.signs 2 0x63808640))).map Grid.toRows)
private def box12906_9_gram6_run0 : Option (Grid 12) := box12906_9_gram6_run0Rows.map Grid.ofRows
private theorem box12906_9_gram6_run0_eq : (box12906_9_gram5_left.bind (run row12906Orientation.signs 2 0x63808640)) = box12906_9_gram6_run0 := by decide +kernel

private theorem box12906_9_gram6_run : box12906_9_gram5_left.bind (run row12906Orientation.signs 2 0x63808640) = box12906_9_gram6_run0 :=
  box12906_9_gram6_run0_eq

private def box12906_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_9_gram6_run0 0 0 0 4 (61200343712397) false).map Grid.toRows)
private def box12906_9_gram6_left : Option (Grid 12) := box12906_9_gram6_leftRows.map Grid.ofRows
private theorem box12906_9_gram6_left_eq : splitChild? row12906Orientation.signs box12906_9_gram6_run0 0 0 0 4 (61200343712397) false = box12906_9_gram6_left := by decide +kernel

private def box12906_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_9_gram6_run0 0 0 0 4 (61200343712397) true).map Grid.toRows)
private def box12906_9_gram6_right : Option (Grid 12) := box12906_9_gram6_rightRows.map Grid.ofRows
private theorem box12906_9_gram6_right_eq : splitChild? row12906Orientation.signs box12906_9_gram6_run0 0 0 0 4 (61200343712397) true = box12906_9_gram6_right := by decide +kernel

private def box12906_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram6_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210))).map Grid.toRows)
private def box12906_9_gram7_run0 : Option (Grid 12) := box12906_9_gram7_run0Rows.map Grid.ofRows
private theorem box12906_9_gram7_run0_eq : (box12906_9_gram6_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210)) = box12906_9_gram7_run0 := by decide +kernel

private theorem box12906_9_gram7_run : box12906_9_gram6_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210) = box12906_9_gram7_run0 :=
  box12906_9_gram7_run0_eq

def box12906_9_gram7 : Tree 12 := .close 8 0x43203210426363403240214043204210
private theorem box12906_9_gram7_checked : box12906_9_gram7.checkToFrom row12906Orientation.signs (fun _ => false) box12906_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box12906_9_gram7_run (by decide +kernel)

private def box12906_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram6_right.bind (run row12906Orientation.signs 32 0x427575647563746372634263534276a143613261652163215321213053206120321021635142504261323261213061203210426332402140213042636340324043104210))).map Grid.toRows)
private def box12906_9_gram8_run0 : Option (Grid 12) := box12906_9_gram8_run0Rows.map Grid.ofRows
private theorem box12906_9_gram8_run0_eq : (box12906_9_gram6_right.bind (run row12906Orientation.signs 32 0x427575647563746372634263534276a143613261652163215321213053206120321021635142504261323261213061203210426332402140213042636340324043104210)) = box12906_9_gram8_run0 := by decide +kernel

private def box12906_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram8_run0.bind (run row12906Orientation.signs 2 0x42757564))).map Grid.toRows)
private def box12906_9_gram8_run32 : Option (Grid 12) := box12906_9_gram8_run32Rows.map Grid.ofRows
private theorem box12906_9_gram8_run32_eq : (box12906_9_gram8_run0.bind (run row12906Orientation.signs 2 0x42757564)) = box12906_9_gram8_run32 := by decide +kernel

private theorem box12906_9_gram8_run : box12906_9_gram6_right.bind (run row12906Orientation.signs 34 0x427575647563746372634263534276a143613261652163215321213053206120321021635142504261323261213061203210426332402140213042636340324043104210) = box12906_9_gram8_run32 :=
  run_from_eq row12906Orientation.signs 32 2 0x427575647563746372634263534276a143613261652163215321213053206120321021635142504261323261213061203210426332402140213042636340324043104210 box12906_9_gram8_run0_eq (box12906_9_gram8_run32_eq)

def box12906_9_gram8 : Tree 12 := .close 34 0x427575647563746372634263534276a143613261652163215321213053206120321021635142504261323261213061203210426332402140213042636340324043104210
private theorem box12906_9_gram8_checked : box12906_9_gram8.checkToFrom row12906Orientation.signs (fun _ => false) box12906_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box12906_9_gram8_run (by decide +kernel)

def box12906_9_gram6 : Tree 12 := .split 2 0x63808640 0 4 (61200343712397) box12906_9_gram7 box12906_9_gram8
private theorem box12906_9_gram6_checked : box12906_9_gram6.checkToFrom row12906Orientation.signs (fun _ => false) box12906_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box12906_9_gram6_run box12906_9_gram6_left_eq box12906_9_gram6_right_eq box12906_9_gram7_checked box12906_9_gram8_checked

private def box12906_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram5_right.bind (run row12906Orientation.signs 2 0x50626320))).map Grid.toRows)
private def box12906_9_gram9_run0 : Option (Grid 12) := box12906_9_gram9_run0Rows.map Grid.ofRows
private theorem box12906_9_gram9_run0_eq : (box12906_9_gram5_right.bind (run row12906Orientation.signs 2 0x50626320)) = box12906_9_gram9_run0 := by decide +kernel

private theorem box12906_9_gram9_run : box12906_9_gram5_right.bind (run row12906Orientation.signs 2 0x50626320) = box12906_9_gram9_run0 :=
  box12906_9_gram9_run0_eq

private def box12906_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_9_gram9_run0 0 0 0 4 (61200343712397) false).map Grid.toRows)
private def box12906_9_gram9_left : Option (Grid 12) := box12906_9_gram9_leftRows.map Grid.ofRows
private theorem box12906_9_gram9_left_eq : splitChild? row12906Orientation.signs box12906_9_gram9_run0 0 0 0 4 (61200343712397) false = box12906_9_gram9_left := by decide +kernel

private def box12906_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_9_gram9_run0 0 0 0 4 (61200343712397) true).map Grid.toRows)
private def box12906_9_gram9_right : Option (Grid 12) := box12906_9_gram9_rightRows.map Grid.ofRows
private theorem box12906_9_gram9_right_eq : splitChild? row12906Orientation.signs box12906_9_gram9_run0 0 0 0 4 (61200343712397) true = box12906_9_gram9_right := by decide +kernel

private def box12906_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram9_left.bind (run row12906Orientation.signs 8 0x42104263634021303210639421404320))).map Grid.toRows)
private def box12906_9_gram10_run0 : Option (Grid 12) := box12906_9_gram10_run0Rows.map Grid.ofRows
private theorem box12906_9_gram10_run0_eq : (box12906_9_gram9_left.bind (run row12906Orientation.signs 8 0x42104263634021303210639421404320)) = box12906_9_gram10_run0 := by decide +kernel

private theorem box12906_9_gram10_run : box12906_9_gram9_left.bind (run row12906Orientation.signs 8 0x42104263634021303210639421404320) = box12906_9_gram10_run0 :=
  box12906_9_gram10_run0_eq

def box12906_9_gram10 : Tree 12 := .close 8 0x42104263634021303210639421404320
private theorem box12906_9_gram10_checked : box12906_9_gram10.checkToFrom row12906Orientation.signs (fun _ => false) box12906_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box12906_9_gram10_run (by decide +kernel)

private def box12906_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram9_right.bind (run row12906Orientation.signs 13 0x2130321021402130532042633240421063402130639432404310))).map Grid.toRows)
private def box12906_9_gram11_run0 : Option (Grid 12) := box12906_9_gram11_run0Rows.map Grid.ofRows
private theorem box12906_9_gram11_run0_eq : (box12906_9_gram9_right.bind (run row12906Orientation.signs 13 0x2130321021402130532042633240421063402130639432404310)) = box12906_9_gram11_run0 := by decide +kernel

private theorem box12906_9_gram11_run : box12906_9_gram9_right.bind (run row12906Orientation.signs 13 0x2130321021402130532042633240421063402130639432404310) = box12906_9_gram11_run0 :=
  box12906_9_gram11_run0_eq

private def box12906_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_9_gram11_run0 0 0 0 6 (184461637789600) false).map Grid.toRows)
private def box12906_9_gram11_left : Option (Grid 12) := box12906_9_gram11_leftRows.map Grid.ofRows
private theorem box12906_9_gram11_left_eq : splitChild? row12906Orientation.signs box12906_9_gram11_run0 0 0 0 6 (184461637789600) false = box12906_9_gram11_left := by decide +kernel

private def box12906_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_9_gram11_run0 0 0 0 6 (184461637789600) true).map Grid.toRows)
private def box12906_9_gram11_right : Option (Grid 12) := box12906_9_gram11_rightRows.map Grid.ofRows
private theorem box12906_9_gram11_right_eq : splitChild? row12906Orientation.signs box12906_9_gram11_run0 0 0 0 6 (184461637789600) true = box12906_9_gram11_right := by decide +kernel

private def box12906_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram11_left.bind (run row12906Orientation.signs 32 0x509885b787b595a485a475a4a564906474635042653276a1a571756165214021879084906340214043204210321053a77095a3649064426371637063a543534251425042613276a14021759021402130432042103210a36490644263716370635042613276a12140213043203210907642637163216370639043613276a143616340213061203210))).map Grid.toRows)
private def box12906_9_gram12_run0 : Option (Grid 12) := box12906_9_gram12_run0Rows.map Grid.ofRows
private theorem box12906_9_gram12_run0_eq : (box12906_9_gram11_left.bind (run row12906Orientation.signs 32 0x509885b787b595a485a475a4a564906474635042653276a1a571756165214021879084906340214043204210321053a77095a3649064426371637063a543534251425042613276a14021759021402130432042103210a36490644263716370635042613276a12140213043203210907642637163216370639043613276a143616340213061203210)) = box12906_9_gram12_run0 := by decide +kernel

private def box12906_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram12_run0.bind (run row12906Orientation.signs 32 0x509885b787b595a485a475a4a564906474635042653276a1a571756165214021879084906340214043204210321053a77095a3649064426371637063a543534251425042613276a1))).map Grid.toRows)
private def box12906_9_gram12_run32 : Option (Grid 12) := box12906_9_gram12_run32Rows.map Grid.ofRows
private theorem box12906_9_gram12_run32_eq : (box12906_9_gram12_run0.bind (run row12906Orientation.signs 32 0x509885b787b595a485a475a4a564906474635042653276a1a571756165214021879084906340214043204210321053a77095a3649064426371637063a543534251425042613276a1)) = box12906_9_gram12_run32 := by decide +kernel

private def box12906_9_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram12_run32.bind (run row12906Orientation.signs 4 0x509885b787b595a4))).map Grid.toRows)
private def box12906_9_gram12_run64 : Option (Grid 12) := box12906_9_gram12_run64Rows.map Grid.ofRows
private theorem box12906_9_gram12_run64_eq : (box12906_9_gram12_run32.bind (run row12906Orientation.signs 4 0x509885b787b595a4)) = box12906_9_gram12_run64 := by decide +kernel

private theorem box12906_9_gram12_run : box12906_9_gram11_left.bind (run row12906Orientation.signs 68 0x509885b787b595a485a475a4a564906474635042653276a1a571756165214021879084906340214043204210321053a77095a3649064426371637063a543534251425042613276a14021759021402130432042103210a36490644263716370635042613276a12140213043203210907642637163216370639043613276a143616340213061203210) = box12906_9_gram12_run64 :=
  run_from_eq row12906Orientation.signs 32 36 0x509885b787b595a485a475a4a564906474635042653276a1a571756165214021879084906340214043204210321053a77095a3649064426371637063a543534251425042613276a14021759021402130432042103210a36490644263716370635042613276a12140213043203210907642637163216370639043613276a143616340213061203210 box12906_9_gram12_run0_eq (run_from_eq row12906Orientation.signs 32 4 0x509885b787b595a485a475a4a564906474635042653276a1a571756165214021879084906340214043204210321053a77095a3649064426371637063a543534251425042613276a1 box12906_9_gram12_run32_eq (box12906_9_gram12_run64_eq))

def box12906_9_gram12 : Tree 12 := .close 68 0x509885b787b595a485a475a4a564906474635042653276a1a571756165214021879084906340214043204210321053a77095a3649064426371637063a543534251425042613276a14021759021402130432042103210a36490644263716370635042613276a12140213043203210907642637163216370639043613276a143616340213061203210
private theorem box12906_9_gram12_checked : box12906_9_gram12.checkToFrom row12906Orientation.signs (fun _ => false) box12906_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box12906_9_gram12_run (by decide +kernel)

private def box12906_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram11_right.bind (run row12906Orientation.signs 6 0x536442636592613063204210))).map Grid.toRows)
private def box12906_9_gram13_run0 : Option (Grid 12) := box12906_9_gram13_run0Rows.map Grid.ofRows
private theorem box12906_9_gram13_run0_eq : (box12906_9_gram11_right.bind (run row12906Orientation.signs 6 0x536442636592613063204210)) = box12906_9_gram13_run0 := by decide +kernel

private theorem box12906_9_gram13_run : box12906_9_gram11_right.bind (run row12906Orientation.signs 6 0x536442636592613063204210) = box12906_9_gram13_run0 :=
  box12906_9_gram13_run0_eq

private def box12906_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_9_gram13_run0 0 0 0 4 (80141812137638) false).map Grid.toRows)
private def box12906_9_gram13_left : Option (Grid 12) := box12906_9_gram13_leftRows.map Grid.ofRows
private theorem box12906_9_gram13_left_eq : splitChild? row12906Orientation.signs box12906_9_gram13_run0 0 0 0 4 (80141812137638) false = box12906_9_gram13_left := by decide +kernel

private def box12906_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_9_gram13_run0 0 0 0 4 (80141812137638) true).map Grid.toRows)
private def box12906_9_gram13_right : Option (Grid 12) := box12906_9_gram13_rightRows.map Grid.ofRows
private theorem box12906_9_gram13_right_eq : splitChild? row12906Orientation.signs box12906_9_gram13_run0 0 0 0 4 (80141812137638) true = box12906_9_gram13_right := by decide +kernel

private def box12906_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram13_left.bind (run row12906Orientation.signs 4 0x2064603263404210))).map Grid.toRows)
private def box12906_9_gram14_run0 : Option (Grid 12) := box12906_9_gram14_run0Rows.map Grid.ofRows
private theorem box12906_9_gram14_run0_eq : (box12906_9_gram13_left.bind (run row12906Orientation.signs 4 0x2064603263404210)) = box12906_9_gram14_run0 := by decide +kernel

private theorem box12906_9_gram14_run : box12906_9_gram13_left.bind (run row12906Orientation.signs 4 0x2064603263404210) = box12906_9_gram14_run0 :=
  box12906_9_gram14_run0_eq

def box12906_9_gram14 : Tree 12 := .close 4 0x2064603263404210
private theorem box12906_9_gram14_checked : box12906_9_gram14.checkToFrom row12906Orientation.signs (fun _ => false) box12906_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box12906_9_gram14_run (by decide +kernel)

private def box12906_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram13_right.bind (run row12906Orientation.signs 32 0x206442533240421053a775a4a564a54365325340324021304210321053a77593a54350427590534021402130a364936490647463426370639043506276a16340324061404310))).map Grid.toRows)
private def box12906_9_gram15_run0 : Option (Grid 12) := box12906_9_gram15_run0Rows.map Grid.ofRows
private theorem box12906_9_gram15_run0_eq : (box12906_9_gram13_right.bind (run row12906Orientation.signs 32 0x206442533240421053a775a4a564a54365325340324021304210321053a77593a54350427590534021402130a364936490647463426370639043506276a16340324061404310)) = box12906_9_gram15_run0 := by decide +kernel

private def box12906_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram15_run0.bind (run row12906Orientation.signs 3 0x206442533240))).map Grid.toRows)
private def box12906_9_gram15_run32 : Option (Grid 12) := box12906_9_gram15_run32Rows.map Grid.ofRows
private theorem box12906_9_gram15_run32_eq : (box12906_9_gram15_run0.bind (run row12906Orientation.signs 3 0x206442533240)) = box12906_9_gram15_run32 := by decide +kernel

private theorem box12906_9_gram15_run : box12906_9_gram13_right.bind (run row12906Orientation.signs 35 0x206442533240421053a775a4a564a54365325340324021304210321053a77593a54350427590534021402130a364936490647463426370639043506276a16340324061404310) = box12906_9_gram15_run32 :=
  run_from_eq row12906Orientation.signs 32 3 0x206442533240421053a775a4a564a54365325340324021304210321053a77593a54350427590534021402130a364936490647463426370639043506276a16340324061404310 box12906_9_gram15_run0_eq (box12906_9_gram15_run32_eq)

def box12906_9_gram15 : Tree 12 := .close 35 0x206442533240421053a775a4a564a54365325340324021304210321053a77593a54350427590534021402130a364936490647463426370639043506276a16340324061404310
private theorem box12906_9_gram15_checked : box12906_9_gram15.checkToFrom row12906Orientation.signs (fun _ => false) box12906_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box12906_9_gram15_run (by decide +kernel)

def box12906_9_gram13 : Tree 12 := .split 6 0x536442636592613063204210 0 4 (80141812137638) box12906_9_gram14 box12906_9_gram15
private theorem box12906_9_gram13_checked : box12906_9_gram13.checkToFrom row12906Orientation.signs (fun _ => false) box12906_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box12906_9_gram13_run box12906_9_gram13_left_eq box12906_9_gram13_right_eq box12906_9_gram14_checked box12906_9_gram15_checked

def box12906_9_gram11 : Tree 12 := .split 13 0x2130321021402130532042633240421063402130639432404310 0 6 (184461637789600) box12906_9_gram12 box12906_9_gram13
private theorem box12906_9_gram11_checked : box12906_9_gram11.checkToFrom row12906Orientation.signs (fun _ => false) box12906_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box12906_9_gram11_run box12906_9_gram11_left_eq box12906_9_gram11_right_eq box12906_9_gram12_checked box12906_9_gram13_checked

def box12906_9_gram9 : Tree 12 := .split 2 0x50626320 0 4 (61200343712397) box12906_9_gram10 box12906_9_gram11
private theorem box12906_9_gram9_checked : box12906_9_gram9.checkToFrom row12906Orientation.signs (fun _ => false) box12906_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box12906_9_gram9_run box12906_9_gram9_left_eq box12906_9_gram9_right_eq box12906_9_gram10_checked box12906_9_gram11_checked

def box12906_9_gram5 : Tree 12 := .split 0 0x0 0 6 (161441033371359) box12906_9_gram6 box12906_9_gram9
private theorem box12906_9_gram5_checked : box12906_9_gram5.checkToFrom row12906Orientation.signs (fun _ => false) box12906_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box12906_9_gram5_run box12906_9_gram5_left_eq box12906_9_gram5_right_eq box12906_9_gram6_checked box12906_9_gram9_checked

private def box12906_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram4_right.bind (run row12906Orientation.signs 32 0x9570975075b885b787b595a485a475a4a56474a370a35042653274314031632187908490634032402140843021304310421053a77095a39470a374634263a54380435342504276a1904140317590849093406340324061402130532043104210a3946394a09460949364906470a342638043504290414031632184909340634032402140213043104210a394a0949364906442636143904380436341904140319340634032402130431042106194a064426391439041403163403240213043106394914393414031324063204310304140314310))).map Grid.toRows)
private def box12906_9_gram16_run0 : Option (Grid 12) := box12906_9_gram16_run0Rows.map Grid.ofRows
private theorem box12906_9_gram16_run0_eq : (box12906_9_gram4_right.bind (run row12906Orientation.signs 32 0x9570975075b885b787b595a485a475a4a56474a370a35042653274314031632187908490634032402140843021304310421053a77095a39470a374634263a54380435342504276a1904140317590849093406340324061402130532043104210a3946394a09460949364906470a342638043504290414031632184909340634032402140213043104210a394a0949364906442636143904380436341904140319340634032402130431042106194a064426391439041403163403240213043106394914393414031324063204310304140314310)) = box12906_9_gram16_run0 := by decide +kernel

private def box12906_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram16_run0.bind (run row12906Orientation.signs 32 0x9570975075b885b787b595a485a475a4a56474a370a35042653274314031632187908490634032402140843021304310421053a77095a39470a374634263a54380435342504276a1904140317590849093406340324061402130532043104210a3946394a09460949364906470a342638043504290414031632184909340634032402140213043104210a394a094936490644263))).map Grid.toRows)
private def box12906_9_gram16_run32 : Option (Grid 12) := box12906_9_gram16_run32Rows.map Grid.ofRows
private theorem box12906_9_gram16_run32_eq : (box12906_9_gram16_run0.bind (run row12906Orientation.signs 32 0x9570975075b885b787b595a485a475a4a56474a370a35042653274314031632187908490634032402140843021304310421053a77095a39470a374634263a54380435342504276a1904140317590849093406340324061402130532043104210a3946394a09460949364906470a342638043504290414031632184909340634032402140213043104210a394a094936490644263)) = box12906_9_gram16_run32 := by decide +kernel

private def box12906_9_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram16_run32.bind (run row12906Orientation.signs 32 0x9570975075b885b787b595a485a475a4a56474a370a35042653274314031632187908490634032402140843021304310421053a77095a39470a374634263a54380435342504276a1904140317590849093406340))).map Grid.toRows)
private def box12906_9_gram16_run64 : Option (Grid 12) := box12906_9_gram16_run64Rows.map Grid.ofRows
private theorem box12906_9_gram16_run64_eq : (box12906_9_gram16_run32.bind (run row12906Orientation.signs 32 0x9570975075b885b787b595a485a475a4a56474a370a35042653274314031632187908490634032402140843021304310421053a77095a39470a374634263a54380435342504276a1904140317590849093406340)) = box12906_9_gram16_run64 := by decide +kernel

private def box12906_9_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_9_gram16_run64.bind (run row12906Orientation.signs 10 0x9570975075b885b787b595a485a475a4a56474a3))).map Grid.toRows)
private def box12906_9_gram16_run96 : Option (Grid 12) := box12906_9_gram16_run96Rows.map Grid.ofRows
private theorem box12906_9_gram16_run96_eq : (box12906_9_gram16_run64.bind (run row12906Orientation.signs 10 0x9570975075b885b787b595a485a475a4a56474a3)) = box12906_9_gram16_run96 := by decide +kernel

private theorem box12906_9_gram16_run : box12906_9_gram4_right.bind (run row12906Orientation.signs 106 0x9570975075b885b787b595a485a475a4a56474a370a35042653274314031632187908490634032402140843021304310421053a77095a39470a374634263a54380435342504276a1904140317590849093406340324061402130532043104210a3946394a09460949364906470a342638043504290414031632184909340634032402140213043104210a394a0949364906442636143904380436341904140319340634032402130431042106194a064426391439041403163403240213043106394914393414031324063204310304140314310) = box12906_9_gram16_run96 :=
  run_from_eq row12906Orientation.signs 32 74 0x9570975075b885b787b595a485a475a4a56474a370a35042653274314031632187908490634032402140843021304310421053a77095a39470a374634263a54380435342504276a1904140317590849093406340324061402130532043104210a3946394a09460949364906470a342638043504290414031632184909340634032402140213043104210a394a0949364906442636143904380436341904140319340634032402130431042106194a064426391439041403163403240213043106394914393414031324063204310304140314310 box12906_9_gram16_run0_eq (run_from_eq row12906Orientation.signs 32 42 0x9570975075b885b787b595a485a475a4a56474a370a35042653274314031632187908490634032402140843021304310421053a77095a39470a374634263a54380435342504276a1904140317590849093406340324061402130532043104210a3946394a09460949364906470a342638043504290414031632184909340634032402140213043104210a394a094936490644263 box12906_9_gram16_run32_eq (run_from_eq row12906Orientation.signs 32 10 0x9570975075b885b787b595a485a475a4a56474a370a35042653274314031632187908490634032402140843021304310421053a77095a39470a374634263a54380435342504276a1904140317590849093406340 box12906_9_gram16_run64_eq (box12906_9_gram16_run96_eq)))

def box12906_9_gram16 : Tree 12 := .close 106 0x9570975075b885b787b595a485a475a4a56474a370a35042653274314031632187908490634032402140843021304310421053a77095a39470a374634263a54380435342504276a1904140317590849093406340324061402130532043104210a3946394a09460949364906470a342638043504290414031632184909340634032402140213043104210a394a0949364906442636143904380436341904140319340634032402130431042106194a064426391439041403163403240213043106394914393414031324063204310304140314310
private theorem box12906_9_gram16_checked : box12906_9_gram16.checkToFrom row12906Orientation.signs (fun _ => false) box12906_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box12906_9_gram16_run (by decide +kernel)

def box12906_9_gram4 : Tree 12 := .split 1 0x6320 0 4 (99083280562880) box12906_9_gram5 box12906_9_gram16
private theorem box12906_9_gram4_checked : box12906_9_gram4.checkToFrom row12906Orientation.signs (fun _ => false) box12906_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12906_9_gram4_run box12906_9_gram4_left_eq box12906_9_gram4_right_eq box12906_9_gram5_checked box12906_9_gram16_checked

def box12906_9_gram0 : Tree 12 := .split 14 0x2130321042a992a6a29665922130321092a64031213061a4a5644371 0 6 (115399824534877) box12906_9_gram1 box12906_9_gram4
private theorem box12906_9_gram0_checked : box12906_9_gram0.checkToFrom row12906Orientation.signs (fun _ => false) box12906_9_start = true :=
  Tree.checkToFrom_split_eq box12906_9_gram0_run box12906_9_gram0_left_eq box12906_9_gram0_right_eq box12906_9_gram1_checked box12906_9_gram4_checked

def box12906_9 : CoherenceTree 12 := .box box12906_9_gram0

theorem box12906_9_checked : box12906_9.withAngles row12906Pattern row12906Orientation.signs row12906Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12906Pattern) (s := row12906Orientation.signs) (cuts := row12906Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12906_9_gram0)
    box12906_9_start_eq box12906_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
