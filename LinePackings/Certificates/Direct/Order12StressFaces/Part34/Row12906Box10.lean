module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12906 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12906_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12906Pattern row12906Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12906_10_start : Option (Grid 12) := box12906_10_startRows.map Grid.ofRows
private theorem box12906_10_start_eq : (some (angleStart row12906Pattern row12906Cuts (207482242207841, 207851678114774))) = box12906_10_start := by decide +kernel

private def box12906_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_start.bind (run row12906Orientation.signs 10 0x2130321065922130321042a992a6403161a4a564))).map Grid.toRows)
private def box12906_10_gram0_run0 : Option (Grid 12) := box12906_10_gram0_run0Rows.map Grid.ofRows
private theorem box12906_10_gram0_run0_eq : (box12906_10_start.bind (run row12906Orientation.signs 10 0x2130321065922130321042a992a6403161a4a564)) = box12906_10_gram0_run0 := by decide +kernel

private theorem box12906_10_gram0_run : box12906_10_start.bind (run row12906Orientation.signs 10 0x2130321065922130321042a992a6403161a4a564) = box12906_10_gram0_run0 :=
  box12906_10_gram0_run0_eq

private def box12906_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_10_gram0_run0 0 0 0 6 (116128698489512) false).map Grid.toRows)
private def box12906_10_gram0_left : Option (Grid 12) := box12906_10_gram0_leftRows.map Grid.ofRows
private theorem box12906_10_gram0_left_eq : splitChild? row12906Orientation.signs box12906_10_gram0_run0 0 0 0 6 (116128698489512) false = box12906_10_gram0_left := by decide +kernel

private def box12906_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_10_gram0_run0 0 0 0 6 (116128698489512) true).map Grid.toRows)
private def box12906_10_gram0_right : Option (Grid 12) := box12906_10_gram0_rightRows.map Grid.ofRows
private theorem box12906_10_gram0_right_eq : splitChild? row12906Orientation.signs box12906_10_gram0_run0 0 0 0 6 (116128698489512) true = box12906_10_gram0_right := by decide +kernel

private def box12906_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_gram0_left.bind (run row12906Orientation.signs 1 0x6120))).map Grid.toRows)
private def box12906_10_gram1_run0 : Option (Grid 12) := box12906_10_gram1_run0Rows.map Grid.ofRows
private theorem box12906_10_gram1_run0_eq : (box12906_10_gram0_left.bind (run row12906Orientation.signs 1 0x6120)) = box12906_10_gram1_run0 := by decide +kernel

private theorem box12906_10_gram1_run : box12906_10_gram0_left.bind (run row12906Orientation.signs 1 0x6120) = box12906_10_gram1_run0 :=
  box12906_10_gram1_run0_eq

private def box12906_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_10_gram1_run0 0 0 0 4 (99607170267713) false).map Grid.toRows)
private def box12906_10_gram1_left : Option (Grid 12) := box12906_10_gram1_leftRows.map Grid.ofRows
private theorem box12906_10_gram1_left_eq : splitChild? row12906Orientation.signs box12906_10_gram1_run0 0 0 0 4 (99607170267713) false = box12906_10_gram1_left := by decide +kernel

private def box12906_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_10_gram1_run0 0 0 0 4 (99607170267713) true).map Grid.toRows)
private def box12906_10_gram1_right : Option (Grid 12) := box12906_10_gram1_rightRows.map Grid.ofRows
private theorem box12906_10_gram1_right_eq : splitChild? row12906Orientation.signs box12906_10_gram1_run0 0 0 0 4 (99607170267713) true = box12906_10_gram1_right := by decide +kernel

private def box12906_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_gram1_left.bind (run row12906Orientation.signs 31 0x613063206310608480648043436140618460864061304320631060848064406184606130631084966084638086408496864084a6864084a6864084a68640))).map Grid.toRows)
private def box12906_10_gram2_run0 : Option (Grid 12) := box12906_10_gram2_run0Rows.map Grid.ofRows
private theorem box12906_10_gram2_run0_eq : (box12906_10_gram1_left.bind (run row12906Orientation.signs 31 0x613063206310608480648043436140618460864061304320631060848064406184606130631084966084638086408496864084a6864084a6864084a68640)) = box12906_10_gram2_run0 := by decide +kernel

private theorem box12906_10_gram2_run : box12906_10_gram1_left.bind (run row12906Orientation.signs 31 0x613063206310608480648043436140618460864061304320631060848064406184606130631084966084638086408496864084a6864084a6864084a68640) = box12906_10_gram2_run0 :=
  box12906_10_gram2_run0_eq

def box12906_10_gram2 : Tree 12 := .close 31 0x613063206310608480648043436140618460864061304320631060848064406184606130631084966084638086408496864084a6864084a6864084a68640
private theorem box12906_10_gram2_checked : box12906_10_gram2.checkToFrom row12906Orientation.signs (fun _ => false) box12906_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box12906_10_gram2_run (by decide +kernel)

private def box12906_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_gram1_right.bind (run row12906Orientation.signs 5 0x61404061604140314310))).map Grid.toRows)
private def box12906_10_gram3_run0 : Option (Grid 12) := box12906_10_gram3_run0Rows.map Grid.ofRows
private theorem box12906_10_gram3_run0_eq : (box12906_10_gram1_right.bind (run row12906Orientation.signs 5 0x61404061604140314310)) = box12906_10_gram3_run0 := by decide +kernel

private theorem box12906_10_gram3_run : box12906_10_gram1_right.bind (run row12906Orientation.signs 5 0x61404061604140314310) = box12906_10_gram3_run0 :=
  box12906_10_gram3_run0_eq

def box12906_10_gram3 : Tree 12 := .close 5 0x61404061604140314310
private theorem box12906_10_gram3_checked : box12906_10_gram3.checkToFrom row12906Orientation.signs (fun _ => false) box12906_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box12906_10_gram3_run (by decide +kernel)

def box12906_10_gram1 : Tree 12 := .split 1 0x6120 0 4 (99607170267713) box12906_10_gram2 box12906_10_gram3
private theorem box12906_10_gram1_checked : box12906_10_gram1.checkToFrom row12906Orientation.signs (fun _ => false) box12906_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12906_10_gram1_run box12906_10_gram1_left_eq box12906_10_gram1_right_eq box12906_10_gram2_checked box12906_10_gram3_checked

private def box12906_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_gram0_right.bind (run row12906Orientation.signs 1 0x6320))).map Grid.toRows)
private def box12906_10_gram4_run0 : Option (Grid 12) := box12906_10_gram4_run0Rows.map Grid.ofRows
private theorem box12906_10_gram4_run0_eq : (box12906_10_gram0_right.bind (run row12906Orientation.signs 1 0x6320)) = box12906_10_gram4_run0 := by decide +kernel

private theorem box12906_10_gram4_run : box12906_10_gram0_right.bind (run row12906Orientation.signs 1 0x6320) = box12906_10_gram4_run0 :=
  box12906_10_gram4_run0_eq

private def box12906_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_10_gram4_run0 0 0 0 4 (99607170267713) false).map Grid.toRows)
private def box12906_10_gram4_left : Option (Grid 12) := box12906_10_gram4_leftRows.map Grid.ofRows
private theorem box12906_10_gram4_left_eq : splitChild? row12906Orientation.signs box12906_10_gram4_run0 0 0 0 4 (99607170267713) false = box12906_10_gram4_left := by decide +kernel

private def box12906_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_10_gram4_run0 0 0 0 4 (99607170267713) true).map Grid.toRows)
private def box12906_10_gram4_right : Option (Grid 12) := box12906_10_gram4_rightRows.map Grid.ofRows
private theorem box12906_10_gram4_right_eq : splitChild? row12906Orientation.signs box12906_10_gram4_run0 0 0 0 4 (99607170267713) true = box12906_10_gram4_right := by decide +kernel

private theorem box12906_10_gram5_run : box12906_10_gram4_left.bind (run row12906Orientation.signs 0 0x0) = box12906_10_gram4_left :=
  run_from_zero row12906Orientation.signs 0 box12906_10_gram4_left

private def box12906_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_10_gram4_left 0 0 0 6 (161990188302143) false).map Grid.toRows)
private def box12906_10_gram5_left : Option (Grid 12) := box12906_10_gram5_leftRows.map Grid.ofRows
private theorem box12906_10_gram5_left_eq : splitChild? row12906Orientation.signs box12906_10_gram4_left 0 0 0 6 (161990188302143) false = box12906_10_gram5_left := by decide +kernel

private def box12906_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_10_gram4_left 0 0 0 6 (161990188302143) true).map Grid.toRows)
private def box12906_10_gram5_right : Option (Grid 12) := box12906_10_gram5_rightRows.map Grid.ofRows
private theorem box12906_10_gram5_right_eq : splitChild? row12906Orientation.signs box12906_10_gram4_left 0 0 0 6 (161990188302143) true = box12906_10_gram5_right := by decide +kernel

private def box12906_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_gram5_left.bind (run row12906Orientation.signs 2 0x63808640))).map Grid.toRows)
private def box12906_10_gram6_run0 : Option (Grid 12) := box12906_10_gram6_run0Rows.map Grid.ofRows
private theorem box12906_10_gram6_run0_eq : (box12906_10_gram5_left.bind (run row12906Orientation.signs 2 0x63808640)) = box12906_10_gram6_run0 := by decide +kernel

private theorem box12906_10_gram6_run : box12906_10_gram5_left.bind (run row12906Orientation.signs 2 0x63808640) = box12906_10_gram6_run0 :=
  box12906_10_gram6_run0_eq

private def box12906_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_10_gram6_run0 0 0 0 4 (62006444565981) false).map Grid.toRows)
private def box12906_10_gram6_left : Option (Grid 12) := box12906_10_gram6_leftRows.map Grid.ofRows
private theorem box12906_10_gram6_left_eq : splitChild? row12906Orientation.signs box12906_10_gram6_run0 0 0 0 4 (62006444565981) false = box12906_10_gram6_left := by decide +kernel

private def box12906_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_10_gram6_run0 0 0 0 4 (62006444565981) true).map Grid.toRows)
private def box12906_10_gram6_right : Option (Grid 12) := box12906_10_gram6_rightRows.map Grid.ofRows
private theorem box12906_10_gram6_right_eq : splitChild? row12906Orientation.signs box12906_10_gram6_run0 0 0 0 4 (62006444565981) true = box12906_10_gram6_right := by decide +kernel

private def box12906_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_gram6_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210))).map Grid.toRows)
private def box12906_10_gram7_run0 : Option (Grid 12) := box12906_10_gram7_run0Rows.map Grid.ofRows
private theorem box12906_10_gram7_run0_eq : (box12906_10_gram6_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210)) = box12906_10_gram7_run0 := by decide +kernel

private theorem box12906_10_gram7_run : box12906_10_gram6_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210) = box12906_10_gram7_run0 :=
  box12906_10_gram7_run0_eq

def box12906_10_gram7 : Tree 12 := .close 8 0x43203210426363403240214043204210
private theorem box12906_10_gram7_checked : box12906_10_gram7.checkToFrom row12906Orientation.signs (fun _ => false) box12906_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box12906_10_gram7_run (by decide +kernel)

private def box12906_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_gram6_right.bind (run row12906Orientation.signs 31 0x2061603121602130612032616031632121306120321061949164216332616140214021306120321042639143324021402130936442636340324043104210))).map Grid.toRows)
private def box12906_10_gram8_run0 : Option (Grid 12) := box12906_10_gram8_run0Rows.map Grid.ofRows
private theorem box12906_10_gram8_run0_eq : (box12906_10_gram6_right.bind (run row12906Orientation.signs 31 0x2061603121602130612032616031632121306120321061949164216332616140214021306120321042639143324021402130936442636340324043104210)) = box12906_10_gram8_run0 := by decide +kernel

private theorem box12906_10_gram8_run : box12906_10_gram6_right.bind (run row12906Orientation.signs 31 0x2061603121602130612032616031632121306120321061949164216332616140214021306120321042639143324021402130936442636340324043104210) = box12906_10_gram8_run0 :=
  box12906_10_gram8_run0_eq

def box12906_10_gram8 : Tree 12 := .close 31 0x2061603121602130612032616031632121306120321061949164216332616140214021306120321042639143324021402130936442636340324043104210
private theorem box12906_10_gram8_checked : box12906_10_gram8.checkToFrom row12906Orientation.signs (fun _ => false) box12906_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box12906_10_gram8_run (by decide +kernel)

def box12906_10_gram6 : Tree 12 := .split 2 0x63808640 0 4 (62006444565981) box12906_10_gram7 box12906_10_gram8
private theorem box12906_10_gram6_checked : box12906_10_gram6.checkToFrom row12906Orientation.signs (fun _ => false) box12906_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box12906_10_gram6_run box12906_10_gram6_left_eq box12906_10_gram6_right_eq box12906_10_gram7_checked box12906_10_gram8_checked

private def box12906_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_gram5_right.bind (run row12906Orientation.signs 2 0x50626320))).map Grid.toRows)
private def box12906_10_gram9_run0 : Option (Grid 12) := box12906_10_gram9_run0Rows.map Grid.ofRows
private theorem box12906_10_gram9_run0_eq : (box12906_10_gram5_right.bind (run row12906Orientation.signs 2 0x50626320)) = box12906_10_gram9_run0 := by decide +kernel

private theorem box12906_10_gram9_run : box12906_10_gram5_right.bind (run row12906Orientation.signs 2 0x50626320) = box12906_10_gram9_run0 :=
  box12906_10_gram9_run0_eq

private def box12906_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_10_gram9_run0 0 0 0 4 (62006444565981) false).map Grid.toRows)
private def box12906_10_gram9_left : Option (Grid 12) := box12906_10_gram9_leftRows.map Grid.ofRows
private theorem box12906_10_gram9_left_eq : splitChild? row12906Orientation.signs box12906_10_gram9_run0 0 0 0 4 (62006444565981) false = box12906_10_gram9_left := by decide +kernel

private def box12906_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_10_gram9_run0 0 0 0 4 (62006444565981) true).map Grid.toRows)
private def box12906_10_gram9_right : Option (Grid 12) := box12906_10_gram9_rightRows.map Grid.ofRows
private theorem box12906_10_gram9_right_eq : splitChild? row12906Orientation.signs box12906_10_gram9_run0 0 0 0 4 (62006444565981) true = box12906_10_gram9_right := by decide +kernel

private def box12906_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_gram9_left.bind (run row12906Orientation.signs 8 0x42104263634021303210639421404320))).map Grid.toRows)
private def box12906_10_gram10_run0 : Option (Grid 12) := box12906_10_gram10_run0Rows.map Grid.ofRows
private theorem box12906_10_gram10_run0_eq : (box12906_10_gram9_left.bind (run row12906Orientation.signs 8 0x42104263634021303210639421404320)) = box12906_10_gram10_run0 := by decide +kernel

private theorem box12906_10_gram10_run : box12906_10_gram9_left.bind (run row12906Orientation.signs 8 0x42104263634021303210639421404320) = box12906_10_gram10_run0 :=
  box12906_10_gram10_run0_eq

def box12906_10_gram10 : Tree 12 := .close 8 0x42104263634021303210639421404320
private theorem box12906_10_gram10_checked : box12906_10_gram10.checkToFrom row12906Orientation.signs (fun _ => false) box12906_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box12906_10_gram10_run (by decide +kernel)

private def box12906_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_gram9_right.bind (run row12906Orientation.signs 13 0x2130321021402130532042633240421063402130639432404310))).map Grid.toRows)
private def box12906_10_gram11_run0 : Option (Grid 12) := box12906_10_gram11_run0Rows.map Grid.ofRows
private theorem box12906_10_gram11_run0_eq : (box12906_10_gram9_right.bind (run row12906Orientation.signs 13 0x2130321021402130532042633240421063402130639432404310)) = box12906_10_gram11_run0 := by decide +kernel

private theorem box12906_10_gram11_run : box12906_10_gram9_right.bind (run row12906Orientation.signs 13 0x2130321021402130532042633240421063402130639432404310) = box12906_10_gram11_run0 :=
  box12906_10_gram11_run0_eq

private def box12906_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_10_gram11_run0 0 0 0 6 (184920933208458) false).map Grid.toRows)
private def box12906_10_gram11_left : Option (Grid 12) := box12906_10_gram11_leftRows.map Grid.ofRows
private theorem box12906_10_gram11_left_eq : splitChild? row12906Orientation.signs box12906_10_gram11_run0 0 0 0 6 (184920933208458) false = box12906_10_gram11_left := by decide +kernel

private def box12906_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_10_gram11_run0 0 0 0 6 (184920933208458) true).map Grid.toRows)
private def box12906_10_gram11_right : Option (Grid 12) := box12906_10_gram11_rightRows.map Grid.ofRows
private theorem box12906_10_gram11_right_eq : splitChild? row12906Orientation.signs box12906_10_gram11_run0 0 0 0 6 (184920933208458) true = box12906_10_gram11_right := by decide +kernel

private def box12906_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_gram11_left.bind (run row12906Orientation.signs 32 0x206442534320321053a775a4a564a36474634263a543534276a1652121402130432042103210a3645164426371635142613276a121402130432061204210321061944263214021304320321091a6426321636340324061204210))).map Grid.toRows)
private def box12906_10_gram12_run0 : Option (Grid 12) := box12906_10_gram12_run0Rows.map Grid.ofRows
private theorem box12906_10_gram12_run0_eq : (box12906_10_gram11_left.bind (run row12906Orientation.signs 32 0x206442534320321053a775a4a564a36474634263a543534276a1652121402130432042103210a3645164426371635142613276a121402130432061204210321061944263214021304320321091a6426321636340324061204210)) = box12906_10_gram12_run0 := by decide +kernel

private def box12906_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_gram12_run0.bind (run row12906Orientation.signs 13 0x206442534320321053a775a4a564a36474634263a543534276a1))).map Grid.toRows)
private def box12906_10_gram12_run32 : Option (Grid 12) := box12906_10_gram12_run32Rows.map Grid.ofRows
private theorem box12906_10_gram12_run32_eq : (box12906_10_gram12_run0.bind (run row12906Orientation.signs 13 0x206442534320321053a775a4a564a36474634263a543534276a1)) = box12906_10_gram12_run32 := by decide +kernel

private theorem box12906_10_gram12_run : box12906_10_gram11_left.bind (run row12906Orientation.signs 45 0x206442534320321053a775a4a564a36474634263a543534276a1652121402130432042103210a3645164426371635142613276a121402130432061204210321061944263214021304320321091a6426321636340324061204210) = box12906_10_gram12_run32 :=
  run_from_eq row12906Orientation.signs 32 13 0x206442534320321053a775a4a564a36474634263a543534276a1652121402130432042103210a3645164426371635142613276a121402130432061204210321061944263214021304320321091a6426321636340324061204210 box12906_10_gram12_run0_eq (box12906_10_gram12_run32_eq)

def box12906_10_gram12 : Tree 12 := .close 45 0x206442534320321053a775a4a564a36474634263a543534276a1652121402130432042103210a3645164426371635142613276a121402130432061204210321061944263214021304320321091a6426321636340324061204210
private theorem box12906_10_gram12_checked : box12906_10_gram12.checkToFrom row12906Orientation.signs (fun _ => false) box12906_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box12906_10_gram12_run (by decide +kernel)

private def box12906_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_gram11_right.bind (run row12906Orientation.signs 11 0x421065922130321092a6a26321405364426363206120))).map Grid.toRows)
private def box12906_10_gram13_run0 : Option (Grid 12) := box12906_10_gram13_run0Rows.map Grid.ofRows
private theorem box12906_10_gram13_run0_eq : (box12906_10_gram11_right.bind (run row12906Orientation.signs 11 0x421065922130321092a6a26321405364426363206120)) = box12906_10_gram13_run0 := by decide +kernel

private theorem box12906_10_gram13_run : box12906_10_gram11_right.bind (run row12906Orientation.signs 11 0x421065922130321092a6a26321405364426363206120) = box12906_10_gram13_run0 :=
  box12906_10_gram13_run0_eq

private def box12906_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_10_gram13_run0 0 0 0 4 (80806807416847) false).map Grid.toRows)
private def box12906_10_gram13_left : Option (Grid 12) := box12906_10_gram13_leftRows.map Grid.ofRows
private theorem box12906_10_gram13_left_eq : splitChild? row12906Orientation.signs box12906_10_gram13_run0 0 0 0 4 (80806807416847) false = box12906_10_gram13_left := by decide +kernel

private def box12906_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_10_gram13_run0 0 0 0 4 (80806807416847) true).map Grid.toRows)
private def box12906_10_gram13_right : Option (Grid 12) := box12906_10_gram13_rightRows.map Grid.ofRows
private theorem box12906_10_gram13_right_eq : splitChild? row12906Orientation.signs box12906_10_gram13_run0 0 0 0 4 (80806807416847) true = box12906_10_gram13_right := by decide +kernel

private def box12906_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_gram13_left.bind (run row12906Orientation.signs 6 0x206460326340324043104210))).map Grid.toRows)
private def box12906_10_gram14_run0 : Option (Grid 12) := box12906_10_gram14_run0Rows.map Grid.ofRows
private theorem box12906_10_gram14_run0_eq : (box12906_10_gram13_left.bind (run row12906Orientation.signs 6 0x206460326340324043104210)) = box12906_10_gram14_run0 := by decide +kernel

private theorem box12906_10_gram14_run : box12906_10_gram13_left.bind (run row12906Orientation.signs 6 0x206460326340324043104210) = box12906_10_gram14_run0 :=
  box12906_10_gram14_run0_eq

def box12906_10_gram14 : Tree 12 := .close 6 0x206460326340324043104210
private theorem box12906_10_gram14_checked : box12906_10_gram14.checkToFrom row12906Orientation.signs (fun _ => false) box12906_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box12906_10_gram14_run (by decide +kernel)

private def box12906_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_gram13_right.bind (run row12906Orientation.signs 32 0x2064425353a775a4a5646532539795646532759053a770a37593a543504275905340a3649364a06490647463426370639043a0625062653276a163405340324061404310))).map Grid.toRows)
private def box12906_10_gram15_run0 : Option (Grid 12) := box12906_10_gram15_run0Rows.map Grid.ofRows
private theorem box12906_10_gram15_run0_eq : (box12906_10_gram13_right.bind (run row12906Orientation.signs 32 0x2064425353a775a4a5646532539795646532759053a770a37593a543504275905340a3649364a06490647463426370639043a0625062653276a163405340324061404310)) = box12906_10_gram15_run0 := by decide +kernel

private def box12906_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_gram15_run0.bind (run row12906Orientation.signs 2 0x20644253))).map Grid.toRows)
private def box12906_10_gram15_run32 : Option (Grid 12) := box12906_10_gram15_run32Rows.map Grid.ofRows
private theorem box12906_10_gram15_run32_eq : (box12906_10_gram15_run0.bind (run row12906Orientation.signs 2 0x20644253)) = box12906_10_gram15_run32 := by decide +kernel

private theorem box12906_10_gram15_run : box12906_10_gram13_right.bind (run row12906Orientation.signs 34 0x2064425353a775a4a5646532539795646532759053a770a37593a543504275905340a3649364a06490647463426370639043a0625062653276a163405340324061404310) = box12906_10_gram15_run32 :=
  run_from_eq row12906Orientation.signs 32 2 0x2064425353a775a4a5646532539795646532759053a770a37593a543504275905340a3649364a06490647463426370639043a0625062653276a163405340324061404310 box12906_10_gram15_run0_eq (box12906_10_gram15_run32_eq)

def box12906_10_gram15 : Tree 12 := .close 34 0x2064425353a775a4a5646532539795646532759053a770a37593a543504275905340a3649364a06490647463426370639043a0625062653276a163405340324061404310
private theorem box12906_10_gram15_checked : box12906_10_gram15.checkToFrom row12906Orientation.signs (fun _ => false) box12906_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box12906_10_gram15_run (by decide +kernel)

def box12906_10_gram13 : Tree 12 := .split 11 0x421065922130321092a6a26321405364426363206120 0 4 (80806807416847) box12906_10_gram14 box12906_10_gram15
private theorem box12906_10_gram13_checked : box12906_10_gram13.checkToFrom row12906Orientation.signs (fun _ => false) box12906_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box12906_10_gram13_run box12906_10_gram13_left_eq box12906_10_gram13_right_eq box12906_10_gram14_checked box12906_10_gram15_checked

def box12906_10_gram11 : Tree 12 := .split 13 0x2130321021402130532042633240421063402130639432404310 0 6 (184920933208458) box12906_10_gram12 box12906_10_gram13
private theorem box12906_10_gram11_checked : box12906_10_gram11.checkToFrom row12906Orientation.signs (fun _ => false) box12906_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box12906_10_gram11_run box12906_10_gram11_left_eq box12906_10_gram11_right_eq box12906_10_gram12_checked box12906_10_gram13_checked

def box12906_10_gram9 : Tree 12 := .split 2 0x50626320 0 4 (62006444565981) box12906_10_gram10 box12906_10_gram11
private theorem box12906_10_gram9_checked : box12906_10_gram9.checkToFrom row12906Orientation.signs (fun _ => false) box12906_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box12906_10_gram9_run box12906_10_gram9_left_eq box12906_10_gram9_right_eq box12906_10_gram10_checked box12906_10_gram11_checked

def box12906_10_gram5 : Tree 12 := .split 0 0x0 0 6 (161990188302143) box12906_10_gram6 box12906_10_gram9
private theorem box12906_10_gram5_checked : box12906_10_gram5.checkToFrom row12906Orientation.signs (fun _ => false) box12906_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box12906_10_gram5_run box12906_10_gram5_left_eq box12906_10_gram5_right_eq box12906_10_gram6_checked box12906_10_gram9_checked

private def box12906_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_gram4_right.bind (run row12906Orientation.signs 32 0x4352324053a775a4a394a56474634263425365326321934063403240214021304310421053a7a394a5644263a54376a1403165216321759093406340534032406140514021402130431042105097a39470a34263504240319340634032402130612043104210a3946394a09460949364906442639043536290414031632193406340324021402130431042106394516442636143904140319340634032402130431042106194a064426391439041403163403240213043106394914340313240431040314310))).map Grid.toRows)
private def box12906_10_gram16_run0 : Option (Grid 12) := box12906_10_gram16_run0Rows.map Grid.ofRows
private theorem box12906_10_gram16_run0_eq : (box12906_10_gram4_right.bind (run row12906Orientation.signs 32 0x4352324053a775a4a394a56474634263425365326321934063403240214021304310421053a7a394a5644263a54376a1403165216321759093406340534032406140514021402130431042105097a39470a34263504240319340634032402130612043104210a3946394a09460949364906442639043536290414031632193406340324021402130431042106394516442636143904140319340634032402130431042106194a064426391439041403163403240213043106394914340313240431040314310)) = box12906_10_gram16_run0 := by decide +kernel

private def box12906_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_gram16_run0.bind (run row12906Orientation.signs 32 0x4352324053a775a4a394a56474634263425365326321934063403240214021304310421053a7a394a5644263a54376a1403165216321759093406340534032406140514021402130431042105097a39470a34263504240319340634032402130612043104210a3946394a0946094936490644263904353629041403163219340634032402140))).map Grid.toRows)
private def box12906_10_gram16_run32 : Option (Grid 12) := box12906_10_gram16_run32Rows.map Grid.ofRows
private theorem box12906_10_gram16_run32_eq : (box12906_10_gram16_run0.bind (run row12906Orientation.signs 32 0x4352324053a775a4a394a56474634263425365326321934063403240214021304310421053a7a394a5644263a54376a1403165216321759093406340534032406140514021402130431042105097a39470a34263504240319340634032402130612043104210a3946394a0946094936490644263904353629041403163219340634032402140)) = box12906_10_gram16_run32 := by decide +kernel

private def box12906_10_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_gram16_run32.bind (run row12906Orientation.signs 32 0x4352324053a775a4a394a56474634263425365326321934063403240214021304310421053a7a394a5644263a54376a140316521632175909340634053403240614051402140))).map Grid.toRows)
private def box12906_10_gram16_run64 : Option (Grid 12) := box12906_10_gram16_run64Rows.map Grid.ofRows
private theorem box12906_10_gram16_run64_eq : (box12906_10_gram16_run32.bind (run row12906Orientation.signs 32 0x4352324053a775a4a394a56474634263425365326321934063403240214021304310421053a7a394a5644263a54376a140316521632175909340634053403240614051402140)) = box12906_10_gram16_run64 := by decide +kernel

private def box12906_10_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_10_gram16_run64.bind (run row12906Orientation.signs 3 0x4352324053a7))).map Grid.toRows)
private def box12906_10_gram16_run96 : Option (Grid 12) := box12906_10_gram16_run96Rows.map Grid.ofRows
private theorem box12906_10_gram16_run96_eq : (box12906_10_gram16_run64.bind (run row12906Orientation.signs 3 0x4352324053a7)) = box12906_10_gram16_run96 := by decide +kernel

private theorem box12906_10_gram16_run : box12906_10_gram4_right.bind (run row12906Orientation.signs 99 0x4352324053a775a4a394a56474634263425365326321934063403240214021304310421053a7a394a5644263a54376a1403165216321759093406340534032406140514021402130431042105097a39470a34263504240319340634032402130612043104210a3946394a09460949364906442639043536290414031632193406340324021402130431042106394516442636143904140319340634032402130431042106194a064426391439041403163403240213043106394914340313240431040314310) = box12906_10_gram16_run96 :=
  run_from_eq row12906Orientation.signs 32 67 0x4352324053a775a4a394a56474634263425365326321934063403240214021304310421053a7a394a5644263a54376a1403165216321759093406340534032406140514021402130431042105097a39470a34263504240319340634032402130612043104210a3946394a09460949364906442639043536290414031632193406340324021402130431042106394516442636143904140319340634032402130431042106194a064426391439041403163403240213043106394914340313240431040314310 box12906_10_gram16_run0_eq (run_from_eq row12906Orientation.signs 32 35 0x4352324053a775a4a394a56474634263425365326321934063403240214021304310421053a7a394a5644263a54376a1403165216321759093406340534032406140514021402130431042105097a39470a34263504240319340634032402130612043104210a3946394a0946094936490644263904353629041403163219340634032402140 box12906_10_gram16_run32_eq (run_from_eq row12906Orientation.signs 32 3 0x4352324053a775a4a394a56474634263425365326321934063403240214021304310421053a7a394a5644263a54376a140316521632175909340634053403240614051402140 box12906_10_gram16_run64_eq (box12906_10_gram16_run96_eq)))

def box12906_10_gram16 : Tree 12 := .close 99 0x4352324053a775a4a394a56474634263425365326321934063403240214021304310421053a7a394a5644263a54376a1403165216321759093406340534032406140514021402130431042105097a39470a34263504240319340634032402130612043104210a3946394a09460949364906442639043536290414031632193406340324021402130431042106394516442636143904140319340634032402130431042106194a064426391439041403163403240213043106394914340313240431040314310
private theorem box12906_10_gram16_checked : box12906_10_gram16.checkToFrom row12906Orientation.signs (fun _ => false) box12906_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box12906_10_gram16_run (by decide +kernel)

def box12906_10_gram4 : Tree 12 := .split 1 0x6320 0 4 (99607170267713) box12906_10_gram5 box12906_10_gram16
private theorem box12906_10_gram4_checked : box12906_10_gram4.checkToFrom row12906Orientation.signs (fun _ => false) box12906_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12906_10_gram4_run box12906_10_gram4_left_eq box12906_10_gram4_right_eq box12906_10_gram5_checked box12906_10_gram16_checked

def box12906_10_gram0 : Tree 12 := .split 10 0x2130321065922130321042a992a6403161a4a564 0 6 (116128698489512) box12906_10_gram1 box12906_10_gram4
private theorem box12906_10_gram0_checked : box12906_10_gram0.checkToFrom row12906Orientation.signs (fun _ => false) box12906_10_start = true :=
  Tree.checkToFrom_split_eq box12906_10_gram0_run box12906_10_gram0_left_eq box12906_10_gram0_right_eq box12906_10_gram1_checked box12906_10_gram4_checked

def box12906_10 : CoherenceTree 12 := .box box12906_10_gram0

theorem box12906_10_checked : box12906_10.withAngles row12906Pattern row12906Orientation.signs row12906Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12906Pattern) (s := row12906Orientation.signs) (cuts := row12906Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12906_10_gram0)
    box12906_10_start_eq box12906_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
