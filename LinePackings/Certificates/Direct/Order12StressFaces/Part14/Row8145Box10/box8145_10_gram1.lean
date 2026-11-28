module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box10.Bounds

/-! # Gram checks for row 8145 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_10_gram1_run : box8145_10_gram0_left.bind (run row8145Orientation.signs 0 0x0) = box8145_10_gram0_left :=
  run_from_zero row8145Orientation.signs 0 box8145_10_gram0_left

private def box8145_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram0_left 0 0 5 6 (109098606414040) false).map Grid.toRows)
private def box8145_10_gram1_left : Option (Grid 12) := box8145_10_gram1_leftRows.map Grid.ofRows
private theorem box8145_10_gram1_left_eq : splitChild? row8145Orientation.signs box8145_10_gram0_left 0 0 5 6 (109098606414040) false = box8145_10_gram1_left := by decide +kernel

private def box8145_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram0_left 0 0 5 6 (109098606414040) true).map Grid.toRows)
private def box8145_10_gram1_right : Option (Grid 12) := box8145_10_gram1_rightRows.map Grid.ofRows
private theorem box8145_10_gram1_right_eq : splitChild? row8145Orientation.signs box8145_10_gram0_left 0 0 5 6 (109098606414040) true = box8145_10_gram1_right := by decide +kernel

private def box8145_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram1_left.bind (run row8145Orientation.signs 1 0x8165))).map Grid.toRows)
private def box8145_10_gram2_run0 : Option (Grid 12) := box8145_10_gram2_run0Rows.map Grid.ofRows
private theorem box8145_10_gram2_run0_eq : (box8145_10_gram1_left.bind (run row8145Orientation.signs 1 0x8165)) = box8145_10_gram2_run0 := by decide +kernel

private theorem box8145_10_gram2_run : box8145_10_gram1_left.bind (run row8145Orientation.signs 1 0x8165) = box8145_10_gram2_run0 :=
  box8145_10_gram2_run0_eq

private def box8145_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram2_run0 0 0 1 5 (-6415420491205) false).map Grid.toRows)
private def box8145_10_gram2_left : Option (Grid 12) := box8145_10_gram2_leftRows.map Grid.ofRows
private theorem box8145_10_gram2_left_eq : splitChild? row8145Orientation.signs box8145_10_gram2_run0 0 0 1 5 (-6415420491205) false = box8145_10_gram2_left := by decide +kernel

private def box8145_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram2_run0 0 0 1 5 (-6415420491205) true).map Grid.toRows)
private def box8145_10_gram2_right : Option (Grid 12) := box8145_10_gram2_rightRows.map Grid.ofRows
private theorem box8145_10_gram2_right_eq : splitChild? row8145Orientation.signs box8145_10_gram2_run0 0 0 1 5 (-6415420491205) true = box8145_10_gram2_right := by decide +kernel

private def box8145_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram2_left.bind (run row8145Orientation.signs 32 0x51a8a198a1849154a15281425142a46142518541542182a6a1846184218461542154a15281425142a4618651425182416521542182a68165a18421842154a1525142a46186516521542182a6a1958165a184218491428651824182a6a265816521545461865192516521))).map Grid.toRows)
private def box8145_10_gram3_run0 : Option (Grid 12) := box8145_10_gram3_run0Rows.map Grid.ofRows
private theorem box8145_10_gram3_run0_eq : (box8145_10_gram2_left.bind (run row8145Orientation.signs 32 0x51a8a198a1849154a15281425142a46142518541542182a6a1846184218461542154a15281425142a4618651425182416521542182a68165a18421842154a1525142a46186516521542182a6a1958165a184218491428651824182a6a265816521545461865192516521)) = box8145_10_gram3_run0 := by decide +kernel

private def box8145_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram3_run0.bind (run row8145Orientation.signs 21 0x51a8a198a1849154a15281425142a46142518541542182a6a1846184218461542154a15281425142a461))).map Grid.toRows)
private def box8145_10_gram3_run32 : Option (Grid 12) := box8145_10_gram3_run32Rows.map Grid.ofRows
private theorem box8145_10_gram3_run32_eq : (box8145_10_gram3_run0.bind (run row8145Orientation.signs 21 0x51a8a198a1849154a15281425142a46142518541542182a6a1846184218461542154a15281425142a461)) = box8145_10_gram3_run32 := by decide +kernel

private theorem box8145_10_gram3_run : box8145_10_gram2_left.bind (run row8145Orientation.signs 53 0x51a8a198a1849154a15281425142a46142518541542182a6a1846184218461542154a15281425142a4618651425182416521542182a68165a18421842154a1525142a46186516521542182a6a1958165a184218491428651824182a6a265816521545461865192516521) = box8145_10_gram3_run32 :=
  run_from_eq row8145Orientation.signs 32 21 0x51a8a198a1849154a15281425142a46142518541542182a6a1846184218461542154a15281425142a4618651425182416521542182a68165a18421842154a1525142a46186516521542182a6a1958165a184218491428651824182a6a265816521545461865192516521 box8145_10_gram3_run0_eq (box8145_10_gram3_run32_eq)

def box8145_10_gram3 : Tree 12 := .close 53 0x51a8a198a1849154a15281425142a46142518541542182a6a1846184218461542154a15281425142a4618651425182416521542182a68165a18421842154a1525142a46186516521542182a6a1958165a184218491428651824182a6a265816521545461865192516521
private theorem box8145_10_gram3_checked : box8145_10_gram3.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box8145_10_gram3_run (by decide +kernel)

private def box8145_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram2_right.bind (run row8145Orientation.signs 1 0x5461))).map Grid.toRows)
private def box8145_10_gram4_run0 : Option (Grid 12) := box8145_10_gram4_run0Rows.map Grid.ofRows
private theorem box8145_10_gram4_run0_eq : (box8145_10_gram2_right.bind (run row8145Orientation.signs 1 0x5461)) = box8145_10_gram4_run0 := by decide +kernel

private theorem box8145_10_gram4_run : box8145_10_gram2_right.bind (run row8145Orientation.signs 1 0x5461) = box8145_10_gram4_run0 :=
  box8145_10_gram4_run0_eq

private def box8145_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram4_run0 0 0 4 5 (87702682642977) false).map Grid.toRows)
private def box8145_10_gram4_left : Option (Grid 12) := box8145_10_gram4_leftRows.map Grid.ofRows
private theorem box8145_10_gram4_left_eq : splitChild? row8145Orientation.signs box8145_10_gram4_run0 0 0 4 5 (87702682642977) false = box8145_10_gram4_left := by decide +kernel

private def box8145_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram4_run0 0 0 4 5 (87702682642977) true).map Grid.toRows)
private def box8145_10_gram4_right : Option (Grid 12) := box8145_10_gram4_rightRows.map Grid.ofRows
private theorem box8145_10_gram4_right_eq : splitChild? row8145Orientation.signs box8145_10_gram4_run0 0 0 4 5 (87702682642977) true = box8145_10_gram4_right := by decide +kernel

private theorem box8145_10_gram5_run : box8145_10_gram4_left.bind (run row8145Orientation.signs 0 0x0) = box8145_10_gram4_left :=
  run_from_zero row8145Orientation.signs 0 box8145_10_gram4_left

private def box8145_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram4_left 0 0 5 6 (66752162639145) false).map Grid.toRows)
private def box8145_10_gram5_left : Option (Grid 12) := box8145_10_gram5_leftRows.map Grid.ofRows
private theorem box8145_10_gram5_left_eq : splitChild? row8145Orientation.signs box8145_10_gram4_left 0 0 5 6 (66752162639145) false = box8145_10_gram5_left := by decide +kernel

private def box8145_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram4_left 0 0 5 6 (66752162639145) true).map Grid.toRows)
private def box8145_10_gram5_right : Option (Grid 12) := box8145_10_gram5_rightRows.map Grid.ofRows
private theorem box8145_10_gram5_right_eq : splitChild? row8145Orientation.signs box8145_10_gram4_left 0 0 5 6 (66752162639145) true = box8145_10_gram5_right := by decide +kernel

private def box8145_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram5_left.bind (run row8145Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box8145_10_gram6_run0 : Option (Grid 12) := box8145_10_gram6_run0Rows.map Grid.ofRows
private theorem box8145_10_gram6_run0_eq : (box8145_10_gram5_left.bind (run row8145Orientation.signs 2 0xa652a265)) = box8145_10_gram6_run0 := by decide +kernel

private theorem box8145_10_gram6_run : box8145_10_gram5_left.bind (run row8145Orientation.signs 2 0xa652a265) = box8145_10_gram6_run0 :=
  box8145_10_gram6_run0_eq

def box8145_10_gram6 : Tree 12 := .close 2 0xa652a265
private theorem box8145_10_gram6_checked : box8145_10_gram6.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box8145_10_gram6_run (by decide +kernel)

private def box8145_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram5_right.bind (run row8145Orientation.signs 2 0xa2658654))).map Grid.toRows)
private def box8145_10_gram7_run0 : Option (Grid 12) := box8145_10_gram7_run0Rows.map Grid.ofRows
private theorem box8145_10_gram7_run0_eq : (box8145_10_gram5_right.bind (run row8145Orientation.signs 2 0xa2658654)) = box8145_10_gram7_run0 := by decide +kernel

private theorem box8145_10_gram7_run : box8145_10_gram5_right.bind (run row8145Orientation.signs 2 0xa2658654) = box8145_10_gram7_run0 :=
  box8145_10_gram7_run0_eq

private def box8145_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram7_run0 0 0 1 5 (29295762609791) false).map Grid.toRows)
private def box8145_10_gram7_left : Option (Grid 12) := box8145_10_gram7_leftRows.map Grid.ofRows
private theorem box8145_10_gram7_left_eq : splitChild? row8145Orientation.signs box8145_10_gram7_run0 0 0 1 5 (29295762609791) false = box8145_10_gram7_left := by decide +kernel

private def box8145_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram7_run0 0 0 1 5 (29295762609791) true).map Grid.toRows)
private def box8145_10_gram7_right : Option (Grid 12) := box8145_10_gram7_rightRows.map Grid.ofRows
private theorem box8145_10_gram7_right_eq : splitChild? row8145Orientation.signs box8145_10_gram7_run0 0 0 1 5 (29295762609791) true = box8145_10_gram7_right := by decide +kernel

private def box8145_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram7_left.bind (run row8145Orientation.signs 8 0xa461a184a461a184a461a1658165a152))).map Grid.toRows)
private def box8145_10_gram8_run0 : Option (Grid 12) := box8145_10_gram8_run0Rows.map Grid.ofRows
private theorem box8145_10_gram8_run0_eq : (box8145_10_gram7_left.bind (run row8145Orientation.signs 8 0xa461a184a461a184a461a1658165a152)) = box8145_10_gram8_run0 := by decide +kernel

private theorem box8145_10_gram8_run : box8145_10_gram7_left.bind (run row8145Orientation.signs 8 0xa461a184a461a184a461a1658165a152) = box8145_10_gram8_run0 :=
  box8145_10_gram8_run0_eq

private def box8145_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram8_run0 0 0 4 5 (56054200753613) false).map Grid.toRows)
private def box8145_10_gram8_left : Option (Grid 12) := box8145_10_gram8_leftRows.map Grid.ofRows
private theorem box8145_10_gram8_left_eq : splitChild? row8145Orientation.signs box8145_10_gram8_run0 0 0 4 5 (56054200753613) false = box8145_10_gram8_left := by decide +kernel

private def box8145_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram8_run0 0 0 4 5 (56054200753613) true).map Grid.toRows)
private def box8145_10_gram8_right : Option (Grid 12) := box8145_10_gram8_rightRows.map Grid.ofRows
private theorem box8145_10_gram8_right_eq : splitChild? row8145Orientation.signs box8145_10_gram8_run0 0 0 4 5 (56054200753613) true = box8145_10_gram8_right := by decide +kernel

private def box8145_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram8_left.bind (run row8145Orientation.signs 21 0x658185618651854185a681a686a5a165a18461848651854181a686a5a184865185418165865461548541))).map Grid.toRows)
private def box8145_10_gram9_run0 : Option (Grid 12) := box8145_10_gram9_run0Rows.map Grid.ofRows
private theorem box8145_10_gram9_run0_eq : (box8145_10_gram8_left.bind (run row8145Orientation.signs 21 0x658185618651854185a681a686a5a165a18461848651854181a686a5a184865185418165865461548541)) = box8145_10_gram9_run0 := by decide +kernel

private theorem box8145_10_gram9_run : box8145_10_gram8_left.bind (run row8145Orientation.signs 21 0x658185618651854185a681a686a5a165a18461848651854181a686a5a184865185418165865461548541) = box8145_10_gram9_run0 :=
  box8145_10_gram9_run0_eq

def box8145_10_gram9 : Tree 12 := .close 21 0x658185618651854185a681a686a5a165a18461848651854181a686a5a184865185418165865461548541
private theorem box8145_10_gram9_checked : box8145_10_gram9.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box8145_10_gram9_run (by decide +kernel)

private def box8145_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram8_right.bind (run row8145Orientation.signs 12 0x91a8a19881a6a165a18491649654865491546154a4526541))).map Grid.toRows)
private def box8145_10_gram10_run0 : Option (Grid 12) := box8145_10_gram10_run0Rows.map Grid.ofRows
private theorem box8145_10_gram10_run0_eq : (box8145_10_gram8_right.bind (run row8145Orientation.signs 12 0x91a8a19881a6a165a18491649654865491546154a4526541)) = box8145_10_gram10_run0 := by decide +kernel

private theorem box8145_10_gram10_run : box8145_10_gram8_right.bind (run row8145Orientation.signs 12 0x91a8a19881a6a165a18491649654865491546154a4526541) = box8145_10_gram10_run0 :=
  box8145_10_gram10_run0_eq

def box8145_10_gram10 : Tree 12 := .close 12 0x91a8a19881a6a165a18491649654865491546154a4526541
private theorem box8145_10_gram10_checked : box8145_10_gram10.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box8145_10_gram10_run (by decide +kernel)

def box8145_10_gram8 : Tree 12 := .split 8 0xa461a184a461a184a461a1658165a152 4 5 (56054200753613) box8145_10_gram9 box8145_10_gram10
private theorem box8145_10_gram8_checked : box8145_10_gram8.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box8145_10_gram8_run box8145_10_gram8_left_eq box8145_10_gram8_right_eq box8145_10_gram9_checked box8145_10_gram10_checked

private def box8145_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram7_right.bind (run row8145Orientation.signs 1 0xa152))).map Grid.toRows)
private def box8145_10_gram11_run0 : Option (Grid 12) := box8145_10_gram11_run0Rows.map Grid.ofRows
private theorem box8145_10_gram11_run0_eq : (box8145_10_gram7_right.bind (run row8145Orientation.signs 1 0xa152)) = box8145_10_gram11_run0 := by decide +kernel

private theorem box8145_10_gram11_run : box8145_10_gram7_right.bind (run row8145Orientation.signs 1 0xa152) = box8145_10_gram11_run0 :=
  box8145_10_gram11_run0_eq

private def box8145_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram11_run0 0 0 4 5 (56054200753613) false).map Grid.toRows)
private def box8145_10_gram11_left : Option (Grid 12) := box8145_10_gram11_leftRows.map Grid.ofRows
private theorem box8145_10_gram11_left_eq : splitChild? row8145Orientation.signs box8145_10_gram11_run0 0 0 4 5 (56054200753613) false = box8145_10_gram11_left := by decide +kernel

private def box8145_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram11_run0 0 0 4 5 (56054200753613) true).map Grid.toRows)
private def box8145_10_gram11_right : Option (Grid 12) := box8145_10_gram11_rightRows.map Grid.ofRows
private theorem box8145_10_gram11_right_eq : splitChild? row8145Orientation.signs box8145_10_gram11_run0 0 0 4 5 (56054200753613) true = box8145_10_gram11_right := by decide +kernel

private def box8145_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram11_left.bind (run row8145Orientation.signs 32 0x312032b8b3a8b298a397b38782a5218497a3b2839382a36283428541634182419321632143212130321093b7b387a38782a52184438281528342854193418241432121304310321082a581652184854182412130321086a582a5816521848654825485412130321086a58165218486548254854186a582a581658654854186a58165854186a581658654854181658654854181658654854186b981659654865492549154))).map Grid.toRows)
private def box8145_10_gram12_run0 : Option (Grid 12) := box8145_10_gram12_run0Rows.map Grid.ofRows
private theorem box8145_10_gram12_run0_eq : (box8145_10_gram11_left.bind (run row8145Orientation.signs 32 0x312032b8b3a8b298a397b38782a5218497a3b2839382a36283428541634182419321632143212130321093b7b387a38782a52184438281528342854193418241432121304310321082a581652184854182412130321086a582a5816521848654825485412130321086a58165218486548254854186a582a581658654854186a58165854186a581658654854181658654854181658654854186b981659654865492549154)) = box8145_10_gram12_run0 := by decide +kernel

private def box8145_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram12_run0.bind (run row8145Orientation.signs 32 0x312032b8b3a8b298a397b38782a5218497a3b2839382a36283428541634182419321632143212130321093b7b387a38782a52184438281528342854193418241432121304310321082a581652184854182412130321086a582a581652184865482548541))).map Grid.toRows)
private def box8145_10_gram12_run32 : Option (Grid 12) := box8145_10_gram12_run32Rows.map Grid.ofRows
private theorem box8145_10_gram12_run32_eq : (box8145_10_gram12_run0.bind (run row8145Orientation.signs 32 0x312032b8b3a8b298a397b38782a5218497a3b2839382a36283428541634182419321632143212130321093b7b387a38782a52184438281528342854193418241432121304310321082a581652184854182412130321086a582a581652184865482548541)) = box8145_10_gram12_run32 := by decide +kernel

private def box8145_10_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram12_run32.bind (run row8145Orientation.signs 18 0x312032b8b3a8b298a397b38782a5218497a3b2839382a362834285416341824193216321))).map Grid.toRows)
private def box8145_10_gram12_run64 : Option (Grid 12) := box8145_10_gram12_run64Rows.map Grid.ofRows
private theorem box8145_10_gram12_run64_eq : (box8145_10_gram12_run32.bind (run row8145Orientation.signs 18 0x312032b8b3a8b298a397b38782a5218497a3b2839382a362834285416341824193216321)) = box8145_10_gram12_run64 := by decide +kernel

private theorem box8145_10_gram12_run : box8145_10_gram11_left.bind (run row8145Orientation.signs 82 0x312032b8b3a8b298a397b38782a5218497a3b2839382a36283428541634182419321632143212130321093b7b387a38782a52184438281528342854193418241432121304310321082a581652184854182412130321086a582a5816521848654825485412130321086a58165218486548254854186a582a581658654854186a58165854186a581658654854181658654854181658654854186b981659654865492549154) = box8145_10_gram12_run64 :=
  run_from_eq row8145Orientation.signs 32 50 0x312032b8b3a8b298a397b38782a5218497a3b2839382a36283428541634182419321632143212130321093b7b387a38782a52184438281528342854193418241432121304310321082a581652184854182412130321086a582a5816521848654825485412130321086a58165218486548254854186a582a581658654854186a58165854186a581658654854181658654854181658654854186b981659654865492549154 box8145_10_gram12_run0_eq (run_from_eq row8145Orientation.signs 32 18 0x312032b8b3a8b298a397b38782a5218497a3b2839382a36283428541634182419321632143212130321093b7b387a38782a52184438281528342854193418241432121304310321082a581652184854182412130321086a582a581652184865482548541 box8145_10_gram12_run32_eq (box8145_10_gram12_run64_eq))

def box8145_10_gram12 : Tree 12 := .close 82 0x312032b8b3a8b298a397b38782a5218497a3b2839382a36283428541634182419321632143212130321093b7b387a38782a52184438281528342854193418241432121304310321082a581652184854182412130321086a582a5816521848654825485412130321086a58165218486548254854186a582a581658654854186a58165854186a581658654854181658654854181658654854186b981659654865492549154
private theorem box8145_10_gram12_checked : box8145_10_gram12.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box8145_10_gram12_run (by decide +kernel)

private def box8145_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram11_right.bind (run row8145Orientation.signs 30 0x107370a9a062a052905160515021213032102184914282912130321071a981a6a18421848192829182a9a4b882a6b465a165865492549154a4525042))).map Grid.toRows)
private def box8145_10_gram13_run0 : Option (Grid 12) := box8145_10_gram13_run0Rows.map Grid.ofRows
private theorem box8145_10_gram13_run0_eq : (box8145_10_gram11_right.bind (run row8145Orientation.signs 30 0x107370a9a062a052905160515021213032102184914282912130321071a981a6a18421848192829182a9a4b882a6b465a165865492549154a4525042)) = box8145_10_gram13_run0 := by decide +kernel

private theorem box8145_10_gram13_run : box8145_10_gram11_right.bind (run row8145Orientation.signs 30 0x107370a9a062a052905160515021213032102184914282912130321071a981a6a18421848192829182a9a4b882a6b465a165865492549154a4525042) = box8145_10_gram13_run0 :=
  box8145_10_gram13_run0_eq

def box8145_10_gram13 : Tree 12 := .close 30 0x107370a9a062a052905160515021213032102184914282912130321071a981a6a18421848192829182a9a4b882a6b465a165865492549154a4525042
private theorem box8145_10_gram13_checked : box8145_10_gram13.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box8145_10_gram13_run (by decide +kernel)

def box8145_10_gram11 : Tree 12 := .split 1 0xa152 4 5 (56054200753613) box8145_10_gram12 box8145_10_gram13
private theorem box8145_10_gram11_checked : box8145_10_gram11.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box8145_10_gram11_run box8145_10_gram11_left_eq box8145_10_gram11_right_eq box8145_10_gram12_checked box8145_10_gram13_checked

def box8145_10_gram7 : Tree 12 := .split 2 0xa2658654 1 5 (29295762609791) box8145_10_gram8 box8145_10_gram11
private theorem box8145_10_gram7_checked : box8145_10_gram7.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box8145_10_gram7_run box8145_10_gram7_left_eq box8145_10_gram7_right_eq box8145_10_gram8_checked box8145_10_gram11_checked

def box8145_10_gram5 : Tree 12 := .split 0 0x0 5 6 (66752162639145) box8145_10_gram6 box8145_10_gram7
private theorem box8145_10_gram5_checked : box8145_10_gram5.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box8145_10_gram5_run box8145_10_gram5_left_eq box8145_10_gram5_right_eq box8145_10_gram6_checked box8145_10_gram7_checked

private def box8145_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram4_right.bind (run row8145Orientation.signs 32 0x4295921090a721849154a0525142504242519041703154215021402171302130321071a92184915482a982a6a26586545142925165417031542171302130321071a9a1842184915421549142514254617031713081a971a982a6a1842184865491425142546182a681652184865482549154a152514254616541816521845142703171a98165a1842184a452a152854282a6a26581658654825491542154854254616541a4b882a6b465a26551648654))).map Grid.toRows)
private def box8145_10_gram14_run0 : Option (Grid 12) := box8145_10_gram14_run0Rows.map Grid.ofRows
private theorem box8145_10_gram14_run0_eq : (box8145_10_gram4_right.bind (run row8145Orientation.signs 32 0x4295921090a721849154a0525142504242519041703154215021402171302130321071a92184915482a982a6a26586545142925165417031542171302130321071a9a1842184915421549142514254617031713081a971a982a6a1842184865491425142546182a681652184865482549154a152514254616541816521845142703171a98165a1842184a452a152854282a6a26581658654825491542154854254616541a4b882a6b465a26551648654)) = box8145_10_gram14_run0 := by decide +kernel

private def box8145_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram14_run0.bind (run row8145Orientation.signs 32 0x4295921090a721849154a0525142504242519041703154215021402171302130321071a92184915482a982a6a26586545142925165417031542171302130321071a9a1842184915421549142514254617031713081a971a982a6a1842184865491425142546182a68165218486548254))).map Grid.toRows)
private def box8145_10_gram14_run32 : Option (Grid 12) := box8145_10_gram14_run32Rows.map Grid.ofRows
private theorem box8145_10_gram14_run32_eq : (box8145_10_gram14_run0.bind (run row8145Orientation.signs 32 0x4295921090a721849154a0525142504242519041703154215021402171302130321071a92184915482a982a6a26586545142925165417031542171302130321071a9a1842184915421549142514254617031713081a971a982a6a1842184865491425142546182a68165218486548254)) = box8145_10_gram14_run32 := by decide +kernel

private def box8145_10_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram14_run32.bind (run row8145Orientation.signs 24 0x4295921090a721849154a0525142504242519041703154215021402171302130321071a92184915482a982a6a2658654))).map Grid.toRows)
private def box8145_10_gram14_run64 : Option (Grid 12) := box8145_10_gram14_run64Rows.map Grid.ofRows
private theorem box8145_10_gram14_run64_eq : (box8145_10_gram14_run32.bind (run row8145Orientation.signs 24 0x4295921090a721849154a0525142504242519041703154215021402171302130321071a92184915482a982a6a2658654)) = box8145_10_gram14_run64 := by decide +kernel

private theorem box8145_10_gram14_run : box8145_10_gram4_right.bind (run row8145Orientation.signs 88 0x4295921090a721849154a0525142504242519041703154215021402171302130321071a92184915482a982a6a26586545142925165417031542171302130321071a9a1842184915421549142514254617031713081a971a982a6a1842184865491425142546182a681652184865482549154a152514254616541816521845142703171a98165a1842184a452a152854282a6a26581658654825491542154854254616541a4b882a6b465a26551648654) = box8145_10_gram14_run64 :=
  run_from_eq row8145Orientation.signs 32 56 0x4295921090a721849154a0525142504242519041703154215021402171302130321071a92184915482a982a6a26586545142925165417031542171302130321071a9a1842184915421549142514254617031713081a971a982a6a1842184865491425142546182a681652184865482549154a152514254616541816521845142703171a98165a1842184a452a152854282a6a26581658654825491542154854254616541a4b882a6b465a26551648654 box8145_10_gram14_run0_eq (run_from_eq row8145Orientation.signs 32 24 0x4295921090a721849154a0525142504242519041703154215021402171302130321071a92184915482a982a6a26586545142925165417031542171302130321071a9a1842184915421549142514254617031713081a971a982a6a1842184865491425142546182a68165218486548254 box8145_10_gram14_run32_eq (box8145_10_gram14_run64_eq))

def box8145_10_gram14 : Tree 12 := .close 88 0x4295921090a721849154a0525142504242519041703154215021402171302130321071a92184915482a982a6a26586545142925165417031542171302130321071a9a1842184915421549142514254617031713081a971a982a6a1842184865491425142546182a681652184865482549154a152514254616541816521845142703171a98165a1842184a452a152854282a6a26581658654825491542154854254616541a4b882a6b465a26551648654
private theorem box8145_10_gram14_checked : box8145_10_gram14.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box8145_10_gram14_run (by decide +kernel)

def box8145_10_gram4 : Tree 12 := .split 1 0x5461 4 5 (87702682642977) box8145_10_gram5 box8145_10_gram14
private theorem box8145_10_gram4_checked : box8145_10_gram4.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box8145_10_gram4_run box8145_10_gram4_left_eq box8145_10_gram4_right_eq box8145_10_gram5_checked box8145_10_gram14_checked

def box8145_10_gram2 : Tree 12 := .split 1 0x8165 1 5 (-6415420491205) box8145_10_gram3 box8145_10_gram4
private theorem box8145_10_gram2_checked : box8145_10_gram2.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box8145_10_gram2_run box8145_10_gram2_left_eq box8145_10_gram2_right_eq box8145_10_gram3_checked box8145_10_gram4_checked

private def box8145_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram1_right.bind (run row8145Orientation.signs 14 0x96b881b5a195b194b164916486545461a4b874b896a5b46575645164))).map Grid.toRows)
private def box8145_10_gram15_run0 : Option (Grid 12) := box8145_10_gram15_run0Rows.map Grid.ofRows
private theorem box8145_10_gram15_run0_eq : (box8145_10_gram1_right.bind (run row8145Orientation.signs 14 0x96b881b5a195b194b164916486545461a4b874b896a5b46575645164)) = box8145_10_gram15_run0 := by decide +kernel

private theorem box8145_10_gram15_run : box8145_10_gram1_right.bind (run row8145Orientation.signs 14 0x96b881b5a195b194b164916486545461a4b874b896a5b46575645164) = box8145_10_gram15_run0 :=
  box8145_10_gram15_run0_eq

private def box8145_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram15_run0 0 0 5 6 (146058041335572) false).map Grid.toRows)
private def box8145_10_gram15_left : Option (Grid 12) := box8145_10_gram15_leftRows.map Grid.ofRows
private theorem box8145_10_gram15_left_eq : splitChild? row8145Orientation.signs box8145_10_gram15_run0 0 0 5 6 (146058041335572) false = box8145_10_gram15_left := by decide +kernel

private def box8145_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram15_run0 0 0 5 6 (146058041335572) true).map Grid.toRows)
private def box8145_10_gram15_right : Option (Grid 12) := box8145_10_gram15_rightRows.map Grid.ofRows
private theorem box8145_10_gram15_right_eq : splitChild? row8145Orientation.signs box8145_10_gram15_run0 0 0 5 6 (146058041335572) true = box8145_10_gram15_right := by decide +kernel

private def box8145_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram15_left.bind (run row8145Orientation.signs 30 0x2073724370434382834282414321402121304310321072a982a681a621a6a165a1849254a15254612130321086b951a621a681b572a5a265a184b154))).map Grid.toRows)
private def box8145_10_gram16_run0 : Option (Grid 12) := box8145_10_gram16_run0Rows.map Grid.ofRows
private theorem box8145_10_gram16_run0_eq : (box8145_10_gram15_left.bind (run row8145Orientation.signs 30 0x2073724370434382834282414321402121304310321072a982a681a621a6a165a1849254a15254612130321086b951a621a681b572a5a265a184b154)) = box8145_10_gram16_run0 := by decide +kernel

private theorem box8145_10_gram16_run : box8145_10_gram15_left.bind (run row8145Orientation.signs 30 0x2073724370434382834282414321402121304310321072a982a681a621a6a165a1849254a15254612130321086b951a621a681b572a5a265a184b154) = box8145_10_gram16_run0 :=
  box8145_10_gram16_run0_eq

def box8145_10_gram16 : Tree 12 := .close 30 0x2073724370434382834282414321402121304310321072a982a681a621a6a165a1849254a15254612130321086b951a621a681b572a5a265a184b154
private theorem box8145_10_gram16_checked : box8145_10_gram16.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box8145_10_gram16_run (by decide +kernel)

private def box8145_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram15_right.bind (run row8145Orientation.signs 1 0x9065))).map Grid.toRows)
private def box8145_10_gram17_run0 : Option (Grid 12) := box8145_10_gram17_run0Rows.map Grid.ofRows
private theorem box8145_10_gram17_run0_eq : (box8145_10_gram15_right.bind (run row8145Orientation.signs 1 0x9065)) = box8145_10_gram17_run0 := by decide +kernel

private theorem box8145_10_gram17_run : box8145_10_gram15_right.bind (run row8145Orientation.signs 1 0x9065) = box8145_10_gram17_run0 :=
  box8145_10_gram17_run0_eq

def box8145_10_gram17 : Tree 12 := .close 1 0x9065
private theorem box8145_10_gram17_checked : box8145_10_gram17.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box8145_10_gram17_run (by decide +kernel)

def box8145_10_gram15 : Tree 12 := .split 14 0x96b881b5a195b194b164916486545461a4b874b896a5b46575645164 5 6 (146058041335572) box8145_10_gram16 box8145_10_gram17
private theorem box8145_10_gram15_checked : box8145_10_gram15.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box8145_10_gram15_run box8145_10_gram15_left_eq box8145_10_gram15_right_eq box8145_10_gram16_checked box8145_10_gram17_checked

def box8145_10_gram1 : Tree 12 := .split 0 0x0 5 6 (109098606414040) box8145_10_gram2 box8145_10_gram15
theorem box8145_10_gram1_checked : box8145_10_gram1.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box8145_10_gram1_run box8145_10_gram1_left_eq box8145_10_gram1_right_eq box8145_10_gram2_checked box8145_10_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
