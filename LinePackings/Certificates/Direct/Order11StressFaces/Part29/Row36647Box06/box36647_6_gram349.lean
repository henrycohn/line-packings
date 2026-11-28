module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_6_gram349_run : box36647_6_gram1_right.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram1_right :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram1_right

private def box36647_6_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram1_right 0 0 5 6 (95469058943211) false).map Grid.toRows)
private def box36647_6_gram349_left : Option (Grid 11) := box36647_6_gram349_leftRows.map Grid.ofRows
private theorem box36647_6_gram349_left_eq : splitChild? row36647Orientation.signs box36647_6_gram1_right 0 0 5 6 (95469058943211) false = box36647_6_gram349_left := by decide +kernel

private def box36647_6_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram1_right 0 0 5 6 (95469058943211) true).map Grid.toRows)
private def box36647_6_gram349_right : Option (Grid 11) := box36647_6_gram349_rightRows.map Grid.ofRows
private theorem box36647_6_gram349_right_eq : splitChild? row36647Orientation.signs box36647_6_gram1_right 0 0 5 6 (95469058943211) true = box36647_6_gram349_right := by decide +kernel

private def box36647_6_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram349_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_6_gram350_run0 : Option (Grid 11) := box36647_6_gram350_run0Rows.map Grid.ofRows
private theorem box36647_6_gram350_run0_eq : (box36647_6_gram349_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_6_gram350_run0 := by decide +kernel

private theorem box36647_6_gram350_run : box36647_6_gram349_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_6_gram350_run0 :=
  box36647_6_gram350_run0_eq

private def box36647_6_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram350_run0 0 0 4 6 (-44590193718658) false).map Grid.toRows)
private def box36647_6_gram350_left : Option (Grid 11) := box36647_6_gram350_leftRows.map Grid.ofRows
private theorem box36647_6_gram350_left_eq : splitChild? row36647Orientation.signs box36647_6_gram350_run0 0 0 4 6 (-44590193718658) false = box36647_6_gram350_left := by decide +kernel

private def box36647_6_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram350_run0 0 0 4 6 (-44590193718658) true).map Grid.toRows)
private def box36647_6_gram350_right : Option (Grid 11) := box36647_6_gram350_rightRows.map Grid.ofRows
private theorem box36647_6_gram350_right_eq : splitChild? row36647Orientation.signs box36647_6_gram350_run0 0 0 4 6 (-44590193718658) true = box36647_6_gram350_right := by decide +kernel

private theorem box36647_6_gram351_run : box36647_6_gram350_left.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram350_left :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram350_left

private def box36647_6_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram350_left 0 0 4 5 (44590193718657) false).map Grid.toRows)
private def box36647_6_gram351_left : Option (Grid 11) := box36647_6_gram351_leftRows.map Grid.ofRows
private theorem box36647_6_gram351_left_eq : splitChild? row36647Orientation.signs box36647_6_gram350_left 0 0 4 5 (44590193718657) false = box36647_6_gram351_left := by decide +kernel

private def box36647_6_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram350_left 0 0 4 5 (44590193718657) true).map Grid.toRows)
private def box36647_6_gram351_right : Option (Grid 11) := box36647_6_gram351_rightRows.map Grid.ofRows
private theorem box36647_6_gram351_right_eq : splitChild? row36647Orientation.signs box36647_6_gram350_left 0 0 4 5 (44590193718657) true = box36647_6_gram351_right := by decide +kernel

private def box36647_6_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram351_left.bind (run row36647Orientation.signs 4 0x21a6619491549564))).map Grid.toRows)
private def box36647_6_gram352_run0 : Option (Grid 11) := box36647_6_gram352_run0Rows.map Grid.ofRows
private theorem box36647_6_gram352_run0_eq : (box36647_6_gram351_left.bind (run row36647Orientation.signs 4 0x21a6619491549564)) = box36647_6_gram352_run0 := by decide +kernel

private theorem box36647_6_gram352_run : box36647_6_gram351_left.bind (run row36647Orientation.signs 4 0x21a6619491549564) = box36647_6_gram352_run0 :=
  box36647_6_gram352_run0_eq

private def box36647_6_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram352_run0 0 0 5 6 (44590193718657) false).map Grid.toRows)
private def box36647_6_gram352_left : Option (Grid 11) := box36647_6_gram352_leftRows.map Grid.ofRows
private theorem box36647_6_gram352_left_eq : splitChild? row36647Orientation.signs box36647_6_gram352_run0 0 0 5 6 (44590193718657) false = box36647_6_gram352_left := by decide +kernel

private def box36647_6_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram352_run0 0 0 5 6 (44590193718657) true).map Grid.toRows)
private def box36647_6_gram352_right : Option (Grid 11) := box36647_6_gram352_rightRows.map Grid.ofRows
private theorem box36647_6_gram352_right_eq : splitChild? row36647Orientation.signs box36647_6_gram352_run0 0 0 5 6 (44590193718657) true = box36647_6_gram352_right := by decide +kernel

private def box36647_6_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram352_left.bind (run row36647Orientation.signs 8 0x8073879270928062984286a1904142109286918682a5986485648164605486a154615061426540656194816491548154605454614251502186a5216561948564915465a2546161a5a2659564))).map Grid.toRows)
private def box36647_6_gram353_run0 : Option (Grid 11) := box36647_6_gram353_run0Rows.map Grid.ofRows
private theorem box36647_6_gram353_run0_eq : (box36647_6_gram352_left.bind (run row36647Orientation.signs 8 0x8073879270928062984286a1904142109286918682a5986485648164605486a154615061426540656194816491548154605454614251502186a5216561948564915465a2546161a5a2659564)) = box36647_6_gram353_run0 := by decide +kernel

private def box36647_6_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram353_run0.bind (run row36647Orientation.signs 8 0x8073879270928062984286a1904142109286918682a5986485648164605486a154615061426540656194816491548154605454614251502186a52165))).map Grid.toRows)
private def box36647_6_gram353_run8 : Option (Grid 11) := box36647_6_gram353_run8Rows.map Grid.ofRows
private theorem box36647_6_gram353_run8_eq : (box36647_6_gram353_run0.bind (run row36647Orientation.signs 8 0x8073879270928062984286a1904142109286918682a5986485648164605486a154615061426540656194816491548154605454614251502186a52165)) = box36647_6_gram353_run8 := by decide +kernel

private def box36647_6_gram353_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram353_run8.bind (run row36647Orientation.signs 8 0x8073879270928062984286a1904142109286918682a5986485648164605486a1546150614265406561948164))).map Grid.toRows)
private def box36647_6_gram353_run16 : Option (Grid 11) := box36647_6_gram353_run16Rows.map Grid.ofRows
private theorem box36647_6_gram353_run16_eq : (box36647_6_gram353_run8.bind (run row36647Orientation.signs 8 0x8073879270928062984286a1904142109286918682a5986485648164605486a1546150614265406561948164)) = box36647_6_gram353_run16 := by decide +kernel

private def box36647_6_gram353_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram353_run16.bind (run row36647Orientation.signs 8 0x8073879270928062984286a1904142109286918682a5986485648164))).map Grid.toRows)
private def box36647_6_gram353_run24 : Option (Grid 11) := box36647_6_gram353_run24Rows.map Grid.ofRows
private theorem box36647_6_gram353_run24_eq : (box36647_6_gram353_run16.bind (run row36647Orientation.signs 8 0x8073879270928062984286a1904142109286918682a5986485648164)) = box36647_6_gram353_run24 := by decide +kernel

private def box36647_6_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram353_run24.bind (run row36647Orientation.signs 6 0x8073879270928062984286a1))).map Grid.toRows)
private def box36647_6_gram353_run32 : Option (Grid 11) := box36647_6_gram353_run32Rows.map Grid.ofRows
private theorem box36647_6_gram353_run32_eq : (box36647_6_gram353_run24.bind (run row36647Orientation.signs 6 0x8073879270928062984286a1)) = box36647_6_gram353_run32 := by decide +kernel

private theorem box36647_6_gram353_run : box36647_6_gram352_left.bind (run row36647Orientation.signs 38 0x8073879270928062984286a1904142109286918682a5986485648164605486a154615061426540656194816491548154605454614251502186a5216561948564915465a2546161a5a2659564) = box36647_6_gram353_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x8073879270928062984286a1904142109286918682a5986485648164605486a154615061426540656194816491548154605454614251502186a5216561948564915465a2546161a5a2659564 box36647_6_gram353_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x8073879270928062984286a1904142109286918682a5986485648164605486a154615061426540656194816491548154605454614251502186a52165 box36647_6_gram353_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x8073879270928062984286a1904142109286918682a5986485648164605486a1546150614265406561948164 box36647_6_gram353_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x8073879270928062984286a1904142109286918682a5986485648164 box36647_6_gram353_run24_eq (box36647_6_gram353_run32_eq))))

def box36647_6_gram353 : Tree 11 := .close 38 0x8073879270928062984286a1904142109286918682a5986485648164605486a154615061426540656194816491548154605454614251502186a5216561948564915465a2546161a5a2659564
private theorem box36647_6_gram353_checked : box36647_6_gram353.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram352_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram353_run (by decide +kernel)

private def box36647_6_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram352_right.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_6_gram354_run0 : Option (Grid 11) := box36647_6_gram354_run0Rows.map Grid.ofRows
private theorem box36647_6_gram354_run0_eq : (box36647_6_gram352_right.bind (run row36647Orientation.signs 1 0x6152)) = box36647_6_gram354_run0 := by decide +kernel

private theorem box36647_6_gram354_run : box36647_6_gram352_right.bind (run row36647Orientation.signs 1 0x6152) = box36647_6_gram354_run0 :=
  box36647_6_gram354_run0_eq

private def box36647_6_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram354_run0 0 0 4 6 (-70029626330935) false).map Grid.toRows)
private def box36647_6_gram354_left : Option (Grid 11) := box36647_6_gram354_leftRows.map Grid.ofRows
private theorem box36647_6_gram354_left_eq : splitChild? row36647Orientation.signs box36647_6_gram354_run0 0 0 4 6 (-70029626330935) false = box36647_6_gram354_left := by decide +kernel

private def box36647_6_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram354_run0 0 0 4 6 (-70029626330935) true).map Grid.toRows)
private def box36647_6_gram354_right : Option (Grid 11) := box36647_6_gram354_rightRows.map Grid.ofRows
private theorem box36647_6_gram354_right_eq : splitChild? row36647Orientation.signs box36647_6_gram354_run0 0 0 4 6 (-70029626330935) true = box36647_6_gram354_right := by decide +kernel

private def box36647_6_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram354_left.bind (run row36647Orientation.signs 8 0x8073879280927092904182969286918682a5406598648564506286a154616194916481646054502121a686a461949154a461546161949564))).map Grid.toRows)
private def box36647_6_gram355_run0 : Option (Grid 11) := box36647_6_gram355_run0Rows.map Grid.ofRows
private theorem box36647_6_gram355_run0_eq : (box36647_6_gram354_left.bind (run row36647Orientation.signs 8 0x8073879280927092904182969286918682a5406598648564506286a154616194916481646054502121a686a461949154a461546161949564)) = box36647_6_gram355_run0 := by decide +kernel

private def box36647_6_gram355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram355_run0.bind (run row36647Orientation.signs 8 0x8073879280927092904182969286918682a5406598648564506286a1546161949164816460545021))).map Grid.toRows)
private def box36647_6_gram355_run8 : Option (Grid 11) := box36647_6_gram355_run8Rows.map Grid.ofRows
private theorem box36647_6_gram355_run8_eq : (box36647_6_gram355_run0.bind (run row36647Orientation.signs 8 0x8073879280927092904182969286918682a5406598648564506286a1546161949164816460545021)) = box36647_6_gram355_run8 := by decide +kernel

private def box36647_6_gram355_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram355_run8.bind (run row36647Orientation.signs 8 0x8073879280927092904182969286918682a5406598648564))).map Grid.toRows)
private def box36647_6_gram355_run16 : Option (Grid 11) := box36647_6_gram355_run16Rows.map Grid.ofRows
private theorem box36647_6_gram355_run16_eq : (box36647_6_gram355_run8.bind (run row36647Orientation.signs 8 0x8073879280927092904182969286918682a5406598648564)) = box36647_6_gram355_run16 := by decide +kernel

private def box36647_6_gram355_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram355_run16.bind (run row36647Orientation.signs 4 0x8073879280927092))).map Grid.toRows)
private def box36647_6_gram355_run24 : Option (Grid 11) := box36647_6_gram355_run24Rows.map Grid.ofRows
private theorem box36647_6_gram355_run24_eq : (box36647_6_gram355_run16.bind (run row36647Orientation.signs 4 0x8073879280927092)) = box36647_6_gram355_run24 := by decide +kernel

private theorem box36647_6_gram355_run : box36647_6_gram354_left.bind (run row36647Orientation.signs 28 0x8073879280927092904182969286918682a5406598648564506286a154616194916481646054502121a686a461949154a461546161949564) = box36647_6_gram355_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x8073879280927092904182969286918682a5406598648564506286a154616194916481646054502121a686a461949154a461546161949564 box36647_6_gram355_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x8073879280927092904182969286918682a5406598648564506286a1546161949164816460545021 box36647_6_gram355_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x8073879280927092904182969286918682a5406598648564 box36647_6_gram355_run16_eq (box36647_6_gram355_run24_eq)))

def box36647_6_gram355 : Tree 11 := .close 28 0x8073879280927092904182969286918682a5406598648564506286a154616194916481646054502121a686a461949154a461546161949564
private theorem box36647_6_gram355_checked : box36647_6_gram355.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram354_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram355_run (by decide +kernel)

private def box36647_6_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram354_right.bind (run row36647Orientation.signs 8 0x80738792709290628062605286a150619041604192a682a54065a964986485648164605486a1a461546150212165819461949864916491a66194a964a461))).map Grid.toRows)
private def box36647_6_gram356_run0 : Option (Grid 11) := box36647_6_gram356_run0Rows.map Grid.ofRows
private theorem box36647_6_gram356_run0_eq : (box36647_6_gram354_right.bind (run row36647Orientation.signs 8 0x80738792709290628062605286a150619041604192a682a54065a964986485648164605486a1a461546150212165819461949864916491a66194a964a461)) = box36647_6_gram356_run0 := by decide +kernel

private def box36647_6_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram356_run0.bind (run row36647Orientation.signs 8 0x80738792709290628062605286a150619041604192a682a54065a964986485648164605486a1a461546150212165))).map Grid.toRows)
private def box36647_6_gram356_run8 : Option (Grid 11) := box36647_6_gram356_run8Rows.map Grid.ofRows
private theorem box36647_6_gram356_run8_eq : (box36647_6_gram356_run0.bind (run row36647Orientation.signs 8 0x80738792709290628062605286a150619041604192a682a54065a964986485648164605486a1a461546150212165)) = box36647_6_gram356_run8 := by decide +kernel

private def box36647_6_gram356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram356_run8.bind (run row36647Orientation.signs 8 0x80738792709290628062605286a150619041604192a682a54065a9649864))).map Grid.toRows)
private def box36647_6_gram356_run16 : Option (Grid 11) := box36647_6_gram356_run16Rows.map Grid.ofRows
private theorem box36647_6_gram356_run16_eq : (box36647_6_gram356_run8.bind (run row36647Orientation.signs 8 0x80738792709290628062605286a150619041604192a682a54065a9649864)) = box36647_6_gram356_run16 := by decide +kernel

private def box36647_6_gram356_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram356_run16.bind (run row36647Orientation.signs 7 0x80738792709290628062605286a1))).map Grid.toRows)
private def box36647_6_gram356_run24 : Option (Grid 11) := box36647_6_gram356_run24Rows.map Grid.ofRows
private theorem box36647_6_gram356_run24_eq : (box36647_6_gram356_run16.bind (run row36647Orientation.signs 7 0x80738792709290628062605286a1)) = box36647_6_gram356_run24 := by decide +kernel

private theorem box36647_6_gram356_run : box36647_6_gram354_right.bind (run row36647Orientation.signs 31 0x80738792709290628062605286a150619041604192a682a54065a964986485648164605486a1a461546150212165819461949864916491a66194a964a461) = box36647_6_gram356_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x80738792709290628062605286a150619041604192a682a54065a964986485648164605486a1a461546150212165819461949864916491a66194a964a461 box36647_6_gram356_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x80738792709290628062605286a150619041604192a682a54065a964986485648164605486a1a461546150212165 box36647_6_gram356_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x80738792709290628062605286a150619041604192a682a54065a9649864 box36647_6_gram356_run16_eq (box36647_6_gram356_run24_eq)))

def box36647_6_gram356 : Tree 11 := .close 31 0x80738792709290628062605286a150619041604192a682a54065a964986485648164605486a1a461546150212165819461949864916491a66194a964a461
private theorem box36647_6_gram356_checked : box36647_6_gram356.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram354_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram356_run (by decide +kernel)

def box36647_6_gram354 : Tree 11 := .split 1 0x6152 4 6 (-70029626330935) box36647_6_gram355 box36647_6_gram356
private theorem box36647_6_gram354_checked : box36647_6_gram354.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram352_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram354_run box36647_6_gram354_left_eq box36647_6_gram354_right_eq box36647_6_gram355_checked box36647_6_gram356_checked

def box36647_6_gram352 : Tree 11 := .split 4 0x21a6619491549564 5 6 (44590193718657) box36647_6_gram353 box36647_6_gram354
private theorem box36647_6_gram352_checked : box36647_6_gram352.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram351_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram352_run box36647_6_gram352_left_eq box36647_6_gram352_right_eq box36647_6_gram353_checked box36647_6_gram354_checked

private theorem box36647_6_gram357_run : box36647_6_gram351_right.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram351_right :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram351_right

private def box36647_6_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram351_right 0 0 5 6 (44590193718657) false).map Grid.toRows)
private def box36647_6_gram357_left : Option (Grid 11) := box36647_6_gram357_leftRows.map Grid.ofRows
private theorem box36647_6_gram357_left_eq : splitChild? row36647Orientation.signs box36647_6_gram351_right 0 0 5 6 (44590193718657) false = box36647_6_gram357_left := by decide +kernel

private def box36647_6_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram351_right 0 0 5 6 (44590193718657) true).map Grid.toRows)
private def box36647_6_gram357_right : Option (Grid 11) := box36647_6_gram357_rightRows.map Grid.ofRows
private theorem box36647_6_gram357_right_eq : splitChild? row36647Orientation.signs box36647_6_gram351_right 0 0 5 6 (44590193718657) true = box36647_6_gram357_right := by decide +kernel

private def box36647_6_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram357_left.bind (run row36647Orientation.signs 5 0x65416194915461a59564))).map Grid.toRows)
private def box36647_6_gram358_run0 : Option (Grid 11) := box36647_6_gram358_run0Rows.map Grid.ofRows
private theorem box36647_6_gram358_run0_eq : (box36647_6_gram357_left.bind (run row36647Orientation.signs 5 0x65416194915461a59564)) = box36647_6_gram358_run0 := by decide +kernel

private theorem box36647_6_gram358_run : box36647_6_gram357_left.bind (run row36647Orientation.signs 5 0x65416194915461a59564) = box36647_6_gram358_run0 :=
  box36647_6_gram358_run0_eq

def box36647_6_gram358 : Tree 11 := .close 5 0x65416194915461a59564
private theorem box36647_6_gram358_checked : box36647_6_gram358.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram357_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram358_run (by decide +kernel)

private def box36647_6_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram357_right.bind (run row36647Orientation.signs 3 0x42a6a4659564))).map Grid.toRows)
private def box36647_6_gram359_run0 : Option (Grid 11) := box36647_6_gram359_run0Rows.map Grid.ofRows
private theorem box36647_6_gram359_run0_eq : (box36647_6_gram357_right.bind (run row36647Orientation.signs 3 0x42a6a4659564)) = box36647_6_gram359_run0 := by decide +kernel

private theorem box36647_6_gram359_run : box36647_6_gram357_right.bind (run row36647Orientation.signs 3 0x42a6a4659564) = box36647_6_gram359_run0 :=
  box36647_6_gram359_run0_eq

private def box36647_6_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram359_run0 0 0 4 5 (70029626330934) false).map Grid.toRows)
private def box36647_6_gram359_left : Option (Grid 11) := box36647_6_gram359_leftRows.map Grid.ofRows
private theorem box36647_6_gram359_left_eq : splitChild? row36647Orientation.signs box36647_6_gram359_run0 0 0 4 5 (70029626330934) false = box36647_6_gram359_left := by decide +kernel

private def box36647_6_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram359_run0 0 0 4 5 (70029626330934) true).map Grid.toRows)
private def box36647_6_gram359_right : Option (Grid 11) := box36647_6_gram359_rightRows.map Grid.ofRows
private theorem box36647_6_gram359_right_eq : splitChild? row36647Orientation.signs box36647_6_gram359_run0 0 0 4 5 (70029626330934) true = box36647_6_gram359_right := by decide +kernel

private def box36647_6_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram359_left.bind (run row36647Orientation.signs 7 0x654161a561949154645265424251))).map Grid.toRows)
private def box36647_6_gram360_run0 : Option (Grid 11) := box36647_6_gram360_run0Rows.map Grid.ofRows
private theorem box36647_6_gram360_run0_eq : (box36647_6_gram359_left.bind (run row36647Orientation.signs 7 0x654161a561949154645265424251)) = box36647_6_gram360_run0 := by decide +kernel

private theorem box36647_6_gram360_run : box36647_6_gram359_left.bind (run row36647Orientation.signs 7 0x654161a561949154645265424251) = box36647_6_gram360_run0 :=
  box36647_6_gram360_run0_eq

def box36647_6_gram360 : Tree 11 := .close 7 0x654161a561949154645265424251
private theorem box36647_6_gram360_checked : box36647_6_gram360.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram359_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram360_run (by decide +kernel)

private def box36647_6_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram359_right.bind (run row36647Orientation.signs 7 0x425121a642656194915465424251))).map Grid.toRows)
private def box36647_6_gram361_run0 : Option (Grid 11) := box36647_6_gram361_run0Rows.map Grid.ofRows
private theorem box36647_6_gram361_run0_eq : (box36647_6_gram359_right.bind (run row36647Orientation.signs 7 0x425121a642656194915465424251)) = box36647_6_gram361_run0 := by decide +kernel

private theorem box36647_6_gram361_run : box36647_6_gram359_right.bind (run row36647Orientation.signs 7 0x425121a642656194915465424251) = box36647_6_gram361_run0 :=
  box36647_6_gram361_run0_eq

def box36647_6_gram361 : Tree 11 := .close 7 0x425121a642656194915465424251
private theorem box36647_6_gram361_checked : box36647_6_gram361.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram359_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram361_run (by decide +kernel)

def box36647_6_gram359 : Tree 11 := .split 3 0x42a6a4659564 4 5 (70029626330934) box36647_6_gram360 box36647_6_gram361
private theorem box36647_6_gram359_checked : box36647_6_gram359.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram357_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram359_run box36647_6_gram359_left_eq box36647_6_gram359_right_eq box36647_6_gram360_checked box36647_6_gram361_checked

def box36647_6_gram357 : Tree 11 := .split 0 0x0 5 6 (44590193718657) box36647_6_gram358 box36647_6_gram359
private theorem box36647_6_gram357_checked : box36647_6_gram357.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram351_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram357_run box36647_6_gram357_left_eq box36647_6_gram357_right_eq box36647_6_gram358_checked box36647_6_gram359_checked

def box36647_6_gram351 : Tree 11 := .split 0 0x0 4 5 (44590193718657) box36647_6_gram352 box36647_6_gram357
private theorem box36647_6_gram351_checked : box36647_6_gram351.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram350_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram351_run box36647_6_gram351_left_eq box36647_6_gram351_right_eq box36647_6_gram352_checked box36647_6_gram357_checked

private def box36647_6_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram350_right.bind (run row36647Orientation.signs 8 0x429692a6a964a462429692a621a66184a964))).map Grid.toRows)
private def box36647_6_gram362_run0 : Option (Grid 11) := box36647_6_gram362_run0Rows.map Grid.ofRows
private theorem box36647_6_gram362_run0_eq : (box36647_6_gram350_right.bind (run row36647Orientation.signs 8 0x429692a6a964a462429692a621a66184a964)) = box36647_6_gram362_run0 := by decide +kernel

private def box36647_6_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram362_run0.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_6_gram362_run8 : Option (Grid 11) := box36647_6_gram362_run8Rows.map Grid.ofRows
private theorem box36647_6_gram362_run8_eq : (box36647_6_gram362_run0.bind (run row36647Orientation.signs 1 0x4296)) = box36647_6_gram362_run8 := by decide +kernel

private theorem box36647_6_gram362_run : box36647_6_gram350_right.bind (run row36647Orientation.signs 9 0x429692a6a964a462429692a621a66184a964) = box36647_6_gram362_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x429692a6a964a462429692a621a66184a964 box36647_6_gram362_run0_eq (box36647_6_gram362_run8_eq)

private def box36647_6_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram362_run8 0 0 4 5 (44590193718657) false).map Grid.toRows)
private def box36647_6_gram362_left : Option (Grid 11) := box36647_6_gram362_leftRows.map Grid.ofRows
private theorem box36647_6_gram362_left_eq : splitChild? row36647Orientation.signs box36647_6_gram362_run8 0 0 4 5 (44590193718657) false = box36647_6_gram362_left := by decide +kernel

private def box36647_6_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram362_run8 0 0 4 5 (44590193718657) true).map Grid.toRows)
private def box36647_6_gram362_right : Option (Grid 11) := box36647_6_gram362_rightRows.map Grid.ofRows
private theorem box36647_6_gram362_right_eq : splitChild? row36647Orientation.signs box36647_6_gram362_run8 0 0 4 5 (44590193718657) true = box36647_6_gram362_right := by decide +kernel

private def box36647_6_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram362_left.bind (run row36647Orientation.signs 8 0x4210406550425021219492a642969154a962956292a6a265a964a45265424251))).map Grid.toRows)
private def box36647_6_gram363_run0 : Option (Grid 11) := box36647_6_gram363_run0Rows.map Grid.ofRows
private theorem box36647_6_gram363_run0_eq : (box36647_6_gram362_left.bind (run row36647Orientation.signs 8 0x4210406550425021219492a642969154a962956292a6a265a964a45265424251)) = box36647_6_gram363_run0 := by decide +kernel

private def box36647_6_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram363_run0.bind (run row36647Orientation.signs 8 0x4210406550425021219492a642969154))).map Grid.toRows)
private def box36647_6_gram363_run8 : Option (Grid 11) := box36647_6_gram363_run8Rows.map Grid.ofRows
private theorem box36647_6_gram363_run8_eq : (box36647_6_gram363_run0.bind (run row36647Orientation.signs 8 0x4210406550425021219492a642969154)) = box36647_6_gram363_run8 := by decide +kernel

private theorem box36647_6_gram363_run : box36647_6_gram362_left.bind (run row36647Orientation.signs 16 0x4210406550425021219492a642969154a962956292a6a265a964a45265424251) = box36647_6_gram363_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x4210406550425021219492a642969154a962956292a6a265a964a45265424251 box36647_6_gram363_run0_eq (box36647_6_gram363_run8_eq)

def box36647_6_gram363 : Tree 11 := .close 16 0x4210406550425021219492a642969154a962956292a6a265a964a45265424251
private theorem box36647_6_gram363_checked : box36647_6_gram363.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram362_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram363_run (by decide +kernel)

private def box36647_6_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram362_right.bind (run row36647Orientation.signs 3 0xa65265424251))).map Grid.toRows)
private def box36647_6_gram364_run0 : Option (Grid 11) := box36647_6_gram364_run0Rows.map Grid.ofRows
private theorem box36647_6_gram364_run0_eq : (box36647_6_gram362_right.bind (run row36647Orientation.signs 3 0xa65265424251)) = box36647_6_gram364_run0 := by decide +kernel

private theorem box36647_6_gram364_run : box36647_6_gram362_right.bind (run row36647Orientation.signs 3 0xa65265424251) = box36647_6_gram364_run0 :=
  box36647_6_gram364_run0_eq

def box36647_6_gram364 : Tree 11 := .close 3 0xa65265424251
private theorem box36647_6_gram364_checked : box36647_6_gram364.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram362_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram364_run (by decide +kernel)

def box36647_6_gram362 : Tree 11 := .split 9 0x429692a6a964a462429692a621a66184a964 4 5 (44590193718657) box36647_6_gram363 box36647_6_gram364
private theorem box36647_6_gram362_checked : box36647_6_gram362.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram350_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram362_run box36647_6_gram362_left_eq box36647_6_gram362_right_eq box36647_6_gram363_checked box36647_6_gram364_checked

def box36647_6_gram350 : Tree 11 := .split 2 0x61a5a265 4 6 (-44590193718658) box36647_6_gram351 box36647_6_gram362
private theorem box36647_6_gram350_checked : box36647_6_gram350.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram349_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram350_run box36647_6_gram350_left_eq box36647_6_gram350_right_eq box36647_6_gram351_checked box36647_6_gram362_checked

private def box36647_6_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram349_right.bind (run row36647Orientation.signs 4 0x9276506276526052))).map Grid.toRows)
private def box36647_6_gram365_run0 : Option (Grid 11) := box36647_6_gram365_run0Rows.map Grid.ofRows
private theorem box36647_6_gram365_run0_eq : (box36647_6_gram349_right.bind (run row36647Orientation.signs 4 0x9276506276526052)) = box36647_6_gram365_run0 := by decide +kernel

private theorem box36647_6_gram365_run : box36647_6_gram349_right.bind (run row36647Orientation.signs 4 0x9276506276526052) = box36647_6_gram365_run0 :=
  box36647_6_gram365_run0_eq

private def box36647_6_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram365_run0 0 0 4 6 (-44590193718658) false).map Grid.toRows)
private def box36647_6_gram365_left : Option (Grid 11) := box36647_6_gram365_leftRows.map Grid.ofRows
private theorem box36647_6_gram365_left_eq : splitChild? row36647Orientation.signs box36647_6_gram365_run0 0 0 4 6 (-44590193718658) false = box36647_6_gram365_left := by decide +kernel

private def box36647_6_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram365_run0 0 0 4 6 (-44590193718658) true).map Grid.toRows)
private def box36647_6_gram365_right : Option (Grid 11) := box36647_6_gram365_rightRows.map Grid.ofRows
private theorem box36647_6_gram365_right_eq : splitChild? row36647Orientation.signs box36647_6_gram365_run0 0 0 4 6 (-44590193718658) true = box36647_6_gram365_right := by decide +kernel

private theorem box36647_6_gram366_run : box36647_6_gram365_left.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram365_left :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram365_left

private def box36647_6_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram365_left 0 0 5 6 (146347924167765) false).map Grid.toRows)
private def box36647_6_gram366_left : Option (Grid 11) := box36647_6_gram366_leftRows.map Grid.ofRows
private theorem box36647_6_gram366_left_eq : splitChild? row36647Orientation.signs box36647_6_gram365_left 0 0 5 6 (146347924167765) false = box36647_6_gram366_left := by decide +kernel

private def box36647_6_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram365_left 0 0 5 6 (146347924167765) true).map Grid.toRows)
private def box36647_6_gram366_right : Option (Grid 11) := box36647_6_gram366_rightRows.map Grid.ofRows
private theorem box36647_6_gram366_right_eq : splitChild? row36647Orientation.signs box36647_6_gram365_left 0 0 5 6 (146347924167765) true = box36647_6_gram366_right := by decide +kernel

private def box36647_6_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram366_left.bind (run row36647Orientation.signs 3 0x42a621a5a265))).map Grid.toRows)
private def box36647_6_gram367_run0 : Option (Grid 11) := box36647_6_gram367_run0Rows.map Grid.ofRows
private theorem box36647_6_gram367_run0_eq : (box36647_6_gram366_left.bind (run row36647Orientation.signs 3 0x42a621a5a265)) = box36647_6_gram367_run0 := by decide +kernel

private theorem box36647_6_gram367_run : box36647_6_gram366_left.bind (run row36647Orientation.signs 3 0x42a621a5a265) = box36647_6_gram367_run0 :=
  box36647_6_gram367_run0_eq

private def box36647_6_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram367_run0 0 0 4 5 (44590193718657) false).map Grid.toRows)
private def box36647_6_gram367_left : Option (Grid 11) := box36647_6_gram367_leftRows.map Grid.ofRows
private theorem box36647_6_gram367_left_eq : splitChild? row36647Orientation.signs box36647_6_gram367_run0 0 0 4 5 (44590193718657) false = box36647_6_gram367_left := by decide +kernel

private def box36647_6_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram367_run0 0 0 4 5 (44590193718657) true).map Grid.toRows)
private def box36647_6_gram367_right : Option (Grid 11) := box36647_6_gram367_rightRows.map Grid.ofRows
private theorem box36647_6_gram367_right_eq : splitChild? row36647Orientation.signs box36647_6_gram367_run0 0 0 4 5 (44590193718657) true = box36647_6_gram367_right := by decide +kernel

private def box36647_6_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram367_left.bind (run row36647Orientation.signs 8 0x4210426565424061425160514051502121656194916491545462645261526542425121a6a26542656194915454626452615265424251))).map Grid.toRows)
private def box36647_6_gram368_run0 : Option (Grid 11) := box36647_6_gram368_run0Rows.map Grid.ofRows
private theorem box36647_6_gram368_run0_eq : (box36647_6_gram367_left.bind (run row36647Orientation.signs 8 0x4210426565424061425160514051502121656194916491545462645261526542425121a6a26542656194915454626452615265424251)) = box36647_6_gram368_run0 := by decide +kernel

private def box36647_6_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram368_run0.bind (run row36647Orientation.signs 8 0x4210426565424061425160514051502121656194916491545462645261526542425121a6a265))).map Grid.toRows)
private def box36647_6_gram368_run8 : Option (Grid 11) := box36647_6_gram368_run8Rows.map Grid.ofRows
private theorem box36647_6_gram368_run8_eq : (box36647_6_gram368_run0.bind (run row36647Orientation.signs 8 0x4210426565424061425160514051502121656194916491545462645261526542425121a6a265)) = box36647_6_gram368_run8 := by decide +kernel

private def box36647_6_gram368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram368_run8.bind (run row36647Orientation.signs 8 0x42104265654240614251605140515021216561949164))).map Grid.toRows)
private def box36647_6_gram368_run16 : Option (Grid 11) := box36647_6_gram368_run16Rows.map Grid.ofRows
private theorem box36647_6_gram368_run16_eq : (box36647_6_gram368_run8.bind (run row36647Orientation.signs 8 0x42104265654240614251605140515021216561949164)) = box36647_6_gram368_run16 := by decide +kernel

private def box36647_6_gram368_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram368_run16.bind (run row36647Orientation.signs 3 0x421042656542))).map Grid.toRows)
private def box36647_6_gram368_run24 : Option (Grid 11) := box36647_6_gram368_run24Rows.map Grid.ofRows
private theorem box36647_6_gram368_run24_eq : (box36647_6_gram368_run16.bind (run row36647Orientation.signs 3 0x421042656542)) = box36647_6_gram368_run24 := by decide +kernel

private theorem box36647_6_gram368_run : box36647_6_gram367_left.bind (run row36647Orientation.signs 27 0x4210426565424061425160514051502121656194916491545462645261526542425121a6a26542656194915454626452615265424251) = box36647_6_gram368_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x4210426565424061425160514051502121656194916491545462645261526542425121a6a26542656194915454626452615265424251 box36647_6_gram368_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x4210426565424061425160514051502121656194916491545462645261526542425121a6a265 box36647_6_gram368_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x42104265654240614251605140515021216561949164 box36647_6_gram368_run16_eq (box36647_6_gram368_run24_eq)))

def box36647_6_gram368 : Tree 11 := .close 27 0x4210426565424061425160514051502121656194916491545462645261526542425121a6a26542656194915454626452615265424251
private theorem box36647_6_gram368_checked : box36647_6_gram368.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram367_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram368_run (by decide +kernel)

private def box36647_6_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram367_right.bind (run row36647Orientation.signs 3 0x645265424251))).map Grid.toRows)
private def box36647_6_gram369_run0 : Option (Grid 11) := box36647_6_gram369_run0Rows.map Grid.ofRows
private theorem box36647_6_gram369_run0_eq : (box36647_6_gram367_right.bind (run row36647Orientation.signs 3 0x645265424251)) = box36647_6_gram369_run0 := by decide +kernel

private theorem box36647_6_gram369_run : box36647_6_gram367_right.bind (run row36647Orientation.signs 3 0x645265424251) = box36647_6_gram369_run0 :=
  box36647_6_gram369_run0_eq

def box36647_6_gram369 : Tree 11 := .close 3 0x645265424251
private theorem box36647_6_gram369_checked : box36647_6_gram369.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram367_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram369_run (by decide +kernel)

def box36647_6_gram367 : Tree 11 := .split 3 0x42a621a5a265 4 5 (44590193718657) box36647_6_gram368 box36647_6_gram369
private theorem box36647_6_gram367_checked : box36647_6_gram367.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram366_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram367_run box36647_6_gram367_left_eq box36647_6_gram367_right_eq box36647_6_gram368_checked box36647_6_gram369_checked

private def box36647_6_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram366_right.bind (run row36647Orientation.signs 5 0x4296927621a5a2657652))).map Grid.toRows)
private def box36647_6_gram370_run0 : Option (Grid 11) := box36647_6_gram370_run0Rows.map Grid.ofRows
private theorem box36647_6_gram370_run0_eq : (box36647_6_gram366_right.bind (run row36647Orientation.signs 5 0x4296927621a5a2657652)) = box36647_6_gram370_run0 := by decide +kernel

private theorem box36647_6_gram370_run : box36647_6_gram366_right.bind (run row36647Orientation.signs 5 0x4296927621a5a2657652) = box36647_6_gram370_run0 :=
  box36647_6_gram370_run0_eq

private def box36647_6_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram370_run0 0 0 4 5 (44590193718657) false).map Grid.toRows)
private def box36647_6_gram370_left : Option (Grid 11) := box36647_6_gram370_leftRows.map Grid.ofRows
private theorem box36647_6_gram370_left_eq : splitChild? row36647Orientation.signs box36647_6_gram370_run0 0 0 4 5 (44590193718657) false = box36647_6_gram370_left := by decide +kernel

private def box36647_6_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram370_run0 0 0 4 5 (44590193718657) true).map Grid.toRows)
private def box36647_6_gram370_right : Option (Grid 11) := box36647_6_gram370_rightRows.map Grid.ofRows
private theorem box36647_6_gram370_right_eq : splitChild? row36647Orientation.signs box36647_6_gram370_run0 0 0 4 5 (44590193718657) true = box36647_6_gram370_right := by decide +kernel

private def box36647_6_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram370_left.bind (run row36647Orientation.signs 8 0x4251426554626542426542a6a4654251))).map Grid.toRows)
private def box36647_6_gram371_run0 : Option (Grid 11) := box36647_6_gram371_run0Rows.map Grid.ofRows
private theorem box36647_6_gram371_run0_eq : (box36647_6_gram370_left.bind (run row36647Orientation.signs 8 0x4251426554626542426542a6a4654251)) = box36647_6_gram371_run0 := by decide +kernel

private theorem box36647_6_gram371_run : box36647_6_gram370_left.bind (run row36647Orientation.signs 8 0x4251426554626542426542a6a4654251) = box36647_6_gram371_run0 :=
  box36647_6_gram371_run0_eq

def box36647_6_gram371 : Tree 11 := .close 8 0x4251426554626542426542a6a4654251
private theorem box36647_6_gram371_checked : box36647_6_gram371.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram370_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram371_run (by decide +kernel)

private def box36647_6_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram370_right.bind (run row36647Orientation.signs 8 0x427676947264647274624297769474624251))).map Grid.toRows)
private def box36647_6_gram372_run0 : Option (Grid 11) := box36647_6_gram372_run0Rows.map Grid.ofRows
private theorem box36647_6_gram372_run0_eq : (box36647_6_gram370_right.bind (run row36647Orientation.signs 8 0x427676947264647274624297769474624251)) = box36647_6_gram372_run0 := by decide +kernel

private def box36647_6_gram372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram372_run0.bind (run row36647Orientation.signs 1 0x4276))).map Grid.toRows)
private def box36647_6_gram372_run8 : Option (Grid 11) := box36647_6_gram372_run8Rows.map Grid.ofRows
private theorem box36647_6_gram372_run8_eq : (box36647_6_gram372_run0.bind (run row36647Orientation.signs 1 0x4276)) = box36647_6_gram372_run8 := by decide +kernel

private theorem box36647_6_gram372_run : box36647_6_gram370_right.bind (run row36647Orientation.signs 9 0x427676947264647274624297769474624251) = box36647_6_gram372_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x427676947264647274624297769474624251 box36647_6_gram372_run0_eq (box36647_6_gram372_run8_eq)

def box36647_6_gram372 : Tree 11 := .close 9 0x427676947264647274624297769474624251
private theorem box36647_6_gram372_checked : box36647_6_gram372.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram370_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram372_run (by decide +kernel)

def box36647_6_gram370 : Tree 11 := .split 5 0x4296927621a5a2657652 4 5 (44590193718657) box36647_6_gram371 box36647_6_gram372
private theorem box36647_6_gram370_checked : box36647_6_gram370.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram366_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram370_run box36647_6_gram370_left_eq box36647_6_gram370_right_eq box36647_6_gram371_checked box36647_6_gram372_checked

def box36647_6_gram366 : Tree 11 := .split 0 0x0 5 6 (146347924167765) box36647_6_gram367 box36647_6_gram370
private theorem box36647_6_gram366_checked : box36647_6_gram366.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram365_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram366_run box36647_6_gram366_left_eq box36647_6_gram366_right_eq box36647_6_gram367_checked box36647_6_gram370_checked

private def box36647_6_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram365_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_6_gram373_run0 : Option (Grid 11) := box36647_6_gram373_run0Rows.map Grid.ofRows
private theorem box36647_6_gram373_run0_eq : (box36647_6_gram365_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_6_gram373_run0 := by decide +kernel

private theorem box36647_6_gram373_run : box36647_6_gram365_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_6_gram373_run0 :=
  box36647_6_gram373_run0_eq

private def box36647_6_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram373_run0 0 0 5 6 (146347924167765) false).map Grid.toRows)
private def box36647_6_gram373_left : Option (Grid 11) := box36647_6_gram373_leftRows.map Grid.ofRows
private theorem box36647_6_gram373_left_eq : splitChild? row36647Orientation.signs box36647_6_gram373_run0 0 0 5 6 (146347924167765) false = box36647_6_gram373_left := by decide +kernel

private def box36647_6_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram373_run0 0 0 5 6 (146347924167765) true).map Grid.toRows)
private def box36647_6_gram373_right : Option (Grid 11) := box36647_6_gram373_rightRows.map Grid.ofRows
private theorem box36647_6_gram373_right_eq : splitChild? row36647Orientation.signs box36647_6_gram373_run0 0 0 5 6 (146347924167765) true = box36647_6_gram373_right := by decide +kernel

private def box36647_6_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram373_left.bind (run row36647Orientation.signs 8 0x4021426521654065615421545462654242a6a2656452))).map Grid.toRows)
private def box36647_6_gram374_run0 : Option (Grid 11) := box36647_6_gram374_run0Rows.map Grid.ofRows
private theorem box36647_6_gram374_run0_eq : (box36647_6_gram373_left.bind (run row36647Orientation.signs 8 0x4021426521654065615421545462654242a6a2656452)) = box36647_6_gram374_run0 := by decide +kernel

private def box36647_6_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram374_run0.bind (run row36647Orientation.signs 3 0x402142652165))).map Grid.toRows)
private def box36647_6_gram374_run8 : Option (Grid 11) := box36647_6_gram374_run8Rows.map Grid.ofRows
private theorem box36647_6_gram374_run8_eq : (box36647_6_gram374_run0.bind (run row36647Orientation.signs 3 0x402142652165)) = box36647_6_gram374_run8 := by decide +kernel

private theorem box36647_6_gram374_run : box36647_6_gram373_left.bind (run row36647Orientation.signs 11 0x4021426521654065615421545462654242a6a2656452) = box36647_6_gram374_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x4021426521654065615421545462654242a6a2656452 box36647_6_gram374_run0_eq (box36647_6_gram374_run8_eq)

def box36647_6_gram374 : Tree 11 := .close 11 0x4021426521654065615421545462654242a6a2656452
private theorem box36647_6_gram374_checked : box36647_6_gram374.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram373_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram374_run (by decide +kernel)

private def box36647_6_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram373_right.bind (run row36647Orientation.signs 8 0x645242514296927621a5a26554627652))).map Grid.toRows)
private def box36647_6_gram375_run0 : Option (Grid 11) := box36647_6_gram375_run0Rows.map Grid.ofRows
private theorem box36647_6_gram375_run0_eq : (box36647_6_gram373_right.bind (run row36647Orientation.signs 8 0x645242514296927621a5a26554627652)) = box36647_6_gram375_run0 := by decide +kernel

private theorem box36647_6_gram375_run : box36647_6_gram373_right.bind (run row36647Orientation.signs 8 0x645242514296927621a5a26554627652) = box36647_6_gram375_run0 :=
  box36647_6_gram375_run0_eq

def box36647_6_gram375 : Tree 11 := .close 8 0x645242514296927621a5a26554627652
private theorem box36647_6_gram375_checked : box36647_6_gram375.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram373_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram375_run (by decide +kernel)

def box36647_6_gram373 : Tree 11 := .split 1 0x4296 5 6 (146347924167765) box36647_6_gram374 box36647_6_gram375
private theorem box36647_6_gram373_checked : box36647_6_gram373.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram365_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram373_run box36647_6_gram373_left_eq box36647_6_gram373_right_eq box36647_6_gram374_checked box36647_6_gram375_checked

def box36647_6_gram365 : Tree 11 := .split 4 0x9276506276526052 4 6 (-44590193718658) box36647_6_gram366 box36647_6_gram373
private theorem box36647_6_gram365_checked : box36647_6_gram365.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram349_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram365_run box36647_6_gram365_left_eq box36647_6_gram365_right_eq box36647_6_gram366_checked box36647_6_gram373_checked

def box36647_6_gram349 : Tree 11 := .split 0 0x0 5 6 (95469058943211) box36647_6_gram350 box36647_6_gram365
theorem box36647_6_gram349_checked : box36647_6_gram349.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram349_run box36647_6_gram349_left_eq box36647_6_gram349_right_eq box36647_6_gram350_checked box36647_6_gram365_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
