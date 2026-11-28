module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.Bounds

/-! # Gram checks for row 30498 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_14_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram162_right.bind (run row30498Orientation.signs 9 0x42a664baba7575bab497ba62b762b7a5b2a5))).map Grid.toRows)
private def box30498_14_gram208_run0 : Option (Grid 12) := box30498_14_gram208_run0Rows.map Grid.ofRows
private theorem box30498_14_gram208_run0_eq : (box30498_14_gram162_right.bind (run row30498Orientation.signs 9 0x42a664baba7575bab497ba62b762b7a5b2a5)) = box30498_14_gram208_run0 := by decide +kernel

private theorem box30498_14_gram208_run : box30498_14_gram162_right.bind (run row30498Orientation.signs 9 0x42a664baba7575bab497ba62b762b7a5b2a5) = box30498_14_gram208_run0 :=
  box30498_14_gram208_run0_eq

private def box30498_14_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram208_run0 0 0 2 10 (-82842013571265) false).map Grid.toRows)
private def box30498_14_gram208_left : Option (Grid 12) := box30498_14_gram208_leftRows.map Grid.ofRows
private theorem box30498_14_gram208_left_eq : splitChild? row30498Orientation.signs box30498_14_gram208_run0 0 0 2 10 (-82842013571265) false = box30498_14_gram208_left := by decide +kernel

private def box30498_14_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram208_run0 0 0 2 10 (-82842013571265) true).map Grid.toRows)
private def box30498_14_gram208_right : Option (Grid 12) := box30498_14_gram208_rightRows.map Grid.ofRows
private theorem box30498_14_gram208_right_eq : splitChild? row30498Orientation.signs box30498_14_gram208_run0 0 0 2 10 (-82842013571265) true = box30498_14_gram208_right := by decide +kernel

private def box30498_14_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram208_left.bind (run row30498Orientation.signs 17 0x40a660a46072a0424051504164ba42ba42a640a6b2a576a254a250a2a082a072ba52))).map Grid.toRows)
private def box30498_14_gram209_run0 : Option (Grid 12) := box30498_14_gram209_run0Rows.map Grid.ofRows
private theorem box30498_14_gram209_run0_eq : (box30498_14_gram208_left.bind (run row30498Orientation.signs 17 0x40a660a46072a0424051504164ba42ba42a640a6b2a576a254a250a2a082a072ba52)) = box30498_14_gram209_run0 := by decide +kernel

private theorem box30498_14_gram209_run : box30498_14_gram208_left.bind (run row30498Orientation.signs 17 0x40a660a46072a0424051504164ba42ba42a640a6b2a576a254a250a2a082a072ba52) = box30498_14_gram209_run0 :=
  box30498_14_gram209_run0_eq

def box30498_14_gram209 : Tree 12 := .close 17 0x40a660a46072a0424051504164ba42ba42a640a6b2a576a254a250a2a082a072ba52
private theorem box30498_14_gram209_checked : box30498_14_gram209.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram208_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram209_run (by decide +kernel)

private def box30498_14_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram208_right.bind (run row30498Orientation.signs 7 0x64ba42a687b5b8a5b8a2a072ba62))).map Grid.toRows)
private def box30498_14_gram210_run0 : Option (Grid 12) := box30498_14_gram210_run0Rows.map Grid.ofRows
private theorem box30498_14_gram210_run0_eq : (box30498_14_gram208_right.bind (run row30498Orientation.signs 7 0x64ba42a687b5b8a5b8a2a072ba62)) = box30498_14_gram210_run0 := by decide +kernel

private theorem box30498_14_gram210_run : box30498_14_gram208_right.bind (run row30498Orientation.signs 7 0x64ba42a687b5b8a5b8a2a072ba62) = box30498_14_gram210_run0 :=
  box30498_14_gram210_run0_eq

private def box30498_14_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram210_run0 0 0 5 10 (118476419625249) false).map Grid.toRows)
private def box30498_14_gram210_left : Option (Grid 12) := box30498_14_gram210_leftRows.map Grid.ofRows
private theorem box30498_14_gram210_left_eq : splitChild? row30498Orientation.signs box30498_14_gram210_run0 0 0 5 10 (118476419625249) false = box30498_14_gram210_left := by decide +kernel

private def box30498_14_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram210_run0 0 0 5 10 (118476419625249) true).map Grid.toRows)
private def box30498_14_gram210_right : Option (Grid 12) := box30498_14_gram210_rightRows.map Grid.ofRows
private theorem box30498_14_gram210_right_eq : splitChild? row30498Orientation.signs box30498_14_gram210_run0 0 0 5 10 (118476419625249) true = box30498_14_gram210_right := by decide +kernel

private def box30498_14_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram210_left.bind (run row30498Orientation.signs 1 0x75ba))).map Grid.toRows)
private def box30498_14_gram211_run0 : Option (Grid 12) := box30498_14_gram211_run0Rows.map Grid.ofRows
private theorem box30498_14_gram211_run0_eq : (box30498_14_gram210_left.bind (run row30498Orientation.signs 1 0x75ba)) = box30498_14_gram211_run0 := by decide +kernel

private theorem box30498_14_gram211_run : box30498_14_gram210_left.bind (run row30498Orientation.signs 1 0x75ba) = box30498_14_gram211_run0 :=
  box30498_14_gram211_run0_eq

private def box30498_14_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram211_run0 0 0 2 10 (-77435648440010) false).map Grid.toRows)
private def box30498_14_gram211_left : Option (Grid 12) := box30498_14_gram211_leftRows.map Grid.ofRows
private theorem box30498_14_gram211_left_eq : splitChild? row30498Orientation.signs box30498_14_gram211_run0 0 0 2 10 (-77435648440010) false = box30498_14_gram211_left := by decide +kernel

private def box30498_14_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram211_run0 0 0 2 10 (-77435648440010) true).map Grid.toRows)
private def box30498_14_gram211_right : Option (Grid 12) := box30498_14_gram211_rightRows.map Grid.ofRows
private theorem box30498_14_gram211_right_eq : splitChild? row30498Orientation.signs box30498_14_gram211_run0 0 0 2 10 (-77435648440010) true = box30498_14_gram211_right := by decide +kernel

private def box30498_14_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram211_left.bind (run row30498Orientation.signs 26 0x60a440a2a042405142a054a2a0424051504142a042a640a642a554a25471405171b064ba42a654a2b0a270a250a2a082a072ba52))).map Grid.toRows)
private def box30498_14_gram212_run0 : Option (Grid 12) := box30498_14_gram212_run0Rows.map Grid.ofRows
private theorem box30498_14_gram212_run0_eq : (box30498_14_gram211_left.bind (run row30498Orientation.signs 26 0x60a440a2a042405142a054a2a0424051504142a042a640a642a554a25471405171b064ba42a654a2b0a270a250a2a082a072ba52)) = box30498_14_gram212_run0 := by decide +kernel

private theorem box30498_14_gram212_run : box30498_14_gram211_left.bind (run row30498Orientation.signs 26 0x60a440a2a042405142a054a2a0424051504142a042a640a642a554a25471405171b064ba42a654a2b0a270a250a2a082a072ba52) = box30498_14_gram212_run0 :=
  box30498_14_gram212_run0_eq

def box30498_14_gram212 : Tree 12 := .close 26 0x60a440a2a042405142a054a2a0424051504142a042a640a642a554a25471405171b064ba42a654a2b0a270a250a2a082a072ba52
private theorem box30498_14_gram212_checked : box30498_14_gram212.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram211_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram212_run (by decide +kernel)

private def box30498_14_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram211_right.bind (run row30498Orientation.signs 20 0x547171b065a7a975b17575a275a842a640a6647587a2547171b082a576a265a2b0a270a2ba62a062))).map Grid.toRows)
private def box30498_14_gram213_run0 : Option (Grid 12) := box30498_14_gram213_run0Rows.map Grid.ofRows
private theorem box30498_14_gram213_run0_eq : (box30498_14_gram211_right.bind (run row30498Orientation.signs 20 0x547171b065a7a975b17575a275a842a640a6647587a2547171b082a576a265a2b0a270a2ba62a062)) = box30498_14_gram213_run0 := by decide +kernel

private theorem box30498_14_gram213_run : box30498_14_gram211_right.bind (run row30498Orientation.signs 20 0x547171b065a7a975b17575a275a842a640a6647587a2547171b082a576a265a2b0a270a2ba62a062) = box30498_14_gram213_run0 :=
  box30498_14_gram213_run0_eq

private def box30498_14_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram213_run0 0 0 5 10 (114803177045370) false).map Grid.toRows)
private def box30498_14_gram213_left : Option (Grid 12) := box30498_14_gram213_leftRows.map Grid.ofRows
private theorem box30498_14_gram213_left_eq : splitChild? row30498Orientation.signs box30498_14_gram213_run0 0 0 5 10 (114803177045370) false = box30498_14_gram213_left := by decide +kernel

private def box30498_14_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram213_run0 0 0 5 10 (114803177045370) true).map Grid.toRows)
private def box30498_14_gram213_right : Option (Grid 12) := box30498_14_gram213_rightRows.map Grid.ofRows
private theorem box30498_14_gram213_right_eq : splitChild? row30498Orientation.signs box30498_14_gram213_run0 0 0 5 10 (114803177045370) true = box30498_14_gram213_right := by decide +kernel

private def box30498_14_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram213_left.bind (run row30498Orientation.signs 32 0x92ba53a884a2a942428092ba84a2a942428084a25471a1b071b0428092baa375b175617561a484a2a94271b06480428092bab17584a2a9424280405171b092ba53a850a8b175a154807384a2b0a270a2a08254a787a582a542a5ba75a37575a2))).map Grid.toRows)
private def box30498_14_gram214_run0 : Option (Grid 12) := box30498_14_gram214_run0Rows.map Grid.ofRows
private theorem box30498_14_gram214_run0_eq : (box30498_14_gram213_left.bind (run row30498Orientation.signs 32 0x92ba53a884a2a942428092ba84a2a942428084a25471a1b071b0428092baa375b175617561a484a2a94271b06480428092bab17584a2a9424280405171b092ba53a850a8b175a154807384a2b0a270a2a08254a787a582a542a5ba75a37575a2)) = box30498_14_gram214_run0 := by decide +kernel

private def box30498_14_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram214_run0.bind (run row30498Orientation.signs 16 0x92ba53a884a2a942428092ba84a2a942428084a25471a1b071b0428092baa375))).map Grid.toRows)
private def box30498_14_gram214_run32 : Option (Grid 12) := box30498_14_gram214_run32Rows.map Grid.ofRows
private theorem box30498_14_gram214_run32_eq : (box30498_14_gram214_run0.bind (run row30498Orientation.signs 16 0x92ba53a884a2a942428092ba84a2a942428084a25471a1b071b0428092baa375)) = box30498_14_gram214_run32 := by decide +kernel

private theorem box30498_14_gram214_run : box30498_14_gram213_left.bind (run row30498Orientation.signs 48 0x92ba53a884a2a942428092ba84a2a942428084a25471a1b071b0428092baa375b175617561a484a2a94271b06480428092bab17584a2a9424280405171b092ba53a850a8b175a154807384a2b0a270a2a08254a787a582a542a5ba75a37575a2) = box30498_14_gram214_run32 :=
  run_from_eq row30498Orientation.signs 32 16 0x92ba53a884a2a942428092ba84a2a942428084a25471a1b071b0428092baa375b175617561a484a2a94271b06480428092bab17584a2a9424280405171b092ba53a850a8b175a154807384a2b0a270a2a08254a787a582a542a5ba75a37575a2 box30498_14_gram214_run0_eq (box30498_14_gram214_run32_eq)

private def box30498_14_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram214_run32 0 0 2 10 (-74732465874382) false).map Grid.toRows)
private def box30498_14_gram214_left : Option (Grid 12) := box30498_14_gram214_leftRows.map Grid.ofRows
private theorem box30498_14_gram214_left_eq : splitChild? row30498Orientation.signs box30498_14_gram214_run32 0 0 2 10 (-74732465874382) false = box30498_14_gram214_left := by decide +kernel

private def box30498_14_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram214_run32 0 0 2 10 (-74732465874382) true).map Grid.toRows)
private def box30498_14_gram214_right : Option (Grid 12) := box30498_14_gram214_rightRows.map Grid.ofRows
private theorem box30498_14_gram214_right_eq : splitChild? row30498Orientation.signs box30498_14_gram214_run32 0 0 2 10 (-74732465874382) true = box30498_14_gram214_right := by decide +kernel

private def box30498_14_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram214_left.bind (run row30498Orientation.signs 32 0xb975759495749783984254714280712092ba95b784a574a5716561a421a49274a154978364a270a2a9429842a04254714051a1b042802180712092ba50a884a581a521a5b1757165216561a4a154807387a264a254a2b0a270a2ba62b762a942a04254714051a1b04280712092ba42a687a574a5b2a582a521a5b1757165216561a421a4a154807387a275a265a284a264a254a2b0a270a250a2a082a072ba52a9424280))).map Grid.toRows)
private def box30498_14_gram215_run0 : Option (Grid 12) := box30498_14_gram215_run0Rows.map Grid.ofRows
private theorem box30498_14_gram215_run0_eq : (box30498_14_gram214_left.bind (run row30498Orientation.signs 32 0xb975759495749783984254714280712092ba95b784a574a5716561a421a49274a154978364a270a2a9429842a04254714051a1b042802180712092ba50a884a581a521a5b1757165216561a4a154807387a264a254a2b0a270a2ba62b762a942a04254714051a1b04280712092ba42a687a574a5b2a582a521a5b1757165216561a421a4a154807387a275a265a284a264a254a2b0a270a250a2a082a072ba52a9424280)) = box30498_14_gram215_run0 := by decide +kernel

private def box30498_14_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram215_run0.bind (run row30498Orientation.signs 32 0xb975759495749783984254714280712092ba95b784a574a5716561a421a49274a154978364a270a2a9429842a04254714051a1b042802180712092ba50a884a581a521a5b1757165216561a4a154807387a264a254a2b0a270a2ba62b762a942a0425471))).map Grid.toRows)
private def box30498_14_gram215_run32 : Option (Grid 12) := box30498_14_gram215_run32Rows.map Grid.ofRows
private theorem box30498_14_gram215_run32_eq : (box30498_14_gram215_run0.bind (run row30498Orientation.signs 32 0xb975759495749783984254714280712092ba95b784a574a5716561a421a49274a154978364a270a2a9429842a04254714051a1b042802180712092ba50a884a581a521a5b1757165216561a4a154807387a264a254a2b0a270a2ba62b762a942a0425471)) = box30498_14_gram215_run32 := by decide +kernel

private def box30498_14_gram215_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram215_run32.bind (run row30498Orientation.signs 18 0xb975759495749783984254714280712092ba95b784a574a5716561a421a49274a1549783))).map Grid.toRows)
private def box30498_14_gram215_run64 : Option (Grid 12) := box30498_14_gram215_run64Rows.map Grid.ofRows
private theorem box30498_14_gram215_run64_eq : (box30498_14_gram215_run32.bind (run row30498Orientation.signs 18 0xb975759495749783984254714280712092ba95b784a574a5716561a421a49274a1549783)) = box30498_14_gram215_run64 := by decide +kernel

private theorem box30498_14_gram215_run : box30498_14_gram214_left.bind (run row30498Orientation.signs 82 0xb975759495749783984254714280712092ba95b784a574a5716561a421a49274a154978364a270a2a9429842a04254714051a1b042802180712092ba50a884a581a521a5b1757165216561a4a154807387a264a254a2b0a270a2ba62b762a942a04254714051a1b04280712092ba42a687a574a5b2a582a521a5b1757165216561a421a4a154807387a275a265a284a264a254a2b0a270a250a2a082a072ba52a9424280) = box30498_14_gram215_run64 :=
  run_from_eq row30498Orientation.signs 32 50 0xb975759495749783984254714280712092ba95b784a574a5716561a421a49274a154978364a270a2a9429842a04254714051a1b042802180712092ba50a884a581a521a5b1757165216561a4a154807387a264a254a2b0a270a2ba62b762a942a04254714051a1b04280712092ba42a687a574a5b2a582a521a5b1757165216561a421a4a154807387a275a265a284a264a254a2b0a270a250a2a082a072ba52a9424280 box30498_14_gram215_run0_eq (run_from_eq row30498Orientation.signs 32 18 0xb975759495749783984254714280712092ba95b784a574a5716561a421a49274a154978364a270a2a9429842a04254714051a1b042802180712092ba50a884a581a521a5b1757165216561a4a154807387a264a254a2b0a270a2ba62b762a942a0425471 box30498_14_gram215_run32_eq (box30498_14_gram215_run64_eq))

def box30498_14_gram215 : Tree 12 := .close 82 0xb975759495749783984254714280712092ba95b784a574a5716561a421a49274a154978364a270a2a9429842a04254714051a1b042802180712092ba50a884a581a521a5b1757165216561a4a154807387a264a254a2b0a270a2ba62b762a942a04254714051a1b04280712092ba42a687a574a5b2a582a521a5b1757165216561a421a4a154807387a275a265a284a264a254a2b0a270a250a2a082a072ba52a9424280
private theorem box30498_14_gram215_checked : box30498_14_gram215.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram214_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram215_run (by decide +kernel)

private def box30498_14_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram214_right.bind (run row30498Orientation.signs 32 0xa08580935093908390a280a2a9429842a04240515041428092ba53a850a895b75497a37595749274978384a274a2a0824082a9429842a042547140514280712092ba53a895b721a5ba75a375716561a421a49274a1549783807387a284a270a250a2a082b762a9429842a04254714051a1b071b06480428092ba53a854a742a787a574a582a5ba75a375b175b265807387a275a265a284a2b0a250a2a062a9424280))).map Grid.toRows)
private def box30498_14_gram216_run0 : Option (Grid 12) := box30498_14_gram216_run0Rows.map Grid.ofRows
private theorem box30498_14_gram216_run0_eq : (box30498_14_gram214_right.bind (run row30498Orientation.signs 32 0xa08580935093908390a280a2a9429842a04240515041428092ba53a850a895b75497a37595749274978384a274a2a0824082a9429842a042547140514280712092ba53a895b721a5ba75a375716561a421a49274a1549783807387a284a270a250a2a082b762a9429842a04254714051a1b071b06480428092ba53a854a742a787a574a582a5ba75a375b175b265807387a275a265a284a2b0a250a2a062a9424280)) = box30498_14_gram216_run0 := by decide +kernel

private def box30498_14_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram216_run0.bind (run row30498Orientation.signs 32 0xa08580935093908390a280a2a9429842a04240515041428092ba53a850a895b75497a37595749274978384a274a2a0824082a9429842a042547140514280712092ba53a895b721a5ba75a375716561a421a49274a1549783807387a284a270a250a2))).map Grid.toRows)
private def box30498_14_gram216_run32 : Option (Grid 12) := box30498_14_gram216_run32Rows.map Grid.ofRows
private theorem box30498_14_gram216_run32_eq : (box30498_14_gram216_run0.bind (run row30498Orientation.signs 32 0xa08580935093908390a280a2a9429842a04240515041428092ba53a850a895b75497a37595749274978384a274a2a0824082a9429842a042547140514280712092ba53a895b721a5ba75a375716561a421a49274a1549783807387a284a270a250a2)) = box30498_14_gram216_run32 := by decide +kernel

private def box30498_14_gram216_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram216_run32.bind (run row30498Orientation.signs 17 0xa08580935093908390a280a2a9429842a04240515041428092ba53a850a895b75497))).map Grid.toRows)
private def box30498_14_gram216_run64 : Option (Grid 12) := box30498_14_gram216_run64Rows.map Grid.ofRows
private theorem box30498_14_gram216_run64_eq : (box30498_14_gram216_run32.bind (run row30498Orientation.signs 17 0xa08580935093908390a280a2a9429842a04240515041428092ba53a850a895b75497)) = box30498_14_gram216_run64 := by decide +kernel

private theorem box30498_14_gram216_run : box30498_14_gram214_right.bind (run row30498Orientation.signs 81 0xa08580935093908390a280a2a9429842a04240515041428092ba53a850a895b75497a37595749274978384a274a2a0824082a9429842a042547140514280712092ba53a895b721a5ba75a375716561a421a49274a1549783807387a284a270a250a2a082b762a9429842a04254714051a1b071b06480428092ba53a854a742a787a574a582a5ba75a375b175b265807387a275a265a284a2b0a250a2a062a9424280) = box30498_14_gram216_run64 :=
  run_from_eq row30498Orientation.signs 32 49 0xa08580935093908390a280a2a9429842a04240515041428092ba53a850a895b75497a37595749274978384a274a2a0824082a9429842a042547140514280712092ba53a895b721a5ba75a375716561a421a49274a1549783807387a284a270a250a2a082b762a9429842a04254714051a1b071b06480428092ba53a854a742a787a574a582a5ba75a375b175b265807387a275a265a284a2b0a250a2a062a9424280 box30498_14_gram216_run0_eq (run_from_eq row30498Orientation.signs 32 17 0xa08580935093908390a280a2a9429842a04240515041428092ba53a850a895b75497a37595749274978384a274a2a0824082a9429842a042547140514280712092ba53a895b721a5ba75a375716561a421a49274a1549783807387a284a270a250a2 box30498_14_gram216_run32_eq (box30498_14_gram216_run64_eq))

def box30498_14_gram216 : Tree 12 := .close 81 0xa08580935093908390a280a2a9429842a04240515041428092ba53a850a895b75497a37595749274978384a274a2a0824082a9429842a042547140514280712092ba53a895b721a5ba75a375716561a421a49274a1549783807387a284a270a250a2a082b762a9429842a04254714051a1b071b06480428092ba53a854a742a787a574a582a5ba75a375b175b265807387a275a265a284a2b0a250a2a062a9424280
private theorem box30498_14_gram216_checked : box30498_14_gram216.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram214_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram216_run (by decide +kernel)

def box30498_14_gram214 : Tree 12 := .split 48 0x92ba53a884a2a942428092ba84a2a942428084a25471a1b071b0428092baa375b175617561a484a2a94271b06480428092bab17584a2a9424280405171b092ba53a850a8b175a154807384a2b0a270a2a08254a787a582a542a5ba75a37575a2 2 10 (-74732465874382) box30498_14_gram215 box30498_14_gram216
private theorem box30498_14_gram214_checked : box30498_14_gram214.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram213_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram214_run box30498_14_gram214_left_eq box30498_14_gram214_right_eq box30498_14_gram215_checked box30498_14_gram216_checked

private def box30498_14_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram213_right.bind (run row30498Orientation.signs 32 0x5420541050a840a680a560a4807387a2a04240515041428050a840a682b5b8a584a5807387a264a260a2ba52a04254714051504154a782b5b8a587a5b2a582a542a575a250a2ba52))).map Grid.toRows)
private def box30498_14_gram217_run0 : Option (Grid 12) := box30498_14_gram217_run0Rows.map Grid.ofRows
private theorem box30498_14_gram217_run0_eq : (box30498_14_gram213_right.bind (run row30498Orientation.signs 32 0x5420541050a840a680a560a4807387a2a04240515041428050a840a682b5b8a584a5807387a264a260a2ba52a04254714051504154a782b5b8a587a5b2a582a542a575a250a2ba52)) = box30498_14_gram217_run0 := by decide +kernel

private def box30498_14_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram217_run0.bind (run row30498Orientation.signs 4 0x5420541050a840a6))).map Grid.toRows)
private def box30498_14_gram217_run32 : Option (Grid 12) := box30498_14_gram217_run32Rows.map Grid.ofRows
private theorem box30498_14_gram217_run32_eq : (box30498_14_gram217_run0.bind (run row30498Orientation.signs 4 0x5420541050a840a6)) = box30498_14_gram217_run32 := by decide +kernel

private theorem box30498_14_gram217_run : box30498_14_gram213_right.bind (run row30498Orientation.signs 36 0x5420541050a840a680a560a4807387a2a04240515041428050a840a682b5b8a584a5807387a264a260a2ba52a04254714051504154a782b5b8a587a5b2a582a542a575a250a2ba52) = box30498_14_gram217_run32 :=
  run_from_eq row30498Orientation.signs 32 4 0x5420541050a840a680a560a4807387a2a04240515041428050a840a682b5b8a584a5807387a264a260a2ba52a04254714051504154a782b5b8a587a5b2a582a542a575a250a2ba52 box30498_14_gram217_run0_eq (box30498_14_gram217_run32_eq)

def box30498_14_gram217 : Tree 12 := .close 36 0x5420541050a840a680a560a4807387a2a04240515041428050a840a682b5b8a584a5807387a264a260a2ba52a04254714051504154a782b5b8a587a5b2a582a542a575a250a2ba52
private theorem box30498_14_gram217_checked : box30498_14_gram217.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram213_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram217_run (by decide +kernel)

def box30498_14_gram213 : Tree 12 := .split 20 0x547171b065a7a975b17575a275a842a640a6647587a2547171b082a576a265a2b0a270a2ba62a062 5 10 (114803177045370) box30498_14_gram214 box30498_14_gram217
private theorem box30498_14_gram213_checked : box30498_14_gram213.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram211_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram213_run box30498_14_gram213_left_eq box30498_14_gram213_right_eq box30498_14_gram214_checked box30498_14_gram217_checked

def box30498_14_gram211 : Tree 12 := .split 1 0x75ba 2 10 (-77435648440010) box30498_14_gram212 box30498_14_gram213
private theorem box30498_14_gram211_checked : box30498_14_gram211.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram210_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram211_run box30498_14_gram211_left_eq box30498_14_gram211_right_eq box30498_14_gram212_checked box30498_14_gram213_checked

private def box30498_14_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram210_right.bind (run row30498Orientation.signs 32 0x541050a854a740a660a4807387a24072a04250425471405171b042a0428075baa0b754a742a6807384a2b0a270a2a082b762ba52b052405175ba64ba42ba50a854a7b49740a687b582b5b8a5b7a5b2a550a2ba52))).map Grid.toRows)
private def box30498_14_gram218_run0 : Option (Grid 12) := box30498_14_gram218_run0Rows.map Grid.ofRows
private theorem box30498_14_gram218_run0_eq : (box30498_14_gram210_right.bind (run row30498Orientation.signs 32 0x541050a854a740a660a4807387a24072a04250425471405171b042a0428075baa0b754a742a6807384a2b0a270a2a082b762ba52b052405175ba64ba42ba50a854a7b49740a687b582b5b8a5b7a5b2a550a2ba52)) = box30498_14_gram218_run0 := by decide +kernel

private def box30498_14_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram218_run0.bind (run row30498Orientation.signs 10 0x541050a854a740a660a4807387a24072a0425042))).map Grid.toRows)
private def box30498_14_gram218_run32 : Option (Grid 12) := box30498_14_gram218_run32Rows.map Grid.ofRows
private theorem box30498_14_gram218_run32_eq : (box30498_14_gram218_run0.bind (run row30498Orientation.signs 10 0x541050a854a740a660a4807387a24072a0425042)) = box30498_14_gram218_run32 := by decide +kernel

private theorem box30498_14_gram218_run : box30498_14_gram210_right.bind (run row30498Orientation.signs 42 0x541050a854a740a660a4807387a24072a04250425471405171b042a0428075baa0b754a742a6807384a2b0a270a2a082b762ba52b052405175ba64ba42ba50a854a7b49740a687b582b5b8a5b7a5b2a550a2ba52) = box30498_14_gram218_run32 :=
  run_from_eq row30498Orientation.signs 32 10 0x541050a854a740a660a4807387a24072a04250425471405171b042a0428075baa0b754a742a6807384a2b0a270a2a082b762ba52b052405175ba64ba42ba50a854a7b49740a687b582b5b8a5b7a5b2a550a2ba52 box30498_14_gram218_run0_eq (box30498_14_gram218_run32_eq)

def box30498_14_gram218 : Tree 12 := .close 42 0x541050a854a740a660a4807387a24072a04250425471405171b042a0428075baa0b754a742a6807384a2b0a270a2a082b762ba52b052405175ba64ba42ba50a854a7b49740a687b582b5b8a5b7a5b2a550a2ba52
private theorem box30498_14_gram218_checked : box30498_14_gram218.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram210_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram218_run (by decide +kernel)

def box30498_14_gram210 : Tree 12 := .split 7 0x64ba42a687b5b8a5b8a2a072ba62 5 10 (118476419625249) box30498_14_gram211 box30498_14_gram218
private theorem box30498_14_gram210_checked : box30498_14_gram210.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram208_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram210_run box30498_14_gram210_left_eq box30498_14_gram210_right_eq box30498_14_gram211_checked box30498_14_gram218_checked

def box30498_14_gram208 : Tree 12 := .split 9 0x42a664baba7575bab497ba62b762b7a5b2a5 2 10 (-82842013571265) box30498_14_gram209 box30498_14_gram210
theorem box30498_14_gram208_checked : box30498_14_gram208.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram162_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram208_run box30498_14_gram208_left_eq box30498_14_gram208_right_eq box30498_14_gram209_checked box30498_14_gram210_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
