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
private theorem box30498_14_gram127_run : box30498_14_gram126_left.bind (run row30498Orientation.signs 0 0x0) = box30498_14_gram126_left :=
  run_from_zero row30498Orientation.signs 0 box30498_14_gram126_left

private def box30498_14_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram126_left 0 0 2 10 (-77435648440010) false).map Grid.toRows)
private def box30498_14_gram127_left : Option (Grid 12) := box30498_14_gram127_leftRows.map Grid.ofRows
private theorem box30498_14_gram127_left_eq : splitChild? row30498Orientation.signs box30498_14_gram126_left 0 0 2 10 (-77435648440010) false = box30498_14_gram127_left := by decide +kernel

private def box30498_14_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram126_left 0 0 2 10 (-77435648440010) true).map Grid.toRows)
private def box30498_14_gram127_right : Option (Grid 12) := box30498_14_gram127_rightRows.map Grid.ofRows
private theorem box30498_14_gram127_right_eq : splitChild? row30498Orientation.signs box30498_14_gram126_left 0 0 2 10 (-77435648440010) true = box30498_14_gram127_right := by decide +kernel

private def box30498_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram127_left.bind (run row30498Orientation.signs 1 0x76a2))).map Grid.toRows)
private def box30498_14_gram128_run0 : Option (Grid 12) := box30498_14_gram128_run0Rows.map Grid.ofRows
private theorem box30498_14_gram128_run0_eq : (box30498_14_gram127_left.bind (run row30498Orientation.signs 1 0x76a2)) = box30498_14_gram128_run0 := by decide +kernel

private theorem box30498_14_gram128_run : box30498_14_gram127_left.bind (run row30498Orientation.signs 1 0x76a2) = box30498_14_gram128_run0 :=
  box30498_14_gram128_run0_eq

private def box30498_14_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram128_run0 0 0 5 10 (83750976292113) false).map Grid.toRows)
private def box30498_14_gram128_left : Option (Grid 12) := box30498_14_gram128_leftRows.map Grid.ofRows
private theorem box30498_14_gram128_left_eq : splitChild? row30498Orientation.signs box30498_14_gram128_run0 0 0 5 10 (83750976292113) false = box30498_14_gram128_left := by decide +kernel

private def box30498_14_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram128_run0 0 0 5 10 (83750976292113) true).map Grid.toRows)
private def box30498_14_gram128_right : Option (Grid 12) := box30498_14_gram128_rightRows.map Grid.ofRows
private theorem box30498_14_gram128_right_eq : splitChild? row30498Orientation.signs box30498_14_gram128_run0 0 0 5 10 (83750976292113) true = box30498_14_gram128_right := by decide +kernel

private def box30498_14_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram128_left.bind (run row30498Orientation.signs 32 0x549774a521a5a1945471549774a5917554717120549774a5549774a521a5a1945471549774a5917554717120a975215095b770a250a2a082b76282a5b26575a265a2))).map Grid.toRows)
private def box30498_14_gram129_run0 : Option (Grid 12) := box30498_14_gram129_run0Rows.map Grid.ofRows
private theorem box30498_14_gram129_run0_eq : (box30498_14_gram128_left.bind (run row30498Orientation.signs 32 0x549774a521a5a1945471549774a5917554717120549774a5549774a521a5a1945471549774a5917554717120a975215095b770a250a2a082b76282a5b26575a265a2)) = box30498_14_gram129_run0 := by decide +kernel

private def box30498_14_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram129_run0.bind (run row30498Orientation.signs 1 0x5497))).map Grid.toRows)
private def box30498_14_gram129_run32 : Option (Grid 12) := box30498_14_gram129_run32Rows.map Grid.ofRows
private theorem box30498_14_gram129_run32_eq : (box30498_14_gram129_run0.bind (run row30498Orientation.signs 1 0x5497)) = box30498_14_gram129_run32 := by decide +kernel

private theorem box30498_14_gram129_run : box30498_14_gram128_left.bind (run row30498Orientation.signs 33 0x549774a521a5a1945471549774a5917554717120549774a5549774a521a5a1945471549774a5917554717120a975215095b770a250a2a082b76282a5b26575a265a2) = box30498_14_gram129_run32 :=
  run_from_eq row30498Orientation.signs 32 1 0x549774a521a5a1945471549774a5917554717120549774a5549774a521a5a1945471549774a5917554717120a975215095b770a250a2a082b76282a5b26575a265a2 box30498_14_gram129_run0_eq (box30498_14_gram129_run32_eq)

private def box30498_14_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram129_run32 0 0 2 10 (-80138831005638) false).map Grid.toRows)
private def box30498_14_gram129_left : Option (Grid 12) := box30498_14_gram129_leftRows.map Grid.ofRows
private theorem box30498_14_gram129_left_eq : splitChild? row30498Orientation.signs box30498_14_gram129_run32 0 0 2 10 (-80138831005638) false = box30498_14_gram129_left := by decide +kernel

private def box30498_14_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram129_run32 0 0 2 10 (-80138831005638) true).map Grid.toRows)
private def box30498_14_gram129_right : Option (Grid 12) := box30498_14_gram129_rightRows.map Grid.ofRows
private theorem box30498_14_gram129_right_eq : splitChild? row30498Orientation.signs box30498_14_gram129_run32 0 0 2 10 (-80138831005638) true = box30498_14_gram129_right := by decide +kernel

private def box30498_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram129_left.bind (run row30498Orientation.signs 32 0x10a5a1b450a4a08254714051504154b7b49774a571a540a5b475b175a1b4807387a250a2a082ba62b76254714051712054b7b49774a582a5b475b175b765b265807387a276a275a265a270a2a08254717120))).map Grid.toRows)
private def box30498_14_gram130_run0 : Option (Grid 12) := box30498_14_gram130_run0Rows.map Grid.ofRows
private theorem box30498_14_gram130_run0_eq : (box30498_14_gram129_left.bind (run row30498Orientation.signs 32 0x10a5a1b450a4a08254714051504154b7b49774a571a540a5b475b175a1b4807387a250a2a082ba62b76254714051712054b7b49774a582a5b475b175b765b265807387a276a275a265a270a2a08254717120)) = box30498_14_gram130_run0 := by decide +kernel

private def box30498_14_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram130_run0.bind (run row30498Orientation.signs 9 0x10a5a1b450a4a08254714051504154b7b497))).map Grid.toRows)
private def box30498_14_gram130_run32 : Option (Grid 12) := box30498_14_gram130_run32Rows.map Grid.ofRows
private theorem box30498_14_gram130_run32_eq : (box30498_14_gram130_run0.bind (run row30498Orientation.signs 9 0x10a5a1b450a4a08254714051504154b7b497)) = box30498_14_gram130_run32 := by decide +kernel

private theorem box30498_14_gram130_run : box30498_14_gram129_left.bind (run row30498Orientation.signs 41 0x10a5a1b450a4a08254714051504154b7b49774a571a540a5b475b175a1b4807387a250a2a082ba62b76254714051712054b7b49774a582a5b475b175b765b265807387a276a275a265a270a2a08254717120) = box30498_14_gram130_run32 :=
  run_from_eq row30498Orientation.signs 32 9 0x10a5a1b450a4a08254714051504154b7b49774a571a540a5b475b175a1b4807387a250a2a082ba62b76254714051712054b7b49774a582a5b475b175b765b265807387a276a275a265a270a2a08254717120 box30498_14_gram130_run0_eq (box30498_14_gram130_run32_eq)

def box30498_14_gram130 : Tree 12 := .close 41 0x10a5a1b450a4a08254714051504154b7b49774a571a540a5b475b175a1b4807387a250a2a082ba62b76254714051712054b7b49774a582a5b475b175b765b265807387a276a275a265a270a2a08254717120
private theorem box30498_14_gram130_checked : box30498_14_gram130.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram129_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram130_run (by decide +kernel)

private def box30498_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram129_right.bind (run row30498Orientation.signs 32 0xb97595749783748384a254a2984284a092a042a043b995b7b3a797a584a574a592a542a540a5a975b475a954a054a382a082547140515041923095b754b732a7b497a38774a571a590a540a5b475a1b4807387a250a2a082ba62b76254714051712054b7b49774a582a521a5b475b175b765b265807387a276a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_14_gram131_run0 : Option (Grid 12) := box30498_14_gram131_run0Rows.map Grid.ofRows
private theorem box30498_14_gram131_run0_eq : (box30498_14_gram129_right.bind (run row30498Orientation.signs 32 0xb97595749783748384a254a2984284a092a042a043b995b7b3a797a584a574a592a542a540a5a975b475a954a054a382a082547140515041923095b754b732a7b497a38774a571a590a540a5b475a1b4807387a250a2a082ba62b76254714051712054b7b49774a582a521a5b475b175b765b265807387a276a275a265a270a250a2a082)) = box30498_14_gram131_run0 := by decide +kernel

private def box30498_14_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram131_run0.bind (run row30498Orientation.signs 32 0xb97595749783748384a254a2984284a092a042a043b995b7b3a797a584a574a592a542a540a5a975b475a954a054a382a082547140515041923095b754b732a7b497a387))).map Grid.toRows)
private def box30498_14_gram131_run32 : Option (Grid 12) := box30498_14_gram131_run32Rows.map Grid.ofRows
private theorem box30498_14_gram131_run32_eq : (box30498_14_gram131_run0.bind (run row30498Orientation.signs 32 0xb97595749783748384a254a2984284a092a042a043b995b7b3a797a584a574a592a542a540a5a975b475a954a054a382a082547140515041923095b754b732a7b497a387)) = box30498_14_gram131_run32 := by decide +kernel

private def box30498_14_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram131_run32.bind (run row30498Orientation.signs 2 0xb9759574))).map Grid.toRows)
private def box30498_14_gram131_run64 : Option (Grid 12) := box30498_14_gram131_run64Rows.map Grid.ofRows
private theorem box30498_14_gram131_run64_eq : (box30498_14_gram131_run32.bind (run row30498Orientation.signs 2 0xb9759574)) = box30498_14_gram131_run64 := by decide +kernel

private theorem box30498_14_gram131_run : box30498_14_gram129_right.bind (run row30498Orientation.signs 66 0xb97595749783748384a254a2984284a092a042a043b995b7b3a797a584a574a592a542a540a5a975b475a954a054a382a082547140515041923095b754b732a7b497a38774a571a590a540a5b475a1b4807387a250a2a082ba62b76254714051712054b7b49774a582a521a5b475b175b765b265807387a276a275a265a270a250a2a082) = box30498_14_gram131_run64 :=
  run_from_eq row30498Orientation.signs 32 34 0xb97595749783748384a254a2984284a092a042a043b995b7b3a797a584a574a592a542a540a5a975b475a954a054a382a082547140515041923095b754b732a7b497a38774a571a590a540a5b475a1b4807387a250a2a082ba62b76254714051712054b7b49774a582a521a5b475b175b765b265807387a276a275a265a270a250a2a082 box30498_14_gram131_run0_eq (run_from_eq row30498Orientation.signs 32 2 0xb97595749783748384a254a2984284a092a042a043b995b7b3a797a584a574a592a542a540a5a975b475a954a054a382a082547140515041923095b754b732a7b497a387 box30498_14_gram131_run32_eq (box30498_14_gram131_run64_eq))

def box30498_14_gram131 : Tree 12 := .close 66 0xb97595749783748384a254a2984284a092a042a043b995b7b3a797a584a574a592a542a540a5a975b475a954a054a382a082547140515041923095b754b732a7b497a38774a571a590a540a5b475a1b4807387a250a2a082ba62b76254714051712054b7b49774a582a521a5b475b175b765b265807387a276a275a265a270a250a2a082
private theorem box30498_14_gram131_checked : box30498_14_gram131.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram129_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram131_run (by decide +kernel)

def box30498_14_gram129 : Tree 12 := .split 33 0x549774a521a5a1945471549774a5917554717120549774a5549774a521a5a1945471549774a5917554717120a975215095b770a250a2a082b76282a5b26575a265a2 2 10 (-80138831005638) box30498_14_gram130 box30498_14_gram131
private theorem box30498_14_gram129_checked : box30498_14_gram129.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram128_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram129_run box30498_14_gram129_left_eq box30498_14_gram129_right_eq box30498_14_gram130_checked box30498_14_gram131_checked

private def box30498_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram128_right.bind (run row30498Orientation.signs 16 0x547174a554717120215095b7807370a250a2a082b76287a582a5b26575a265a2))).map Grid.toRows)
private def box30498_14_gram132_run0 : Option (Grid 12) := box30498_14_gram132_run0Rows.map Grid.ofRows
private theorem box30498_14_gram132_run0_eq : (box30498_14_gram128_right.bind (run row30498Orientation.signs 16 0x547174a554717120215095b7807370a250a2a082b76287a582a5b26575a265a2)) = box30498_14_gram132_run0 := by decide +kernel

private theorem box30498_14_gram132_run : box30498_14_gram128_right.bind (run row30498Orientation.signs 16 0x547174a554717120215095b7807370a250a2a082b76287a582a5b26575a265a2) = box30498_14_gram132_run0 :=
  box30498_14_gram132_run0_eq

private def box30498_14_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram132_run0 0 0 2 10 (-80138831005638) false).map Grid.toRows)
private def box30498_14_gram132_left : Option (Grid 12) := box30498_14_gram132_leftRows.map Grid.ofRows
private theorem box30498_14_gram132_left_eq : splitChild? row30498Orientation.signs box30498_14_gram132_run0 0 0 2 10 (-80138831005638) false = box30498_14_gram132_left := by decide +kernel

private def box30498_14_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram132_run0 0 0 2 10 (-80138831005638) true).map Grid.toRows)
private def box30498_14_gram132_right : Option (Grid 12) := box30498_14_gram132_rightRows.map Grid.ofRows
private theorem box30498_14_gram132_right_eq : splitChild? row30498Orientation.signs box30498_14_gram132_run0 0 0 2 10 (-80138831005638) true = box30498_14_gram132_right := by decide +kernel

private def box30498_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram132_left.bind (run row30498Orientation.signs 32 0x8073874384a280a2a0424251405154a021802150812043b954b7b49774a542a581a5b475a1b4978398425471b3714051504142a07120312092ba92a732a7b497549792b697a584a574a542a571a521a540a5b475b175a194a95450a2a082547140512150712095b75497a38774a521a5a975a1759175a194807387a270a250a2a082ba62b76254712150712095b754b791b7b49774a582a5a975b475b175b765b265807387a276a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_14_gram133_run0 : Option (Grid 12) := box30498_14_gram133_run0Rows.map Grid.ofRows
private theorem box30498_14_gram133_run0_eq : (box30498_14_gram132_left.bind (run row30498Orientation.signs 32 0x8073874384a280a2a0424251405154a021802150812043b954b7b49774a542a581a5b475a1b4978398425471b3714051504142a07120312092ba92a732a7b497549792b697a584a574a542a571a521a540a5b475b175a194a95450a2a082547140512150712095b75497a38774a521a5a975a1759175a194807387a270a250a2a082ba62b76254712150712095b754b791b7b49774a582a5a975b475b175b765b265807387a276a275a265a270a250a2a082)) = box30498_14_gram133_run0 := by decide +kernel

private def box30498_14_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram133_run0.bind (run row30498Orientation.signs 32 0x8073874384a280a2a0424251405154a021802150812043b954b7b49774a542a581a5b475a1b4978398425471b3714051504142a07120312092ba92a732a7b497549792b697a584a574a542a571a521a540a5b475b175a194a95450a2a082547140512150712095b75497a38774a521a5a975))).map Grid.toRows)
private def box30498_14_gram133_run32 : Option (Grid 12) := box30498_14_gram133_run32Rows.map Grid.ofRows
private theorem box30498_14_gram133_run32_eq : (box30498_14_gram133_run0.bind (run row30498Orientation.signs 32 0x8073874384a280a2a0424251405154a021802150812043b954b7b49774a542a581a5b475a1b4978398425471b3714051504142a07120312092ba92a732a7b497549792b697a584a574a542a571a521a540a5b475b175a194a95450a2a082547140512150712095b75497a38774a521a5a975)) = box30498_14_gram133_run32 := by decide +kernel

private def box30498_14_gram133_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram133_run32.bind (run row30498Orientation.signs 25 0x8073874384a280a2a0424251405154a021802150812043b954b7b49774a542a581a5b475a1b4978398425471b37140515041))).map Grid.toRows)
private def box30498_14_gram133_run64 : Option (Grid 12) := box30498_14_gram133_run64Rows.map Grid.ofRows
private theorem box30498_14_gram133_run64_eq : (box30498_14_gram133_run32.bind (run row30498Orientation.signs 25 0x8073874384a280a2a0424251405154a021802150812043b954b7b49774a542a581a5b475a1b4978398425471b37140515041)) = box30498_14_gram133_run64 := by decide +kernel

private theorem box30498_14_gram133_run : box30498_14_gram132_left.bind (run row30498Orientation.signs 89 0x8073874384a280a2a0424251405154a021802150812043b954b7b49774a542a581a5b475a1b4978398425471b3714051504142a07120312092ba92a732a7b497549792b697a584a574a542a571a521a540a5b475b175a194a95450a2a082547140512150712095b75497a38774a521a5a975a1759175a194807387a270a250a2a082ba62b76254712150712095b754b791b7b49774a582a5a975b475b175b765b265807387a276a275a265a270a250a2a082) = box30498_14_gram133_run64 :=
  run_from_eq row30498Orientation.signs 32 57 0x8073874384a280a2a0424251405154a021802150812043b954b7b49774a542a581a5b475a1b4978398425471b3714051504142a07120312092ba92a732a7b497549792b697a584a574a542a571a521a540a5b475b175a194a95450a2a082547140512150712095b75497a38774a521a5a975a1759175a194807387a270a250a2a082ba62b76254712150712095b754b791b7b49774a582a5a975b475b175b765b265807387a276a275a265a270a250a2a082 box30498_14_gram133_run0_eq (run_from_eq row30498Orientation.signs 32 25 0x8073874384a280a2a0424251405154a021802150812043b954b7b49774a542a581a5b475a1b4978398425471b3714051504142a07120312092ba92a732a7b497549792b697a584a574a542a571a521a540a5b475b175a194a95450a2a082547140512150712095b75497a38774a521a5a975 box30498_14_gram133_run32_eq (box30498_14_gram133_run64_eq))

def box30498_14_gram133 : Tree 12 := .close 89 0x8073874384a280a2a0424251405154a021802150812043b954b7b49774a542a581a5b475a1b4978398425471b3714051504142a07120312092ba92a732a7b497549792b697a584a574a542a571a521a540a5b475b175a194a95450a2a082547140512150712095b75497a38774a521a5a975a1759175a194807387a270a250a2a082ba62b76254712150712095b754b791b7b49774a582a5a975b475b175b765b265807387a276a275a265a270a250a2a082
private theorem box30498_14_gram133_checked : box30498_14_gram133.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram132_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram133_run (by decide +kernel)

private def box30498_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram132_right.bind (run row30498Orientation.signs 32 0xa054547140515041712054b7b49774a571a521a540a5a185b475a194978398425471504142808120712092ba549797a584a574a542a521a540a59175a194a9545471405121509230712090ba32a7549774a571a5a3759175a194b0a270a250a2a08254712150712053a895b75497a38774a5a9759175807387a270a250a2a082ba62b7625471215095b754b7b49774a582a5b765b265807387a276a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_14_gram134_run0 : Option (Grid 12) := box30498_14_gram134_run0Rows.map Grid.ofRows
private theorem box30498_14_gram134_run0_eq : (box30498_14_gram132_right.bind (run row30498Orientation.signs 32 0xa054547140515041712054b7b49774a571a521a540a5a185b475a194978398425471504142808120712092ba549797a584a574a542a521a540a59175a194a9545471405121509230712090ba32a7549774a571a5a3759175a194b0a270a250a2a08254712150712053a895b75497a38774a5a9759175807387a270a250a2a082ba62b7625471215095b754b7b49774a582a5b765b265807387a276a275a265a270a250a2a082)) = box30498_14_gram134_run0 := by decide +kernel

private def box30498_14_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram134_run0.bind (run row30498Orientation.signs 32 0xa054547140515041712054b7b49774a571a521a540a5a185b475a194978398425471504142808120712092ba549797a584a574a542a521a540a59175a194a9545471405121509230712090ba32a7549774a571a5a3759175a194b0a270a250a2a08254712150))).map Grid.toRows)
private def box30498_14_gram134_run32 : Option (Grid 12) := box30498_14_gram134_run32Rows.map Grid.ofRows
private theorem box30498_14_gram134_run32_eq : (box30498_14_gram134_run0.bind (run row30498Orientation.signs 32 0xa054547140515041712054b7b49774a571a521a540a5a185b475a194978398425471504142808120712092ba549797a584a574a542a521a540a59175a194a9545471405121509230712090ba32a7549774a571a5a3759175a194b0a270a250a2a08254712150)) = box30498_14_gram134_run32 := by decide +kernel

private def box30498_14_gram134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram134_run32.bind (run row30498Orientation.signs 19 0xa054547140515041712054b7b49774a571a521a540a5a185b475a19497839842547150414280))).map Grid.toRows)
private def box30498_14_gram134_run64 : Option (Grid 12) := box30498_14_gram134_run64Rows.map Grid.ofRows
private theorem box30498_14_gram134_run64_eq : (box30498_14_gram134_run32.bind (run row30498Orientation.signs 19 0xa054547140515041712054b7b49774a571a521a540a5a185b475a19497839842547150414280)) = box30498_14_gram134_run64 := by decide +kernel

private theorem box30498_14_gram134_run : box30498_14_gram132_right.bind (run row30498Orientation.signs 83 0xa054547140515041712054b7b49774a571a521a540a5a185b475a194978398425471504142808120712092ba549797a584a574a542a521a540a59175a194a9545471405121509230712090ba32a7549774a571a5a3759175a194b0a270a250a2a08254712150712053a895b75497a38774a5a9759175807387a270a250a2a082ba62b7625471215095b754b7b49774a582a5b765b265807387a276a275a265a270a250a2a082) = box30498_14_gram134_run64 :=
  run_from_eq row30498Orientation.signs 32 51 0xa054547140515041712054b7b49774a571a521a540a5a185b475a194978398425471504142808120712092ba549797a584a574a542a521a540a59175a194a9545471405121509230712090ba32a7549774a571a5a3759175a194b0a270a250a2a08254712150712053a895b75497a38774a5a9759175807387a270a250a2a082ba62b7625471215095b754b7b49774a582a5b765b265807387a276a275a265a270a250a2a082 box30498_14_gram134_run0_eq (run_from_eq row30498Orientation.signs 32 19 0xa054547140515041712054b7b49774a571a521a540a5a185b475a194978398425471504142808120712092ba549797a584a574a542a521a540a59175a194a9545471405121509230712090ba32a7549774a571a5a3759175a194b0a270a250a2a08254712150 box30498_14_gram134_run32_eq (box30498_14_gram134_run64_eq))

def box30498_14_gram134 : Tree 12 := .close 83 0xa054547140515041712054b7b49774a571a521a540a5a185b475a194978398425471504142808120712092ba549797a584a574a542a521a540a59175a194a9545471405121509230712090ba32a7549774a571a5a3759175a194b0a270a250a2a08254712150712053a895b75497a38774a5a9759175807387a270a250a2a082ba62b7625471215095b754b7b49774a582a5b765b265807387a276a275a265a270a250a2a082
private theorem box30498_14_gram134_checked : box30498_14_gram134.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram132_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram134_run (by decide +kernel)

def box30498_14_gram132 : Tree 12 := .split 16 0x547174a554717120215095b7807370a250a2a082b76287a582a5b26575a265a2 2 10 (-80138831005638) box30498_14_gram133 box30498_14_gram134
private theorem box30498_14_gram132_checked : box30498_14_gram132.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram128_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram132_run box30498_14_gram132_left_eq box30498_14_gram132_right_eq box30498_14_gram133_checked box30498_14_gram134_checked

def box30498_14_gram128 : Tree 12 := .split 1 0x76a2 5 10 (83750976292113) box30498_14_gram129 box30498_14_gram132
private theorem box30498_14_gram128_checked : box30498_14_gram128.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram127_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram128_run box30498_14_gram128_left_eq box30498_14_gram128_right_eq box30498_14_gram129_checked box30498_14_gram132_checked

private def box30498_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram127_right.bind (run row30498Orientation.signs 1 0x76a2))).map Grid.toRows)
private def box30498_14_gram135_run0 : Option (Grid 12) := box30498_14_gram135_run0Rows.map Grid.ofRows
private theorem box30498_14_gram135_run0_eq : (box30498_14_gram127_right.bind (run row30498Orientation.signs 1 0x76a2)) = box30498_14_gram135_run0 := by decide +kernel

private theorem box30498_14_gram135_run : box30498_14_gram127_right.bind (run row30498Orientation.signs 1 0x76a2) = box30498_14_gram135_run0 :=
  box30498_14_gram135_run0_eq

private def box30498_14_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram135_run0 0 0 5 10 (83750976292113) false).map Grid.toRows)
private def box30498_14_gram135_left : Option (Grid 12) := box30498_14_gram135_leftRows.map Grid.ofRows
private theorem box30498_14_gram135_left_eq : splitChild? row30498Orientation.signs box30498_14_gram135_run0 0 0 5 10 (83750976292113) false = box30498_14_gram135_left := by decide +kernel

private def box30498_14_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram135_run0 0 0 5 10 (83750976292113) true).map Grid.toRows)
private def box30498_14_gram135_right : Option (Grid 12) := box30498_14_gram135_rightRows.map Grid.ofRows
private theorem box30498_14_gram135_right_eq : splitChild? row30498Orientation.signs box30498_14_gram135_run0 0 0 5 10 (83750976292113) true = box30498_14_gram135_right := by decide +kernel

private def box30498_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram135_left.bind (run row30498Orientation.signs 23 0x549774a521a5a1945471549774a5917554717120a975215095b7807370a250a2a082b76287a582a5b26575a265a2))).map Grid.toRows)
private def box30498_14_gram136_run0 : Option (Grid 12) := box30498_14_gram136_run0Rows.map Grid.ofRows
private theorem box30498_14_gram136_run0_eq : (box30498_14_gram135_left.bind (run row30498Orientation.signs 23 0x549774a521a5a1945471549774a5917554717120a975215095b7807370a250a2a082b76287a582a5b26575a265a2)) = box30498_14_gram136_run0 := by decide +kernel

private theorem box30498_14_gram136_run : box30498_14_gram135_left.bind (run row30498Orientation.signs 23 0x549774a521a5a1945471549774a5917554717120a975215095b7807370a250a2a082b76287a582a5b26575a265a2) = box30498_14_gram136_run0 :=
  box30498_14_gram136_run0_eq

private def box30498_14_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram136_run0 0 0 2 10 (-74732465874382) false).map Grid.toRows)
private def box30498_14_gram136_left : Option (Grid 12) := box30498_14_gram136_leftRows.map Grid.ofRows
private theorem box30498_14_gram136_left_eq : splitChild? row30498Orientation.signs box30498_14_gram136_run0 0 0 2 10 (-74732465874382) false = box30498_14_gram136_left := by decide +kernel

private def box30498_14_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram136_run0 0 0 2 10 (-74732465874382) true).map Grid.toRows)
private def box30498_14_gram136_right : Option (Grid 12) := box30498_14_gram136_rightRows.map Grid.ofRows
private theorem box30498_14_gram136_right_eq : splitChild? row30498Orientation.signs box30498_14_gram136_run0 0 0 2 10 (-74732465874382) true = box30498_14_gram136_right := by decide +kernel

private def box30498_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram136_left.bind (run row30498Orientation.signs 32 0xa09590a49574a0549783a082a94298424051504154a092a042a095b754b7b49797a584a574a592a542a540a5a975b475a954a054807370a250a2a0825471405150419230712090ba95b754b7b49774a571a540a5b475a1b4a194807387a2b0a270a250a2a082ba62b76254714051712054b7b49774a582a5a975b475b175b765b265807387a276a275a265a270a250a2a08254717120))).map Grid.toRows)
private def box30498_14_gram137_run0 : Option (Grid 12) := box30498_14_gram137_run0Rows.map Grid.ofRows
private theorem box30498_14_gram137_run0_eq : (box30498_14_gram136_left.bind (run row30498Orientation.signs 32 0xa09590a49574a0549783a082a94298424051504154a092a042a095b754b7b49797a584a574a592a542a540a5a975b475a954a054807370a250a2a0825471405150419230712090ba95b754b7b49774a571a540a5b475a1b4a194807387a2b0a270a250a2a082ba62b76254714051712054b7b49774a582a5a975b475b175b765b265807387a276a275a265a270a250a2a08254717120)) = box30498_14_gram137_run0 := by decide +kernel

private def box30498_14_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram137_run0.bind (run row30498Orientation.signs 32 0xa09590a49574a0549783a082a94298424051504154a092a042a095b754b7b49797a584a574a592a542a540a5a975b475a954a054807370a250a2a0825471405150419230712090ba95b754b7b49774a571a540a5b475))).map Grid.toRows)
private def box30498_14_gram137_run32 : Option (Grid 12) := box30498_14_gram137_run32Rows.map Grid.ofRows
private theorem box30498_14_gram137_run32_eq : (box30498_14_gram137_run0.bind (run row30498Orientation.signs 32 0xa09590a49574a0549783a082a94298424051504154a092a042a095b754b7b49797a584a574a592a542a540a5a975b475a954a054807370a250a2a0825471405150419230712090ba95b754b7b49774a571a540a5b475)) = box30498_14_gram137_run32 := by decide +kernel

private def box30498_14_gram137_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram137_run32.bind (run row30498Orientation.signs 11 0xa09590a49574a0549783a082a94298424051504154a0))).map Grid.toRows)
private def box30498_14_gram137_run64 : Option (Grid 12) := box30498_14_gram137_run64Rows.map Grid.ofRows
private theorem box30498_14_gram137_run64_eq : (box30498_14_gram137_run32.bind (run row30498Orientation.signs 11 0xa09590a49574a0549783a082a94298424051504154a0)) = box30498_14_gram137_run64 := by decide +kernel

private theorem box30498_14_gram137_run : box30498_14_gram136_left.bind (run row30498Orientation.signs 75 0xa09590a49574a0549783a082a94298424051504154a092a042a095b754b7b49797a584a574a592a542a540a5a975b475a954a054807370a250a2a0825471405150419230712090ba95b754b7b49774a571a540a5b475a1b4a194807387a2b0a270a250a2a082ba62b76254714051712054b7b49774a582a5a975b475b175b765b265807387a276a275a265a270a250a2a08254717120) = box30498_14_gram137_run64 :=
  run_from_eq row30498Orientation.signs 32 43 0xa09590a49574a0549783a082a94298424051504154a092a042a095b754b7b49797a584a574a592a542a540a5a975b475a954a054807370a250a2a0825471405150419230712090ba95b754b7b49774a571a540a5b475a1b4a194807387a2b0a270a250a2a082ba62b76254714051712054b7b49774a582a5a975b475b175b765b265807387a276a275a265a270a250a2a08254717120 box30498_14_gram137_run0_eq (run_from_eq row30498Orientation.signs 32 11 0xa09590a49574a0549783a082a94298424051504154a092a042a095b754b7b49797a584a574a592a542a540a5a975b475a954a054807370a250a2a0825471405150419230712090ba95b754b7b49774a571a540a5b475 box30498_14_gram137_run32_eq (box30498_14_gram137_run64_eq))

def box30498_14_gram137 : Tree 12 := .close 75 0xa09590a49574a0549783a082a94298424051504154a092a042a095b754b7b49797a584a574a592a542a540a5a975b475a954a054807370a250a2a0825471405150419230712090ba95b754b7b49774a571a540a5b475a1b4a194807387a2b0a270a250a2a082ba62b76254714051712054b7b49774a582a5a975b475b175b765b265807387a276a275a265a270a250a2a08254717120
private theorem box30498_14_gram137_checked : box30498_14_gram137.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram136_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram137_run (by decide +kernel)

private def box30498_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram136_right.bind (run row30498Orientation.signs 32 0x821081a521a5a1b4807370a2a0828120b49774a521a5b475b175a1b4a194807387a270a2a082ba62b76275625471712054b7b49774a582a521a5a975b475b1759175b765b265807387a276a275a265a270a2a0825471))).map Grid.toRows)
private def box30498_14_gram138_run0 : Option (Grid 12) := box30498_14_gram138_run0Rows.map Grid.ofRows
private theorem box30498_14_gram138_run0_eq : (box30498_14_gram136_right.bind (run row30498Orientation.signs 32 0x821081a521a5a1b4807370a2a0828120b49774a521a5b475b175a1b4a194807387a270a2a082ba62b76275625471712054b7b49774a582a521a5a975b475b1759175b765b265807387a276a275a265a270a2a0825471)) = box30498_14_gram138_run0 := by decide +kernel

private def box30498_14_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram138_run0.bind (run row30498Orientation.signs 11 0x821081a521a5a1b4807370a2a0828120b49774a521a5))).map Grid.toRows)
private def box30498_14_gram138_run32 : Option (Grid 12) := box30498_14_gram138_run32Rows.map Grid.ofRows
private theorem box30498_14_gram138_run32_eq : (box30498_14_gram138_run0.bind (run row30498Orientation.signs 11 0x821081a521a5a1b4807370a2a0828120b49774a521a5)) = box30498_14_gram138_run32 := by decide +kernel

private theorem box30498_14_gram138_run : box30498_14_gram136_right.bind (run row30498Orientation.signs 43 0x821081a521a5a1b4807370a2a0828120b49774a521a5b475b175a1b4a194807387a270a2a082ba62b76275625471712054b7b49774a582a521a5a975b475b1759175b765b265807387a276a275a265a270a2a0825471) = box30498_14_gram138_run32 :=
  run_from_eq row30498Orientation.signs 32 11 0x821081a521a5a1b4807370a2a0828120b49774a521a5b475b175a1b4a194807387a270a2a082ba62b76275625471712054b7b49774a582a521a5a975b475b1759175b765b265807387a276a275a265a270a2a0825471 box30498_14_gram138_run0_eq (box30498_14_gram138_run32_eq)

def box30498_14_gram138 : Tree 12 := .close 43 0x821081a521a5a1b4807370a2a0828120b49774a521a5b475b175a1b4a194807387a270a2a082ba62b76275625471712054b7b49774a582a521a5a975b475b1759175b765b265807387a276a275a265a270a2a0825471
private theorem box30498_14_gram138_checked : box30498_14_gram138.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram136_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram138_run (by decide +kernel)

def box30498_14_gram136 : Tree 12 := .split 23 0x549774a521a5a1945471549774a5917554717120a975215095b7807370a250a2a082b76287a582a5b26575a265a2 2 10 (-74732465874382) box30498_14_gram137 box30498_14_gram138
private theorem box30498_14_gram136_checked : box30498_14_gram136.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram135_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram136_run box30498_14_gram136_left_eq box30498_14_gram136_right_eq box30498_14_gram137_checked box30498_14_gram138_checked

private def box30498_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram135_right.bind (run row30498Orientation.signs 16 0x5471712074a554712150712050a2a0822150807370a250a2a08287a582a575a2))).map Grid.toRows)
private def box30498_14_gram139_run0 : Option (Grid 12) := box30498_14_gram139_run0Rows.map Grid.ofRows
private theorem box30498_14_gram139_run0_eq : (box30498_14_gram135_right.bind (run row30498Orientation.signs 16 0x5471712074a554712150712050a2a0822150807370a250a2a08287a582a575a2)) = box30498_14_gram139_run0 := by decide +kernel

private theorem box30498_14_gram139_run : box30498_14_gram135_right.bind (run row30498Orientation.signs 16 0x5471712074a554712150712050a2a0822150807370a250a2a08287a582a575a2) = box30498_14_gram139_run0 :=
  box30498_14_gram139_run0_eq

private def box30498_14_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram139_run0 0 0 2 10 (-74732465874382) false).map Grid.toRows)
private def box30498_14_gram139_left : Option (Grid 12) := box30498_14_gram139_leftRows.map Grid.ofRows
private theorem box30498_14_gram139_left_eq : splitChild? row30498Orientation.signs box30498_14_gram139_run0 0 0 2 10 (-74732465874382) false = box30498_14_gram139_left := by decide +kernel

private def box30498_14_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram139_run0 0 0 2 10 (-74732465874382) true).map Grid.toRows)
private def box30498_14_gram139_right : Option (Grid 12) := box30498_14_gram139_rightRows.map Grid.ofRows
private theorem box30498_14_gram139_right_eq : splitChild? row30498Orientation.signs box30498_14_gram139_run0 0 0 2 10 (-74732465874382) true = box30498_14_gram139_right := by decide +kernel

private def box30498_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram139_left.bind (run row30498Orientation.signs 32 0x504154b7b49774a540a5978350a2a08298425471504192a042a0712092ba549797a584a574a542a521a540a5a185b475a954807370a2a0825471405181207120549774a571a521a5a194807370a250a2a08254712150712095b7549774a5a9759175807387a270a250a2a082ba62b76254712150712095b754b7b49774a582a5b765b265807387a276a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_14_gram140_run0 : Option (Grid 12) := box30498_14_gram140_run0Rows.map Grid.ofRows
private theorem box30498_14_gram140_run0_eq : (box30498_14_gram139_left.bind (run row30498Orientation.signs 32 0x504154b7b49774a540a5978350a2a08298425471504192a042a0712092ba549797a584a574a542a521a540a5a185b475a954807370a2a0825471405181207120549774a571a521a5a194807370a250a2a08254712150712095b7549774a5a9759175807387a270a250a2a082ba62b76254712150712095b754b7b49774a582a5b765b265807387a276a275a265a270a250a2a082)) = box30498_14_gram140_run0 := by decide +kernel

private def box30498_14_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram140_run0.bind (run row30498Orientation.signs 32 0x504154b7b49774a540a5978350a2a08298425471504192a042a0712092ba549797a584a574a542a521a540a5a185b475a954807370a2a0825471405181207120549774a571a521a5a194807370a250a2a0825471))).map Grid.toRows)
private def box30498_14_gram140_run32 : Option (Grid 12) := box30498_14_gram140_run32Rows.map Grid.ofRows
private theorem box30498_14_gram140_run32_eq : (box30498_14_gram140_run0.bind (run row30498Orientation.signs 32 0x504154b7b49774a540a5978350a2a08298425471504192a042a0712092ba549797a584a574a542a521a540a5a185b475a954807370a2a0825471405181207120549774a571a521a5a194807370a250a2a0825471)) = box30498_14_gram140_run32 := by decide +kernel

private def box30498_14_gram140_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram140_run32.bind (run row30498Orientation.signs 10 0x504154b7b49774a540a5978350a2a08298425471))).map Grid.toRows)
private def box30498_14_gram140_run64 : Option (Grid 12) := box30498_14_gram140_run64Rows.map Grid.ofRows
private theorem box30498_14_gram140_run64_eq : (box30498_14_gram140_run32.bind (run row30498Orientation.signs 10 0x504154b7b49774a540a5978350a2a08298425471)) = box30498_14_gram140_run64 := by decide +kernel

private theorem box30498_14_gram140_run : box30498_14_gram139_left.bind (run row30498Orientation.signs 74 0x504154b7b49774a540a5978350a2a08298425471504192a042a0712092ba549797a584a574a542a521a540a5a185b475a954807370a2a0825471405181207120549774a571a521a5a194807370a250a2a08254712150712095b7549774a5a9759175807387a270a250a2a082ba62b76254712150712095b754b7b49774a582a5b765b265807387a276a275a265a270a250a2a082) = box30498_14_gram140_run64 :=
  run_from_eq row30498Orientation.signs 32 42 0x504154b7b49774a540a5978350a2a08298425471504192a042a0712092ba549797a584a574a542a521a540a5a185b475a954807370a2a0825471405181207120549774a571a521a5a194807370a250a2a08254712150712095b7549774a5a9759175807387a270a250a2a082ba62b76254712150712095b754b7b49774a582a5b765b265807387a276a275a265a270a250a2a082 box30498_14_gram140_run0_eq (run_from_eq row30498Orientation.signs 32 10 0x504154b7b49774a540a5978350a2a08298425471504192a042a0712092ba549797a584a574a542a521a540a5a185b475a954807370a2a0825471405181207120549774a571a521a5a194807370a250a2a0825471 box30498_14_gram140_run32_eq (box30498_14_gram140_run64_eq))

def box30498_14_gram140 : Tree 12 := .close 74 0x504154b7b49774a540a5978350a2a08298425471504192a042a0712092ba549797a584a574a542a521a540a5a185b475a954807370a2a0825471405181207120549774a571a521a5a194807370a250a2a08254712150712095b7549774a5a9759175807387a270a250a2a082ba62b76254712150712095b754b7b49774a582a5b765b265807387a276a275a265a270a250a2a082
private theorem box30498_14_gram140_checked : box30498_14_gram140.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram139_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram140_run (by decide +kernel)

private def box30498_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram139_right.bind (run row30498Orientation.signs 32 0x50a454a2a0824051504142a054b7b49774a540a5b4759783807370a250a2a08298425471405150419230712092ba32a7549784a574a542a571a590a540a5a194a954807370a250a2a382a082547140512150712095b732a75497a38774a5ba75a9759175807387a270a250a2a082ba62b76254712150712095b754b7b49774a582a5b475b765b265807387a276a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_14_gram141_run0 : Option (Grid 12) := box30498_14_gram141_run0Rows.map Grid.ofRows
private theorem box30498_14_gram141_run0_eq : (box30498_14_gram139_right.bind (run row30498Orientation.signs 32 0x50a454a2a0824051504142a054b7b49774a540a5b4759783807370a250a2a08298425471405150419230712092ba32a7549784a574a542a571a590a540a5a194a954807370a250a2a382a082547140512150712095b732a75497a38774a5ba75a9759175807387a270a250a2a082ba62b76254712150712095b754b7b49774a582a5b475b765b265807387a276a275a265a270a250a2a082)) = box30498_14_gram141_run0 := by decide +kernel

private def box30498_14_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram141_run0.bind (run row30498Orientation.signs 32 0x50a454a2a0824051504142a054b7b49774a540a5b4759783807370a250a2a08298425471405150419230712092ba32a7549784a574a542a571a590a540a5a194a954807370a250a2a382a082547140512150712095b732a7))).map Grid.toRows)
private def box30498_14_gram141_run32 : Option (Grid 12) := box30498_14_gram141_run32Rows.map Grid.ofRows
private theorem box30498_14_gram141_run32_eq : (box30498_14_gram141_run0.bind (run row30498Orientation.signs 32 0x50a454a2a0824051504142a054b7b49774a540a5b4759783807370a250a2a08298425471405150419230712092ba32a7549784a574a542a571a590a540a5a194a954807370a250a2a382a082547140512150712095b732a7)) = box30498_14_gram141_run32 := by decide +kernel

private def box30498_14_gram141_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram141_run32.bind (run row30498Orientation.signs 12 0x50a454a2a0824051504142a054b7b49774a540a5b4759783))).map Grid.toRows)
private def box30498_14_gram141_run64 : Option (Grid 12) := box30498_14_gram141_run64Rows.map Grid.ofRows
private theorem box30498_14_gram141_run64_eq : (box30498_14_gram141_run32.bind (run row30498Orientation.signs 12 0x50a454a2a0824051504142a054b7b49774a540a5b4759783)) = box30498_14_gram141_run64 := by decide +kernel

private theorem box30498_14_gram141_run : box30498_14_gram139_right.bind (run row30498Orientation.signs 76 0x50a454a2a0824051504142a054b7b49774a540a5b4759783807370a250a2a08298425471405150419230712092ba32a7549784a574a542a571a590a540a5a194a954807370a250a2a382a082547140512150712095b732a75497a38774a5ba75a9759175807387a270a250a2a082ba62b76254712150712095b754b7b49774a582a5b475b765b265807387a276a275a265a270a250a2a082) = box30498_14_gram141_run64 :=
  run_from_eq row30498Orientation.signs 32 44 0x50a454a2a0824051504142a054b7b49774a540a5b4759783807370a250a2a08298425471405150419230712092ba32a7549784a574a542a571a590a540a5a194a954807370a250a2a382a082547140512150712095b732a75497a38774a5ba75a9759175807387a270a250a2a082ba62b76254712150712095b754b7b49774a582a5b475b765b265807387a276a275a265a270a250a2a082 box30498_14_gram141_run0_eq (run_from_eq row30498Orientation.signs 32 12 0x50a454a2a0824051504142a054b7b49774a540a5b4759783807370a250a2a08298425471405150419230712092ba32a7549784a574a542a571a590a540a5a194a954807370a250a2a382a082547140512150712095b732a7 box30498_14_gram141_run32_eq (box30498_14_gram141_run64_eq))

def box30498_14_gram141 : Tree 12 := .close 76 0x50a454a2a0824051504142a054b7b49774a540a5b4759783807370a250a2a08298425471405150419230712092ba32a7549784a574a542a571a590a540a5a194a954807370a250a2a382a082547140512150712095b732a75497a38774a5ba75a9759175807387a270a250a2a082ba62b76254712150712095b754b7b49774a582a5b475b765b265807387a276a275a265a270a250a2a082
private theorem box30498_14_gram141_checked : box30498_14_gram141.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram139_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram141_run (by decide +kernel)

def box30498_14_gram139 : Tree 12 := .split 16 0x5471712074a554712150712050a2a0822150807370a250a2a08287a582a575a2 2 10 (-74732465874382) box30498_14_gram140 box30498_14_gram141
private theorem box30498_14_gram139_checked : box30498_14_gram139.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram135_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram139_run box30498_14_gram139_left_eq box30498_14_gram139_right_eq box30498_14_gram140_checked box30498_14_gram141_checked

def box30498_14_gram135 : Tree 12 := .split 1 0x76a2 5 10 (83750976292113) box30498_14_gram136 box30498_14_gram139
private theorem box30498_14_gram135_checked : box30498_14_gram135.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram127_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram135_run box30498_14_gram135_left_eq box30498_14_gram135_right_eq box30498_14_gram136_checked box30498_14_gram139_checked

def box30498_14_gram127 : Tree 12 := .split 0 0x0 2 10 (-77435648440010) box30498_14_gram128 box30498_14_gram135
theorem box30498_14_gram127_checked : box30498_14_gram127.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram126_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram127_run box30498_14_gram127_left_eq box30498_14_gram127_right_eq box30498_14_gram128_checked box30498_14_gram135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
