module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box08.Bounds

/-! # Gram checks for row 30502 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram0_right.bind (run row30502Orientation.signs 3 0x539298323120))).map Grid.toRows)
private def box30502_8_gram22_run0 : Option (Grid 12) := box30502_8_gram22_run0Rows.map Grid.ofRows
private theorem box30502_8_gram22_run0_eq : (box30502_8_gram0_right.bind (run row30502Orientation.signs 3 0x539298323120)) = box30502_8_gram22_run0 := by decide +kernel

private theorem box30502_8_gram22_run : box30502_8_gram0_right.bind (run row30502Orientation.signs 3 0x539298323120) = box30502_8_gram22_run0 :=
  box30502_8_gram22_run0_eq

private def box30502_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram22_run0 0 0 0 5 (129366020148848) false).map Grid.toRows)
private def box30502_8_gram22_left : Option (Grid 12) := box30502_8_gram22_leftRows.map Grid.ofRows
private theorem box30502_8_gram22_left_eq : splitChild? row30502Orientation.signs box30502_8_gram22_run0 0 0 0 5 (129366020148848) false = box30502_8_gram22_left := by decide +kernel

private def box30502_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram22_run0 0 0 0 5 (129366020148848) true).map Grid.toRows)
private def box30502_8_gram22_right : Option (Grid 12) := box30502_8_gram22_rightRows.map Grid.ofRows
private theorem box30502_8_gram22_right_eq : splitChild? row30502Orientation.signs box30502_8_gram22_run0 0 0 0 5 (129366020148848) true = box30502_8_gram22_right := by decide +kernel

private def box30502_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram22_left.bind (run row30502Orientation.signs 19 0x6085806580939052605285605086907570658093769290526052852050869075706585935310))).map Grid.toRows)
private def box30502_8_gram23_run0 : Option (Grid 12) := box30502_8_gram23_run0Rows.map Grid.ofRows
private theorem box30502_8_gram23_run0_eq : (box30502_8_gram22_left.bind (run row30502Orientation.signs 19 0x6085806580939052605285605086907570658093769290526052852050869075706585935310)) = box30502_8_gram23_run0 := by decide +kernel

private theorem box30502_8_gram23_run : box30502_8_gram22_left.bind (run row30502Orientation.signs 19 0x6085806580939052605285605086907570658093769290526052852050869075706585935310) = box30502_8_gram23_run0 :=
  box30502_8_gram23_run0_eq

def box30502_8_gram23 : Tree 12 := .close 19 0x6085806580939052605285605086907570658093769290526052852050869075706585935310
private theorem box30502_8_gram23_checked : box30502_8_gram23.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box30502_8_gram23_run (by decide +kernel)

private theorem box30502_8_gram24_run : box30502_8_gram22_right.bind (run row30502Orientation.signs 0 0x0) = box30502_8_gram22_right :=
  run_from_zero row30502Orientation.signs 0 box30502_8_gram22_right

private def box30502_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram22_right 0 0 2 3 (158842596021880) false).map Grid.toRows)
private def box30502_8_gram24_left : Option (Grid 12) := box30502_8_gram24_leftRows.map Grid.ofRows
private theorem box30502_8_gram24_left_eq : splitChild? row30502Orientation.signs box30502_8_gram22_right 0 0 2 3 (158842596021880) false = box30502_8_gram24_left := by decide +kernel

private def box30502_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram22_right 0 0 2 3 (158842596021880) true).map Grid.toRows)
private def box30502_8_gram24_right : Option (Grid 12) := box30502_8_gram24_rightRows.map Grid.ofRows
private theorem box30502_8_gram24_right_eq : splitChild? row30502Orientation.signs box30502_8_gram22_right 0 0 2 3 (158842596021880) true = box30502_8_gram24_right := by decide +kernel

private def box30502_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram24_left.bind (run row30502Orientation.signs 1 0x8130))).map Grid.toRows)
private def box30502_8_gram25_run0 : Option (Grid 12) := box30502_8_gram25_run0Rows.map Grid.ofRows
private theorem box30502_8_gram25_run0_eq : (box30502_8_gram24_left.bind (run row30502Orientation.signs 1 0x8130)) = box30502_8_gram25_run0 := by decide +kernel

private theorem box30502_8_gram25_run : box30502_8_gram24_left.bind (run row30502Orientation.signs 1 0x8130) = box30502_8_gram25_run0 :=
  box30502_8_gram25_run0_eq

private def box30502_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram25_run0 0 0 0 5 (168239413224878) false).map Grid.toRows)
private def box30502_8_gram25_left : Option (Grid 12) := box30502_8_gram25_leftRows.map Grid.ofRows
private theorem box30502_8_gram25_left_eq : splitChild? row30502Orientation.signs box30502_8_gram25_run0 0 0 0 5 (168239413224878) false = box30502_8_gram25_left := by decide +kernel

private def box30502_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram25_run0 0 0 0 5 (168239413224878) true).map Grid.toRows)
private def box30502_8_gram25_right : Option (Grid 12) := box30502_8_gram25_rightRows.map Grid.ofRows
private theorem box30502_8_gram25_right_eq : splitChild? row30502Orientation.signs box30502_8_gram25_run0 0 0 0 5 (168239413224878) true = box30502_8_gram25_right := by decide +kernel

private def box30502_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram25_left.bind (run row30502Orientation.signs 32 0x329032808093908398b290b280b2b982b932b05182b0b280b160b6509230b32090868093b0829832b0518260b160b0869086b685b0658093b682b051856082609086b68580939863905285606320b986908660528520))).map Grid.toRows)
private def box30502_8_gram26_run0 : Option (Grid 12) := box30502_8_gram26_run0Rows.map Grid.ofRows
private theorem box30502_8_gram26_run0_eq : (box30502_8_gram25_left.bind (run row30502Orientation.signs 32 0x329032808093908398b290b280b2b982b932b05182b0b280b160b6509230b32090868093b0829832b0518260b160b0869086b685b0658093b682b051856082609086b68580939863905285606320b986908660528520)) = box30502_8_gram26_run0 := by decide +kernel

private def box30502_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram26_run0.bind (run row30502Orientation.signs 11 0x329032808093908398b290b280b2b982b932b05182b0))).map Grid.toRows)
private def box30502_8_gram26_run32 : Option (Grid 12) := box30502_8_gram26_run32Rows.map Grid.ofRows
private theorem box30502_8_gram26_run32_eq : (box30502_8_gram26_run0.bind (run row30502Orientation.signs 11 0x329032808093908398b290b280b2b982b932b05182b0)) = box30502_8_gram26_run32 := by decide +kernel

private theorem box30502_8_gram26_run : box30502_8_gram25_left.bind (run row30502Orientation.signs 43 0x329032808093908398b290b280b2b982b932b05182b0b280b160b6509230b32090868093b0829832b0518260b160b0869086b685b0658093b682b051856082609086b68580939863905285606320b986908660528520) = box30502_8_gram26_run32 :=
  run_from_eq row30502Orientation.signs 32 11 0x329032808093908398b290b280b2b982b932b05182b0b280b160b6509230b32090868093b0829832b0518260b160b0869086b685b0658093b682b051856082609086b68580939863905285606320b986908660528520 box30502_8_gram26_run0_eq (box30502_8_gram26_run32_eq)

def box30502_8_gram26 : Tree 12 := .close 43 0x329032808093908398b290b280b2b982b932b05182b0b280b160b6509230b32090868093b0829832b0518260b160b0869086b685b0658093b682b051856082609086b68580939863905285606320b986908660528520
private theorem box30502_8_gram26_checked : box30502_8_gram26.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box30502_8_gram26_run (by decide +kernel)

private def box30502_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram25_right.bind (run row30502Orientation.signs 19 0x918681b2b680b051b160b680b051b160b983b680b320b082b051b18281602160812060522150))).map Grid.toRows)
private def box30502_8_gram27_run0 : Option (Grid 12) := box30502_8_gram27_run0Rows.map Grid.ofRows
private theorem box30502_8_gram27_run0_eq : (box30502_8_gram25_right.bind (run row30502Orientation.signs 19 0x918681b2b680b051b160b680b051b160b983b680b320b082b051b18281602160812060522150)) = box30502_8_gram27_run0 := by decide +kernel

private theorem box30502_8_gram27_run : box30502_8_gram25_right.bind (run row30502Orientation.signs 19 0x918681b2b680b051b160b680b051b160b983b680b320b082b051b18281602160812060522150) = box30502_8_gram27_run0 :=
  box30502_8_gram27_run0_eq

private def box30502_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram27_run0 0 0 2 3 (136074002417915) false).map Grid.toRows)
private def box30502_8_gram27_left : Option (Grid 12) := box30502_8_gram27_leftRows.map Grid.ofRows
private theorem box30502_8_gram27_left_eq : splitChild? row30502Orientation.signs box30502_8_gram27_run0 0 0 2 3 (136074002417915) false = box30502_8_gram27_left := by decide +kernel

private def box30502_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram27_run0 0 0 2 3 (136074002417915) true).map Grid.toRows)
private def box30502_8_gram27_right : Option (Grid 12) := box30502_8_gram27_rightRows.map Grid.ofRows
private theorem box30502_8_gram27_right_eq : splitChild? row30502Orientation.signs box30502_8_gram27_run0 0 0 2 3 (136074002417915) true = box30502_8_gram27_right := by decide +kernel

private def box30502_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram27_left.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30502_8_gram28_run0 : Option (Grid 12) := box30502_8_gram28_run0Rows.map Grid.ofRows
private theorem box30502_8_gram28_run0_eq : (box30502_8_gram27_left.bind (run row30502Orientation.signs 1 0x7032)) = box30502_8_gram28_run0 := by decide +kernel

private theorem box30502_8_gram28_run : box30502_8_gram27_left.bind (run row30502Orientation.signs 1 0x7032) = box30502_8_gram28_run0 :=
  box30502_8_gram28_run0_eq

private def box30502_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram28_run0 0 0 0 5 (187676109762893) false).map Grid.toRows)
private def box30502_8_gram28_left : Option (Grid 12) := box30502_8_gram28_leftRows.map Grid.ofRows
private theorem box30502_8_gram28_left_eq : splitChild? row30502Orientation.signs box30502_8_gram28_run0 0 0 0 5 (187676109762893) false = box30502_8_gram28_left := by decide +kernel

private def box30502_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram28_run0 0 0 0 5 (187676109762893) true).map Grid.toRows)
private def box30502_8_gram28_right : Option (Grid 12) := box30502_8_gram28_rightRows.map Grid.ofRows
private theorem box30502_8_gram28_right_eq : splitChild? row30502Orientation.signs box30502_8_gram28_run0 0 0 0 5 (187676109762893) true = box30502_8_gram28_right := by decide +kernel

private def box30502_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram28_left.bind (run row30502Orientation.signs 32 0x9741712074ba21b691b5b4957194917491639753b982b9327532713270326381543182b0b6803160b720b620b320532074ba63b832b892b69186b7954395b26581b2b492b982b082b932b06142515431b62182b0b680b160b720b32054104310b26598634253b0826381b0614031b62182b0b680b1608160712031204310b26580939863907261529052b0514051b621b680b1607160316021606150632054979753925381b26052b051b62121505320))).map Grid.toRows)
private def box30502_8_gram29_run0 : Option (Grid 12) := box30502_8_gram29_run0Rows.map Grid.ofRows
private theorem box30502_8_gram29_run0_eq : (box30502_8_gram28_left.bind (run row30502Orientation.signs 32 0x9741712074ba21b691b5b4957194917491639753b982b9327532713270326381543182b0b6803160b720b620b320532074ba63b832b892b69186b7954395b26581b2b492b982b082b932b06142515431b62182b0b680b160b720b32054104310b26598634253b0826381b0614031b62182b0b680b1608160712031204310b26580939863907261529052b0514051b621b680b1607160316021606150632054979753925381b26052b051b62121505320)) = box30502_8_gram29_run0 := by decide +kernel

private def box30502_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram29_run0.bind (run row30502Orientation.signs 32 0x9741712074ba21b691b5b4957194917491639753b982b9327532713270326381543182b0b6803160b720b620b320532074ba63b832b892b69186b7954395b26581b2b492b982b082b932b06142515431b62182b0b680b160b720b32054104310b26598634253b0826381b0614031b621))).map Grid.toRows)
private def box30502_8_gram29_run32 : Option (Grid 12) := box30502_8_gram29_run32Rows.map Grid.ofRows
private theorem box30502_8_gram29_run32_eq : (box30502_8_gram29_run0.bind (run row30502Orientation.signs 32 0x9741712074ba21b691b5b4957194917491639753b982b9327532713270326381543182b0b6803160b720b620b320532074ba63b832b892b69186b7954395b26581b2b492b982b082b932b06142515431b62182b0b680b160b720b32054104310b26598634253b0826381b0614031b621)) = box30502_8_gram29_run32 := by decide +kernel

private def box30502_8_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram29_run32.bind (run row30502Orientation.signs 24 0x9741712074ba21b691b5b4957194917491639753b982b9327532713270326381543182b0b6803160b720b620b3205320))).map Grid.toRows)
private def box30502_8_gram29_run64 : Option (Grid 12) := box30502_8_gram29_run64Rows.map Grid.ofRows
private theorem box30502_8_gram29_run64_eq : (box30502_8_gram29_run32.bind (run row30502Orientation.signs 24 0x9741712074ba21b691b5b4957194917491639753b982b9327532713270326381543182b0b6803160b720b620b3205320)) = box30502_8_gram29_run64 := by decide +kernel

private theorem box30502_8_gram29_run : box30502_8_gram28_left.bind (run row30502Orientation.signs 88 0x9741712074ba21b691b5b4957194917491639753b982b9327532713270326381543182b0b6803160b720b620b320532074ba63b832b892b69186b7954395b26581b2b492b982b082b932b06142515431b62182b0b680b160b720b32054104310b26598634253b0826381b0614031b62182b0b680b1608160712031204310b26580939863907261529052b0514051b621b680b1607160316021606150632054979753925381b26052b051b62121505320) = box30502_8_gram29_run64 :=
  run_from_eq row30502Orientation.signs 32 56 0x9741712074ba21b691b5b4957194917491639753b982b9327532713270326381543182b0b6803160b720b620b320532074ba63b832b892b69186b7954395b26581b2b492b982b082b932b06142515431b62182b0b680b160b720b32054104310b26598634253b0826381b0614031b62182b0b680b1608160712031204310b26580939863907261529052b0514051b621b680b1607160316021606150632054979753925381b26052b051b62121505320 box30502_8_gram29_run0_eq (run_from_eq row30502Orientation.signs 32 24 0x9741712074ba21b691b5b4957194917491639753b982b9327532713270326381543182b0b6803160b720b620b320532074ba63b832b892b69186b7954395b26581b2b492b982b082b932b06142515431b62182b0b680b160b720b32054104310b26598634253b0826381b0614031b621 box30502_8_gram29_run32_eq (box30502_8_gram29_run64_eq))

def box30502_8_gram29 : Tree 12 := .close 88 0x9741712074ba21b691b5b4957194917491639753b982b9327532713270326381543182b0b6803160b720b620b320532074ba63b832b892b69186b7954395b26581b2b492b982b082b932b06142515431b62182b0b680b160b720b32054104310b26598634253b0826381b0614031b62182b0b680b1608160712031204310b26580939863907261529052b0514051b621b680b1607160316021606150632054979753925381b26052b051b62121505320
private theorem box30502_8_gram29_checked : box30502_8_gram29.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box30502_8_gram29_run (by decide +kernel)

private def box30502_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram28_right.bind (run row30502Orientation.signs 9 0x8160216061b5b26581b2b1826052b6212150))).map Grid.toRows)
private def box30502_8_gram30_run0 : Option (Grid 12) := box30502_8_gram30_run0Rows.map Grid.ofRows
private theorem box30502_8_gram30_run0_eq : (box30502_8_gram28_right.bind (run row30502Orientation.signs 9 0x8160216061b5b26581b2b1826052b6212150)) = box30502_8_gram30_run0 := by decide +kernel

private theorem box30502_8_gram30_run : box30502_8_gram28_right.bind (run row30502Orientation.signs 9 0x8160216061b5b26581b2b1826052b6212150) = box30502_8_gram30_run0 :=
  box30502_8_gram30_run0_eq

private def box30502_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram30_run0 0 0 2 3 (124689705615933) false).map Grid.toRows)
private def box30502_8_gram30_left : Option (Grid 12) := box30502_8_gram30_leftRows.map Grid.ofRows
private theorem box30502_8_gram30_left_eq : splitChild? row30502Orientation.signs box30502_8_gram30_run0 0 0 2 3 (124689705615933) false = box30502_8_gram30_left := by decide +kernel

private def box30502_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram30_run0 0 0 2 3 (124689705615933) true).map Grid.toRows)
private def box30502_8_gram30_right : Option (Grid 12) := box30502_8_gram30_rightRows.map Grid.ofRows
private theorem box30502_8_gram30_right_eq : splitChild? row30502Orientation.signs box30502_8_gram30_run0 0 0 2 3 (124689705615933) true = box30502_8_gram30_right := by decide +kernel

private def box30502_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram30_left.bind (run row30502Orientation.signs 32 0xb320b26581b2b182b051b621b680b26581b2b182b082b051b68061b5b26581b2b182b051b621b680b26581b2b1829072b051b621b680b2659753925381b2b1827032b051b6215320))).map Grid.toRows)
private def box30502_8_gram31_run0 : Option (Grid 12) := box30502_8_gram31_run0Rows.map Grid.ofRows
private theorem box30502_8_gram31_run0_eq : (box30502_8_gram30_left.bind (run row30502Orientation.signs 32 0xb320b26581b2b182b051b621b680b26581b2b182b082b051b68061b5b26581b2b182b051b621b680b26581b2b1829072b051b621b680b2659753925381b2b1827032b051b6215320)) = box30502_8_gram31_run0 := by decide +kernel

private def box30502_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram31_run0.bind (run row30502Orientation.signs 4 0xb320b26581b2b182))).map Grid.toRows)
private def box30502_8_gram31_run32 : Option (Grid 12) := box30502_8_gram31_run32Rows.map Grid.ofRows
private theorem box30502_8_gram31_run32_eq : (box30502_8_gram31_run0.bind (run row30502Orientation.signs 4 0xb320b26581b2b182)) = box30502_8_gram31_run32 := by decide +kernel

private theorem box30502_8_gram31_run : box30502_8_gram30_left.bind (run row30502Orientation.signs 36 0xb320b26581b2b182b051b621b680b26581b2b182b082b051b68061b5b26581b2b182b051b621b680b26581b2b1829072b051b621b680b2659753925381b2b1827032b051b6215320) = box30502_8_gram31_run32 :=
  run_from_eq row30502Orientation.signs 32 4 0xb320b26581b2b182b051b621b680b26581b2b182b082b051b68061b5b26581b2b182b051b621b680b26581b2b1829072b051b621b680b2659753925381b2b1827032b051b6215320 box30502_8_gram31_run0_eq (box30502_8_gram31_run32_eq)

private def box30502_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram31_run32 0 0 0 5 (197394458031900) false).map Grid.toRows)
private def box30502_8_gram31_left : Option (Grid 12) := box30502_8_gram31_leftRows.map Grid.ofRows
private theorem box30502_8_gram31_left_eq : splitChild? row30502Orientation.signs box30502_8_gram31_run32 0 0 0 5 (197394458031900) false = box30502_8_gram31_left := by decide +kernel

private def box30502_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram31_run32 0 0 0 5 (197394458031900) true).map Grid.toRows)
private def box30502_8_gram31_right : Option (Grid 12) := box30502_8_gram31_rightRows.map Grid.ofRows
private theorem box30502_8_gram31_right_eq : splitChild? row30502Orientation.signs box30502_8_gram31_run32 0 0 0 5 (197394458031900) true = box30502_8_gram31_right := by decide +kernel

private def box30502_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram31_left.bind (run row30502Orientation.signs 21 0x65326381816031606150312063b8809390739863975381b2b1826352605275328261b621615021505320))).map Grid.toRows)
private def box30502_8_gram32_run0 : Option (Grid 12) := box30502_8_gram32_run0Rows.map Grid.ofRows
private theorem box30502_8_gram32_run0_eq : (box30502_8_gram31_left.bind (run row30502Orientation.signs 21 0x65326381816031606150312063b8809390739863975381b2b1826352605275328261b621615021505320)) = box30502_8_gram32_run0 := by decide +kernel

private theorem box30502_8_gram32_run : box30502_8_gram31_left.bind (run row30502Orientation.signs 21 0x65326381816031606150312063b8809390739863975381b2b1826352605275328261b621615021505320) = box30502_8_gram32_run0 :=
  box30502_8_gram32_run0_eq

def box30502_8_gram32 : Tree 12 := .close 21 0x65326381816031606150312063b8809390739863975381b2b1826352605275328261b621615021505320
private theorem box30502_8_gram32_checked : box30502_8_gram32.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box30502_8_gram32_run (by decide +kernel)

private def box30502_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram31_right.bind (run row30502Orientation.signs 17 0x30626032638181603160632063b8318661b581b2b182635260528261b62121505320))).map Grid.toRows)
private def box30502_8_gram33_run0 : Option (Grid 12) := box30502_8_gram33_run0Rows.map Grid.ofRows
private theorem box30502_8_gram33_run0_eq : (box30502_8_gram31_right.bind (run row30502Orientation.signs 17 0x30626032638181603160632063b8318661b581b2b182635260528261b62121505320)) = box30502_8_gram33_run0 := by decide +kernel

private theorem box30502_8_gram33_run : box30502_8_gram31_right.bind (run row30502Orientation.signs 17 0x30626032638181603160632063b8318661b581b2b182635260528261b62121505320) = box30502_8_gram33_run0 :=
  box30502_8_gram33_run0_eq

def box30502_8_gram33 : Tree 12 := .close 17 0x30626032638181603160632063b8318661b581b2b182635260528261b62121505320
private theorem box30502_8_gram33_checked : box30502_8_gram33.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box30502_8_gram33_run (by decide +kernel)

def box30502_8_gram31 : Tree 12 := .split 36 0xb320b26581b2b182b051b621b680b26581b2b182b082b051b68061b5b26581b2b182b051b621b680b26581b2b1829072b051b621b680b2659753925381b2b1827032b051b6215320 0 5 (197394458031900) box30502_8_gram32 box30502_8_gram33
private theorem box30502_8_gram31_checked : box30502_8_gram31.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box30502_8_gram31_run box30502_8_gram31_left_eq box30502_8_gram31_right_eq box30502_8_gram32_checked box30502_8_gram33_checked

private def box30502_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram30_right.bind (run row30502Orientation.signs 32 0x917474535431716074ba918661b5b795b495439581b2b492b982b182b93242515431b3204395b265b082b05154315410431040514031b621b6808160762054974395809390739863975392534253b182907275327032b051632053203120))).map Grid.toRows)
private def box30502_8_gram34_run0 : Option (Grid 12) := box30502_8_gram34_run0Rows.map Grid.ofRows
private theorem box30502_8_gram34_run0_eq : (box30502_8_gram30_right.bind (run row30502Orientation.signs 32 0x917474535431716074ba918661b5b795b495439581b2b492b982b182b93242515431b3204395b265b082b05154315410431040514031b621b6808160762054974395809390739863975392534253b182907275327032b051632053203120)) = box30502_8_gram34_run0 := by decide +kernel

private def box30502_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram34_run0.bind (run row30502Orientation.signs 15 0x917474535431716074ba918661b5b795b495439581b2b492b982b182b932))).map Grid.toRows)
private def box30502_8_gram34_run32 : Option (Grid 12) := box30502_8_gram34_run32Rows.map Grid.ofRows
private theorem box30502_8_gram34_run32_eq : (box30502_8_gram34_run0.bind (run row30502Orientation.signs 15 0x917474535431716074ba918661b5b795b495439581b2b492b982b182b932)) = box30502_8_gram34_run32 := by decide +kernel

private theorem box30502_8_gram34_run : box30502_8_gram30_right.bind (run row30502Orientation.signs 47 0x917474535431716074ba918661b5b795b495439581b2b492b982b182b93242515431b3204395b265b082b05154315410431040514031b621b6808160762054974395809390739863975392534253b182907275327032b051632053203120) = box30502_8_gram34_run32 :=
  run_from_eq row30502Orientation.signs 32 15 0x917474535431716074ba918661b5b795b495439581b2b492b982b182b93242515431b3204395b265b082b05154315410431040514031b621b6808160762054974395809390739863975392534253b182907275327032b051632053203120 box30502_8_gram34_run0_eq (box30502_8_gram34_run32_eq)

def box30502_8_gram34 : Tree 12 := .close 47 0x917474535431716074ba918661b5b795b495439581b2b492b982b182b93242515431b3204395b265b082b05154315410431040514031b621b6808160762054974395809390739863975392534253b182907275327032b051632053203120
private theorem box30502_8_gram34_checked : box30502_8_gram34.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box30502_8_gram34_run (by decide +kernel)

def box30502_8_gram30 : Tree 12 := .split 9 0x8160216061b5b26581b2b1826052b6212150 2 3 (124689705615933) box30502_8_gram31 box30502_8_gram34
private theorem box30502_8_gram30_checked : box30502_8_gram30.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box30502_8_gram30_run box30502_8_gram30_left_eq box30502_8_gram30_right_eq box30502_8_gram31_checked box30502_8_gram34_checked

def box30502_8_gram28 : Tree 12 := .split 1 0x7032 0 5 (187676109762893) box30502_8_gram29 box30502_8_gram30
private theorem box30502_8_gram28_checked : box30502_8_gram28.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box30502_8_gram28_run box30502_8_gram28_left_eq box30502_8_gram28_right_eq box30502_8_gram29_checked box30502_8_gram30_checked

private def box30502_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram27_right.bind (run row30502Orientation.signs 32 0x74ba4097b795b49574954075719490b2b982b932b0614051543182b0b680b160b320312074ba92b621b691b5b795b695b4954395b29592b3809398b290b2b392b982b932b061543182b0b680b16071609230b320312021b69086b6954395b295809398b290b2b982b082b932b0615431b680b1609230b32043109086b295809398b290b2b982b682b082b93254b1b0614051b680b1609230b3209086b295809398b2b982b082b93254b1b061b680b1609230b3209086b295809398b2b492b982b682b082b932b061b680b1609230b3209086b2958093b982b682b082b932b061b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b29580934253b982b682b082b932b051b680b1609230b320431042109086b2958093b982b082b932b0514051b680b160b320712054979086b29597539253b9829072b93298327032b05192314031b160b32053203120))).map Grid.toRows)
private def box30502_8_gram35_run0 : Option (Grid 12) := box30502_8_gram35_run0Rows.map Grid.ofRows
private theorem box30502_8_gram35_run0_eq : (box30502_8_gram27_right.bind (run row30502Orientation.signs 32 0x74ba4097b795b49574954075719490b2b982b932b0614051543182b0b680b160b320312074ba92b621b691b5b795b695b4954395b29592b3809398b290b2b392b982b932b061543182b0b680b16071609230b320312021b69086b6954395b295809398b290b2b982b082b932b0615431b680b1609230b32043109086b295809398b290b2b982b682b082b93254b1b0614051b680b1609230b3209086b295809398b2b982b082b93254b1b061b680b1609230b3209086b295809398b2b492b982b682b082b932b061b680b1609230b3209086b2958093b982b682b082b932b061b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b29580934253b982b682b082b932b051b680b1609230b320431042109086b2958093b982b082b932b0514051b680b160b320712054979086b29597539253b9829072b93298327032b05192314031b160b32053203120)) = box30502_8_gram35_run0 := by decide +kernel

private def box30502_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram35_run0.bind (run row30502Orientation.signs 32 0x74ba4097b795b49574954075719490b2b982b932b0614051543182b0b680b160b320312074ba92b621b691b5b795b695b4954395b29592b3809398b290b2b392b982b932b061543182b0b680b16071609230b320312021b69086b6954395b295809398b290b2b982b082b932b0615431b680b1609230b32043109086b295809398b290b2b982b682b082b93254b1b0614051b680b1609230b3209086b295809398b2b982b082b93254b1b061b680b1609230b3209086b295809398b2b492b982b682b082b932b061b680b1609230b3209086b2958093b982b682b082b932b061b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b29580934253b982b682b082b932b051b680b1609230))).map Grid.toRows)
private def box30502_8_gram35_run32 : Option (Grid 12) := box30502_8_gram35_run32Rows.map Grid.ofRows
private theorem box30502_8_gram35_run32_eq : (box30502_8_gram35_run0.bind (run row30502Orientation.signs 32 0x74ba4097b795b49574954075719490b2b982b932b0614051543182b0b680b160b320312074ba92b621b691b5b795b695b4954395b29592b3809398b290b2b392b982b932b061543182b0b680b16071609230b320312021b69086b6954395b295809398b290b2b982b082b932b0615431b680b1609230b32043109086b295809398b290b2b982b682b082b93254b1b0614051b680b1609230b3209086b295809398b2b982b082b93254b1b061b680b1609230b3209086b295809398b2b492b982b682b082b932b061b680b1609230b3209086b2958093b982b682b082b932b061b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b29580934253b982b682b082b932b051b680b1609230)) = box30502_8_gram35_run32 := by decide +kernel

private def box30502_8_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram35_run32.bind (run row30502Orientation.signs 32 0x74ba4097b795b49574954075719490b2b982b932b0614051543182b0b680b160b320312074ba92b621b691b5b795b695b4954395b29592b3809398b290b2b392b982b932b061543182b0b680b16071609230b320312021b69086b6954395b295809398b290b2b982b082b932b0615431b680b1609230b32043109086b295809398b290b2b982b682b082b93254b1b0614051b680b1609230b3209086b295809398b2b982b082b93254b1b061b680b1609230b3209086b295809398b2b492b982b682b082b932b061b680b1609230b3209086b2958093b982b682b082b932b061b680b1609230b3209086b2958093b982))).map Grid.toRows)
private def box30502_8_gram35_run64 : Option (Grid 12) := box30502_8_gram35_run64Rows.map Grid.ofRows
private theorem box30502_8_gram35_run64_eq : (box30502_8_gram35_run32.bind (run row30502Orientation.signs 32 0x74ba4097b795b49574954075719490b2b982b932b0614051543182b0b680b160b320312074ba92b621b691b5b795b695b4954395b29592b3809398b290b2b392b982b932b061543182b0b680b16071609230b320312021b69086b6954395b295809398b290b2b982b082b932b0615431b680b1609230b32043109086b295809398b290b2b982b682b082b93254b1b0614051b680b1609230b3209086b295809398b2b982b082b93254b1b061b680b1609230b3209086b295809398b2b492b982b682b082b932b061b680b1609230b3209086b2958093b982b682b082b932b061b680b1609230b3209086b2958093b982)) = box30502_8_gram35_run64 := by decide +kernel

private def box30502_8_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram35_run64.bind (run row30502Orientation.signs 32 0x74ba4097b795b49574954075719490b2b982b932b0614051543182b0b680b160b320312074ba92b621b691b5b795b695b4954395b29592b3809398b290b2b392b982b932b061543182b0b680b16071609230b320312021b69086b6954395b295809398b290b2b982b082b932b0615431b680b1609230b32043109086b295809398b290b2b982b682b082b93254b1b0614051b680b1609230b3209086b295809398b2b982b082b93254b1b061b680b160))).map Grid.toRows)
private def box30502_8_gram35_run96 : Option (Grid 12) := box30502_8_gram35_run96Rows.map Grid.ofRows
private theorem box30502_8_gram35_run96_eq : (box30502_8_gram35_run64.bind (run row30502Orientation.signs 32 0x74ba4097b795b49574954075719490b2b982b932b0614051543182b0b680b160b320312074ba92b621b691b5b795b695b4954395b29592b3809398b290b2b392b982b932b061543182b0b680b16071609230b320312021b69086b6954395b295809398b290b2b982b082b932b0615431b680b1609230b32043109086b295809398b290b2b982b682b082b93254b1b0614051b680b1609230b3209086b295809398b2b982b082b93254b1b061b680b160)) = box30502_8_gram35_run96 := by decide +kernel

private def box30502_8_gram35_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram35_run96.bind (run row30502Orientation.signs 32 0x74ba4097b795b49574954075719490b2b982b932b0614051543182b0b680b160b320312074ba92b621b691b5b795b695b4954395b29592b3809398b290b2b392b982b932b061543182b0b680b16071609230b320312021b69086b6954395b295809398b290b2b982b082b932b0615431))).map Grid.toRows)
private def box30502_8_gram35_run128 : Option (Grid 12) := box30502_8_gram35_run128Rows.map Grid.ofRows
private theorem box30502_8_gram35_run128_eq : (box30502_8_gram35_run96.bind (run row30502Orientation.signs 32 0x74ba4097b795b49574954075719490b2b982b932b0614051543182b0b680b160b320312074ba92b621b691b5b795b695b4954395b29592b3809398b290b2b392b982b932b061543182b0b680b16071609230b320312021b69086b6954395b295809398b290b2b982b082b932b0615431)) = box30502_8_gram35_run128 := by decide +kernel

private def box30502_8_gram35_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram35_run128.bind (run row30502Orientation.signs 24 0x74ba4097b795b49574954075719490b2b982b932b0614051543182b0b680b160b320312074ba92b621b691b5b795b695))).map Grid.toRows)
private def box30502_8_gram35_run160 : Option (Grid 12) := box30502_8_gram35_run160Rows.map Grid.ofRows
private theorem box30502_8_gram35_run160_eq : (box30502_8_gram35_run128.bind (run row30502Orientation.signs 24 0x74ba4097b795b49574954075719490b2b982b932b0614051543182b0b680b160b320312074ba92b621b691b5b795b695)) = box30502_8_gram35_run160 := by decide +kernel

private theorem box30502_8_gram35_run : box30502_8_gram27_right.bind (run row30502Orientation.signs 184 0x74ba4097b795b49574954075719490b2b982b932b0614051543182b0b680b160b320312074ba92b621b691b5b795b695b4954395b29592b3809398b290b2b392b982b932b061543182b0b680b16071609230b320312021b69086b6954395b295809398b290b2b982b082b932b0615431b680b1609230b32043109086b295809398b290b2b982b682b082b93254b1b0614051b680b1609230b3209086b295809398b2b982b082b93254b1b061b680b1609230b3209086b295809398b2b492b982b682b082b932b061b680b1609230b3209086b2958093b982b682b082b932b061b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b29580934253b982b682b082b932b051b680b1609230b320431042109086b2958093b982b082b932b0514051b680b160b320712054979086b29597539253b9829072b93298327032b05192314031b160b32053203120) = box30502_8_gram35_run160 :=
  run_from_eq row30502Orientation.signs 32 152 0x74ba4097b795b49574954075719490b2b982b932b0614051543182b0b680b160b320312074ba92b621b691b5b795b695b4954395b29592b3809398b290b2b392b982b932b061543182b0b680b16071609230b320312021b69086b6954395b295809398b290b2b982b082b932b0615431b680b1609230b32043109086b295809398b290b2b982b682b082b93254b1b0614051b680b1609230b3209086b295809398b2b982b082b93254b1b061b680b1609230b3209086b295809398b2b492b982b682b082b932b061b680b1609230b3209086b2958093b982b682b082b932b061b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b29580934253b982b682b082b932b051b680b1609230b320431042109086b2958093b982b082b932b0514051b680b160b320712054979086b29597539253b9829072b93298327032b05192314031b160b32053203120 box30502_8_gram35_run0_eq (run_from_eq row30502Orientation.signs 32 120 0x74ba4097b795b49574954075719490b2b982b932b0614051543182b0b680b160b320312074ba92b621b691b5b795b695b4954395b29592b3809398b290b2b392b982b932b061543182b0b680b16071609230b320312021b69086b6954395b295809398b290b2b982b082b932b0615431b680b1609230b32043109086b295809398b290b2b982b682b082b93254b1b0614051b680b1609230b3209086b295809398b2b982b082b93254b1b061b680b1609230b3209086b295809398b2b492b982b682b082b932b061b680b1609230b3209086b2958093b982b682b082b932b061b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b29580934253b982b682b082b932b051b680b1609230 box30502_8_gram35_run32_eq (run_from_eq row30502Orientation.signs 32 88 0x74ba4097b795b49574954075719490b2b982b932b0614051543182b0b680b160b320312074ba92b621b691b5b795b695b4954395b29592b3809398b290b2b392b982b932b061543182b0b680b16071609230b320312021b69086b6954395b295809398b290b2b982b082b932b0615431b680b1609230b32043109086b295809398b290b2b982b682b082b93254b1b0614051b680b1609230b3209086b295809398b2b982b082b93254b1b061b680b1609230b3209086b295809398b2b492b982b682b082b932b061b680b1609230b3209086b2958093b982b682b082b932b061b680b1609230b3209086b2958093b982 box30502_8_gram35_run64_eq (run_from_eq row30502Orientation.signs 32 56 0x74ba4097b795b49574954075719490b2b982b932b0614051543182b0b680b160b320312074ba92b621b691b5b795b695b4954395b29592b3809398b290b2b392b982b932b061543182b0b680b16071609230b320312021b69086b6954395b295809398b290b2b982b082b932b0615431b680b1609230b32043109086b295809398b290b2b982b682b082b93254b1b0614051b680b1609230b3209086b295809398b2b982b082b93254b1b061b680b160 box30502_8_gram35_run96_eq (run_from_eq row30502Orientation.signs 32 24 0x74ba4097b795b49574954075719490b2b982b932b0614051543182b0b680b160b320312074ba92b621b691b5b795b695b4954395b29592b3809398b290b2b392b982b932b061543182b0b680b16071609230b320312021b69086b6954395b295809398b290b2b982b082b932b0615431 box30502_8_gram35_run128_eq (box30502_8_gram35_run160_eq)))))

private def box30502_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram35_run160 0 0 0 5 (187676109762893) false).map Grid.toRows)
private def box30502_8_gram35_left : Option (Grid 12) := box30502_8_gram35_leftRows.map Grid.ofRows
private theorem box30502_8_gram35_left_eq : splitChild? row30502Orientation.signs box30502_8_gram35_run160 0 0 0 5 (187676109762893) false = box30502_8_gram35_left := by decide +kernel

private def box30502_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_8_gram35_run160 0 0 0 5 (187676109762893) true).map Grid.toRows)
private def box30502_8_gram35_right : Option (Grid 12) := box30502_8_gram35_rightRows.map Grid.ofRows
private theorem box30502_8_gram35_right_eq : splitChild? row30502Orientation.signs box30502_8_gram35_run160 0 0 0 5 (187676109762893) true = box30502_8_gram35_right := by decide +kernel

private def box30502_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram35_left.bind (run row30502Orientation.signs 2 0x50717540))).map Grid.toRows)
private def box30502_8_gram36_run0 : Option (Grid 12) := box30502_8_gram36_run0Rows.map Grid.ofRows
private theorem box30502_8_gram36_run0_eq : (box30502_8_gram35_left.bind (run row30502Orientation.signs 2 0x50717540)) = box30502_8_gram36_run0 := by decide +kernel

private theorem box30502_8_gram36_run : box30502_8_gram35_left.bind (run row30502Orientation.signs 2 0x50717540) = box30502_8_gram36_run0 :=
  box30502_8_gram36_run0_eq

def box30502_8_gram36 : Tree 12 := .close 2 0x50717540
private theorem box30502_8_gram36_checked : box30502_8_gram36.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box30502_8_gram36_run (by decide +kernel)

private def box30502_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram35_right.bind (run row30502Orientation.signs 3 0x507170517510))).map Grid.toRows)
private def box30502_8_gram37_run0 : Option (Grid 12) := box30502_8_gram37_run0Rows.map Grid.ofRows
private theorem box30502_8_gram37_run0_eq : (box30502_8_gram35_right.bind (run row30502Orientation.signs 3 0x507170517510)) = box30502_8_gram37_run0 := by decide +kernel

private theorem box30502_8_gram37_run : box30502_8_gram35_right.bind (run row30502Orientation.signs 3 0x507170517510) = box30502_8_gram37_run0 :=
  box30502_8_gram37_run0_eq

def box30502_8_gram37 : Tree 12 := .close 3 0x507170517510
private theorem box30502_8_gram37_checked : box30502_8_gram37.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box30502_8_gram37_run (by decide +kernel)

def box30502_8_gram35 : Tree 12 := .split 184 0x74ba4097b795b49574954075719490b2b982b932b0614051543182b0b680b160b320312074ba92b621b691b5b795b695b4954395b29592b3809398b290b2b392b982b932b061543182b0b680b16071609230b320312021b69086b6954395b295809398b290b2b982b082b932b0615431b680b1609230b32043109086b295809398b290b2b982b682b082b93254b1b0614051b680b1609230b3209086b295809398b2b982b082b93254b1b061b680b1609230b3209086b295809398b2b492b982b682b082b932b061b680b1609230b3209086b2958093b982b682b082b932b061b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b29580934253b982b682b082b932b051b680b1609230b320431042109086b2958093b982b082b932b0514051b680b160b320712054979086b29597539253b9829072b93298327032b05192314031b160b32053203120 0 5 (187676109762893) box30502_8_gram36 box30502_8_gram37
private theorem box30502_8_gram35_checked : box30502_8_gram35.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box30502_8_gram35_run box30502_8_gram35_left_eq box30502_8_gram35_right_eq box30502_8_gram36_checked box30502_8_gram37_checked

def box30502_8_gram27 : Tree 12 := .split 19 0x918681b2b680b051b160b680b051b160b983b680b320b082b051b18281602160812060522150 2 3 (136074002417915) box30502_8_gram28 box30502_8_gram35
private theorem box30502_8_gram27_checked : box30502_8_gram27.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box30502_8_gram27_run box30502_8_gram27_left_eq box30502_8_gram27_right_eq box30502_8_gram28_checked box30502_8_gram35_checked

def box30502_8_gram25 : Tree 12 := .split 1 0x8130 0 5 (168239413224878) box30502_8_gram26 box30502_8_gram27
private theorem box30502_8_gram25_checked : box30502_8_gram25.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box30502_8_gram25_run box30502_8_gram25_left_eq box30502_8_gram25_right_eq box30502_8_gram26_checked box30502_8_gram27_checked

private def box30502_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_8_gram24_right.bind (run row30502Orientation.signs 1 0x9832))).map Grid.toRows)
private def box30502_8_gram38_run0 : Option (Grid 12) := box30502_8_gram38_run0Rows.map Grid.ofRows
private theorem box30502_8_gram38_run0_eq : (box30502_8_gram24_right.bind (run row30502Orientation.signs 1 0x9832)) = box30502_8_gram38_run0 := by decide +kernel

private theorem box30502_8_gram38_run : box30502_8_gram24_right.bind (run row30502Orientation.signs 1 0x9832) = box30502_8_gram38_run0 :=
  box30502_8_gram38_run0_eq

def box30502_8_gram38 : Tree 12 := .close 1 0x9832
private theorem box30502_8_gram38_checked : box30502_8_gram38.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box30502_8_gram38_run (by decide +kernel)

def box30502_8_gram24 : Tree 12 := .split 0 0x0 2 3 (158842596021880) box30502_8_gram25 box30502_8_gram38
private theorem box30502_8_gram24_checked : box30502_8_gram24.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box30502_8_gram24_run box30502_8_gram24_left_eq box30502_8_gram24_right_eq box30502_8_gram25_checked box30502_8_gram38_checked

def box30502_8_gram22 : Tree 12 := .split 3 0x539298323120 0 5 (129366020148848) box30502_8_gram23 box30502_8_gram24
theorem box30502_8_gram22_checked : box30502_8_gram22.checkToFrom row30502Orientation.signs (fun _ => false) box30502_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30502_8_gram22_run box30502_8_gram22_left_eq box30502_8_gram22_right_eq box30502_8_gram23_checked box30502_8_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
