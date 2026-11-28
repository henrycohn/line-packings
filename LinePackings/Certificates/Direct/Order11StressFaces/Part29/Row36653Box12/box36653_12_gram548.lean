module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

/-! # Gram checks for row 36653 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_12_gram548_run : box36653_12_gram547_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram547_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram547_left

private def box36653_12_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram547_left 0 0 0 5 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram548_left : Option (Grid 11) := box36653_12_gram548_leftRows.map Grid.ofRows
private theorem box36653_12_gram548_left_eq : splitChild? row36653Orientation.signs box36653_12_gram547_left 0 0 0 5 (174951694146125) false = box36653_12_gram548_left := by decide +kernel

private def box36653_12_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram547_left 0 0 0 5 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram548_right : Option (Grid 11) := box36653_12_gram548_rightRows.map Grid.ofRows
private theorem box36653_12_gram548_right_eq : splitChild? row36653Orientation.signs box36653_12_gram547_left 0 0 0 5 (174951694146125) true = box36653_12_gram548_right := by decide +kernel

private def box36653_12_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram548_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_12_gram549_run0 : Option (Grid 11) := box36653_12_gram549_run0Rows.map Grid.ofRows
private theorem box36653_12_gram549_run0_eq : (box36653_12_gram548_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_12_gram549_run0 := by decide +kernel

private theorem box36653_12_gram549_run : box36653_12_gram548_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_12_gram549_run0 :=
  box36653_12_gram549_run0_eq

private def box36653_12_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram549_run0 0 0 0 8 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram549_left : Option (Grid 11) := box36653_12_gram549_leftRows.map Grid.ofRows
private theorem box36653_12_gram549_left_eq : splitChild? row36653Orientation.signs box36653_12_gram549_run0 0 0 0 8 (125243122861795) false = box36653_12_gram549_left := by decide +kernel

private def box36653_12_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram549_run0 0 0 0 8 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram549_right : Option (Grid 11) := box36653_12_gram549_rightRows.map Grid.ofRows
private theorem box36653_12_gram549_right_eq : splitChild? row36653Orientation.signs box36653_12_gram549_run0 0 0 0 8 (125243122861795) true = box36653_12_gram549_right := by decide +kernel

private theorem box36653_12_gram550_run : box36653_12_gram549_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram549_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram549_left

private def box36653_12_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram549_left 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram550_left : Option (Grid 11) := box36653_12_gram550_leftRows.map Grid.ofRows
private theorem box36653_12_gram550_left_eq : splitChild? row36653Orientation.signs box36653_12_gram549_left 0 0 5 8 (-75534551577466) false = box36653_12_gram550_left := by decide +kernel

private def box36653_12_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram549_left 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram550_right : Option (Grid 11) := box36653_12_gram550_rightRows.map Grid.ofRows
private theorem box36653_12_gram550_right_eq : splitChild? row36653Orientation.signs box36653_12_gram549_left 0 0 5 8 (-75534551577466) true = box36653_12_gram550_right := by decide +kernel

private def box36653_12_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram550_left.bind (run row36653Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36653_12_gram551_run0 : Option (Grid 11) := box36653_12_gram551_run0Rows.map Grid.ofRows
private theorem box36653_12_gram551_run0_eq : (box36653_12_gram550_left.bind (run row36653Orientation.signs 1 0x4251)) = box36653_12_gram551_run0 := by decide +kernel

private theorem box36653_12_gram551_run : box36653_12_gram550_left.bind (run row36653Orientation.signs 1 0x4251) = box36653_12_gram551_run0 :=
  box36653_12_gram551_run0_eq

private def box36653_12_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram551_run0 0 0 0 5 (162524551325042) false).map Grid.toRows)
private def box36653_12_gram551_left : Option (Grid 11) := box36653_12_gram551_leftRows.map Grid.ofRows
private theorem box36653_12_gram551_left_eq : splitChild? row36653Orientation.signs box36653_12_gram551_run0 0 0 0 5 (162524551325042) false = box36653_12_gram551_left := by decide +kernel

private def box36653_12_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram551_run0 0 0 0 5 (162524551325042) true).map Grid.toRows)
private def box36653_12_gram551_right : Option (Grid 11) := box36653_12_gram551_rightRows.map Grid.ofRows
private theorem box36653_12_gram551_right_eq : splitChild? row36653Orientation.signs box36653_12_gram551_run0 0 0 0 5 (162524551325042) true = box36653_12_gram551_right := by decide +kernel

private def box36653_12_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram551_left.bind (run row36653Orientation.signs 8 0x53a8a3846184648343806120603253203210318081502150))).map Grid.toRows)
private def box36653_12_gram552_run0 : Option (Grid 11) := box36653_12_gram552_run0Rows.map Grid.ofRows
private theorem box36653_12_gram552_run0_eq : (box36653_12_gram551_left.bind (run row36653Orientation.signs 8 0x53a8a3846184648343806120603253203210318081502150)) = box36653_12_gram552_run0 := by decide +kernel

private def box36653_12_gram552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram552_run0.bind (run row36653Orientation.signs 4 0x53a8a38461846483))).map Grid.toRows)
private def box36653_12_gram552_run8 : Option (Grid 11) := box36653_12_gram552_run8Rows.map Grid.ofRows
private theorem box36653_12_gram552_run8_eq : (box36653_12_gram552_run0.bind (run row36653Orientation.signs 4 0x53a8a38461846483)) = box36653_12_gram552_run8 := by decide +kernel

private theorem box36653_12_gram552_run : box36653_12_gram551_left.bind (run row36653Orientation.signs 12 0x53a8a3846184648343806120603253203210318081502150) = box36653_12_gram552_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x53a8a3846184648343806120603253203210318081502150 box36653_12_gram552_run0_eq (box36653_12_gram552_run8_eq)

private def box36653_12_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram552_run8 0 0 0 8 (112815980040712) false).map Grid.toRows)
private def box36653_12_gram552_left : Option (Grid 11) := box36653_12_gram552_leftRows.map Grid.ofRows
private theorem box36653_12_gram552_left_eq : splitChild? row36653Orientation.signs box36653_12_gram552_run8 0 0 0 8 (112815980040712) false = box36653_12_gram552_left := by decide +kernel

private def box36653_12_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram552_run8 0 0 0 8 (112815980040712) true).map Grid.toRows)
private def box36653_12_gram552_right : Option (Grid 11) := box36653_12_gram552_rightRows.map Grid.ofRows
private theorem box36653_12_gram552_right_eq : splitChild? row36653Orientation.signs box36653_12_gram552_run8 0 0 0 8 (112815980040712) true = box36653_12_gram552_right := by decide +kernel

private def box36653_12_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram552_left.bind (run row36653Orientation.signs 8 0x3182814231428241324142314321438032104286645365824081543153804380318082508150))).map Grid.toRows)
private def box36653_12_gram553_run0 : Option (Grid 11) := box36653_12_gram553_run0Rows.map Grid.ofRows
private theorem box36653_12_gram553_run0_eq : (box36653_12_gram552_left.bind (run row36653Orientation.signs 8 0x3182814231428241324142314321438032104286645365824081543153804380318082508150)) = box36653_12_gram553_run0 := by decide +kernel

private def box36653_12_gram553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram553_run0.bind (run row36653Orientation.signs 8 0x31828142314282413241423143214380321042866453))).map Grid.toRows)
private def box36653_12_gram553_run8 : Option (Grid 11) := box36653_12_gram553_run8Rows.map Grid.ofRows
private theorem box36653_12_gram553_run8_eq : (box36653_12_gram553_run0.bind (run row36653Orientation.signs 8 0x31828142314282413241423143214380321042866453)) = box36653_12_gram553_run8 := by decide +kernel

private def box36653_12_gram553_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram553_run8.bind (run row36653Orientation.signs 3 0x318281423142))).map Grid.toRows)
private def box36653_12_gram553_run16 : Option (Grid 11) := box36653_12_gram553_run16Rows.map Grid.ofRows
private theorem box36653_12_gram553_run16_eq : (box36653_12_gram553_run8.bind (run row36653Orientation.signs 3 0x318281423142)) = box36653_12_gram553_run16 := by decide +kernel

private theorem box36653_12_gram553_run : box36653_12_gram552_left.bind (run row36653Orientation.signs 19 0x3182814231428241324142314321438032104286645365824081543153804380318082508150) = box36653_12_gram553_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x3182814231428241324142314321438032104286645365824081543153804380318082508150 box36653_12_gram553_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x31828142314282413241423143214380321042866453 box36653_12_gram553_run8_eq (box36653_12_gram553_run16_eq))

def box36653_12_gram553 : Tree 11 := .close 19 0x3182814231428241324142314321438032104286645365824081543153804380318082508150
private theorem box36653_12_gram553_checked : box36653_12_gram553.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram552_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram553_run (by decide +kernel)

private def box36653_12_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram552_right.bind (run row36653Orientation.signs 8 0x1054546364536582405242514051824142315421432143808210321053a84286a384405164315431423153804380318082508150))).map Grid.toRows)
private def box36653_12_gram554_run0 : Option (Grid 11) := box36653_12_gram554_run0Rows.map Grid.ofRows
private theorem box36653_12_gram554_run0_eq : (box36653_12_gram552_right.bind (run row36653Orientation.signs 8 0x1054546364536582405242514051824142315421432143808210321053a84286a384405164315431423153804380318082508150)) = box36653_12_gram554_run0 := by decide +kernel

private def box36653_12_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram554_run0.bind (run row36653Orientation.signs 8 0x1054546364536582405242514051824142315421432143808210321053a84286a3844051))).map Grid.toRows)
private def box36653_12_gram554_run8 : Option (Grid 11) := box36653_12_gram554_run8Rows.map Grid.ofRows
private theorem box36653_12_gram554_run8_eq : (box36653_12_gram554_run0.bind (run row36653Orientation.signs 8 0x1054546364536582405242514051824142315421432143808210321053a84286a3844051)) = box36653_12_gram554_run8 := by decide +kernel

private def box36653_12_gram554_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram554_run8.bind (run row36653Orientation.signs 8 0x1054546364536582405242514051824142315421))).map Grid.toRows)
private def box36653_12_gram554_run16 : Option (Grid 11) := box36653_12_gram554_run16Rows.map Grid.ofRows
private theorem box36653_12_gram554_run16_eq : (box36653_12_gram554_run8.bind (run row36653Orientation.signs 8 0x1054546364536582405242514051824142315421)) = box36653_12_gram554_run16 := by decide +kernel

private def box36653_12_gram554_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram554_run16.bind (run row36653Orientation.signs 2 0x10545463))).map Grid.toRows)
private def box36653_12_gram554_run24 : Option (Grid 11) := box36653_12_gram554_run24Rows.map Grid.ofRows
private theorem box36653_12_gram554_run24_eq : (box36653_12_gram554_run16.bind (run row36653Orientation.signs 2 0x10545463)) = box36653_12_gram554_run24 := by decide +kernel

private theorem box36653_12_gram554_run : box36653_12_gram552_right.bind (run row36653Orientation.signs 26 0x1054546364536582405242514051824142315421432143808210321053a84286a384405164315431423153804380318082508150) = box36653_12_gram554_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x1054546364536582405242514051824142315421432143808210321053a84286a384405164315431423153804380318082508150 box36653_12_gram554_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x1054546364536582405242514051824142315421432143808210321053a84286a3844051 box36653_12_gram554_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x1054546364536582405242514051824142315421 box36653_12_gram554_run16_eq (box36653_12_gram554_run24_eq)))

def box36653_12_gram554 : Tree 11 := .close 26 0x1054546364536582405242514051824142315421432143808210321053a84286a384405164315431423153804380318082508150
private theorem box36653_12_gram554_checked : box36653_12_gram554.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram552_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram554_run (by decide +kernel)

def box36653_12_gram552 : Tree 11 := .split 12 0x53a8a3846184648343806120603253203210318081502150 0 8 (112815980040712) box36653_12_gram553 box36653_12_gram554
private theorem box36653_12_gram552_checked : box36653_12_gram552.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram551_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram552_run box36653_12_gram552_left_eq box36653_12_gram552_right_eq box36653_12_gram553_checked box36653_12_gram554_checked

private def box36653_12_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram551_right.bind (run row36653Orientation.signs 8 0x6184648343805320612060323210318081502150))).map Grid.toRows)
private def box36653_12_gram555_run0 : Option (Grid 11) := box36653_12_gram555_run0Rows.map Grid.ofRows
private theorem box36653_12_gram555_run0_eq : (box36653_12_gram551_right.bind (run row36653Orientation.signs 8 0x6184648343805320612060323210318081502150)) = box36653_12_gram555_run0 := by decide +kernel

private def box36653_12_gram555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram555_run0.bind (run row36653Orientation.signs 2 0x61846483))).map Grid.toRows)
private def box36653_12_gram555_run8 : Option (Grid 11) := box36653_12_gram555_run8Rows.map Grid.ofRows
private theorem box36653_12_gram555_run8_eq : (box36653_12_gram555_run0.bind (run row36653Orientation.signs 2 0x61846483)) = box36653_12_gram555_run8 := by decide +kernel

private theorem box36653_12_gram555_run : box36653_12_gram551_right.bind (run row36653Orientation.signs 10 0x6184648343805320612060323210318081502150) = box36653_12_gram555_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6184648343805320612060323210318081502150 box36653_12_gram555_run0_eq (box36653_12_gram555_run8_eq)

private def box36653_12_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram555_run8 0 0 0 8 (112815980040712) false).map Grid.toRows)
private def box36653_12_gram555_left : Option (Grid 11) := box36653_12_gram555_leftRows.map Grid.ofRows
private theorem box36653_12_gram555_left_eq : splitChild? row36653Orientation.signs box36653_12_gram555_run8 0 0 0 8 (112815980040712) false = box36653_12_gram555_left := by decide +kernel

private def box36653_12_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram555_run8 0 0 0 8 (112815980040712) true).map Grid.toRows)
private def box36653_12_gram555_right : Option (Grid 11) := box36653_12_gram555_rightRows.map Grid.ofRows
private theorem box36653_12_gram555_right_eq : splitChild? row36653Orientation.signs box36653_12_gram555_run8 0 0 0 8 (112815980040712) true = box36653_12_gram555_right := by decide +kernel

private def box36653_12_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram555_left.bind (run row36653Orientation.signs 8 0x2186216565846184546364536153658231428241653154314231432153a84286a3846184643153804380318082508150))).map Grid.toRows)
private def box36653_12_gram556_run0 : Option (Grid 11) := box36653_12_gram556_run0Rows.map Grid.ofRows
private theorem box36653_12_gram556_run0_eq : (box36653_12_gram555_left.bind (run row36653Orientation.signs 8 0x2186216565846184546364536153658231428241653154314231432153a84286a3846184643153804380318082508150)) = box36653_12_gram556_run0 := by decide +kernel

private def box36653_12_gram556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram556_run0.bind (run row36653Orientation.signs 8 0x2186216565846184546364536153658231428241653154314231432153a84286))).map Grid.toRows)
private def box36653_12_gram556_run8 : Option (Grid 11) := box36653_12_gram556_run8Rows.map Grid.ofRows
private theorem box36653_12_gram556_run8_eq : (box36653_12_gram556_run0.bind (run row36653Orientation.signs 8 0x2186216565846184546364536153658231428241653154314231432153a84286)) = box36653_12_gram556_run8 := by decide +kernel

private def box36653_12_gram556_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram556_run8.bind (run row36653Orientation.signs 8 0x21862165658461845463645361536582))).map Grid.toRows)
private def box36653_12_gram556_run16 : Option (Grid 11) := box36653_12_gram556_run16Rows.map Grid.ofRows
private theorem box36653_12_gram556_run16_eq : (box36653_12_gram556_run8.bind (run row36653Orientation.signs 8 0x21862165658461845463645361536582)) = box36653_12_gram556_run16 := by decide +kernel

private theorem box36653_12_gram556_run : box36653_12_gram555_left.bind (run row36653Orientation.signs 24 0x2186216565846184546364536153658231428241653154314231432153a84286a3846184643153804380318082508150) = box36653_12_gram556_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x2186216565846184546364536153658231428241653154314231432153a84286a3846184643153804380318082508150 box36653_12_gram556_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x2186216565846184546364536153658231428241653154314231432153a84286 box36653_12_gram556_run8_eq (box36653_12_gram556_run16_eq))

def box36653_12_gram556 : Tree 11 := .close 24 0x2186216565846184546364536153658231428241653154314231432153a84286a3846184643153804380318082508150
private theorem box36653_12_gram556_checked : box36653_12_gram556.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram555_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram556_run (by decide +kernel)

private def box36653_12_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram555_right.bind (run row36653Orientation.signs 8 0x54205410428640866052405240516531643154314231432153a84286a384618464314380318082508150))).map Grid.toRows)
private def box36653_12_gram557_run0 : Option (Grid 11) := box36653_12_gram557_run0Rows.map Grid.ofRows
private theorem box36653_12_gram557_run0_eq : (box36653_12_gram555_right.bind (run row36653Orientation.signs 8 0x54205410428640866052405240516531643154314231432153a84286a384618464314380318082508150)) = box36653_12_gram557_run0 := by decide +kernel

private def box36653_12_gram557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram557_run0.bind (run row36653Orientation.signs 8 0x54205410428640866052405240516531643154314231432153a8))).map Grid.toRows)
private def box36653_12_gram557_run8 : Option (Grid 11) := box36653_12_gram557_run8Rows.map Grid.ofRows
private theorem box36653_12_gram557_run8_eq : (box36653_12_gram557_run0.bind (run row36653Orientation.signs 8 0x54205410428640866052405240516531643154314231432153a8)) = box36653_12_gram557_run8 := by decide +kernel

private def box36653_12_gram557_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram557_run8.bind (run row36653Orientation.signs 5 0x54205410428640866052))).map Grid.toRows)
private def box36653_12_gram557_run16 : Option (Grid 11) := box36653_12_gram557_run16Rows.map Grid.ofRows
private theorem box36653_12_gram557_run16_eq : (box36653_12_gram557_run8.bind (run row36653Orientation.signs 5 0x54205410428640866052)) = box36653_12_gram557_run16 := by decide +kernel

private theorem box36653_12_gram557_run : box36653_12_gram555_right.bind (run row36653Orientation.signs 21 0x54205410428640866052405240516531643154314231432153a84286a384618464314380318082508150) = box36653_12_gram557_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x54205410428640866052405240516531643154314231432153a84286a384618464314380318082508150 box36653_12_gram557_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x54205410428640866052405240516531643154314231432153a8 box36653_12_gram557_run8_eq (box36653_12_gram557_run16_eq))

def box36653_12_gram557 : Tree 11 := .close 21 0x54205410428640866052405240516531643154314231432153a84286a384618464314380318082508150
private theorem box36653_12_gram557_checked : box36653_12_gram557.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram555_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram557_run (by decide +kernel)

def box36653_12_gram555 : Tree 11 := .split 10 0x6184648343805320612060323210318081502150 0 8 (112815980040712) box36653_12_gram556 box36653_12_gram557
private theorem box36653_12_gram555_checked : box36653_12_gram555.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram551_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram555_run box36653_12_gram555_left_eq box36653_12_gram555_right_eq box36653_12_gram556_checked box36653_12_gram557_checked

def box36653_12_gram551 : Tree 11 := .split 1 0x4251 0 5 (162524551325042) box36653_12_gram552 box36653_12_gram555
private theorem box36653_12_gram551_checked : box36653_12_gram551.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram550_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram551_run box36653_12_gram551_left_eq box36653_12_gram551_right_eq box36653_12_gram552_checked box36653_12_gram555_checked

private def box36653_12_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram550_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_12_gram558_run0 : Option (Grid 11) := box36653_12_gram558_run0Rows.map Grid.ofRows
private theorem box36653_12_gram558_run0_eq : (box36653_12_gram550_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_12_gram558_run0 := by decide +kernel

private theorem box36653_12_gram558_run : box36653_12_gram550_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_12_gram558_run0 :=
  box36653_12_gram558_run0_eq

private def box36653_12_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram558_run0 0 0 0 5 (162524551325042) false).map Grid.toRows)
private def box36653_12_gram558_left : Option (Grid 11) := box36653_12_gram558_leftRows.map Grid.ofRows
private theorem box36653_12_gram558_left_eq : splitChild? row36653Orientation.signs box36653_12_gram558_run0 0 0 0 5 (162524551325042) false = box36653_12_gram558_left := by decide +kernel

private def box36653_12_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram558_run0 0 0 0 5 (162524551325042) true).map Grid.toRows)
private def box36653_12_gram558_right : Option (Grid 11) := box36653_12_gram558_rightRows.map Grid.ofRows
private theorem box36653_12_gram558_right_eq : splitChild? row36653Orientation.signs box36653_12_gram558_run0 0 0 0 5 (162524551325042) true = box36653_12_gram558_right := by decide +kernel

private def box36653_12_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram558_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a2858250))).map Grid.toRows)
private def box36653_12_gram559_run0 : Option (Grid 11) := box36653_12_gram559_run0Rows.map Grid.ofRows
private theorem box36653_12_gram559_run0_eq : (box36653_12_gram558_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a2858250)) = box36653_12_gram559_run0 := by decide +kernel

private theorem box36653_12_gram559_run : box36653_12_gram558_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a2858250) = box36653_12_gram559_run0 :=
  box36653_12_gram559_run0_eq

def box36653_12_gram559 : Tree 11 := .close 8 0x80a5a083a340a085a0524380a2858250
private theorem box36653_12_gram559_checked : box36653_12_gram559.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram558_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram559_run (by decide +kernel)

private def box36653_12_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram558_right.bind (run row36653Orientation.signs 5 0x53a8a384438042512150))).map Grid.toRows)
private def box36653_12_gram560_run0 : Option (Grid 11) := box36653_12_gram560_run0Rows.map Grid.ofRows
private theorem box36653_12_gram560_run0_eq : (box36653_12_gram558_right.bind (run row36653Orientation.signs 5 0x53a8a384438042512150)) = box36653_12_gram560_run0 := by decide +kernel

private theorem box36653_12_gram560_run : box36653_12_gram558_right.bind (run row36653Orientation.signs 5 0x53a8a384438042512150) = box36653_12_gram560_run0 :=
  box36653_12_gram560_run0_eq

private def box36653_12_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram560_run0 0 0 0 8 (112815980040712) false).map Grid.toRows)
private def box36653_12_gram560_left : Option (Grid 11) := box36653_12_gram560_leftRows.map Grid.ofRows
private theorem box36653_12_gram560_left_eq : splitChild? row36653Orientation.signs box36653_12_gram560_run0 0 0 0 8 (112815980040712) false = box36653_12_gram560_left := by decide +kernel

private def box36653_12_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram560_run0 0 0 0 8 (112815980040712) true).map Grid.toRows)
private def box36653_12_gram560_right : Option (Grid 11) := box36653_12_gram560_rightRows.map Grid.ofRows
private theorem box36653_12_gram560_right_eq : splitChild? row36653Orientation.signs box36653_12_gram560_run0 0 0 0 8 (112815980040712) true = box36653_12_gram560_right := by decide +kernel

private def box36653_12_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram560_left.bind (run row36653Orientation.signs 8 0x40324051324143214380542032104286645365824081423153804380318082508150))).map Grid.toRows)
private def box36653_12_gram561_run0 : Option (Grid 11) := box36653_12_gram561_run0Rows.map Grid.ofRows
private theorem box36653_12_gram561_run0_eq : (box36653_12_gram560_left.bind (run row36653Orientation.signs 8 0x40324051324143214380542032104286645365824081423153804380318082508150)) = box36653_12_gram561_run0 := by decide +kernel

private def box36653_12_gram561_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram561_run0.bind (run row36653Orientation.signs 8 0x403240513241432143805420321042866453))).map Grid.toRows)
private def box36653_12_gram561_run8 : Option (Grid 11) := box36653_12_gram561_run8Rows.map Grid.ofRows
private theorem box36653_12_gram561_run8_eq : (box36653_12_gram561_run0.bind (run row36653Orientation.signs 8 0x403240513241432143805420321042866453)) = box36653_12_gram561_run8 := by decide +kernel

private def box36653_12_gram561_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram561_run8.bind (run row36653Orientation.signs 1 0x4032))).map Grid.toRows)
private def box36653_12_gram561_run16 : Option (Grid 11) := box36653_12_gram561_run16Rows.map Grid.ofRows
private theorem box36653_12_gram561_run16_eq : (box36653_12_gram561_run8.bind (run row36653Orientation.signs 1 0x4032)) = box36653_12_gram561_run16 := by decide +kernel

private theorem box36653_12_gram561_run : box36653_12_gram560_left.bind (run row36653Orientation.signs 17 0x40324051324143214380542032104286645365824081423153804380318082508150) = box36653_12_gram561_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x40324051324143214380542032104286645365824081423153804380318082508150 box36653_12_gram561_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x403240513241432143805420321042866453 box36653_12_gram561_run8_eq (box36653_12_gram561_run16_eq))

def box36653_12_gram561 : Tree 11 := .close 17 0x40324051324143214380542032104286645365824081423153804380318082508150
private theorem box36653_12_gram561_checked : box36653_12_gram561.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram560_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram561_run (by decide +kernel)

private def box36653_12_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram560_right.bind (run row36653Orientation.signs 8 0x814381423142423143214380428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_12_gram562_run0 : Option (Grid 11) := box36653_12_gram562_run0Rows.map Grid.ofRows
private theorem box36653_12_gram562_run0_eq : (box36653_12_gram560_right.bind (run row36653Orientation.signs 8 0x814381423142423143214380428664536582408153804380318082508150)) = box36653_12_gram562_run0 := by decide +kernel

private def box36653_12_gram562_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram562_run0.bind (run row36653Orientation.signs 7 0x8143814231424231432143804286))).map Grid.toRows)
private def box36653_12_gram562_run8 : Option (Grid 11) := box36653_12_gram562_run8Rows.map Grid.ofRows
private theorem box36653_12_gram562_run8_eq : (box36653_12_gram562_run0.bind (run row36653Orientation.signs 7 0x8143814231424231432143804286)) = box36653_12_gram562_run8 := by decide +kernel

private theorem box36653_12_gram562_run : box36653_12_gram560_right.bind (run row36653Orientation.signs 15 0x814381423142423143214380428664536582408153804380318082508150) = box36653_12_gram562_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x814381423142423143214380428664536582408153804380318082508150 box36653_12_gram562_run0_eq (box36653_12_gram562_run8_eq)

def box36653_12_gram562 : Tree 11 := .close 15 0x814381423142423143214380428664536582408153804380318082508150
private theorem box36653_12_gram562_checked : box36653_12_gram562.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram560_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram562_run (by decide +kernel)

def box36653_12_gram560 : Tree 11 := .split 5 0x53a8a384438042512150 0 8 (112815980040712) box36653_12_gram561 box36653_12_gram562
private theorem box36653_12_gram560_checked : box36653_12_gram560.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram558_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram560_run box36653_12_gram560_left_eq box36653_12_gram560_right_eq box36653_12_gram561_checked box36653_12_gram562_checked

def box36653_12_gram558 : Tree 11 := .split 3 0x531031808150 0 5 (162524551325042) box36653_12_gram559 box36653_12_gram560
private theorem box36653_12_gram558_checked : box36653_12_gram558.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram550_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram558_run box36653_12_gram558_left_eq box36653_12_gram558_right_eq box36653_12_gram559_checked box36653_12_gram560_checked

def box36653_12_gram550 : Tree 11 := .split 0 0x0 5 8 (-75534551577466) box36653_12_gram551 box36653_12_gram558
private theorem box36653_12_gram550_checked : box36653_12_gram550.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram549_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram550_run box36653_12_gram550_left_eq box36653_12_gram550_right_eq box36653_12_gram551_checked box36653_12_gram558_checked

private def box36653_12_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram549_right.bind (run row36653Orientation.signs 7 0x8130312064834380326040833180))).map Grid.toRows)
private def box36653_12_gram563_run0 : Option (Grid 11) := box36653_12_gram563_run0Rows.map Grid.ofRows
private theorem box36653_12_gram563_run0_eq : (box36653_12_gram549_right.bind (run row36653Orientation.signs 7 0x8130312064834380326040833180)) = box36653_12_gram563_run0 := by decide +kernel

private theorem box36653_12_gram563_run : box36653_12_gram549_right.bind (run row36653Orientation.signs 7 0x8130312064834380326040833180) = box36653_12_gram563_run0 :=
  box36653_12_gram563_run0_eq

private def box36653_12_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram563_run0 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram563_left : Option (Grid 11) := box36653_12_gram563_leftRows.map Grid.ofRows
private theorem box36653_12_gram563_left_eq : splitChild? row36653Orientation.signs box36653_12_gram563_run0 0 0 5 8 (-75534551577466) false = box36653_12_gram563_left := by decide +kernel

private def box36653_12_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram563_run0 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram563_right : Option (Grid 11) := box36653_12_gram563_rightRows.map Grid.ofRows
private theorem box36653_12_gram563_right_eq : splitChild? row36653Orientation.signs box36653_12_gram563_run0 0 0 5 8 (-75534551577466) true = box36653_12_gram563_right := by decide +kernel

private def box36653_12_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram563_left.bind (run row36653Orientation.signs 4 0x53a8a38432106580))).map Grid.toRows)
private def box36653_12_gram564_run0 : Option (Grid 11) := box36653_12_gram564_run0Rows.map Grid.ofRows
private theorem box36653_12_gram564_run0_eq : (box36653_12_gram563_left.bind (run row36653Orientation.signs 4 0x53a8a38432106580)) = box36653_12_gram564_run0 := by decide +kernel

private theorem box36653_12_gram564_run : box36653_12_gram563_left.bind (run row36653Orientation.signs 4 0x53a8a38432106580) = box36653_12_gram564_run0 :=
  box36653_12_gram564_run0_eq

private def box36653_12_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram564_run0 0 0 0 5 (162524551325042) false).map Grid.toRows)
private def box36653_12_gram564_left : Option (Grid 11) := box36653_12_gram564_leftRows.map Grid.ofRows
private theorem box36653_12_gram564_left_eq : splitChild? row36653Orientation.signs box36653_12_gram564_run0 0 0 0 5 (162524551325042) false = box36653_12_gram564_left := by decide +kernel

private def box36653_12_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram564_run0 0 0 0 5 (162524551325042) true).map Grid.toRows)
private def box36653_12_gram564_right : Option (Grid 11) := box36653_12_gram564_rightRows.map Grid.ofRows
private theorem box36653_12_gram564_right_eq : splitChild? row36653Orientation.signs box36653_12_gram564_run0 0 0 0 5 (162524551325042) true = box36653_12_gram564_right := by decide +kernel

private def box36653_12_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram564_left.bind (run row36653Orientation.signs 8 0x40864063645360524051653154315321315053a86184a3546453543143803180815081306520532061203120321053a8a3546052405154313180815021505320))).map Grid.toRows)
private def box36653_12_gram565_run0 : Option (Grid 11) := box36653_12_gram565_run0Rows.map Grid.ofRows
private theorem box36653_12_gram565_run0_eq : (box36653_12_gram564_left.bind (run row36653Orientation.signs 8 0x40864063645360524051653154315321315053a86184a3546453543143803180815081306520532061203120321053a8a3546052405154313180815021505320)) = box36653_12_gram565_run0 := by decide +kernel

private def box36653_12_gram565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram565_run0.bind (run row36653Orientation.signs 8 0x40864063645360524051653154315321315053a86184a3546453543143803180815081306520532061203120321053a8))).map Grid.toRows)
private def box36653_12_gram565_run8 : Option (Grid 11) := box36653_12_gram565_run8Rows.map Grid.ofRows
private theorem box36653_12_gram565_run8_eq : (box36653_12_gram565_run0.bind (run row36653Orientation.signs 8 0x40864063645360524051653154315321315053a86184a3546453543143803180815081306520532061203120321053a8)) = box36653_12_gram565_run8 := by decide +kernel

private def box36653_12_gram565_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram565_run8.bind (run row36653Orientation.signs 8 0x40864063645360524051653154315321315053a86184a3546453543143803180))).map Grid.toRows)
private def box36653_12_gram565_run16 : Option (Grid 11) := box36653_12_gram565_run16Rows.map Grid.ofRows
private theorem box36653_12_gram565_run16_eq : (box36653_12_gram565_run8.bind (run row36653Orientation.signs 8 0x40864063645360524051653154315321315053a86184a3546453543143803180)) = box36653_12_gram565_run16 := by decide +kernel

private def box36653_12_gram565_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram565_run16.bind (run row36653Orientation.signs 8 0x40864063645360524051653154315321))).map Grid.toRows)
private def box36653_12_gram565_run24 : Option (Grid 11) := box36653_12_gram565_run24Rows.map Grid.ofRows
private theorem box36653_12_gram565_run24_eq : (box36653_12_gram565_run16.bind (run row36653Orientation.signs 8 0x40864063645360524051653154315321)) = box36653_12_gram565_run24 := by decide +kernel

private theorem box36653_12_gram565_run : box36653_12_gram564_left.bind (run row36653Orientation.signs 32 0x40864063645360524051653154315321315053a86184a3546453543143803180815081306520532061203120321053a8a3546052405154313180815021505320) = box36653_12_gram565_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x40864063645360524051653154315321315053a86184a3546453543143803180815081306520532061203120321053a8a3546052405154313180815021505320 box36653_12_gram565_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x40864063645360524051653154315321315053a86184a3546453543143803180815081306520532061203120321053a8 box36653_12_gram565_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x40864063645360524051653154315321315053a86184a3546453543143803180 box36653_12_gram565_run16_eq (box36653_12_gram565_run24_eq)))

def box36653_12_gram565 : Tree 11 := .close 32 0x40864063645360524051653154315321315053a86184a3546453543143803180815081306520532061203120321053a8a3546052405154313180815021505320
private theorem box36653_12_gram565_checked : box36653_12_gram565.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram564_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram565_run (by decide +kernel)

private def box36653_12_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram564_right.bind (run row36653Orientation.signs 8 0x40866052405165316431543143803150652053a86184a3544063645360525431318081306520532061203120321060526580318081502150))).map Grid.toRows)
private def box36653_12_gram566_run0 : Option (Grid 11) := box36653_12_gram566_run0Rows.map Grid.ofRows
private theorem box36653_12_gram566_run0_eq : (box36653_12_gram564_right.bind (run row36653Orientation.signs 8 0x40866052405165316431543143803150652053a86184a3544063645360525431318081306520532061203120321060526580318081502150)) = box36653_12_gram566_run0 := by decide +kernel

private def box36653_12_gram566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram566_run0.bind (run row36653Orientation.signs 8 0x40866052405165316431543143803150652053a86184a35440636453605254313180813065205320))).map Grid.toRows)
private def box36653_12_gram566_run8 : Option (Grid 11) := box36653_12_gram566_run8Rows.map Grid.ofRows
private theorem box36653_12_gram566_run8_eq : (box36653_12_gram566_run0.bind (run row36653Orientation.signs 8 0x40866052405165316431543143803150652053a86184a35440636453605254313180813065205320)) = box36653_12_gram566_run8 := by decide +kernel

private def box36653_12_gram566_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram566_run8.bind (run row36653Orientation.signs 8 0x40866052405165316431543143803150652053a86184a354))).map Grid.toRows)
private def box36653_12_gram566_run16 : Option (Grid 11) := box36653_12_gram566_run16Rows.map Grid.ofRows
private theorem box36653_12_gram566_run16_eq : (box36653_12_gram566_run8.bind (run row36653Orientation.signs 8 0x40866052405165316431543143803150652053a86184a354)) = box36653_12_gram566_run16 := by decide +kernel

private def box36653_12_gram566_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram566_run16.bind (run row36653Orientation.signs 4 0x4086605240516531))).map Grid.toRows)
private def box36653_12_gram566_run24 : Option (Grid 11) := box36653_12_gram566_run24Rows.map Grid.ofRows
private theorem box36653_12_gram566_run24_eq : (box36653_12_gram566_run16.bind (run row36653Orientation.signs 4 0x4086605240516531)) = box36653_12_gram566_run24 := by decide +kernel

private theorem box36653_12_gram566_run : box36653_12_gram564_right.bind (run row36653Orientation.signs 28 0x40866052405165316431543143803150652053a86184a3544063645360525431318081306520532061203120321060526580318081502150) = box36653_12_gram566_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x40866052405165316431543143803150652053a86184a3544063645360525431318081306520532061203120321060526580318081502150 box36653_12_gram566_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x40866052405165316431543143803150652053a86184a35440636453605254313180813065205320 box36653_12_gram566_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x40866052405165316431543143803150652053a86184a354 box36653_12_gram566_run16_eq (box36653_12_gram566_run24_eq)))

def box36653_12_gram566 : Tree 11 := .close 28 0x40866052405165316431543143803150652053a86184a3544063645360525431318081306520532061203120321060526580318081502150
private theorem box36653_12_gram566_checked : box36653_12_gram566.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram564_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram566_run (by decide +kernel)

def box36653_12_gram564 : Tree 11 := .split 4 0x53a8a38432106580 0 5 (162524551325042) box36653_12_gram565 box36653_12_gram566
private theorem box36653_12_gram564_checked : box36653_12_gram564.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram563_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram564_run box36653_12_gram564_left_eq box36653_12_gram564_right_eq box36653_12_gram565_checked box36653_12_gram566_checked

private theorem box36653_12_gram567_run : box36653_12_gram563_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram563_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram563_right

private def box36653_12_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram563_right 0 0 0 5 (162524551325042) false).map Grid.toRows)
private def box36653_12_gram567_left : Option (Grid 11) := box36653_12_gram567_leftRows.map Grid.ofRows
private theorem box36653_12_gram567_left_eq : splitChild? row36653Orientation.signs box36653_12_gram563_right 0 0 0 5 (162524551325042) false = box36653_12_gram567_left := by decide +kernel

private def box36653_12_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram563_right 0 0 0 5 (162524551325042) true).map Grid.toRows)
private def box36653_12_gram567_right : Option (Grid 11) := box36653_12_gram567_rightRows.map Grid.ofRows
private theorem box36653_12_gram567_right_eq : splitChild? row36653Orientation.signs box36653_12_gram563_right 0 0 0 5 (162524551325042) true = box36653_12_gram567_right := by decide +kernel

private def box36653_12_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram567_left.bind (run row36653Orientation.signs 3 0x53a8a3845310))).map Grid.toRows)
private def box36653_12_gram568_run0 : Option (Grid 11) := box36653_12_gram568_run0Rows.map Grid.ofRows
private theorem box36653_12_gram568_run0_eq : (box36653_12_gram567_left.bind (run row36653Orientation.signs 3 0x53a8a3845310)) = box36653_12_gram568_run0 := by decide +kernel

private theorem box36653_12_gram568_run : box36653_12_gram567_left.bind (run row36653Orientation.signs 3 0x53a8a3845310) = box36653_12_gram568_run0 :=
  box36653_12_gram568_run0_eq

private def box36653_12_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram568_run0 0 0 0 8 (137670265682877) false).map Grid.toRows)
private def box36653_12_gram568_left : Option (Grid 11) := box36653_12_gram568_leftRows.map Grid.ofRows
private theorem box36653_12_gram568_left_eq : splitChild? row36653Orientation.signs box36653_12_gram568_run0 0 0 0 8 (137670265682877) false = box36653_12_gram568_left := by decide +kernel

private def box36653_12_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram568_run0 0 0 0 8 (137670265682877) true).map Grid.toRows)
private def box36653_12_gram568_right : Option (Grid 11) := box36653_12_gram568_rightRows.map Grid.ofRows
private theorem box36653_12_gram568_right_eq : splitChild? row36653Orientation.signs box36653_12_gram568_run0 0 0 0 8 (137670265682877) true = box36653_12_gram568_right := by decide +kernel

private def box36653_12_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram568_left.bind (run row36653Orientation.signs 7 0x853053a8a3545431538043803180))).map Grid.toRows)
private def box36653_12_gram569_run0 : Option (Grid 11) := box36653_12_gram569_run0Rows.map Grid.ofRows
private theorem box36653_12_gram569_run0_eq : (box36653_12_gram568_left.bind (run row36653Orientation.signs 7 0x853053a8a3545431538043803180)) = box36653_12_gram569_run0 := by decide +kernel

private theorem box36653_12_gram569_run : box36653_12_gram568_left.bind (run row36653Orientation.signs 7 0x853053a8a3545431538043803180) = box36653_12_gram569_run0 :=
  box36653_12_gram569_run0_eq

def box36653_12_gram569 : Tree 11 := .close 7 0x853053a8a3545431538043803180
private theorem box36653_12_gram569_checked : box36653_12_gram569.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram568_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram569_run (by decide +kernel)

private def box36653_12_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram568_right.bind (run row36653Orientation.signs 6 0x835053a8a354543153803180))).map Grid.toRows)
private def box36653_12_gram570_run0 : Option (Grid 11) := box36653_12_gram570_run0Rows.map Grid.ofRows
private theorem box36653_12_gram570_run0_eq : (box36653_12_gram568_right.bind (run row36653Orientation.signs 6 0x835053a8a354543153803180)) = box36653_12_gram570_run0 := by decide +kernel

private theorem box36653_12_gram570_run : box36653_12_gram568_right.bind (run row36653Orientation.signs 6 0x835053a8a354543153803180) = box36653_12_gram570_run0 :=
  box36653_12_gram570_run0_eq

def box36653_12_gram570 : Tree 11 := .close 6 0x835053a8a354543153803180
private theorem box36653_12_gram570_checked : box36653_12_gram570.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram568_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram570_run (by decide +kernel)

def box36653_12_gram568 : Tree 11 := .split 3 0x53a8a3845310 0 8 (137670265682877) box36653_12_gram569 box36653_12_gram570
private theorem box36653_12_gram568_checked : box36653_12_gram568.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram567_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram568_run box36653_12_gram568_left_eq box36653_12_gram568_right_eq box36653_12_gram569_checked box36653_12_gram570_checked

private def box36653_12_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram567_right.bind (run row36653Orientation.signs 8 0x618464316184643153a8a38461845320612031204210321081502150))).map Grid.toRows)
private def box36653_12_gram571_run0 : Option (Grid 11) := box36653_12_gram571_run0Rows.map Grid.ofRows
private theorem box36653_12_gram571_run0_eq : (box36653_12_gram567_right.bind (run row36653Orientation.signs 8 0x618464316184643153a8a38461845320612031204210321081502150)) = box36653_12_gram571_run0 := by decide +kernel

private def box36653_12_gram571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram571_run0.bind (run row36653Orientation.signs 6 0x618464316184643153a8a384))).map Grid.toRows)
private def box36653_12_gram571_run8 : Option (Grid 11) := box36653_12_gram571_run8Rows.map Grid.ofRows
private theorem box36653_12_gram571_run8_eq : (box36653_12_gram571_run0.bind (run row36653Orientation.signs 6 0x618464316184643153a8a384)) = box36653_12_gram571_run8 := by decide +kernel

private theorem box36653_12_gram571_run : box36653_12_gram567_right.bind (run row36653Orientation.signs 14 0x618464316184643153a8a38461845320612031204210321081502150) = box36653_12_gram571_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x618464316184643153a8a38461845320612031204210321081502150 box36653_12_gram571_run0_eq (box36653_12_gram571_run8_eq)

private def box36653_12_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram571_run8 0 0 0 8 (137670265682877) false).map Grid.toRows)
private def box36653_12_gram571_left : Option (Grid 11) := box36653_12_gram571_leftRows.map Grid.ofRows
private theorem box36653_12_gram571_left_eq : splitChild? row36653Orientation.signs box36653_12_gram571_run8 0 0 0 8 (137670265682877) false = box36653_12_gram571_left := by decide +kernel

private def box36653_12_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram571_run8 0 0 0 8 (137670265682877) true).map Grid.toRows)
private def box36653_12_gram571_right : Option (Grid 11) := box36653_12_gram571_rightRows.map Grid.ofRows
private theorem box36653_12_gram571_right_eq : splitChild? row36653Orientation.signs box36653_12_gram571_run8 0 0 0 8 (137670265682877) true = box36653_12_gram571_right := by decide +kernel

private def box36653_12_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram571_left.bind (run row36653Orientation.signs 8 0x865285428241653154314231432153a8428643856184a35465826431543153804380318082508150))).map Grid.toRows)
private def box36653_12_gram572_run0 : Option (Grid 11) := box36653_12_gram572_run0Rows.map Grid.ofRows
private theorem box36653_12_gram572_run0_eq : (box36653_12_gram571_left.bind (run row36653Orientation.signs 8 0x865285428241653154314231432153a8428643856184a35465826431543153804380318082508150)) = box36653_12_gram572_run0 := by decide +kernel

private def box36653_12_gram572_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram572_run0.bind (run row36653Orientation.signs 8 0x865285428241653154314231432153a8428643856184a354))).map Grid.toRows)
private def box36653_12_gram572_run8 : Option (Grid 11) := box36653_12_gram572_run8Rows.map Grid.ofRows
private theorem box36653_12_gram572_run8_eq : (box36653_12_gram572_run0.bind (run row36653Orientation.signs 8 0x865285428241653154314231432153a8428643856184a354)) = box36653_12_gram572_run8 := by decide +kernel

private def box36653_12_gram572_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram572_run8.bind (run row36653Orientation.signs 4 0x8652854282416531))).map Grid.toRows)
private def box36653_12_gram572_run16 : Option (Grid 11) := box36653_12_gram572_run16Rows.map Grid.ofRows
private theorem box36653_12_gram572_run16_eq : (box36653_12_gram572_run8.bind (run row36653Orientation.signs 4 0x8652854282416531)) = box36653_12_gram572_run16 := by decide +kernel

private theorem box36653_12_gram572_run : box36653_12_gram571_left.bind (run row36653Orientation.signs 20 0x865285428241653154314231432153a8428643856184a35465826431543153804380318082508150) = box36653_12_gram572_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x865285428241653154314231432153a8428643856184a35465826431543153804380318082508150 box36653_12_gram572_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x865285428241653154314231432153a8428643856184a354 box36653_12_gram572_run8_eq (box36653_12_gram572_run16_eq))

def box36653_12_gram572 : Tree 11 := .close 20 0x865285428241653154314231432153a8428643856184a35465826431543153804380318082508150
private theorem box36653_12_gram572_checked : box36653_12_gram572.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram571_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram572_run (by decide +kernel)

private def box36653_12_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram571_right.bind (run row36653Orientation.signs 8 0x4086648560524051653154313150652053a8a354614360526431543165805380438031808150))).map Grid.toRows)
private def box36653_12_gram573_run0 : Option (Grid 11) := box36653_12_gram573_run0Rows.map Grid.ofRows
private theorem box36653_12_gram573_run0_eq : (box36653_12_gram571_right.bind (run row36653Orientation.signs 8 0x4086648560524051653154313150652053a8a354614360526431543165805380438031808150)) = box36653_12_gram573_run0 := by decide +kernel

private def box36653_12_gram573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram573_run0.bind (run row36653Orientation.signs 8 0x4086648560524051653154313150652053a8a3546143))).map Grid.toRows)
private def box36653_12_gram573_run8 : Option (Grid 11) := box36653_12_gram573_run8Rows.map Grid.ofRows
private theorem box36653_12_gram573_run8_eq : (box36653_12_gram573_run0.bind (run row36653Orientation.signs 8 0x4086648560524051653154313150652053a8a3546143)) = box36653_12_gram573_run8 := by decide +kernel

private def box36653_12_gram573_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram573_run8.bind (run row36653Orientation.signs 3 0x408664856052))).map Grid.toRows)
private def box36653_12_gram573_run16 : Option (Grid 11) := box36653_12_gram573_run16Rows.map Grid.ofRows
private theorem box36653_12_gram573_run16_eq : (box36653_12_gram573_run8.bind (run row36653Orientation.signs 3 0x408664856052)) = box36653_12_gram573_run16 := by decide +kernel

private theorem box36653_12_gram573_run : box36653_12_gram571_right.bind (run row36653Orientation.signs 19 0x4086648560524051653154313150652053a8a354614360526431543165805380438031808150) = box36653_12_gram573_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4086648560524051653154313150652053a8a354614360526431543165805380438031808150 box36653_12_gram573_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x4086648560524051653154313150652053a8a3546143 box36653_12_gram573_run8_eq (box36653_12_gram573_run16_eq))

def box36653_12_gram573 : Tree 11 := .close 19 0x4086648560524051653154313150652053a8a354614360526431543165805380438031808150
private theorem box36653_12_gram573_checked : box36653_12_gram573.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram571_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram573_run (by decide +kernel)

def box36653_12_gram571 : Tree 11 := .split 14 0x618464316184643153a8a38461845320612031204210321081502150 0 8 (137670265682877) box36653_12_gram572 box36653_12_gram573
private theorem box36653_12_gram571_checked : box36653_12_gram571.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram567_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram571_run box36653_12_gram571_left_eq box36653_12_gram571_right_eq box36653_12_gram572_checked box36653_12_gram573_checked

def box36653_12_gram567 : Tree 11 := .split 0 0x0 0 5 (162524551325042) box36653_12_gram568 box36653_12_gram571
private theorem box36653_12_gram567_checked : box36653_12_gram567.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram563_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram567_run box36653_12_gram567_left_eq box36653_12_gram567_right_eq box36653_12_gram568_checked box36653_12_gram571_checked

def box36653_12_gram563 : Tree 11 := .split 7 0x8130312064834380326040833180 5 8 (-75534551577466) box36653_12_gram564 box36653_12_gram567
private theorem box36653_12_gram563_checked : box36653_12_gram563.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram549_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram563_run box36653_12_gram563_left_eq box36653_12_gram563_right_eq box36653_12_gram564_checked box36653_12_gram567_checked

def box36653_12_gram549 : Tree 11 := .split 1 0x2150 0 8 (125243122861795) box36653_12_gram550 box36653_12_gram563
private theorem box36653_12_gram549_checked : box36653_12_gram549.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram548_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram549_run box36653_12_gram549_left_eq box36653_12_gram549_right_eq box36653_12_gram550_checked box36653_12_gram563_checked

private def box36653_12_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram548_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_12_gram574_run0 : Option (Grid 11) := box36653_12_gram574_run0Rows.map Grid.ofRows
private theorem box36653_12_gram574_run0_eq : (box36653_12_gram548_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_12_gram574_run0 := by decide +kernel

private theorem box36653_12_gram574_run : box36653_12_gram548_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_12_gram574_run0 :=
  box36653_12_gram574_run0_eq

private def box36653_12_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram574_run0 0 0 0 8 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram574_left : Option (Grid 11) := box36653_12_gram574_leftRows.map Grid.ofRows
private theorem box36653_12_gram574_left_eq : splitChild? row36653Orientation.signs box36653_12_gram574_run0 0 0 0 8 (125243122861795) false = box36653_12_gram574_left := by decide +kernel

private def box36653_12_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram574_run0 0 0 0 8 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram574_right : Option (Grid 11) := box36653_12_gram574_rightRows.map Grid.ofRows
private theorem box36653_12_gram574_right_eq : splitChild? row36653Orientation.signs box36653_12_gram574_run0 0 0 0 8 (125243122861795) true = box36653_12_gram574_right := by decide +kernel

private theorem box36653_12_gram575_run : box36653_12_gram574_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram574_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram574_left

private def box36653_12_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram574_left 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram575_left : Option (Grid 11) := box36653_12_gram575_leftRows.map Grid.ofRows
private theorem box36653_12_gram575_left_eq : splitChild? row36653Orientation.signs box36653_12_gram574_left 0 0 5 8 (-75534551577466) false = box36653_12_gram575_left := by decide +kernel

private def box36653_12_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram574_left 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram575_right : Option (Grid 11) := box36653_12_gram575_rightRows.map Grid.ofRows
private theorem box36653_12_gram575_right_eq : splitChild? row36653Orientation.signs box36653_12_gram574_left 0 0 5 8 (-75534551577466) true = box36653_12_gram575_right := by decide +kernel

private def box36653_12_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram575_left.bind (run row36653Orientation.signs 1 0x6580))).map Grid.toRows)
private def box36653_12_gram576_run0 : Option (Grid 11) := box36653_12_gram576_run0Rows.map Grid.ofRows
private theorem box36653_12_gram576_run0_eq : (box36653_12_gram575_left.bind (run row36653Orientation.signs 1 0x6580)) = box36653_12_gram576_run0 := by decide +kernel

private theorem box36653_12_gram576_run : box36653_12_gram575_left.bind (run row36653Orientation.signs 1 0x6580) = box36653_12_gram576_run0 :=
  box36653_12_gram576_run0_eq

private def box36653_12_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram576_run0 0 0 0 5 (187378836967208) false).map Grid.toRows)
private def box36653_12_gram576_left : Option (Grid 11) := box36653_12_gram576_leftRows.map Grid.ofRows
private theorem box36653_12_gram576_left_eq : splitChild? row36653Orientation.signs box36653_12_gram576_run0 0 0 0 5 (187378836967208) false = box36653_12_gram576_left := by decide +kernel

private def box36653_12_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram576_run0 0 0 0 5 (187378836967208) true).map Grid.toRows)
private def box36653_12_gram576_right : Option (Grid 11) := box36653_12_gram576_rightRows.map Grid.ofRows
private theorem box36653_12_gram576_right_eq : splitChild? row36653Orientation.signs box36653_12_gram576_run0 0 0 0 5 (187378836967208) true = box36653_12_gram576_right := by decide +kernel

private def box36653_12_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram576_left.bind (run row36653Orientation.signs 8 0xa3846520532061203120605240515480438032606520605265203210605240515480318081502150))).map Grid.toRows)
private def box36653_12_gram577_run0 : Option (Grid 11) := box36653_12_gram577_run0Rows.map Grid.ofRows
private theorem box36653_12_gram577_run0_eq : (box36653_12_gram576_left.bind (run row36653Orientation.signs 8 0xa3846520532061203120605240515480438032606520605265203210605240515480318081502150)) = box36653_12_gram577_run0 := by decide +kernel

private def box36653_12_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram577_run0.bind (run row36653Orientation.signs 8 0xa38465205320612031206052405154804380326065206052))).map Grid.toRows)
private def box36653_12_gram577_run8 : Option (Grid 11) := box36653_12_gram577_run8Rows.map Grid.ofRows
private theorem box36653_12_gram577_run8_eq : (box36653_12_gram577_run0.bind (run row36653Orientation.signs 8 0xa38465205320612031206052405154804380326065206052)) = box36653_12_gram577_run8 := by decide +kernel

private def box36653_12_gram577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram577_run8.bind (run row36653Orientation.signs 4 0xa384652053206120))).map Grid.toRows)
private def box36653_12_gram577_run16 : Option (Grid 11) := box36653_12_gram577_run16Rows.map Grid.ofRows
private theorem box36653_12_gram577_run16_eq : (box36653_12_gram577_run8.bind (run row36653Orientation.signs 4 0xa384652053206120)) = box36653_12_gram577_run16 := by decide +kernel

private theorem box36653_12_gram577_run : box36653_12_gram576_left.bind (run row36653Orientation.signs 20 0xa3846520532061203120605240515480438032606520605265203210605240515480318081502150) = box36653_12_gram577_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0xa3846520532061203120605240515480438032606520605265203210605240515480318081502150 box36653_12_gram577_run0_eq (run_from_eq row36653Orientation.signs 8 4 0xa38465205320612031206052405154804380326065206052 box36653_12_gram577_run8_eq (box36653_12_gram577_run16_eq))

private def box36653_12_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram577_run16 0 0 0 8 (112815980040712) false).map Grid.toRows)
private def box36653_12_gram577_left : Option (Grid 11) := box36653_12_gram577_leftRows.map Grid.ofRows
private theorem box36653_12_gram577_left_eq : splitChild? row36653Orientation.signs box36653_12_gram577_run16 0 0 0 8 (112815980040712) false = box36653_12_gram577_left := by decide +kernel

private def box36653_12_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram577_run16 0 0 0 8 (112815980040712) true).map Grid.toRows)
private def box36653_12_gram577_right : Option (Grid 11) := box36653_12_gram577_rightRows.map Grid.ofRows
private theorem box36653_12_gram577_right_eq : splitChild? row36653Orientation.signs box36653_12_gram577_run16 0 0 0 8 (112815980040712) true = box36653_12_gram577_right := by decide +kernel

private def box36653_12_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram577_left.bind (run row36653Orientation.signs 8 0x54205410421042864086406364536052405165315431438053a86184a35464534051543153804380318082508150))).map Grid.toRows)
private def box36653_12_gram578_run0 : Option (Grid 11) := box36653_12_gram578_run0Rows.map Grid.ofRows
private theorem box36653_12_gram578_run0_eq : (box36653_12_gram577_left.bind (run row36653Orientation.signs 8 0x54205410421042864086406364536052405165315431438053a86184a35464534051543153804380318082508150)) = box36653_12_gram578_run0 := by decide +kernel

private def box36653_12_gram578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram578_run0.bind (run row36653Orientation.signs 8 0x54205410421042864086406364536052405165315431438053a86184a354))).map Grid.toRows)
private def box36653_12_gram578_run8 : Option (Grid 11) := box36653_12_gram578_run8Rows.map Grid.ofRows
private theorem box36653_12_gram578_run8_eq : (box36653_12_gram578_run0.bind (run row36653Orientation.signs 8 0x54205410421042864086406364536052405165315431438053a86184a354)) = box36653_12_gram578_run8 := by decide +kernel

private def box36653_12_gram578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram578_run8.bind (run row36653Orientation.signs 7 0x5420541042104286408640636453))).map Grid.toRows)
private def box36653_12_gram578_run16 : Option (Grid 11) := box36653_12_gram578_run16Rows.map Grid.ofRows
private theorem box36653_12_gram578_run16_eq : (box36653_12_gram578_run8.bind (run row36653Orientation.signs 7 0x5420541042104286408640636453)) = box36653_12_gram578_run16 := by decide +kernel

private theorem box36653_12_gram578_run : box36653_12_gram577_left.bind (run row36653Orientation.signs 23 0x54205410421042864086406364536052405165315431438053a86184a35464534051543153804380318082508150) = box36653_12_gram578_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x54205410421042864086406364536052405165315431438053a86184a35464534051543153804380318082508150 box36653_12_gram578_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x54205410421042864086406364536052405165315431438053a86184a354 box36653_12_gram578_run8_eq (box36653_12_gram578_run16_eq))

def box36653_12_gram578 : Tree 11 := .close 23 0x54205410421042864086406364536052405165315431438053a86184a35464534051543153804380318082508150
private theorem box36653_12_gram578_checked : box36653_12_gram578.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram577_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram578_run (by decide +kernel)

private def box36653_12_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram577_right.bind (run row36653Orientation.signs 8 0x4086406360524051653164315431652053a86184a354645360525431658053804380318081508130))).map Grid.toRows)
private def box36653_12_gram579_run0 : Option (Grid 11) := box36653_12_gram579_run0Rows.map Grid.ofRows
private theorem box36653_12_gram579_run0_eq : (box36653_12_gram577_right.bind (run row36653Orientation.signs 8 0x4086406360524051653164315431652053a86184a354645360525431658053804380318081508130)) = box36653_12_gram579_run0 := by decide +kernel

private def box36653_12_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram579_run0.bind (run row36653Orientation.signs 8 0x4086406360524051653164315431652053a86184a3546453))).map Grid.toRows)
private def box36653_12_gram579_run8 : Option (Grid 11) := box36653_12_gram579_run8Rows.map Grid.ofRows
private theorem box36653_12_gram579_run8_eq : (box36653_12_gram579_run0.bind (run row36653Orientation.signs 8 0x4086406360524051653164315431652053a86184a3546453)) = box36653_12_gram579_run8 := by decide +kernel

private def box36653_12_gram579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram579_run8.bind (run row36653Orientation.signs 4 0x4086406360524051))).map Grid.toRows)
private def box36653_12_gram579_run16 : Option (Grid 11) := box36653_12_gram579_run16Rows.map Grid.ofRows
private theorem box36653_12_gram579_run16_eq : (box36653_12_gram579_run8.bind (run row36653Orientation.signs 4 0x4086406360524051)) = box36653_12_gram579_run16 := by decide +kernel

private theorem box36653_12_gram579_run : box36653_12_gram577_right.bind (run row36653Orientation.signs 20 0x4086406360524051653164315431652053a86184a354645360525431658053804380318081508130) = box36653_12_gram579_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x4086406360524051653164315431652053a86184a354645360525431658053804380318081508130 box36653_12_gram579_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x4086406360524051653164315431652053a86184a3546453 box36653_12_gram579_run8_eq (box36653_12_gram579_run16_eq))

def box36653_12_gram579 : Tree 11 := .close 20 0x4086406360524051653164315431652053a86184a354645360525431658053804380318081508130
private theorem box36653_12_gram579_checked : box36653_12_gram579.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram577_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram579_run (by decide +kernel)

def box36653_12_gram577 : Tree 11 := .split 20 0xa3846520532061203120605240515480438032606520605265203210605240515480318081502150 0 8 (112815980040712) box36653_12_gram578 box36653_12_gram579
private theorem box36653_12_gram577_checked : box36653_12_gram577.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram576_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram577_run box36653_12_gram577_left_eq box36653_12_gram577_right_eq box36653_12_gram578_checked box36653_12_gram579_checked

private def box36653_12_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram576_right.bind (run row36653Orientation.signs 8 0x4086406360524051543131606520651060526531652053a8a3546143643154314380612053a86184a354645360524051543143808130652053203120321040856052405165805480318081502150))).map Grid.toRows)
private def box36653_12_gram580_run0 : Option (Grid 11) := box36653_12_gram580_run0Rows.map Grid.ofRows
private theorem box36653_12_gram580_run0_eq : (box36653_12_gram576_right.bind (run row36653Orientation.signs 8 0x4086406360524051543131606520651060526531652053a8a3546143643154314380612053a86184a354645360524051543143808130652053203120321040856052405165805480318081502150)) = box36653_12_gram580_run0 := by decide +kernel

private def box36653_12_gram580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram580_run0.bind (run row36653Orientation.signs 8 0x4086406360524051543131606520651060526531652053a8a3546143643154314380612053a86184a3546453605240515431438081306520532031203210))).map Grid.toRows)
private def box36653_12_gram580_run8 : Option (Grid 11) := box36653_12_gram580_run8Rows.map Grid.ofRows
private theorem box36653_12_gram580_run8_eq : (box36653_12_gram580_run0.bind (run row36653Orientation.signs 8 0x4086406360524051543131606520651060526531652053a8a3546143643154314380612053a86184a3546453605240515431438081306520532031203210)) = box36653_12_gram580_run8 := by decide +kernel

private def box36653_12_gram580_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram580_run8.bind (run row36653Orientation.signs 8 0x4086406360524051543131606520651060526531652053a8a3546143643154314380612053a86184a35464536052))).map Grid.toRows)
private def box36653_12_gram580_run16 : Option (Grid 11) := box36653_12_gram580_run16Rows.map Grid.ofRows
private theorem box36653_12_gram580_run16_eq : (box36653_12_gram580_run8.bind (run row36653Orientation.signs 8 0x4086406360524051543131606520651060526531652053a8a3546143643154314380612053a86184a35464536052)) = box36653_12_gram580_run16 := by decide +kernel

private def box36653_12_gram580_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram580_run16.bind (run row36653Orientation.signs 8 0x4086406360524051543131606520651060526531652053a8a35461436431))).map Grid.toRows)
private def box36653_12_gram580_run24 : Option (Grid 11) := box36653_12_gram580_run24Rows.map Grid.ofRows
private theorem box36653_12_gram580_run24_eq : (box36653_12_gram580_run16.bind (run row36653Orientation.signs 8 0x4086406360524051543131606520651060526531652053a8a35461436431)) = box36653_12_gram580_run24 := by decide +kernel

private def box36653_12_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram580_run24.bind (run row36653Orientation.signs 7 0x4086406360524051543131606520))).map Grid.toRows)
private def box36653_12_gram580_run32 : Option (Grid 11) := box36653_12_gram580_run32Rows.map Grid.ofRows
private theorem box36653_12_gram580_run32_eq : (box36653_12_gram580_run24.bind (run row36653Orientation.signs 7 0x4086406360524051543131606520)) = box36653_12_gram580_run32 := by decide +kernel

private theorem box36653_12_gram580_run : box36653_12_gram576_right.bind (run row36653Orientation.signs 39 0x4086406360524051543131606520651060526531652053a8a3546143643154314380612053a86184a354645360524051543143808130652053203120321040856052405165805480318081502150) = box36653_12_gram580_run32 :=
  run_from_eq row36653Orientation.signs 8 31 0x4086406360524051543131606520651060526531652053a8a3546143643154314380612053a86184a354645360524051543143808130652053203120321040856052405165805480318081502150 box36653_12_gram580_run0_eq (run_from_eq row36653Orientation.signs 8 23 0x4086406360524051543131606520651060526531652053a8a3546143643154314380612053a86184a3546453605240515431438081306520532031203210 box36653_12_gram580_run8_eq (run_from_eq row36653Orientation.signs 8 15 0x4086406360524051543131606520651060526531652053a8a3546143643154314380612053a86184a35464536052 box36653_12_gram580_run16_eq (run_from_eq row36653Orientation.signs 8 7 0x4086406360524051543131606520651060526531652053a8a35461436431 box36653_12_gram580_run24_eq (box36653_12_gram580_run32_eq))))

def box36653_12_gram580 : Tree 11 := .close 39 0x4086406360524051543131606520651060526531652053a8a3546143643154314380612053a86184a354645360524051543143808130652053203120321040856052405165805480318081502150
private theorem box36653_12_gram580_checked : box36653_12_gram580.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram576_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram580_run (by decide +kernel)

def box36653_12_gram576 : Tree 11 := .split 1 0x6580 0 5 (187378836967208) box36653_12_gram577 box36653_12_gram580
private theorem box36653_12_gram576_checked : box36653_12_gram576.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram575_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram576_run box36653_12_gram576_left_eq box36653_12_gram576_right_eq box36653_12_gram577_checked box36653_12_gram580_checked

private theorem box36653_12_gram581_run : box36653_12_gram575_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram575_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram575_right

private def box36653_12_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram575_right 0 0 0 5 (187378836967208) false).map Grid.toRows)
private def box36653_12_gram581_left : Option (Grid 11) := box36653_12_gram581_leftRows.map Grid.ofRows
private theorem box36653_12_gram581_left_eq : splitChild? row36653Orientation.signs box36653_12_gram575_right 0 0 0 5 (187378836967208) false = box36653_12_gram581_left := by decide +kernel

private def box36653_12_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram575_right 0 0 0 5 (187378836967208) true).map Grid.toRows)
private def box36653_12_gram581_right : Option (Grid 11) := box36653_12_gram581_rightRows.map Grid.ofRows
private theorem box36653_12_gram581_right_eq : splitChild? row36653Orientation.signs box36653_12_gram575_right 0 0 0 5 (187378836967208) true = box36653_12_gram581_right := by decide +kernel

private def box36653_12_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram581_left.bind (run row36653Orientation.signs 5 0x53104251318081502150))).map Grid.toRows)
private def box36653_12_gram582_run0 : Option (Grid 11) := box36653_12_gram582_run0Rows.map Grid.ofRows
private theorem box36653_12_gram582_run0_eq : (box36653_12_gram581_left.bind (run row36653Orientation.signs 5 0x53104251318081502150)) = box36653_12_gram582_run0 := by decide +kernel

private theorem box36653_12_gram582_run : box36653_12_gram581_left.bind (run row36653Orientation.signs 5 0x53104251318081502150) = box36653_12_gram582_run0 :=
  box36653_12_gram582_run0_eq

private def box36653_12_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram582_run0 0 0 0 8 (112815980040712) false).map Grid.toRows)
private def box36653_12_gram582_left : Option (Grid 11) := box36653_12_gram582_leftRows.map Grid.ofRows
private theorem box36653_12_gram582_left_eq : splitChild? row36653Orientation.signs box36653_12_gram582_run0 0 0 0 8 (112815980040712) false = box36653_12_gram582_left := by decide +kernel

private def box36653_12_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram582_run0 0 0 0 8 (112815980040712) true).map Grid.toRows)
private def box36653_12_gram582_right : Option (Grid 11) := box36653_12_gram582_rightRows.map Grid.ofRows
private theorem box36653_12_gram582_right_eq : splitChild? row36653Orientation.signs box36653_12_gram582_run0 0 0 0 8 (112815980040712) true = box36653_12_gram582_right := by decide +kernel

private def box36653_12_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram582_left.bind (run row36653Orientation.signs 8 0x4321438042863285408531656184546364536582824142314380428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_12_gram583_run0 : Option (Grid 11) := box36653_12_gram583_run0Rows.map Grid.ofRows
private theorem box36653_12_gram583_run0_eq : (box36653_12_gram582_left.bind (run row36653Orientation.signs 8 0x4321438042863285408531656184546364536582824142314380428664536582408153804380318082508150)) = box36653_12_gram583_run0 := by decide +kernel

private def box36653_12_gram583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram583_run0.bind (run row36653Orientation.signs 8 0x43214380428632854085316561845463645365828241423143804286))).map Grid.toRows)
private def box36653_12_gram583_run8 : Option (Grid 11) := box36653_12_gram583_run8Rows.map Grid.ofRows
private theorem box36653_12_gram583_run8_eq : (box36653_12_gram583_run0.bind (run row36653Orientation.signs 8 0x43214380428632854085316561845463645365828241423143804286)) = box36653_12_gram583_run8 := by decide +kernel

private def box36653_12_gram583_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram583_run8.bind (run row36653Orientation.signs 6 0x432143804286328540853165))).map Grid.toRows)
private def box36653_12_gram583_run16 : Option (Grid 11) := box36653_12_gram583_run16Rows.map Grid.ofRows
private theorem box36653_12_gram583_run16_eq : (box36653_12_gram583_run8.bind (run row36653Orientation.signs 6 0x432143804286328540853165)) = box36653_12_gram583_run16 := by decide +kernel

private theorem box36653_12_gram583_run : box36653_12_gram582_left.bind (run row36653Orientation.signs 22 0x4321438042863285408531656184546364536582824142314380428664536582408153804380318082508150) = box36653_12_gram583_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x4321438042863285408531656184546364536582824142314380428664536582408153804380318082508150 box36653_12_gram583_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x43214380428632854085316561845463645365828241423143804286 box36653_12_gram583_run8_eq (box36653_12_gram583_run16_eq))

def box36653_12_gram583 : Tree 11 := .close 22 0x4321438042863285408531656184546364536582824142314380428664536582408153804380318082508150
private theorem box36653_12_gram583_checked : box36653_12_gram583.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram582_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram583_run (by decide +kernel)

private def box36653_12_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram582_right.bind (run row36653Orientation.signs 8 0x218661a5a685826565846184a154546364536582a14282415431423143214380321053a84286a285a384645365824051543153804380318082508150))).map Grid.toRows)
private def box36653_12_gram584_run0 : Option (Grid 11) := box36653_12_gram584_run0Rows.map Grid.ofRows
private theorem box36653_12_gram584_run0_eq : (box36653_12_gram582_right.bind (run row36653Orientation.signs 8 0x218661a5a685826565846184a154546364536582a14282415431423143214380321053a84286a285a384645365824051543153804380318082508150)) = box36653_12_gram584_run0 := by decide +kernel

private def box36653_12_gram584_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram584_run0.bind (run row36653Orientation.signs 8 0x218661a5a685826565846184a154546364536582a14282415431423143214380321053a84286a285a3846453))).map Grid.toRows)
private def box36653_12_gram584_run8 : Option (Grid 11) := box36653_12_gram584_run8Rows.map Grid.ofRows
private theorem box36653_12_gram584_run8_eq : (box36653_12_gram584_run0.bind (run row36653Orientation.signs 8 0x218661a5a685826565846184a154546364536582a14282415431423143214380321053a84286a285a3846453)) = box36653_12_gram584_run8 := by decide +kernel

private def box36653_12_gram584_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram584_run8.bind (run row36653Orientation.signs 8 0x218661a5a685826565846184a154546364536582a142824154314231))).map Grid.toRows)
private def box36653_12_gram584_run16 : Option (Grid 11) := box36653_12_gram584_run16Rows.map Grid.ofRows
private theorem box36653_12_gram584_run16_eq : (box36653_12_gram584_run8.bind (run row36653Orientation.signs 8 0x218661a5a685826565846184a154546364536582a142824154314231)) = box36653_12_gram584_run16 := by decide +kernel

private def box36653_12_gram584_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram584_run16.bind (run row36653Orientation.signs 6 0x218661a5a685826565846184))).map Grid.toRows)
private def box36653_12_gram584_run24 : Option (Grid 11) := box36653_12_gram584_run24Rows.map Grid.ofRows
private theorem box36653_12_gram584_run24_eq : (box36653_12_gram584_run16.bind (run row36653Orientation.signs 6 0x218661a5a685826565846184)) = box36653_12_gram584_run24 := by decide +kernel

private theorem box36653_12_gram584_run : box36653_12_gram582_right.bind (run row36653Orientation.signs 30 0x218661a5a685826565846184a154546364536582a14282415431423143214380321053a84286a285a384645365824051543153804380318082508150) = box36653_12_gram584_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x218661a5a685826565846184a154546364536582a14282415431423143214380321053a84286a285a384645365824051543153804380318082508150 box36653_12_gram584_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x218661a5a685826565846184a154546364536582a14282415431423143214380321053a84286a285a3846453 box36653_12_gram584_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x218661a5a685826565846184a154546364536582a142824154314231 box36653_12_gram584_run16_eq (box36653_12_gram584_run24_eq)))

def box36653_12_gram584 : Tree 11 := .close 30 0x218661a5a685826565846184a154546364536582a14282415431423143214380321053a84286a285a384645365824051543153804380318082508150
private theorem box36653_12_gram584_checked : box36653_12_gram584.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram582_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram584_run (by decide +kernel)

def box36653_12_gram582 : Tree 11 := .split 5 0x53104251318081502150 0 8 (112815980040712) box36653_12_gram583 box36653_12_gram584
private theorem box36653_12_gram582_checked : box36653_12_gram582.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram581_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram582_run box36653_12_gram582_left_eq box36653_12_gram582_right_eq box36653_12_gram583_checked box36653_12_gram584_checked

private def box36653_12_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram581_right.bind (run row36653Orientation.signs 8 0x53206120312032104251318081502150))).map Grid.toRows)
private def box36653_12_gram585_run0 : Option (Grid 11) := box36653_12_gram585_run0Rows.map Grid.ofRows
private theorem box36653_12_gram585_run0_eq : (box36653_12_gram581_right.bind (run row36653Orientation.signs 8 0x53206120312032104251318081502150)) = box36653_12_gram585_run0 := by decide +kernel

private theorem box36653_12_gram585_run : box36653_12_gram581_right.bind (run row36653Orientation.signs 8 0x53206120312032104251318081502150) = box36653_12_gram585_run0 :=
  box36653_12_gram585_run0_eq

private def box36653_12_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram585_run0 0 0 0 8 (112815980040712) false).map Grid.toRows)
private def box36653_12_gram585_left : Option (Grid 11) := box36653_12_gram585_leftRows.map Grid.ofRows
private theorem box36653_12_gram585_left_eq : splitChild? row36653Orientation.signs box36653_12_gram585_run0 0 0 0 8 (112815980040712) false = box36653_12_gram585_left := by decide +kernel

private def box36653_12_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram585_run0 0 0 0 8 (112815980040712) true).map Grid.toRows)
private def box36653_12_gram585_right : Option (Grid 11) := box36653_12_gram585_rightRows.map Grid.ofRows
private theorem box36653_12_gram585_right_eq : splitChild? row36653Orientation.signs box36653_12_gram585_run0 0 0 0 8 (112815980040712) true = box36653_12_gram585_right := by decide +kernel

private def box36653_12_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram585_left.bind (run row36653Orientation.signs 8 0x218681a561a5a6858265216565846184a1545463645361536582a1428241543142314321326053a84286a354603264315431423143803210a285a3846184645365824051543153804380318082508150))).map Grid.toRows)
private def box36653_12_gram586_run0 : Option (Grid 11) := box36653_12_gram586_run0Rows.map Grid.ofRows
private theorem box36653_12_gram586_run0_eq : (box36653_12_gram585_left.bind (run row36653Orientation.signs 8 0x218681a561a5a6858265216565846184a1545463645361536582a1428241543142314321326053a84286a354603264315431423143803210a285a3846184645365824051543153804380318082508150)) = box36653_12_gram586_run0 := by decide +kernel

private def box36653_12_gram586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram586_run0.bind (run row36653Orientation.signs 8 0x218681a561a5a6858265216565846184a1545463645361536582a1428241543142314321326053a84286a354603264315431423143803210a285a38461846453))).map Grid.toRows)
private def box36653_12_gram586_run8 : Option (Grid 11) := box36653_12_gram586_run8Rows.map Grid.ofRows
private theorem box36653_12_gram586_run8_eq : (box36653_12_gram586_run0.bind (run row36653Orientation.signs 8 0x218681a561a5a6858265216565846184a1545463645361536582a1428241543142314321326053a84286a354603264315431423143803210a285a38461846453)) = box36653_12_gram586_run8 := by decide +kernel

private def box36653_12_gram586_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram586_run8.bind (run row36653Orientation.signs 8 0x218681a561a5a6858265216565846184a1545463645361536582a1428241543142314321326053a84286a35460326431))).map Grid.toRows)
private def box36653_12_gram586_run16 : Option (Grid 11) := box36653_12_gram586_run16Rows.map Grid.ofRows
private theorem box36653_12_gram586_run16_eq : (box36653_12_gram586_run8.bind (run row36653Orientation.signs 8 0x218681a561a5a6858265216565846184a1545463645361536582a1428241543142314321326053a84286a35460326431)) = box36653_12_gram586_run16 := by decide +kernel

private def box36653_12_gram586_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram586_run16.bind (run row36653Orientation.signs 8 0x218681a561a5a6858265216565846184a1545463645361536582a14282415431))).map Grid.toRows)
private def box36653_12_gram586_run24 : Option (Grid 11) := box36653_12_gram586_run24Rows.map Grid.ofRows
private theorem box36653_12_gram586_run24_eq : (box36653_12_gram586_run16.bind (run row36653Orientation.signs 8 0x218681a561a5a6858265216565846184a1545463645361536582a14282415431)) = box36653_12_gram586_run24 := by decide +kernel

private def box36653_12_gram586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram586_run24.bind (run row36653Orientation.signs 8 0x218681a561a5a6858265216565846184))).map Grid.toRows)
private def box36653_12_gram586_run32 : Option (Grid 11) := box36653_12_gram586_run32Rows.map Grid.ofRows
private theorem box36653_12_gram586_run32_eq : (box36653_12_gram586_run24.bind (run row36653Orientation.signs 8 0x218681a561a5a6858265216565846184)) = box36653_12_gram586_run32 := by decide +kernel

private theorem box36653_12_gram586_run : box36653_12_gram585_left.bind (run row36653Orientation.signs 40 0x218681a561a5a6858265216565846184a1545463645361536582a1428241543142314321326053a84286a354603264315431423143803210a285a3846184645365824051543153804380318082508150) = box36653_12_gram586_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x218681a561a5a6858265216565846184a1545463645361536582a1428241543142314321326053a84286a354603264315431423143803210a285a3846184645365824051543153804380318082508150 box36653_12_gram586_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x218681a561a5a6858265216565846184a1545463645361536582a1428241543142314321326053a84286a354603264315431423143803210a285a38461846453 box36653_12_gram586_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x218681a561a5a6858265216565846184a1545463645361536582a1428241543142314321326053a84286a35460326431 box36653_12_gram586_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x218681a561a5a6858265216565846184a1545463645361536582a14282415431 box36653_12_gram586_run24_eq (box36653_12_gram586_run32_eq))))

def box36653_12_gram586 : Tree 11 := .close 40 0x218681a561a5a6858265216565846184a1545463645361536582a1428241543142314321326053a84286a354603264315431423143803210a285a3846184645365824051543153804380318082508150
private theorem box36653_12_gram586_checked : box36653_12_gram586.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram585_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram586_run (by decide +kernel)

private def box36653_12_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram585_right.bind (run row36653Orientation.signs 8 0x643163214380318081406140612040866485618440636052405165316431543143216520612053a842866184a3546052643154314231538043806520612053104085618464836543605240515431658053804380318082508150))).map Grid.toRows)
private def box36653_12_gram587_run0 : Option (Grid 11) := box36653_12_gram587_run0Rows.map Grid.ofRows
private theorem box36653_12_gram587_run0_eq : (box36653_12_gram585_right.bind (run row36653Orientation.signs 8 0x643163214380318081406140612040866485618440636052405165316431543143216520612053a842866184a3546052643154314231538043806520612053104085618464836543605240515431658053804380318082508150)) = box36653_12_gram587_run0 := by decide +kernel

private def box36653_12_gram587_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram587_run0.bind (run row36653Orientation.signs 8 0x643163214380318081406140612040866485618440636052405165316431543143216520612053a842866184a35460526431543142315380438065206120531040856184648365436052))).map Grid.toRows)
private def box36653_12_gram587_run8 : Option (Grid 11) := box36653_12_gram587_run8Rows.map Grid.ofRows
private theorem box36653_12_gram587_run8_eq : (box36653_12_gram587_run0.bind (run row36653Orientation.signs 8 0x643163214380318081406140612040866485618440636052405165316431543143216520612053a842866184a35460526431543142315380438065206120531040856184648365436052)) = box36653_12_gram587_run8 := by decide +kernel

private def box36653_12_gram587_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram587_run8.bind (run row36653Orientation.signs 8 0x643163214380318081406140612040866485618440636052405165316431543143216520612053a842866184a354605264315431423153804380))).map Grid.toRows)
private def box36653_12_gram587_run16 : Option (Grid 11) := box36653_12_gram587_run16Rows.map Grid.ofRows
private theorem box36653_12_gram587_run16_eq : (box36653_12_gram587_run8.bind (run row36653Orientation.signs 8 0x643163214380318081406140612040866485618440636052405165316431543143216520612053a842866184a354605264315431423153804380)) = box36653_12_gram587_run16 := by decide +kernel

private def box36653_12_gram587_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram587_run16.bind (run row36653Orientation.signs 8 0x643163214380318081406140612040866485618440636052405165316431543143216520612053a84286))).map Grid.toRows)
private def box36653_12_gram587_run24 : Option (Grid 11) := box36653_12_gram587_run24Rows.map Grid.ofRows
private theorem box36653_12_gram587_run24_eq : (box36653_12_gram587_run16.bind (run row36653Orientation.signs 8 0x643163214380318081406140612040866485618440636052405165316431543143216520612053a84286)) = box36653_12_gram587_run24 := by decide +kernel

private def box36653_12_gram587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram587_run24.bind (run row36653Orientation.signs 8 0x6431632143803180814061406120408664856184406360524051))).map Grid.toRows)
private def box36653_12_gram587_run32 : Option (Grid 11) := box36653_12_gram587_run32Rows.map Grid.ofRows
private theorem box36653_12_gram587_run32_eq : (box36653_12_gram587_run24.bind (run row36653Orientation.signs 8 0x6431632143803180814061406120408664856184406360524051)) = box36653_12_gram587_run32 := by decide +kernel

private def box36653_12_gram587_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram587_run32.bind (run row36653Orientation.signs 5 0x64316321438031808140))).map Grid.toRows)
private def box36653_12_gram587_run40 : Option (Grid 11) := box36653_12_gram587_run40Rows.map Grid.ofRows
private theorem box36653_12_gram587_run40_eq : (box36653_12_gram587_run32.bind (run row36653Orientation.signs 5 0x64316321438031808140)) = box36653_12_gram587_run40 := by decide +kernel

private theorem box36653_12_gram587_run : box36653_12_gram585_right.bind (run row36653Orientation.signs 45 0x643163214380318081406140612040866485618440636052405165316431543143216520612053a842866184a3546052643154314231538043806520612053104085618464836543605240515431658053804380318082508150) = box36653_12_gram587_run40 :=
  run_from_eq row36653Orientation.signs 8 37 0x643163214380318081406140612040866485618440636052405165316431543143216520612053a842866184a3546052643154314231538043806520612053104085618464836543605240515431658053804380318082508150 box36653_12_gram587_run0_eq (run_from_eq row36653Orientation.signs 8 29 0x643163214380318081406140612040866485618440636052405165316431543143216520612053a842866184a35460526431543142315380438065206120531040856184648365436052 box36653_12_gram587_run8_eq (run_from_eq row36653Orientation.signs 8 21 0x643163214380318081406140612040866485618440636052405165316431543143216520612053a842866184a354605264315431423153804380 box36653_12_gram587_run16_eq (run_from_eq row36653Orientation.signs 8 13 0x643163214380318081406140612040866485618440636052405165316431543143216520612053a84286 box36653_12_gram587_run24_eq (run_from_eq row36653Orientation.signs 8 5 0x6431632143803180814061406120408664856184406360524051 box36653_12_gram587_run32_eq (box36653_12_gram587_run40_eq)))))

def box36653_12_gram587 : Tree 11 := .close 45 0x643163214380318081406140612040866485618440636052405165316431543143216520612053a842866184a3546052643154314231538043806520612053104085618464836543605240515431658053804380318082508150
private theorem box36653_12_gram587_checked : box36653_12_gram587.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram585_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram587_run (by decide +kernel)

def box36653_12_gram585 : Tree 11 := .split 8 0x53206120312032104251318081502150 0 8 (112815980040712) box36653_12_gram586 box36653_12_gram587
private theorem box36653_12_gram585_checked : box36653_12_gram585.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram581_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram585_run box36653_12_gram585_left_eq box36653_12_gram585_right_eq box36653_12_gram586_checked box36653_12_gram587_checked

def box36653_12_gram581 : Tree 11 := .split 0 0x0 0 5 (187378836967208) box36653_12_gram582 box36653_12_gram585
private theorem box36653_12_gram581_checked : box36653_12_gram581.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram575_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram581_run box36653_12_gram581_left_eq box36653_12_gram581_right_eq box36653_12_gram582_checked box36653_12_gram585_checked

def box36653_12_gram575 : Tree 11 := .split 0 0x0 5 8 (-75534551577466) box36653_12_gram576 box36653_12_gram581
private theorem box36653_12_gram575_checked : box36653_12_gram575.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram574_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram575_run box36653_12_gram575_left_eq box36653_12_gram575_right_eq box36653_12_gram576_checked box36653_12_gram581_checked

private def box36653_12_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram574_right.bind (run row36653Orientation.signs 8 0x605281303120a38464834380326040836580))).map Grid.toRows)
private def box36653_12_gram588_run0 : Option (Grid 11) := box36653_12_gram588_run0Rows.map Grid.ofRows
private theorem box36653_12_gram588_run0_eq : (box36653_12_gram574_right.bind (run row36653Orientation.signs 8 0x605281303120a38464834380326040836580)) = box36653_12_gram588_run0 := by decide +kernel

private def box36653_12_gram588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram588_run0.bind (run row36653Orientation.signs 1 0x6052))).map Grid.toRows)
private def box36653_12_gram588_run8 : Option (Grid 11) := box36653_12_gram588_run8Rows.map Grid.ofRows
private theorem box36653_12_gram588_run8_eq : (box36653_12_gram588_run0.bind (run row36653Orientation.signs 1 0x6052)) = box36653_12_gram588_run8 := by decide +kernel

private theorem box36653_12_gram588_run : box36653_12_gram574_right.bind (run row36653Orientation.signs 9 0x605281303120a38464834380326040836580) = box36653_12_gram588_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x605281303120a38464834380326040836580 box36653_12_gram588_run0_eq (box36653_12_gram588_run8_eq)

private def box36653_12_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram588_run8 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram588_left : Option (Grid 11) := box36653_12_gram588_leftRows.map Grid.ofRows
private theorem box36653_12_gram588_left_eq : splitChild? row36653Orientation.signs box36653_12_gram588_run8 0 0 5 8 (-75534551577466) false = box36653_12_gram588_left := by decide +kernel

private def box36653_12_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram588_run8 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram588_right : Option (Grid 11) := box36653_12_gram588_rightRows.map Grid.ofRows
private theorem box36653_12_gram588_right_eq : splitChild? row36653Orientation.signs box36653_12_gram588_run8 0 0 5 8 (-75534551577466) true = box36653_12_gram588_right := by decide +kernel

private def box36653_12_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram588_left.bind (run row36653Orientation.signs 8 0x408660524051643154315360316065205320651053a861436052643143806520612040856184605240516580548031808150))).map Grid.toRows)
private def box36653_12_gram589_run0 : Option (Grid 11) := box36653_12_gram589_run0Rows.map Grid.ofRows
private theorem box36653_12_gram589_run0_eq : (box36653_12_gram588_left.bind (run row36653Orientation.signs 8 0x408660524051643154315360316065205320651053a861436052643143806520612040856184605240516580548031808150)) = box36653_12_gram589_run0 := by decide +kernel

private def box36653_12_gram589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram589_run0.bind (run row36653Orientation.signs 8 0x408660524051643154315360316065205320651053a8614360526431438065206120))).map Grid.toRows)
private def box36653_12_gram589_run8 : Option (Grid 11) := box36653_12_gram589_run8Rows.map Grid.ofRows
private theorem box36653_12_gram589_run8_eq : (box36653_12_gram589_run0.bind (run row36653Orientation.signs 8 0x408660524051643154315360316065205320651053a8614360526431438065206120)) = box36653_12_gram589_run8 := by decide +kernel

private def box36653_12_gram589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram589_run8.bind (run row36653Orientation.signs 8 0x408660524051643154315360316065205320))).map Grid.toRows)
private def box36653_12_gram589_run16 : Option (Grid 11) := box36653_12_gram589_run16Rows.map Grid.ofRows
private theorem box36653_12_gram589_run16_eq : (box36653_12_gram589_run8.bind (run row36653Orientation.signs 8 0x408660524051643154315360316065205320)) = box36653_12_gram589_run16 := by decide +kernel

private def box36653_12_gram589_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram589_run16.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_12_gram589_run24 : Option (Grid 11) := box36653_12_gram589_run24Rows.map Grid.ofRows
private theorem box36653_12_gram589_run24_eq : (box36653_12_gram589_run16.bind (run row36653Orientation.signs 1 0x4086)) = box36653_12_gram589_run24 := by decide +kernel

private theorem box36653_12_gram589_run : box36653_12_gram588_left.bind (run row36653Orientation.signs 25 0x408660524051643154315360316065205320651053a861436052643143806520612040856184605240516580548031808150) = box36653_12_gram589_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x408660524051643154315360316065205320651053a861436052643143806520612040856184605240516580548031808150 box36653_12_gram589_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x408660524051643154315360316065205320651053a8614360526431438065206120 box36653_12_gram589_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x408660524051643154315360316065205320 box36653_12_gram589_run16_eq (box36653_12_gram589_run24_eq)))

def box36653_12_gram589 : Tree 11 := .close 25 0x408660524051643154315360316065205320651053a861436052643143806520612040856184605240516580548031808150
private theorem box36653_12_gram589_checked : box36653_12_gram589.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram588_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram589_run (by decide +kernel)

private def box36653_12_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram588_right.bind (run row36653Orientation.signs 3 0x53a860526520))).map Grid.toRows)
private def box36653_12_gram590_run0 : Option (Grid 11) := box36653_12_gram590_run0Rows.map Grid.ofRows
private theorem box36653_12_gram590_run0_eq : (box36653_12_gram588_right.bind (run row36653Orientation.signs 3 0x53a860526520)) = box36653_12_gram590_run0 := by decide +kernel

private theorem box36653_12_gram590_run : box36653_12_gram588_right.bind (run row36653Orientation.signs 3 0x53a860526520) = box36653_12_gram590_run0 :=
  box36653_12_gram590_run0_eq

private def box36653_12_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram590_run0 0 0 0 5 (187378836967208) false).map Grid.toRows)
private def box36653_12_gram590_left : Option (Grid 11) := box36653_12_gram590_leftRows.map Grid.ofRows
private theorem box36653_12_gram590_left_eq : splitChild? row36653Orientation.signs box36653_12_gram590_run0 0 0 0 5 (187378836967208) false = box36653_12_gram590_left := by decide +kernel

private def box36653_12_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram590_run0 0 0 0 5 (187378836967208) true).map Grid.toRows)
private def box36653_12_gram590_right : Option (Grid 11) := box36653_12_gram590_rightRows.map Grid.ofRows
private theorem box36653_12_gram590_right_eq : splitChild? row36653Orientation.signs box36653_12_gram590_run0 0 0 0 5 (187378836967208) true = box36653_12_gram590_right := by decide +kernel

private def box36653_12_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram590_left.bind (run row36653Orientation.signs 8 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260652053206120651053a8a354406361436052326140516531543143806520312053a8a3546143605261324051643154314380326053a86184a3544051643154314380813065205320612031203210618460524051543131808150215065205310))).map Grid.toRows)
private def box36653_12_gram591_run0 : Option (Grid 11) := box36653_12_gram591_run0Rows.map Grid.ofRows
private theorem box36653_12_gram591_run0_eq : (box36653_12_gram590_left.bind (run row36653Orientation.signs 8 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260652053206120651053a8a354406361436052326140516531543143806520312053a8a3546143605261324051643154314380326053a86184a3544051643154314380813065205320612031203210618460524051543131808150215065205310)) = box36653_12_gram591_run0 := by decide +kernel

private def box36653_12_gram591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram591_run0.bind (run row36653Orientation.signs 8 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260652053206120651053a8a354406361436052326140516531543143806520312053a8a3546143605261324051643154314380326053a86184a35440516431543143808130652053206120312032106184))).map Grid.toRows)
private def box36653_12_gram591_run8 : Option (Grid 11) := box36653_12_gram591_run8Rows.map Grid.ofRows
private theorem box36653_12_gram591_run8_eq : (box36653_12_gram591_run0.bind (run row36653Orientation.signs 8 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260652053206120651053a8a354406361436052326140516531543143806520312053a8a3546143605261324051643154314380326053a86184a35440516431543143808130652053206120312032106184)) = box36653_12_gram591_run8 := by decide +kernel

private def box36653_12_gram591_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram591_run8.bind (run row36653Orientation.signs 8 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260652053206120651053a8a354406361436052326140516531543143806520312053a8a3546143605261324051643154314380326053a86184a354405164315431))).map Grid.toRows)
private def box36653_12_gram591_run16 : Option (Grid 11) := box36653_12_gram591_run16Rows.map Grid.ofRows
private theorem box36653_12_gram591_run16_eq : (box36653_12_gram591_run8.bind (run row36653Orientation.signs 8 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260652053206120651053a8a354406361436052326140516531543143806520312053a8a3546143605261324051643154314380326053a86184a354405164315431)) = box36653_12_gram591_run16 := by decide +kernel

private def box36653_12_gram591_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram591_run16.bind (run row36653Orientation.signs 8 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260652053206120651053a8a354406361436052326140516531543143806520312053a8a354614360526132405164315431))).map Grid.toRows)
private def box36653_12_gram591_run24 : Option (Grid 11) := box36653_12_gram591_run24Rows.map Grid.ofRows
private theorem box36653_12_gram591_run24_eq : (box36653_12_gram591_run16.bind (run row36653Orientation.signs 8 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260652053206120651053a8a354406361436052326140516531543143806520312053a8a354614360526132405164315431)) = box36653_12_gram591_run24 := by decide +kernel

private def box36653_12_gram591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram591_run24.bind (run row36653Orientation.signs 8 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260652053206120651053a8a3544063614360523261405165315431438065203120))).map Grid.toRows)
private def box36653_12_gram591_run32 : Option (Grid 11) := box36653_12_gram591_run32Rows.map Grid.ofRows
private theorem box36653_12_gram591_run32_eq : (box36653_12_gram591_run24.bind (run row36653Orientation.signs 8 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260652053206120651053a8a3544063614360523261405165315431438065203120)) = box36653_12_gram591_run32 := by decide +kernel

private def box36653_12_gram591_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram591_run32.bind (run row36653Orientation.signs 8 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260652053206120651053a8a35440636143))).map Grid.toRows)
private def box36653_12_gram591_run40 : Option (Grid 11) := box36653_12_gram591_run40Rows.map Grid.ofRows
private theorem box36653_12_gram591_run40_eq : (box36653_12_gram591_run32.bind (run row36653Orientation.signs 8 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260652053206120651053a8a35440636143)) = box36653_12_gram591_run40 := by decide +kernel

private def box36653_12_gram591_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram591_run40.bind (run row36653Orientation.signs 8 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260))).map Grid.toRows)
private def box36653_12_gram591_run48 : Option (Grid 11) := box36653_12_gram591_run48Rows.map Grid.ofRows
private theorem box36653_12_gram591_run48_eq : (box36653_12_gram591_run40.bind (run row36653Orientation.signs 8 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260)) = box36653_12_gram591_run48 := by decide +kernel

private def box36653_12_gram591_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram591_run48.bind (run row36653Orientation.signs 8 0x86545463645365435431438031606520532053a8a3544063))).map Grid.toRows)
private def box36653_12_gram591_run56 : Option (Grid 11) := box36653_12_gram591_run56Rows.map Grid.ofRows
private theorem box36653_12_gram591_run56_eq : (box36653_12_gram591_run48.bind (run row36653Orientation.signs 8 0x86545463645365435431438031606520532053a8a3544063)) = box36653_12_gram591_run56 := by decide +kernel

private def box36653_12_gram591_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram591_run56.bind (run row36653Orientation.signs 4 0x8654546364536543))).map Grid.toRows)
private def box36653_12_gram591_run64 : Option (Grid 11) := box36653_12_gram591_run64Rows.map Grid.ofRows
private theorem box36653_12_gram591_run64_eq : (box36653_12_gram591_run56.bind (run row36653Orientation.signs 4 0x8654546364536543)) = box36653_12_gram591_run64 := by decide +kernel

private theorem box36653_12_gram591_run : box36653_12_gram590_left.bind (run row36653Orientation.signs 68 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260652053206120651053a8a354406361436052326140516531543143806520312053a8a3546143605261324051643154314380326053a86184a3544051643154314380813065205320612031203210618460524051543131808150215065205310) = box36653_12_gram591_run64 :=
  run_from_eq row36653Orientation.signs 8 60 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260652053206120651053a8a354406361436052326140516531543143806520312053a8a3546143605261324051643154314380326053a86184a3544051643154314380813065205320612031203210618460524051543131808150215065205310 box36653_12_gram591_run0_eq (run_from_eq row36653Orientation.signs 8 52 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260652053206120651053a8a354406361436052326140516531543143806520312053a8a3546143605261324051643154314380326053a86184a35440516431543143808130652053206120312032106184 box36653_12_gram591_run8_eq (run_from_eq row36653Orientation.signs 8 44 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260652053206120651053a8a354406361436052326140516531543143806520312053a8a3546143605261324051643154314380326053a86184a354405164315431 box36653_12_gram591_run16_eq (run_from_eq row36653Orientation.signs 8 36 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260652053206120651053a8a354406361436052326140516531543143806520312053a8a354614360526132405164315431 box36653_12_gram591_run24_eq (run_from_eq row36653Orientation.signs 8 28 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260652053206120651053a8a3544063614360523261405165315431438065203120 box36653_12_gram591_run32_eq (run_from_eq row36653Orientation.signs 8 20 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260652053206120651053a8a35440636143 box36653_12_gram591_run40_eq (run_from_eq row36653Orientation.signs 8 12 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260 box36653_12_gram591_run48_eq (run_from_eq row36653Orientation.signs 8 4 0x86545463645365435431438031606520532053a8a3544063 box36653_12_gram591_run56_eq (box36653_12_gram591_run64_eq))))))))

def box36653_12_gram591 : Tree 11 := .close 68 0x86545463645365435431438031606520532053a8a354406361436052326140516431543143803260652053206120651053a8a354406361436052326140516531543143806520312053a8a3546143605261324051643154314380326053a86184a3544051643154314380813065205320612031203210618460524051543131808150215065205310
private theorem box36653_12_gram591_checked : box36653_12_gram591.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram590_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram591_run (by decide +kernel)

private def box36653_12_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram590_right.bind (run row36653Orientation.signs 8 0x546065406520541040866485406360524051543143806520651053a86184a354605240516431543143808130652053206120312032104085618460524051658031808150215065205410))).map Grid.toRows)
private def box36653_12_gram592_run0 : Option (Grid 11) := box36653_12_gram592_run0Rows.map Grid.ofRows
private theorem box36653_12_gram592_run0_eq : (box36653_12_gram590_right.bind (run row36653Orientation.signs 8 0x546065406520541040866485406360524051543143806520651053a86184a354605240516431543143808130652053206120312032104085618460524051658031808150215065205410)) = box36653_12_gram592_run0 := by decide +kernel

private def box36653_12_gram592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram592_run0.bind (run row36653Orientation.signs 8 0x546065406520541040866485406360524051543143806520651053a86184a3546052405164315431438081306520532061203120321040856184))).map Grid.toRows)
private def box36653_12_gram592_run8 : Option (Grid 11) := box36653_12_gram592_run8Rows.map Grid.ofRows
private theorem box36653_12_gram592_run8_eq : (box36653_12_gram592_run0.bind (run row36653Orientation.signs 8 0x546065406520541040866485406360524051543143806520651053a86184a3546052405164315431438081306520532061203120321040856184)) = box36653_12_gram592_run8 := by decide +kernel

private def box36653_12_gram592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram592_run8.bind (run row36653Orientation.signs 8 0x546065406520541040866485406360524051543143806520651053a86184a35460524051643154314380))).map Grid.toRows)
private def box36653_12_gram592_run16 : Option (Grid 11) := box36653_12_gram592_run16Rows.map Grid.ofRows
private theorem box36653_12_gram592_run16_eq : (box36653_12_gram592_run8.bind (run row36653Orientation.signs 8 0x546065406520541040866485406360524051543143806520651053a86184a35460524051643154314380)) = box36653_12_gram592_run16 := by decide +kernel

private def box36653_12_gram592_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram592_run16.bind (run row36653Orientation.signs 8 0x5460654065205410408664854063605240515431438065206510))).map Grid.toRows)
private def box36653_12_gram592_run24 : Option (Grid 11) := box36653_12_gram592_run24Rows.map Grid.ofRows
private theorem box36653_12_gram592_run24_eq : (box36653_12_gram592_run16.bind (run row36653Orientation.signs 8 0x5460654065205410408664854063605240515431438065206510)) = box36653_12_gram592_run24 := by decide +kernel

private def box36653_12_gram592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram592_run24.bind (run row36653Orientation.signs 5 0x54606540652054104086))).map Grid.toRows)
private def box36653_12_gram592_run32 : Option (Grid 11) := box36653_12_gram592_run32Rows.map Grid.ofRows
private theorem box36653_12_gram592_run32_eq : (box36653_12_gram592_run24.bind (run row36653Orientation.signs 5 0x54606540652054104086)) = box36653_12_gram592_run32 := by decide +kernel

private theorem box36653_12_gram592_run : box36653_12_gram590_right.bind (run row36653Orientation.signs 37 0x546065406520541040866485406360524051543143806520651053a86184a354605240516431543143808130652053206120312032104085618460524051658031808150215065205410) = box36653_12_gram592_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x546065406520541040866485406360524051543143806520651053a86184a354605240516431543143808130652053206120312032104085618460524051658031808150215065205410 box36653_12_gram592_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x546065406520541040866485406360524051543143806520651053a86184a3546052405164315431438081306520532061203120321040856184 box36653_12_gram592_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x546065406520541040866485406360524051543143806520651053a86184a35460524051643154314380 box36653_12_gram592_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x5460654065205410408664854063605240515431438065206510 box36653_12_gram592_run24_eq (box36653_12_gram592_run32_eq))))

def box36653_12_gram592 : Tree 11 := .close 37 0x546065406520541040866485406360524051543143806520651053a86184a354605240516431543143808130652053206120312032104085618460524051658031808150215065205410
private theorem box36653_12_gram592_checked : box36653_12_gram592.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram590_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram592_run (by decide +kernel)

def box36653_12_gram590 : Tree 11 := .split 3 0x53a860526520 0 5 (187378836967208) box36653_12_gram591 box36653_12_gram592
private theorem box36653_12_gram590_checked : box36653_12_gram590.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram588_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram590_run box36653_12_gram590_left_eq box36653_12_gram590_right_eq box36653_12_gram591_checked box36653_12_gram592_checked

def box36653_12_gram588 : Tree 11 := .split 9 0x605281303120a38464834380326040836580 5 8 (-75534551577466) box36653_12_gram589 box36653_12_gram590
private theorem box36653_12_gram588_checked : box36653_12_gram588.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram574_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram588_run box36653_12_gram588_left_eq box36653_12_gram588_right_eq box36653_12_gram589_checked box36653_12_gram590_checked

def box36653_12_gram574 : Tree 11 := .split 1 0x2150 0 8 (125243122861795) box36653_12_gram575 box36653_12_gram588
private theorem box36653_12_gram574_checked : box36653_12_gram574.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram548_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram574_run box36653_12_gram574_left_eq box36653_12_gram574_right_eq box36653_12_gram575_checked box36653_12_gram588_checked

def box36653_12_gram548 : Tree 11 := .split 0 0x0 0 5 (174951694146125) box36653_12_gram549 box36653_12_gram574
theorem box36653_12_gram548_checked : box36653_12_gram548.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram547_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram548_run box36653_12_gram548_left_eq box36653_12_gram548_right_eq box36653_12_gram549_checked box36653_12_gram574_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
