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
private theorem box36653_12_gram280_run : box36653_12_gram254_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram254_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram254_right

private def box36653_12_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram254_right 0 0 0 8 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram280_left : Option (Grid 11) := box36653_12_gram280_leftRows.map Grid.ofRows
private theorem box36653_12_gram280_left_eq : splitChild? row36653Orientation.signs box36653_12_gram254_right 0 0 0 8 (75534551577465) false = box36653_12_gram280_left := by decide +kernel

private def box36653_12_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram254_right 0 0 0 8 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram280_right : Option (Grid 11) := box36653_12_gram280_rightRows.map Grid.ofRows
private theorem box36653_12_gram280_right_eq : splitChild? row36653Orientation.signs box36653_12_gram254_right 0 0 0 8 (75534551577465) true = box36653_12_gram280_right := by decide +kernel

private theorem box36653_12_gram281_run : box36653_12_gram280_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram280_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram280_left

private def box36653_12_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram280_left 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram281_left : Option (Grid 11) := box36653_12_gram281_leftRows.map Grid.ofRows
private theorem box36653_12_gram281_left_eq : splitChild? row36653Orientation.signs box36653_12_gram280_left 0 0 5 8 (-125243122861796) false = box36653_12_gram281_left := by decide +kernel

private def box36653_12_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram280_left 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram281_right : Option (Grid 11) := box36653_12_gram281_rightRows.map Grid.ofRows
private theorem box36653_12_gram281_right_eq : splitChild? row36653Orientation.signs box36653_12_gram280_left 0 0 5 8 (-125243122861796) true = box36653_12_gram281_right := by decide +kernel

private def box36653_12_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram281_left.bind (run row36653Orientation.signs 5 0x60524051548065a84085))).map Grid.toRows)
private def box36653_12_gram282_run0 : Option (Grid 11) := box36653_12_gram282_run0Rows.map Grid.ofRows
private theorem box36653_12_gram282_run0_eq : (box36653_12_gram281_left.bind (run row36653Orientation.signs 5 0x60524051548065a84085)) = box36653_12_gram282_run0 := by decide +kernel

private theorem box36653_12_gram282_run : box36653_12_gram281_left.bind (run row36653Orientation.signs 5 0x60524051548065a84085) = box36653_12_gram282_run0 :=
  box36653_12_gram282_run0_eq

private def box36653_12_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram282_run0 0 0 0 5 (187378836967208) false).map Grid.toRows)
private def box36653_12_gram282_left : Option (Grid 11) := box36653_12_gram282_leftRows.map Grid.ofRows
private theorem box36653_12_gram282_left_eq : splitChild? row36653Orientation.signs box36653_12_gram282_run0 0 0 0 5 (187378836967208) false = box36653_12_gram282_left := by decide +kernel

private def box36653_12_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram282_run0 0 0 0 5 (187378836967208) true).map Grid.toRows)
private def box36653_12_gram282_right : Option (Grid 11) := box36653_12_gram282_rightRows.map Grid.ofRows
private theorem box36653_12_gram282_right_eq : splitChild? row36653Orientation.signs box36653_12_gram282_run0 0 0 0 5 (187378836967208) true = box36653_12_gram282_right := by decide +kernel

private def box36653_12_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram282_left.bind (run row36653Orientation.signs 8 0x4051548065205320612064a8a685605265203210618460523180815021506520))).map Grid.toRows)
private def box36653_12_gram283_run0 : Option (Grid 11) := box36653_12_gram283_run0Rows.map Grid.ofRows
private theorem box36653_12_gram283_run0_eq : (box36653_12_gram282_left.bind (run row36653Orientation.signs 8 0x4051548065205320612064a8a685605265203210618460523180815021506520)) = box36653_12_gram283_run0 := by decide +kernel

private def box36653_12_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram283_run0.bind (run row36653Orientation.signs 8 0x4051548065205320612064a8a6856052))).map Grid.toRows)
private def box36653_12_gram283_run8 : Option (Grid 11) := box36653_12_gram283_run8Rows.map Grid.ofRows
private theorem box36653_12_gram283_run8_eq : (box36653_12_gram283_run0.bind (run row36653Orientation.signs 8 0x4051548065205320612064a8a6856052)) = box36653_12_gram283_run8 := by decide +kernel

private theorem box36653_12_gram283_run : box36653_12_gram282_left.bind (run row36653Orientation.signs 16 0x4051548065205320612064a8a685605265203210618460523180815021506520) = box36653_12_gram283_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x4051548065205320612064a8a685605265203210618460523180815021506520 box36653_12_gram283_run0_eq (box36653_12_gram283_run8_eq)

private def box36653_12_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram283_run8 0 0 0 8 (63107408756382) false).map Grid.toRows)
private def box36653_12_gram283_left : Option (Grid 11) := box36653_12_gram283_leftRows.map Grid.ofRows
private theorem box36653_12_gram283_left_eq : splitChild? row36653Orientation.signs box36653_12_gram283_run8 0 0 0 8 (63107408756382) false = box36653_12_gram283_left := by decide +kernel

private def box36653_12_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram283_run8 0 0 0 8 (63107408756382) true).map Grid.toRows)
private def box36653_12_gram283_right : Option (Grid 11) := box36653_12_gram283_rightRows.map Grid.ofRows
private theorem box36653_12_gram283_right_eq : splitChild? row36653Orientation.signs box36653_12_gram283_run8 0 0 0 8 (63107408756382) true = box36653_12_gram283_right := by decide +kernel

private def box36653_12_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram283_left.bind (run row36653Orientation.signs 8 0x421042a64086a6856084a254654360524051438065205410421042864086608464a0a680a054a083a051a142405142104286a285a3646431548053804380318082508150))).map Grid.toRows)
private def box36653_12_gram284_run0 : Option (Grid 11) := box36653_12_gram284_run0Rows.map Grid.ofRows
private theorem box36653_12_gram284_run0_eq : (box36653_12_gram283_left.bind (run row36653Orientation.signs 8 0x421042a64086a6856084a254654360524051438065205410421042864086608464a0a680a054a083a051a142405142104286a285a3646431548053804380318082508150)) = box36653_12_gram284_run0 := by decide +kernel

private def box36653_12_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram284_run0.bind (run row36653Orientation.signs 8 0x421042a64086a6856084a254654360524051438065205410421042864086608464a0a680a054a083a051a142405142104286a285))).map Grid.toRows)
private def box36653_12_gram284_run8 : Option (Grid 11) := box36653_12_gram284_run8Rows.map Grid.ofRows
private theorem box36653_12_gram284_run8_eq : (box36653_12_gram284_run0.bind (run row36653Orientation.signs 8 0x421042a64086a6856084a254654360524051438065205410421042864086608464a0a680a054a083a051a142405142104286a285)) = box36653_12_gram284_run8 := by decide +kernel

private def box36653_12_gram284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram284_run8.bind (run row36653Orientation.signs 8 0x421042a64086a6856084a254654360524051438065205410421042864086608464a0a680))).map Grid.toRows)
private def box36653_12_gram284_run16 : Option (Grid 11) := box36653_12_gram284_run16Rows.map Grid.ofRows
private theorem box36653_12_gram284_run16_eq : (box36653_12_gram284_run8.bind (run row36653Orientation.signs 8 0x421042a64086a6856084a254654360524051438065205410421042864086608464a0a680)) = box36653_12_gram284_run16 := by decide +kernel

private def box36653_12_gram284_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram284_run16.bind (run row36653Orientation.signs 8 0x421042a64086a6856084a2546543605240514380))).map Grid.toRows)
private def box36653_12_gram284_run24 : Option (Grid 11) := box36653_12_gram284_run24Rows.map Grid.ofRows
private theorem box36653_12_gram284_run24_eq : (box36653_12_gram284_run16.bind (run row36653Orientation.signs 8 0x421042a64086a6856084a2546543605240514380)) = box36653_12_gram284_run24 := by decide +kernel

private def box36653_12_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram284_run24.bind (run row36653Orientation.signs 2 0x421042a6))).map Grid.toRows)
private def box36653_12_gram284_run32 : Option (Grid 11) := box36653_12_gram284_run32Rows.map Grid.ofRows
private theorem box36653_12_gram284_run32_eq : (box36653_12_gram284_run24.bind (run row36653Orientation.signs 2 0x421042a6)) = box36653_12_gram284_run32 := by decide +kernel

private theorem box36653_12_gram284_run : box36653_12_gram283_left.bind (run row36653Orientation.signs 34 0x421042a64086a6856084a254654360524051438065205410421042864086608464a0a680a054a083a051a142405142104286a285a3646431548053804380318082508150) = box36653_12_gram284_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x421042a64086a6856084a254654360524051438065205410421042864086608464a0a680a054a083a051a142405142104286a285a3646431548053804380318082508150 box36653_12_gram284_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x421042a64086a6856084a254654360524051438065205410421042864086608464a0a680a054a083a051a142405142104286a285 box36653_12_gram284_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x421042a64086a6856084a254654360524051438065205410421042864086608464a0a680 box36653_12_gram284_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x421042a64086a6856084a2546543605240514380 box36653_12_gram284_run24_eq (box36653_12_gram284_run32_eq))))

def box36653_12_gram284 : Tree 11 := .close 34 0x421042a64086a6856084a254654360524051438065205410421042864086608464a0a680a054a083a051a142405142104286a285a3646431548053804380318082508150
private theorem box36653_12_gram284_checked : box36653_12_gram284.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram283_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram284_run (by decide +kernel)

private def box36653_12_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram283_right.bind (run row36653Orientation.signs 8 0x60846052405165316480318081406520541053a8408640856184a354605240516431658054805380438031808150))).map Grid.toRows)
private def box36653_12_gram285_run0 : Option (Grid 11) := box36653_12_gram285_run0Rows.map Grid.ofRows
private theorem box36653_12_gram285_run0_eq : (box36653_12_gram283_right.bind (run row36653Orientation.signs 8 0x60846052405165316480318081406520541053a8408640856184a354605240516431658054805380438031808150)) = box36653_12_gram285_run0 := by decide +kernel

private def box36653_12_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram285_run0.bind (run row36653Orientation.signs 8 0x60846052405165316480318081406520541053a8408640856184a3546052))).map Grid.toRows)
private def box36653_12_gram285_run8 : Option (Grid 11) := box36653_12_gram285_run8Rows.map Grid.ofRows
private theorem box36653_12_gram285_run8_eq : (box36653_12_gram285_run0.bind (run row36653Orientation.signs 8 0x60846052405165316480318081406520541053a8408640856184a3546052)) = box36653_12_gram285_run8 := by decide +kernel

private def box36653_12_gram285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram285_run8.bind (run row36653Orientation.signs 7 0x6084605240516531648031808140))).map Grid.toRows)
private def box36653_12_gram285_run16 : Option (Grid 11) := box36653_12_gram285_run16Rows.map Grid.ofRows
private theorem box36653_12_gram285_run16_eq : (box36653_12_gram285_run8.bind (run row36653Orientation.signs 7 0x6084605240516531648031808140)) = box36653_12_gram285_run16 := by decide +kernel

private theorem box36653_12_gram285_run : box36653_12_gram283_right.bind (run row36653Orientation.signs 23 0x60846052405165316480318081406520541053a8408640856184a354605240516431658054805380438031808150) = box36653_12_gram285_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x60846052405165316480318081406520541053a8408640856184a354605240516431658054805380438031808150 box36653_12_gram285_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x60846052405165316480318081406520541053a8408640856184a3546052 box36653_12_gram285_run8_eq (box36653_12_gram285_run16_eq))

def box36653_12_gram285 : Tree 11 := .close 23 0x60846052405165316480318081406520541053a8408640856184a354605240516431658054805380438031808150
private theorem box36653_12_gram285_checked : box36653_12_gram285.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram283_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram285_run (by decide +kernel)

def box36653_12_gram283 : Tree 11 := .split 16 0x4051548065205320612064a8a685605265203210618460523180815021506520 0 8 (63107408756382) box36653_12_gram284 box36653_12_gram285
private theorem box36653_12_gram283_checked : box36653_12_gram283.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram282_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram283_run box36653_12_gram283_left_eq box36653_12_gram283_right_eq box36653_12_gram284_checked box36653_12_gram285_checked

private def box36653_12_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram282_right.bind (run row36653Orientation.signs 8 0x4086608460524051648065205410408664536052405154804380652053203210408560524051658054803180815021506520))).map Grid.toRows)
private def box36653_12_gram286_run0 : Option (Grid 11) := box36653_12_gram286_run0Rows.map Grid.ofRows
private theorem box36653_12_gram286_run0_eq : (box36653_12_gram282_right.bind (run row36653Orientation.signs 8 0x4086608460524051648065205410408664536052405154804380652053203210408560524051658054803180815021506520)) = box36653_12_gram286_run0 := by decide +kernel

private def box36653_12_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram286_run0.bind (run row36653Orientation.signs 8 0x40866084605240516480652054104086645360524051548043806520532032104085))).map Grid.toRows)
private def box36653_12_gram286_run8 : Option (Grid 11) := box36653_12_gram286_run8Rows.map Grid.ofRows
private theorem box36653_12_gram286_run8_eq : (box36653_12_gram286_run0.bind (run row36653Orientation.signs 8 0x40866084605240516480652054104086645360524051548043806520532032104085)) = box36653_12_gram286_run8 := by decide +kernel

private def box36653_12_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram286_run8.bind (run row36653Orientation.signs 8 0x408660846052405164806520541040866453))).map Grid.toRows)
private def box36653_12_gram286_run16 : Option (Grid 11) := box36653_12_gram286_run16Rows.map Grid.ofRows
private theorem box36653_12_gram286_run16_eq : (box36653_12_gram286_run8.bind (run row36653Orientation.signs 8 0x408660846052405164806520541040866453)) = box36653_12_gram286_run16 := by decide +kernel

private def box36653_12_gram286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram286_run16.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_12_gram286_run24 : Option (Grid 11) := box36653_12_gram286_run24Rows.map Grid.ofRows
private theorem box36653_12_gram286_run24_eq : (box36653_12_gram286_run16.bind (run row36653Orientation.signs 1 0x4086)) = box36653_12_gram286_run24 := by decide +kernel

private theorem box36653_12_gram286_run : box36653_12_gram282_right.bind (run row36653Orientation.signs 25 0x4086608460524051648065205410408664536052405154804380652053203210408560524051658054803180815021506520) = box36653_12_gram286_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x4086608460524051648065205410408664536052405154804380652053203210408560524051658054803180815021506520 box36653_12_gram286_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x40866084605240516480652054104086645360524051548043806520532032104085 box36653_12_gram286_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x408660846052405164806520541040866453 box36653_12_gram286_run16_eq (box36653_12_gram286_run24_eq)))

def box36653_12_gram286 : Tree 11 := .close 25 0x4086608460524051648065205410408664536052405154804380652053203210408560524051658054803180815021506520
private theorem box36653_12_gram286_checked : box36653_12_gram286.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram282_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram286_run (by decide +kernel)

def box36653_12_gram282 : Tree 11 := .split 5 0x60524051548065a84085 0 5 (187378836967208) box36653_12_gram283 box36653_12_gram286
private theorem box36653_12_gram282_checked : box36653_12_gram282.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram281_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram282_run box36653_12_gram282_left_eq box36653_12_gram282_right_eq box36653_12_gram283_checked box36653_12_gram286_checked

private theorem box36653_12_gram287_run : box36653_12_gram281_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram281_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram281_right

private def box36653_12_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram281_right 0 0 0 5 (187378836967208) false).map Grid.toRows)
private def box36653_12_gram287_left : Option (Grid 11) := box36653_12_gram287_leftRows.map Grid.ofRows
private theorem box36653_12_gram287_left_eq : splitChild? row36653Orientation.signs box36653_12_gram281_right 0 0 0 5 (187378836967208) false = box36653_12_gram287_left := by decide +kernel

private def box36653_12_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram281_right 0 0 0 5 (187378836967208) true).map Grid.toRows)
private def box36653_12_gram287_right : Option (Grid 11) := box36653_12_gram287_rightRows.map Grid.ofRows
private theorem box36653_12_gram287_right_eq : splitChild? row36653Orientation.signs box36653_12_gram281_right 0 0 0 5 (187378836967208) true = box36653_12_gram287_right := by decide +kernel

private def box36653_12_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram287_left.bind (run row36653Orientation.signs 4 0x5310318081502150))).map Grid.toRows)
private def box36653_12_gram288_run0 : Option (Grid 11) := box36653_12_gram288_run0Rows.map Grid.ofRows
private theorem box36653_12_gram288_run0_eq : (box36653_12_gram287_left.bind (run row36653Orientation.signs 4 0x5310318081502150)) = box36653_12_gram288_run0 := by decide +kernel

private theorem box36653_12_gram288_run : box36653_12_gram287_left.bind (run row36653Orientation.signs 4 0x5310318081502150) = box36653_12_gram288_run0 :=
  box36653_12_gram288_run0_eq

private def box36653_12_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram288_run0 0 0 0 8 (63107408756382) false).map Grid.toRows)
private def box36653_12_gram288_left : Option (Grid 11) := box36653_12_gram288_leftRows.map Grid.ofRows
private theorem box36653_12_gram288_left_eq : splitChild? row36653Orientation.signs box36653_12_gram288_run0 0 0 0 8 (63107408756382) false = box36653_12_gram288_left := by decide +kernel

private def box36653_12_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram288_run0 0 0 0 8 (63107408756382) true).map Grid.toRows)
private def box36653_12_gram288_right : Option (Grid 11) := box36653_12_gram288_rightRows.map Grid.ofRows
private theorem box36653_12_gram288_right_eq : splitChild? row36653Orientation.signs box36653_12_gram288_run0 0 0 0 8 (63107408756382) true = box36653_12_gram288_right := by decide +kernel

private def box36653_12_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram288_left.bind (run row36653Orientation.signs 8 0x108381623162613232616120312061846032326164316120618464536032548043803210658240815380318082508150))).map Grid.toRows)
private def box36653_12_gram289_run0 : Option (Grid 11) := box36653_12_gram289_run0Rows.map Grid.ofRows
private theorem box36653_12_gram289_run0_eq : (box36653_12_gram288_left.bind (run row36653Orientation.signs 8 0x108381623162613232616120312061846032326164316120618464536032548043803210658240815380318082508150)) = box36653_12_gram289_run0 := by decide +kernel

private def box36653_12_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram289_run0.bind (run row36653Orientation.signs 8 0x1083816231626132326161203120618460323261643161206184645360325480))).map Grid.toRows)
private def box36653_12_gram289_run8 : Option (Grid 11) := box36653_12_gram289_run8Rows.map Grid.ofRows
private theorem box36653_12_gram289_run8_eq : (box36653_12_gram289_run0.bind (run row36653Orientation.signs 8 0x1083816231626132326161203120618460323261643161206184645360325480)) = box36653_12_gram289_run8 := by decide +kernel

private def box36653_12_gram289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram289_run8.bind (run row36653Orientation.signs 8 0x10838162316261323261612031206184))).map Grid.toRows)
private def box36653_12_gram289_run16 : Option (Grid 11) := box36653_12_gram289_run16Rows.map Grid.ofRows
private theorem box36653_12_gram289_run16_eq : (box36653_12_gram289_run8.bind (run row36653Orientation.signs 8 0x10838162316261323261612031206184)) = box36653_12_gram289_run16 := by decide +kernel

private theorem box36653_12_gram289_run : box36653_12_gram288_left.bind (run row36653Orientation.signs 24 0x108381623162613232616120312061846032326164316120618464536032548043803210658240815380318082508150) = box36653_12_gram289_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x108381623162613232616120312061846032326164316120618464536032548043803210658240815380318082508150 box36653_12_gram289_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x1083816231626132326161203120618460323261643161206184645360325480 box36653_12_gram289_run8_eq (box36653_12_gram289_run16_eq))

def box36653_12_gram289 : Tree 11 := .close 24 0x108381623162613232616120312061846032326164316120618464536032548043803210658240815380318082508150
private theorem box36653_12_gram289_checked : box36653_12_gram289.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram288_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram289_run (by decide +kernel)

private def box36653_12_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram288_right.bind (run row36653Orientation.signs 7 0x5480438061206032531032103180))).map Grid.toRows)
private def box36653_12_gram290_run0 : Option (Grid 11) := box36653_12_gram290_run0Rows.map Grid.ofRows
private theorem box36653_12_gram290_run0_eq : (box36653_12_gram288_right.bind (run row36653Orientation.signs 7 0x5480438061206032531032103180)) = box36653_12_gram290_run0 := by decide +kernel

private theorem box36653_12_gram290_run : box36653_12_gram288_right.bind (run row36653Orientation.signs 7 0x5480438061206032531032103180) = box36653_12_gram290_run0 :=
  box36653_12_gram290_run0_eq

private def box36653_12_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram290_run0 0 0 5 8 (-112815980040714) false).map Grid.toRows)
private def box36653_12_gram290_left : Option (Grid 11) := box36653_12_gram290_leftRows.map Grid.ofRows
private theorem box36653_12_gram290_left_eq : splitChild? row36653Orientation.signs box36653_12_gram290_run0 0 0 5 8 (-112815980040714) false = box36653_12_gram290_left := by decide +kernel

private def box36653_12_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram290_run0 0 0 5 8 (-112815980040714) true).map Grid.toRows)
private def box36653_12_gram290_right : Option (Grid 11) := box36653_12_gram290_rightRows.map Grid.ofRows
private theorem box36653_12_gram290_right_eq : splitChild? row36653Orientation.signs box36653_12_gram290_run0 0 0 5 8 (-112815980040714) true = box36653_12_gram290_right := by decide +kernel

private def box36653_12_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram290_left.bind (run row36653Orientation.signs 8 0x10838162316261323261618464536153658254805380318082508150))).map Grid.toRows)
private def box36653_12_gram291_run0 : Option (Grid 11) := box36653_12_gram291_run0Rows.map Grid.ofRows
private theorem box36653_12_gram291_run0_eq : (box36653_12_gram290_left.bind (run row36653Orientation.signs 8 0x10838162316261323261618464536153658254805380318082508150)) = box36653_12_gram291_run0 := by decide +kernel

private def box36653_12_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram291_run0.bind (run row36653Orientation.signs 6 0x108381623162613232616184))).map Grid.toRows)
private def box36653_12_gram291_run8 : Option (Grid 11) := box36653_12_gram291_run8Rows.map Grid.ofRows
private theorem box36653_12_gram291_run8_eq : (box36653_12_gram291_run0.bind (run row36653Orientation.signs 6 0x108381623162613232616184)) = box36653_12_gram291_run8 := by decide +kernel

private theorem box36653_12_gram291_run : box36653_12_gram290_left.bind (run row36653Orientation.signs 14 0x10838162316261323261618464536153658254805380318082508150) = box36653_12_gram291_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x10838162316261323261618464536153658254805380318082508150 box36653_12_gram291_run0_eq (box36653_12_gram291_run8_eq)

def box36653_12_gram291 : Tree 11 := .close 14 0x10838162316261323261618464536153658254805380318082508150
private theorem box36653_12_gram291_checked : box36653_12_gram291.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram290_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram291_run (by decide +kernel)

private def box36653_12_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram290_right.bind (run row36653Orientation.signs 8 0x603232616051653161846453615365825380318082508150))).map Grid.toRows)
private def box36653_12_gram292_run0 : Option (Grid 11) := box36653_12_gram292_run0Rows.map Grid.ofRows
private theorem box36653_12_gram292_run0_eq : (box36653_12_gram290_right.bind (run row36653Orientation.signs 8 0x603232616051653161846453615365825380318082508150)) = box36653_12_gram292_run0 := by decide +kernel

private def box36653_12_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram292_run0.bind (run row36653Orientation.signs 4 0x6032326160516531))).map Grid.toRows)
private def box36653_12_gram292_run8 : Option (Grid 11) := box36653_12_gram292_run8Rows.map Grid.ofRows
private theorem box36653_12_gram292_run8_eq : (box36653_12_gram292_run0.bind (run row36653Orientation.signs 4 0x6032326160516531)) = box36653_12_gram292_run8 := by decide +kernel

private theorem box36653_12_gram292_run : box36653_12_gram290_right.bind (run row36653Orientation.signs 12 0x603232616051653161846453615365825380318082508150) = box36653_12_gram292_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x603232616051653161846453615365825380318082508150 box36653_12_gram292_run0_eq (box36653_12_gram292_run8_eq)

def box36653_12_gram292 : Tree 11 := .close 12 0x603232616051653161846453615365825380318082508150
private theorem box36653_12_gram292_checked : box36653_12_gram292.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram290_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram292_run (by decide +kernel)

def box36653_12_gram290 : Tree 11 := .split 7 0x5480438061206032531032103180 5 8 (-112815980040714) box36653_12_gram291 box36653_12_gram292
private theorem box36653_12_gram290_checked : box36653_12_gram290.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram288_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram290_run box36653_12_gram290_left_eq box36653_12_gram290_right_eq box36653_12_gram291_checked box36653_12_gram292_checked

def box36653_12_gram288 : Tree 11 := .split 4 0x5310318081502150 0 8 (63107408756382) box36653_12_gram289 box36653_12_gram290
private theorem box36653_12_gram288_checked : box36653_12_gram288.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram287_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram288_run box36653_12_gram288_left_eq box36653_12_gram288_right_eq box36653_12_gram289_checked box36653_12_gram290_checked

private def box36653_12_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram287_right.bind (run row36653Orientation.signs 8 0x425165206032405132105480318081502150))).map Grid.toRows)
private def box36653_12_gram293_run0 : Option (Grid 11) := box36653_12_gram293_run0Rows.map Grid.ofRows
private theorem box36653_12_gram293_run0_eq : (box36653_12_gram287_right.bind (run row36653Orientation.signs 8 0x425165206032405132105480318081502150)) = box36653_12_gram293_run0 := by decide +kernel

private def box36653_12_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram293_run0.bind (run row36653Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36653_12_gram293_run8 : Option (Grid 11) := box36653_12_gram293_run8Rows.map Grid.ofRows
private theorem box36653_12_gram293_run8_eq : (box36653_12_gram293_run0.bind (run row36653Orientation.signs 1 0x4251)) = box36653_12_gram293_run8 := by decide +kernel

private theorem box36653_12_gram293_run : box36653_12_gram287_right.bind (run row36653Orientation.signs 9 0x425165206032405132105480318081502150) = box36653_12_gram293_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x425165206032405132105480318081502150 box36653_12_gram293_run0_eq (box36653_12_gram293_run8_eq)

private def box36653_12_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram293_run8 0 0 0 8 (63107408756382) false).map Grid.toRows)
private def box36653_12_gram293_left : Option (Grid 11) := box36653_12_gram293_leftRows.map Grid.ofRows
private theorem box36653_12_gram293_left_eq : splitChild? row36653Orientation.signs box36653_12_gram293_run8 0 0 0 8 (63107408756382) false = box36653_12_gram293_left := by decide +kernel

private def box36653_12_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram293_run8 0 0 0 8 (63107408756382) true).map Grid.toRows)
private def box36653_12_gram293_right : Option (Grid 11) := box36653_12_gram293_rightRows.map Grid.ofRows
private theorem box36653_12_gram293_right_eq : splitChild? row36653Orientation.signs box36653_12_gram293_run8 0 0 0 8 (63107408756382) true = box36653_12_gram293_right := by decide +kernel

private def box36653_12_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram293_left.bind (run row36653Orientation.signs 5 0x43806120531031808150))).map Grid.toRows)
private def box36653_12_gram294_run0 : Option (Grid 11) := box36653_12_gram294_run0Rows.map Grid.ofRows
private theorem box36653_12_gram294_run0_eq : (box36653_12_gram293_left.bind (run row36653Orientation.signs 5 0x43806120531031808150)) = box36653_12_gram294_run0 := by decide +kernel

private theorem box36653_12_gram294_run : box36653_12_gram293_left.bind (run row36653Orientation.signs 5 0x43806120531031808150) = box36653_12_gram294_run0 :=
  box36653_12_gram294_run0_eq

private def box36653_12_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram294_run0 0 0 5 8 (-112815980040714) false).map Grid.toRows)
private def box36653_12_gram294_left : Option (Grid 11) := box36653_12_gram294_leftRows.map Grid.ofRows
private theorem box36653_12_gram294_left_eq : splitChild? row36653Orientation.signs box36653_12_gram294_run0 0 0 5 8 (-112815980040714) false = box36653_12_gram294_left := by decide +kernel

private def box36653_12_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram294_run0 0 0 5 8 (-112815980040714) true).map Grid.toRows)
private def box36653_12_gram294_right : Option (Grid 11) := box36653_12_gram294_rightRows.map Grid.ofRows
private theorem box36653_12_gram294_right_eq : splitChild? row36653Orientation.signs box36653_12_gram294_run0 0 0 5 8 (-112815980040714) true = box36653_12_gram294_right := by decide +kernel

private def box36653_12_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram294_left.bind (run row36653Orientation.signs 8 0x8410408664a28162615260524051653161204286a685a28561846453658260524251658054805380318082508150))).map Grid.toRows)
private def box36653_12_gram295_run0 : Option (Grid 11) := box36653_12_gram295_run0Rows.map Grid.ofRows
private theorem box36653_12_gram295_run0_eq : (box36653_12_gram294_left.bind (run row36653Orientation.signs 8 0x8410408664a28162615260524051653161204286a685a28561846453658260524251658054805380318082508150)) = box36653_12_gram295_run0 := by decide +kernel

private def box36653_12_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram295_run0.bind (run row36653Orientation.signs 8 0x8410408664a28162615260524051653161204286a685a285618464536582))).map Grid.toRows)
private def box36653_12_gram295_run8 : Option (Grid 11) := box36653_12_gram295_run8Rows.map Grid.ofRows
private theorem box36653_12_gram295_run8_eq : (box36653_12_gram295_run0.bind (run row36653Orientation.signs 8 0x8410408664a28162615260524051653161204286a685a285618464536582)) = box36653_12_gram295_run8 := by decide +kernel

private def box36653_12_gram295_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram295_run8.bind (run row36653Orientation.signs 7 0x8410408664a28162615260524051))).map Grid.toRows)
private def box36653_12_gram295_run16 : Option (Grid 11) := box36653_12_gram295_run16Rows.map Grid.ofRows
private theorem box36653_12_gram295_run16_eq : (box36653_12_gram295_run8.bind (run row36653Orientation.signs 7 0x8410408664a28162615260524051)) = box36653_12_gram295_run16 := by decide +kernel

private theorem box36653_12_gram295_run : box36653_12_gram294_left.bind (run row36653Orientation.signs 23 0x8410408664a28162615260524051653161204286a685a28561846453658260524251658054805380318082508150) = box36653_12_gram295_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x8410408664a28162615260524051653161204286a685a28561846453658260524251658054805380318082508150 box36653_12_gram295_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x8410408664a28162615260524051653161204286a685a285618464536582 box36653_12_gram295_run8_eq (box36653_12_gram295_run16_eq))

def box36653_12_gram295 : Tree 11 := .close 23 0x8410408664a28162615260524051653161204286a685a28561846453658260524251658054805380318082508150
private theorem box36653_12_gram295_checked : box36653_12_gram295.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram294_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram295_run (by decide +kernel)

private def box36653_12_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram294_right.bind (run row36653Orientation.signs 8 0x1063316261526052326165316184645365825380328082508150))).map Grid.toRows)
private def box36653_12_gram296_run0 : Option (Grid 11) := box36653_12_gram296_run0Rows.map Grid.ofRows
private theorem box36653_12_gram296_run0_eq : (box36653_12_gram294_right.bind (run row36653Orientation.signs 8 0x1063316261526052326165316184645365825380328082508150)) = box36653_12_gram296_run0 := by decide +kernel

private def box36653_12_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram296_run0.bind (run row36653Orientation.signs 5 0x10633162615260523261))).map Grid.toRows)
private def box36653_12_gram296_run8 : Option (Grid 11) := box36653_12_gram296_run8Rows.map Grid.ofRows
private theorem box36653_12_gram296_run8_eq : (box36653_12_gram296_run0.bind (run row36653Orientation.signs 5 0x10633162615260523261)) = box36653_12_gram296_run8 := by decide +kernel

private theorem box36653_12_gram296_run : box36653_12_gram294_right.bind (run row36653Orientation.signs 13 0x1063316261526052326165316184645365825380328082508150) = box36653_12_gram296_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x1063316261526052326165316184645365825380328082508150 box36653_12_gram296_run0_eq (box36653_12_gram296_run8_eq)

def box36653_12_gram296 : Tree 11 := .close 13 0x1063316261526052326165316184645365825380328082508150
private theorem box36653_12_gram296_checked : box36653_12_gram296.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram294_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram296_run (by decide +kernel)

def box36653_12_gram294 : Tree 11 := .split 5 0x43806120531031808150 5 8 (-112815980040714) box36653_12_gram295 box36653_12_gram296
private theorem box36653_12_gram294_checked : box36653_12_gram294.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram293_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram294_run box36653_12_gram294_left_eq box36653_12_gram294_right_eq box36653_12_gram295_checked box36653_12_gram296_checked

private def box36653_12_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram293_right.bind (run row36653Orientation.signs 8 0x504154204210428640864083605240516531643154314321326082306520532061204286618460523261653164314380823065205320612061846032326140516431548061206184603232614051643161206184603232616431618464315480438032606120618464536032405154804380531032104085405154805380318082508150))).map Grid.toRows)
private def box36653_12_gram297_run0 : Option (Grid 11) := box36653_12_gram297_run0Rows.map Grid.ofRows
private theorem box36653_12_gram297_run0_eq : (box36653_12_gram293_right.bind (run row36653Orientation.signs 8 0x504154204210428640864083605240516531643154314321326082306520532061204286618460523261653164314380823065205320612061846032326140516431548061206184603232614051643161206184603232616431618464315480438032606120618464536032405154804380531032104085405154805380318082508150)) = box36653_12_gram297_run0 := by decide +kernel

private def box36653_12_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram297_run0.bind (run row36653Orientation.signs 8 0x5041542042104286408640836052405165316431543143213260823065205320612042866184605232616531643143808230652053206120618460323261405164315480612061846032326140516431612061846032326164316184643154804380326061206184645360324051548043805310))).map Grid.toRows)
private def box36653_12_gram297_run8 : Option (Grid 11) := box36653_12_gram297_run8Rows.map Grid.ofRows
private theorem box36653_12_gram297_run8_eq : (box36653_12_gram297_run0.bind (run row36653Orientation.signs 8 0x5041542042104286408640836052405165316431543143213260823065205320612042866184605232616531643143808230652053206120618460323261405164315480612061846032326140516431612061846032326164316184643154804380326061206184645360324051548043805310)) = box36653_12_gram297_run8 := by decide +kernel

private def box36653_12_gram297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram297_run8.bind (run row36653Orientation.signs 8 0x50415420421042864086408360524051653164315431432132608230652053206120428661846052326165316431438082306520532061206184603232614051643154806120618460323261405164316120618460323261643161846431548043803260))).map Grid.toRows)
private def box36653_12_gram297_run16 : Option (Grid 11) := box36653_12_gram297_run16Rows.map Grid.ofRows
private theorem box36653_12_gram297_run16_eq : (box36653_12_gram297_run8.bind (run row36653Orientation.signs 8 0x50415420421042864086408360524051653164315431432132608230652053206120428661846052326165316431438082306520532061206184603232614051643154806120618460323261405164316120618460323261643161846431548043803260)) = box36653_12_gram297_run16 := by decide +kernel

private def box36653_12_gram297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram297_run16.bind (run row36653Orientation.signs 8 0x504154204210428640864083605240516531643154314321326082306520532061204286618460523261653164314380823065205320612061846032326140516431548061206184603232614051643161206184))).map Grid.toRows)
private def box36653_12_gram297_run24 : Option (Grid 11) := box36653_12_gram297_run24Rows.map Grid.ofRows
private theorem box36653_12_gram297_run24_eq : (box36653_12_gram297_run16.bind (run row36653Orientation.signs 8 0x504154204210428640864083605240516531643154314321326082306520532061204286618460523261653164314380823065205320612061846032326140516431548061206184603232614051643161206184)) = box36653_12_gram297_run24 := by decide +kernel

private def box36653_12_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram297_run24.bind (run row36653Orientation.signs 8 0x5041542042104286408640836052405165316431543143213260823065205320612042866184605232616531643143808230652053206120618460323261405164315480))).map Grid.toRows)
private def box36653_12_gram297_run32 : Option (Grid 11) := box36653_12_gram297_run32Rows.map Grid.ofRows
private theorem box36653_12_gram297_run32_eq : (box36653_12_gram297_run24.bind (run row36653Orientation.signs 8 0x5041542042104286408640836052405165316431543143213260823065205320612042866184605232616531643143808230652053206120618460323261405164315480)) = box36653_12_gram297_run32 := by decide +kernel

private def box36653_12_gram297_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram297_run32.bind (run row36653Orientation.signs 8 0x50415420421042864086408360524051653164315431432132608230652053206120428661846052326165316431438082306520))).map Grid.toRows)
private def box36653_12_gram297_run40 : Option (Grid 11) := box36653_12_gram297_run40Rows.map Grid.ofRows
private theorem box36653_12_gram297_run40_eq : (box36653_12_gram297_run32.bind (run row36653Orientation.signs 8 0x50415420421042864086408360524051653164315431432132608230652053206120428661846052326165316431438082306520)) = box36653_12_gram297_run40 := by decide +kernel

private def box36653_12_gram297_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram297_run40.bind (run row36653Orientation.signs 8 0x504154204210428640864083605240516531643154314321326082306520532061204286))).map Grid.toRows)
private def box36653_12_gram297_run48 : Option (Grid 11) := box36653_12_gram297_run48Rows.map Grid.ofRows
private theorem box36653_12_gram297_run48_eq : (box36653_12_gram297_run40.bind (run row36653Orientation.signs 8 0x504154204210428640864083605240516531643154314321326082306520532061204286)) = box36653_12_gram297_run48 := by decide +kernel

private def box36653_12_gram297_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram297_run48.bind (run row36653Orientation.signs 8 0x5041542042104286408640836052405165316431))).map Grid.toRows)
private def box36653_12_gram297_run56 : Option (Grid 11) := box36653_12_gram297_run56Rows.map Grid.ofRows
private theorem box36653_12_gram297_run56_eq : (box36653_12_gram297_run48.bind (run row36653Orientation.signs 8 0x5041542042104286408640836052405165316431)) = box36653_12_gram297_run56 := by decide +kernel

private def box36653_12_gram297_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram297_run56.bind (run row36653Orientation.signs 2 0x50415420))).map Grid.toRows)
private def box36653_12_gram297_run64 : Option (Grid 11) := box36653_12_gram297_run64Rows.map Grid.ofRows
private theorem box36653_12_gram297_run64_eq : (box36653_12_gram297_run56.bind (run row36653Orientation.signs 2 0x50415420)) = box36653_12_gram297_run64 := by decide +kernel

private theorem box36653_12_gram297_run : box36653_12_gram293_right.bind (run row36653Orientation.signs 66 0x504154204210428640864083605240516531643154314321326082306520532061204286618460523261653164314380823065205320612061846032326140516431548061206184603232614051643161206184603232616431618464315480438032606120618464536032405154804380531032104085405154805380318082508150) = box36653_12_gram297_run64 :=
  run_from_eq row36653Orientation.signs 8 58 0x504154204210428640864083605240516531643154314321326082306520532061204286618460523261653164314380823065205320612061846032326140516431548061206184603232614051643161206184603232616431618464315480438032606120618464536032405154804380531032104085405154805380318082508150 box36653_12_gram297_run0_eq (run_from_eq row36653Orientation.signs 8 50 0x5041542042104286408640836052405165316431543143213260823065205320612042866184605232616531643143808230652053206120618460323261405164315480612061846032326140516431612061846032326164316184643154804380326061206184645360324051548043805310 box36653_12_gram297_run8_eq (run_from_eq row36653Orientation.signs 8 42 0x50415420421042864086408360524051653164315431432132608230652053206120428661846052326165316431438082306520532061206184603232614051643154806120618460323261405164316120618460323261643161846431548043803260 box36653_12_gram297_run16_eq (run_from_eq row36653Orientation.signs 8 34 0x504154204210428640864083605240516531643154314321326082306520532061204286618460523261653164314380823065205320612061846032326140516431548061206184603232614051643161206184 box36653_12_gram297_run24_eq (run_from_eq row36653Orientation.signs 8 26 0x5041542042104286408640836052405165316431543143213260823065205320612042866184605232616531643143808230652053206120618460323261405164315480 box36653_12_gram297_run32_eq (run_from_eq row36653Orientation.signs 8 18 0x50415420421042864086408360524051653164315431432132608230652053206120428661846052326165316431438082306520 box36653_12_gram297_run40_eq (run_from_eq row36653Orientation.signs 8 10 0x504154204210428640864083605240516531643154314321326082306520532061204286 box36653_12_gram297_run48_eq (run_from_eq row36653Orientation.signs 8 2 0x5041542042104286408640836052405165316431 box36653_12_gram297_run56_eq (box36653_12_gram297_run64_eq))))))))

def box36653_12_gram297 : Tree 11 := .close 66 0x504154204210428640864083605240516531643154314321326082306520532061204286618460523261653164314380823065205320612061846032326140516431548061206184603232614051643161206184603232616431618464315480438032606120618464536032405154804380531032104085405154805380318082508150
private theorem box36653_12_gram297_checked : box36653_12_gram297.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram293_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram297_run (by decide +kernel)

def box36653_12_gram293 : Tree 11 := .split 9 0x425165206032405132105480318081502150 0 8 (63107408756382) box36653_12_gram294 box36653_12_gram297
private theorem box36653_12_gram293_checked : box36653_12_gram293.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram287_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram293_run box36653_12_gram293_left_eq box36653_12_gram293_right_eq box36653_12_gram294_checked box36653_12_gram297_checked

def box36653_12_gram287 : Tree 11 := .split 0 0x0 0 5 (187378836967208) box36653_12_gram288 box36653_12_gram293
private theorem box36653_12_gram287_checked : box36653_12_gram287.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram281_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram287_run box36653_12_gram287_left_eq box36653_12_gram287_right_eq box36653_12_gram288_checked box36653_12_gram293_checked

def box36653_12_gram281 : Tree 11 := .split 0 0x0 5 8 (-125243122861796) box36653_12_gram282 box36653_12_gram287
private theorem box36653_12_gram281_checked : box36653_12_gram281.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram280_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram281_run box36653_12_gram281_left_eq box36653_12_gram281_right_eq box36653_12_gram282_checked box36653_12_gram287_checked

private def box36653_12_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram280_right.bind (run row36653Orientation.signs 4 0x4380408540515480))).map Grid.toRows)
private def box36653_12_gram298_run0 : Option (Grid 11) := box36653_12_gram298_run0Rows.map Grid.ofRows
private theorem box36653_12_gram298_run0_eq : (box36653_12_gram280_right.bind (run row36653Orientation.signs 4 0x4380408540515480)) = box36653_12_gram298_run0 := by decide +kernel

private theorem box36653_12_gram298_run : box36653_12_gram280_right.bind (run row36653Orientation.signs 4 0x4380408540515480) = box36653_12_gram298_run0 :=
  box36653_12_gram298_run0_eq

private def box36653_12_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram298_run0 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram298_left : Option (Grid 11) := box36653_12_gram298_leftRows.map Grid.ofRows
private theorem box36653_12_gram298_left_eq : splitChild? row36653Orientation.signs box36653_12_gram298_run0 0 0 5 8 (-125243122861796) false = box36653_12_gram298_left := by decide +kernel

private def box36653_12_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram298_run0 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram298_right : Option (Grid 11) := box36653_12_gram298_rightRows.map Grid.ofRows
private theorem box36653_12_gram298_right_eq : splitChild? row36653Orientation.signs box36653_12_gram298_run0 0 0 5 8 (-125243122861796) true = box36653_12_gram298_right := by decide +kernel

private def box36653_12_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram298_left.bind (run row36653Orientation.signs 8 0x806460524051504164806430541065a84086a643605243806430652040856052405165805480))).map Grid.toRows)
private def box36653_12_gram299_run0 : Option (Grid 11) := box36653_12_gram299_run0Rows.map Grid.ofRows
private theorem box36653_12_gram299_run0_eq : (box36653_12_gram298_left.bind (run row36653Orientation.signs 8 0x806460524051504164806430541065a84086a643605243806430652040856052405165805480)) = box36653_12_gram299_run0 := by decide +kernel

private def box36653_12_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram299_run0.bind (run row36653Orientation.signs 8 0x806460524051504164806430541065a84086a6436052))).map Grid.toRows)
private def box36653_12_gram299_run8 : Option (Grid 11) := box36653_12_gram299_run8Rows.map Grid.ofRows
private theorem box36653_12_gram299_run8_eq : (box36653_12_gram299_run0.bind (run row36653Orientation.signs 8 0x806460524051504164806430541065a84086a6436052)) = box36653_12_gram299_run8 := by decide +kernel

private def box36653_12_gram299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram299_run8.bind (run row36653Orientation.signs 3 0x806460524051))).map Grid.toRows)
private def box36653_12_gram299_run16 : Option (Grid 11) := box36653_12_gram299_run16Rows.map Grid.ofRows
private theorem box36653_12_gram299_run16_eq : (box36653_12_gram299_run8.bind (run row36653Orientation.signs 3 0x806460524051)) = box36653_12_gram299_run16 := by decide +kernel

private theorem box36653_12_gram299_run : box36653_12_gram298_left.bind (run row36653Orientation.signs 19 0x806460524051504164806430541065a84086a643605243806430652040856052405165805480) = box36653_12_gram299_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x806460524051504164806430541065a84086a643605243806430652040856052405165805480 box36653_12_gram299_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x806460524051504164806430541065a84086a6436052 box36653_12_gram299_run8_eq (box36653_12_gram299_run16_eq))

def box36653_12_gram299 : Tree 11 := .close 19 0x806460524051504164806430541065a84086a643605243806430652040856052405165805480
private theorem box36653_12_gram299_checked : box36653_12_gram299.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram298_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram299_run (by decide +kernel)

private theorem box36653_12_gram300_run : box36653_12_gram298_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram298_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram298_right

private def box36653_12_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram298_right 0 0 0 5 (187378836967208) false).map Grid.toRows)
private def box36653_12_gram300_left : Option (Grid 11) := box36653_12_gram300_leftRows.map Grid.ofRows
private theorem box36653_12_gram300_left_eq : splitChild? row36653Orientation.signs box36653_12_gram298_right 0 0 0 5 (187378836967208) false = box36653_12_gram300_left := by decide +kernel

private def box36653_12_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram298_right 0 0 0 5 (187378836967208) true).map Grid.toRows)
private def box36653_12_gram300_right : Option (Grid 11) := box36653_12_gram300_rightRows.map Grid.ofRows
private theorem box36653_12_gram300_right_eq : splitChild? row36653Orientation.signs box36653_12_gram298_right 0 0 0 5 (187378836967208) true = box36653_12_gram300_right := by decide +kernel

private def box36653_12_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram300_left.bind (run row36653Orientation.signs 8 0x4210a3844051548043806120405154802150))).map Grid.toRows)
private def box36653_12_gram301_run0 : Option (Grid 11) := box36653_12_gram301_run0Rows.map Grid.ofRows
private theorem box36653_12_gram301_run0_eq : (box36653_12_gram300_left.bind (run row36653Orientation.signs 8 0x4210a3844051548043806120405154802150)) = box36653_12_gram301_run0 := by decide +kernel

private def box36653_12_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram301_run0.bind (run row36653Orientation.signs 1 0x4210))).map Grid.toRows)
private def box36653_12_gram301_run8 : Option (Grid 11) := box36653_12_gram301_run8Rows.map Grid.ofRows
private theorem box36653_12_gram301_run8_eq : (box36653_12_gram301_run0.bind (run row36653Orientation.signs 1 0x4210)) = box36653_12_gram301_run8 := by decide +kernel

private theorem box36653_12_gram301_run : box36653_12_gram300_left.bind (run row36653Orientation.signs 9 0x4210a3844051548043806120405154802150) = box36653_12_gram301_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x4210a3844051548043806120405154802150 box36653_12_gram301_run0_eq (box36653_12_gram301_run8_eq)

private def box36653_12_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram301_run8 0 0 0 8 (87961694398547) false).map Grid.toRows)
private def box36653_12_gram301_left : Option (Grid 11) := box36653_12_gram301_leftRows.map Grid.ofRows
private theorem box36653_12_gram301_left_eq : splitChild? row36653Orientation.signs box36653_12_gram301_run8 0 0 0 8 (87961694398547) false = box36653_12_gram301_left := by decide +kernel

private def box36653_12_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram301_run8 0 0 0 8 (87961694398547) true).map Grid.toRows)
private def box36653_12_gram301_right : Option (Grid 11) := box36653_12_gram301_rightRows.map Grid.ofRows
private theorem box36653_12_gram301_right_eq : splitChild? row36653Orientation.signs box36653_12_gram301_run8 0 0 0 8 (87961694398547) true = box36653_12_gram301_right := by decide +kernel

private def box36653_12_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram301_left.bind (run row36653Orientation.signs 8 0x4086608440636052405164315431432165206120651053a842866184a3546052a3426531643142314321548042866184405164315480438053103210a285618464834051548053804380318082508150))).map Grid.toRows)
private def box36653_12_gram302_run0 : Option (Grid 11) := box36653_12_gram302_run0Rows.map Grid.ofRows
private theorem box36653_12_gram302_run0_eq : (box36653_12_gram301_left.bind (run row36653Orientation.signs 8 0x4086608440636052405164315431432165206120651053a842866184a3546052a3426531643142314321548042866184405164315480438053103210a285618464834051548053804380318082508150)) = box36653_12_gram302_run0 := by decide +kernel

private def box36653_12_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram302_run0.bind (run row36653Orientation.signs 8 0x4086608440636052405164315431432165206120651053a842866184a3546052a3426531643142314321548042866184405164315480438053103210a2856184))).map Grid.toRows)
private def box36653_12_gram302_run8 : Option (Grid 11) := box36653_12_gram302_run8Rows.map Grid.ofRows
private theorem box36653_12_gram302_run8_eq : (box36653_12_gram302_run0.bind (run row36653Orientation.signs 8 0x4086608440636052405164315431432165206120651053a842866184a3546052a3426531643142314321548042866184405164315480438053103210a2856184)) = box36653_12_gram302_run8 := by decide +kernel

private def box36653_12_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram302_run8.bind (run row36653Orientation.signs 8 0x4086608440636052405164315431432165206120651053a842866184a3546052a3426531643142314321548042866184))).map Grid.toRows)
private def box36653_12_gram302_run16 : Option (Grid 11) := box36653_12_gram302_run16Rows.map Grid.ofRows
private theorem box36653_12_gram302_run16_eq : (box36653_12_gram302_run8.bind (run row36653Orientation.signs 8 0x4086608440636052405164315431432165206120651053a842866184a3546052a3426531643142314321548042866184)) = box36653_12_gram302_run16 := by decide +kernel

private def box36653_12_gram302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram302_run16.bind (run row36653Orientation.signs 8 0x4086608440636052405164315431432165206120651053a842866184a3546052))).map Grid.toRows)
private def box36653_12_gram302_run24 : Option (Grid 11) := box36653_12_gram302_run24Rows.map Grid.ofRows
private theorem box36653_12_gram302_run24_eq : (box36653_12_gram302_run16.bind (run row36653Orientation.signs 8 0x4086608440636052405164315431432165206120651053a842866184a3546052)) = box36653_12_gram302_run24 := by decide +kernel

private def box36653_12_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram302_run24.bind (run row36653Orientation.signs 8 0x40866084406360524051643154314321))).map Grid.toRows)
private def box36653_12_gram302_run32 : Option (Grid 11) := box36653_12_gram302_run32Rows.map Grid.ofRows
private theorem box36653_12_gram302_run32_eq : (box36653_12_gram302_run24.bind (run row36653Orientation.signs 8 0x40866084406360524051643154314321)) = box36653_12_gram302_run32 := by decide +kernel

private theorem box36653_12_gram302_run : box36653_12_gram301_left.bind (run row36653Orientation.signs 40 0x4086608440636052405164315431432165206120651053a842866184a3546052a3426531643142314321548042866184405164315480438053103210a285618464834051548053804380318082508150) = box36653_12_gram302_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x4086608440636052405164315431432165206120651053a842866184a3546052a3426531643142314321548042866184405164315480438053103210a285618464834051548053804380318082508150 box36653_12_gram302_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x4086608440636052405164315431432165206120651053a842866184a3546052a3426531643142314321548042866184405164315480438053103210a2856184 box36653_12_gram302_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x4086608440636052405164315431432165206120651053a842866184a3546052a3426531643142314321548042866184 box36653_12_gram302_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x4086608440636052405164315431432165206120651053a842866184a3546052 box36653_12_gram302_run24_eq (box36653_12_gram302_run32_eq))))

def box36653_12_gram302 : Tree 11 := .close 40 0x4086608440636052405164315431432165206120651053a842866184a3546052a3426531643142314321548042866184405164315480438053103210a285618464834051548053804380318082508150
private theorem box36653_12_gram302_checked : box36653_12_gram302.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram301_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram302_run (by decide +kernel)

private def box36653_12_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram301_right.bind (run row36653Orientation.signs 8 0x504140866052643143806520612065a840856184a64360526580438031808150))).map Grid.toRows)
private def box36653_12_gram303_run0 : Option (Grid 11) := box36653_12_gram303_run0Rows.map Grid.ofRows
private theorem box36653_12_gram303_run0_eq : (box36653_12_gram301_right.bind (run row36653Orientation.signs 8 0x504140866052643143806520612065a840856184a64360526580438031808150)) = box36653_12_gram303_run0 := by decide +kernel

private def box36653_12_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram303_run0.bind (run row36653Orientation.signs 8 0x504140866052643143806520612065a8))).map Grid.toRows)
private def box36653_12_gram303_run8 : Option (Grid 11) := box36653_12_gram303_run8Rows.map Grid.ofRows
private theorem box36653_12_gram303_run8_eq : (box36653_12_gram303_run0.bind (run row36653Orientation.signs 8 0x504140866052643143806520612065a8)) = box36653_12_gram303_run8 := by decide +kernel

private theorem box36653_12_gram303_run : box36653_12_gram301_right.bind (run row36653Orientation.signs 16 0x504140866052643143806520612065a840856184a64360526580438031808150) = box36653_12_gram303_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x504140866052643143806520612065a840856184a64360526580438031808150 box36653_12_gram303_run0_eq (box36653_12_gram303_run8_eq)

def box36653_12_gram303 : Tree 11 := .close 16 0x504140866052643143806520612065a840856184a64360526580438031808150
private theorem box36653_12_gram303_checked : box36653_12_gram303.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram301_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram303_run (by decide +kernel)

def box36653_12_gram301 : Tree 11 := .split 9 0x4210a3844051548043806120405154802150 0 8 (87961694398547) box36653_12_gram302 box36653_12_gram303
private theorem box36653_12_gram301_checked : box36653_12_gram301.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram300_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram301_run box36653_12_gram301_left_eq box36653_12_gram301_right_eq box36653_12_gram302_checked box36653_12_gram303_checked

private def box36653_12_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram300_right.bind (run row36653Orientation.signs 8 0x6052405154806520312053a86184a35464536052405154804380326065206052405154805320321040854051658054803180815021506520))).map Grid.toRows)
private def box36653_12_gram304_run0 : Option (Grid 11) := box36653_12_gram304_run0Rows.map Grid.ofRows
private theorem box36653_12_gram304_run0_eq : (box36653_12_gram300_right.bind (run row36653Orientation.signs 8 0x6052405154806520312053a86184a35464536052405154804380326065206052405154805320321040854051658054803180815021506520)) = box36653_12_gram304_run0 := by decide +kernel

private def box36653_12_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram304_run0.bind (run row36653Orientation.signs 8 0x6052405154806520312053a86184a354645360524051548043803260652060524051548053203210))).map Grid.toRows)
private def box36653_12_gram304_run8 : Option (Grid 11) := box36653_12_gram304_run8Rows.map Grid.ofRows
private theorem box36653_12_gram304_run8_eq : (box36653_12_gram304_run0.bind (run row36653Orientation.signs 8 0x6052405154806520312053a86184a354645360524051548043803260652060524051548053203210)) = box36653_12_gram304_run8 := by decide +kernel

private def box36653_12_gram304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram304_run8.bind (run row36653Orientation.signs 8 0x6052405154806520312053a86184a3546453605240515480))).map Grid.toRows)
private def box36653_12_gram304_run16 : Option (Grid 11) := box36653_12_gram304_run16Rows.map Grid.ofRows
private theorem box36653_12_gram304_run16_eq : (box36653_12_gram304_run8.bind (run row36653Orientation.signs 8 0x6052405154806520312053a86184a3546453605240515480)) = box36653_12_gram304_run16 := by decide +kernel

private def box36653_12_gram304_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram304_run16.bind (run row36653Orientation.signs 4 0x6052405154806520))).map Grid.toRows)
private def box36653_12_gram304_run24 : Option (Grid 11) := box36653_12_gram304_run24Rows.map Grid.ofRows
private theorem box36653_12_gram304_run24_eq : (box36653_12_gram304_run16.bind (run row36653Orientation.signs 4 0x6052405154806520)) = box36653_12_gram304_run24 := by decide +kernel

private theorem box36653_12_gram304_run : box36653_12_gram300_right.bind (run row36653Orientation.signs 28 0x6052405154806520312053a86184a35464536052405154804380326065206052405154805320321040854051658054803180815021506520) = box36653_12_gram304_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x6052405154806520312053a86184a35464536052405154804380326065206052405154805320321040854051658054803180815021506520 box36653_12_gram304_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x6052405154806520312053a86184a354645360524051548043803260652060524051548053203210 box36653_12_gram304_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x6052405154806520312053a86184a3546453605240515480 box36653_12_gram304_run16_eq (box36653_12_gram304_run24_eq)))

private def box36653_12_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram304_run24 0 0 0 8 (87961694398547) false).map Grid.toRows)
private def box36653_12_gram304_left : Option (Grid 11) := box36653_12_gram304_leftRows.map Grid.ofRows
private theorem box36653_12_gram304_left_eq : splitChild? row36653Orientation.signs box36653_12_gram304_run24 0 0 0 8 (87961694398547) false = box36653_12_gram304_left := by decide +kernel

private def box36653_12_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram304_run24 0 0 0 8 (87961694398547) true).map Grid.toRows)
private def box36653_12_gram304_right : Option (Grid 11) := box36653_12_gram304_rightRows.map Grid.ofRows
private theorem box36653_12_gram304_right_eq : splitChild? row36653Orientation.signs box36653_12_gram304_run24 0 0 0 8 (87961694398547) true = box36653_12_gram304_right := by decide +kernel

private def box36653_12_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram304_left.bind (run row36653Orientation.signs 8 0x6520651060844063614360524051543164804380652065a853a8a354a643605240516431548043803180815065206120))).map Grid.toRows)
private def box36653_12_gram305_run0 : Option (Grid 11) := box36653_12_gram305_run0Rows.map Grid.ofRows
private theorem box36653_12_gram305_run0_eq : (box36653_12_gram304_left.bind (run row36653Orientation.signs 8 0x6520651060844063614360524051543164804380652065a853a8a354a643605240516431548043803180815065206120)) = box36653_12_gram305_run0 := by decide +kernel

private def box36653_12_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram305_run0.bind (run row36653Orientation.signs 8 0x6520651060844063614360524051543164804380652065a853a8a354a6436052))).map Grid.toRows)
private def box36653_12_gram305_run8 : Option (Grid 11) := box36653_12_gram305_run8Rows.map Grid.ofRows
private theorem box36653_12_gram305_run8_eq : (box36653_12_gram305_run0.bind (run row36653Orientation.signs 8 0x6520651060844063614360524051543164804380652065a853a8a354a6436052)) = box36653_12_gram305_run8 := by decide +kernel

private def box36653_12_gram305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram305_run8.bind (run row36653Orientation.signs 8 0x65206510608440636143605240515431))).map Grid.toRows)
private def box36653_12_gram305_run16 : Option (Grid 11) := box36653_12_gram305_run16Rows.map Grid.ofRows
private theorem box36653_12_gram305_run16_eq : (box36653_12_gram305_run8.bind (run row36653Orientation.signs 8 0x65206510608440636143605240515431)) = box36653_12_gram305_run16 := by decide +kernel

private theorem box36653_12_gram305_run : box36653_12_gram304_left.bind (run row36653Orientation.signs 24 0x6520651060844063614360524051543164804380652065a853a8a354a643605240516431548043803180815065206120) = box36653_12_gram305_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x6520651060844063614360524051543164804380652065a853a8a354a643605240516431548043803180815065206120 box36653_12_gram305_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x6520651060844063614360524051543164804380652065a853a8a354a6436052 box36653_12_gram305_run8_eq (box36653_12_gram305_run16_eq))

def box36653_12_gram305 : Tree 11 := .close 24 0x6520651060844063614360524051543164804380652065a853a8a354a643605240516431548043803180815065206120
private theorem box36653_12_gram305_checked : box36653_12_gram305.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram304_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram305_run (by decide +kernel)

private def box36653_12_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram304_right.bind (run row36653Orientation.signs 8 0x54205410421042a642864086a685a2856084a25440636453a6436543605240515431423165804380318082508150823065204210))).map Grid.toRows)
private def box36653_12_gram306_run0 : Option (Grid 11) := box36653_12_gram306_run0Rows.map Grid.ofRows
private theorem box36653_12_gram306_run0_eq : (box36653_12_gram304_right.bind (run row36653Orientation.signs 8 0x54205410421042a642864086a685a2856084a25440636453a6436543605240515431423165804380318082508150823065204210)) = box36653_12_gram306_run0 := by decide +kernel

private def box36653_12_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram306_run0.bind (run row36653Orientation.signs 8 0x54205410421042a642864086a685a2856084a25440636453a64365436052405154314231))).map Grid.toRows)
private def box36653_12_gram306_run8 : Option (Grid 11) := box36653_12_gram306_run8Rows.map Grid.ofRows
private theorem box36653_12_gram306_run8_eq : (box36653_12_gram306_run0.bind (run row36653Orientation.signs 8 0x54205410421042a642864086a685a2856084a25440636453a64365436052405154314231)) = box36653_12_gram306_run8 := by decide +kernel

private def box36653_12_gram306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram306_run8.bind (run row36653Orientation.signs 8 0x54205410421042a642864086a685a2856084a254))).map Grid.toRows)
private def box36653_12_gram306_run16 : Option (Grid 11) := box36653_12_gram306_run16Rows.map Grid.ofRows
private theorem box36653_12_gram306_run16_eq : (box36653_12_gram306_run8.bind (run row36653Orientation.signs 8 0x54205410421042a642864086a685a2856084a254)) = box36653_12_gram306_run16 := by decide +kernel

private def box36653_12_gram306_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram306_run16.bind (run row36653Orientation.signs 2 0x54205410))).map Grid.toRows)
private def box36653_12_gram306_run24 : Option (Grid 11) := box36653_12_gram306_run24Rows.map Grid.ofRows
private theorem box36653_12_gram306_run24_eq : (box36653_12_gram306_run16.bind (run row36653Orientation.signs 2 0x54205410)) = box36653_12_gram306_run24 := by decide +kernel

private theorem box36653_12_gram306_run : box36653_12_gram304_right.bind (run row36653Orientation.signs 26 0x54205410421042a642864086a685a2856084a25440636453a6436543605240515431423165804380318082508150823065204210) = box36653_12_gram306_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x54205410421042a642864086a685a2856084a25440636453a6436543605240515431423165804380318082508150823065204210 box36653_12_gram306_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x54205410421042a642864086a685a2856084a25440636453a64365436052405154314231 box36653_12_gram306_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x54205410421042a642864086a685a2856084a254 box36653_12_gram306_run16_eq (box36653_12_gram306_run24_eq)))

def box36653_12_gram306 : Tree 11 := .close 26 0x54205410421042a642864086a685a2856084a25440636453a6436543605240515431423165804380318082508150823065204210
private theorem box36653_12_gram306_checked : box36653_12_gram306.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram304_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram306_run (by decide +kernel)

def box36653_12_gram304 : Tree 11 := .split 28 0x6052405154806520312053a86184a35464536052405154804380326065206052405154805320321040854051658054803180815021506520 0 8 (87961694398547) box36653_12_gram305 box36653_12_gram306
private theorem box36653_12_gram304_checked : box36653_12_gram304.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram300_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram304_run box36653_12_gram304_left_eq box36653_12_gram304_right_eq box36653_12_gram305_checked box36653_12_gram306_checked

def box36653_12_gram300 : Tree 11 := .split 0 0x0 0 5 (187378836967208) box36653_12_gram301 box36653_12_gram304
private theorem box36653_12_gram300_checked : box36653_12_gram300.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram298_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram300_run box36653_12_gram300_left_eq box36653_12_gram300_right_eq box36653_12_gram301_checked box36653_12_gram304_checked

def box36653_12_gram298 : Tree 11 := .split 4 0x4380408540515480 5 8 (-125243122861796) box36653_12_gram299 box36653_12_gram300
private theorem box36653_12_gram298_checked : box36653_12_gram298.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram280_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram298_run box36653_12_gram298_left_eq box36653_12_gram298_right_eq box36653_12_gram299_checked box36653_12_gram300_checked

def box36653_12_gram280 : Tree 11 := .split 0 0x0 0 8 (75534551577465) box36653_12_gram281 box36653_12_gram298
theorem box36653_12_gram280_checked : box36653_12_gram280.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram254_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram280_run box36653_12_gram280_left_eq box36653_12_gram280_right_eq box36653_12_gram281_checked box36653_12_gram298_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
