module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_15_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram674_left.bind (run row36653Orientation.signs 2 0x42512150))).map Grid.toRows)
private def box36653_15_gram675_run0 : Option (Grid 11) := box36653_15_gram675_run0Rows.map Grid.ofRows
private theorem box36653_15_gram675_run0_eq : (box36653_15_gram674_left.bind (run row36653Orientation.signs 2 0x42512150)) = box36653_15_gram675_run0 := by decide +kernel

private theorem box36653_15_gram675_run : box36653_15_gram674_left.bind (run row36653Orientation.signs 2 0x42512150) = box36653_15_gram675_run0 :=
  box36653_15_gram675_run0_eq

private def box36653_15_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram675_run0 0 0 0 8 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram675_left : Option (Grid 11) := box36653_15_gram675_leftRows.map Grid.ofRows
private theorem box36653_15_gram675_left_eq : splitChild? row36653Orientation.signs box36653_15_gram675_run0 0 0 0 8 (127423732327198) false = box36653_15_gram675_left := by decide +kernel

private def box36653_15_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram675_run0 0 0 0 8 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram675_right : Option (Grid 11) := box36653_15_gram675_rightRows.map Grid.ofRows
private theorem box36653_15_gram675_right_eq : splitChild? row36653Orientation.signs box36653_15_gram675_run0 0 0 0 8 (127423732327198) true = box36653_15_gram675_right := by decide +kernel

private theorem box36653_15_gram676_run : box36653_15_gram675_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram675_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram675_left

private def box36653_15_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram675_left 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram676_left : Option (Grid 11) := box36653_15_gram676_leftRows.map Grid.ofRows
private theorem box36653_15_gram676_left_eq : splitChild? row36653Orientation.signs box36653_15_gram675_left 0 0 5 8 (-78309170554478) false = box36653_15_gram676_left := by decide +kernel

private def box36653_15_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram675_left 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram676_right : Option (Grid 11) := box36653_15_gram676_rightRows.map Grid.ofRows
private theorem box36653_15_gram676_right_eq : splitChild? row36653Orientation.signs box36653_15_gram675_left 0 0 5 8 (-78309170554478) true = box36653_15_gram676_right := by decide +kernel

private theorem box36653_15_gram677_run : box36653_15_gram676_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram676_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram676_left

private def box36653_15_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram676_left 0 0 0 5 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram677_left : Option (Grid 11) := box36653_15_gram677_leftRows.map Grid.ofRows
private theorem box36653_15_gram677_left_eq : splitChild? row36653Orientation.signs box36653_15_gram676_left 0 0 0 5 (164259653656738) false = box36653_15_gram677_left := by decide +kernel

private def box36653_15_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram676_left 0 0 0 5 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram677_right : Option (Grid 11) := box36653_15_gram677_rightRows.map Grid.ofRows
private theorem box36653_15_gram677_right_eq : splitChild? row36653Orientation.signs box36653_15_gram676_left 0 0 0 5 (164259653656738) true = box36653_15_gram677_right := by decide +kernel

private def box36653_15_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram677_left.bind (run row36653Orientation.signs 8 0x61846483438053206120321031808150))).map Grid.toRows)
private def box36653_15_gram678_run0 : Option (Grid 11) := box36653_15_gram678_run0Rows.map Grid.ofRows
private theorem box36653_15_gram678_run0_eq : (box36653_15_gram677_left.bind (run row36653Orientation.signs 8 0x61846483438053206120321031808150)) = box36653_15_gram678_run0 := by decide +kernel

private theorem box36653_15_gram678_run : box36653_15_gram677_left.bind (run row36653Orientation.signs 8 0x61846483438053206120321031808150) = box36653_15_gram678_run0 :=
  box36653_15_gram678_run0_eq

private def box36653_15_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram678_run0 0 0 0 8 (115145091884018) false).map Grid.toRows)
private def box36653_15_gram678_left : Option (Grid 11) := box36653_15_gram678_leftRows.map Grid.ofRows
private theorem box36653_15_gram678_left_eq : splitChild? row36653Orientation.signs box36653_15_gram678_run0 0 0 0 8 (115145091884018) false = box36653_15_gram678_left := by decide +kernel

private def box36653_15_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram678_run0 0 0 0 8 (115145091884018) true).map Grid.toRows)
private def box36653_15_gram678_right : Option (Grid 11) := box36653_15_gram678_rightRows.map Grid.ofRows
private theorem box36653_15_gram678_right_eq : splitChild? row36653Orientation.signs box36653_15_gram678_run0 0 0 0 8 (115145091884018) true = box36653_15_gram678_right := by decide +kernel

private def box36653_15_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram678_left.bind (run row36653Orientation.signs 8 0x853053a8a354a342543153a84286a285a384643153804380318082508150))).map Grid.toRows)
private def box36653_15_gram679_run0 : Option (Grid 11) := box36653_15_gram679_run0Rows.map Grid.ofRows
private theorem box36653_15_gram679_run0_eq : (box36653_15_gram678_left.bind (run row36653Orientation.signs 8 0x853053a8a354a342543153a84286a285a384643153804380318082508150)) = box36653_15_gram679_run0 := by decide +kernel

private def box36653_15_gram679_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram679_run0.bind (run row36653Orientation.signs 7 0x853053a8a354a342543153a84286))).map Grid.toRows)
private def box36653_15_gram679_run8 : Option (Grid 11) := box36653_15_gram679_run8Rows.map Grid.ofRows
private theorem box36653_15_gram679_run8_eq : (box36653_15_gram679_run0.bind (run row36653Orientation.signs 7 0x853053a8a354a342543153a84286)) = box36653_15_gram679_run8 := by decide +kernel

private theorem box36653_15_gram679_run : box36653_15_gram678_left.bind (run row36653Orientation.signs 15 0x853053a8a354a342543153a84286a285a384643153804380318082508150) = box36653_15_gram679_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x853053a8a354a342543153a84286a285a384643153804380318082508150 box36653_15_gram679_run0_eq (box36653_15_gram679_run8_eq)

def box36653_15_gram679 : Tree 11 := .close 15 0x853053a8a354a342543153a84286a285a384643153804380318082508150
private theorem box36653_15_gram679_checked : box36653_15_gram679.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram678_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram679_run (by decide +kernel)

private def box36653_15_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram678_right.bind (run row36653Orientation.signs 8 0x8350853053a8a354543153a8a384538043803180))).map Grid.toRows)
private def box36653_15_gram680_run0 : Option (Grid 11) := box36653_15_gram680_run0Rows.map Grid.ofRows
private theorem box36653_15_gram680_run0_eq : (box36653_15_gram678_right.bind (run row36653Orientation.signs 8 0x8350853053a8a354543153a8a384538043803180)) = box36653_15_gram680_run0 := by decide +kernel

private def box36653_15_gram680_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram680_run0.bind (run row36653Orientation.signs 2 0x83508530))).map Grid.toRows)
private def box36653_15_gram680_run8 : Option (Grid 11) := box36653_15_gram680_run8Rows.map Grid.ofRows
private theorem box36653_15_gram680_run8_eq : (box36653_15_gram680_run0.bind (run row36653Orientation.signs 2 0x83508530)) = box36653_15_gram680_run8 := by decide +kernel

private theorem box36653_15_gram680_run : box36653_15_gram678_right.bind (run row36653Orientation.signs 10 0x8350853053a8a354543153a8a384538043803180) = box36653_15_gram680_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x8350853053a8a354543153a8a384538043803180 box36653_15_gram680_run0_eq (box36653_15_gram680_run8_eq)

def box36653_15_gram680 : Tree 11 := .close 10 0x8350853053a8a354543153a8a384538043803180
private theorem box36653_15_gram680_checked : box36653_15_gram680.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram678_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram680_run (by decide +kernel)

def box36653_15_gram678 : Tree 11 := .split 8 0x61846483438053206120321031808150 0 8 (115145091884018) box36653_15_gram679 box36653_15_gram680
private theorem box36653_15_gram678_checked : box36653_15_gram678.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram677_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram678_run box36653_15_gram678_left_eq box36653_15_gram678_right_eq box36653_15_gram679_checked box36653_15_gram680_checked

private def box36653_15_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram677_right.bind (run row36653Orientation.signs 8 0x6184648343805320612031203210318081502150))).map Grid.toRows)
private def box36653_15_gram681_run0 : Option (Grid 11) := box36653_15_gram681_run0Rows.map Grid.ofRows
private theorem box36653_15_gram681_run0_eq : (box36653_15_gram677_right.bind (run row36653Orientation.signs 8 0x6184648343805320612031203210318081502150)) = box36653_15_gram681_run0 := by decide +kernel

private def box36653_15_gram681_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram681_run0.bind (run row36653Orientation.signs 2 0x61846483))).map Grid.toRows)
private def box36653_15_gram681_run8 : Option (Grid 11) := box36653_15_gram681_run8Rows.map Grid.ofRows
private theorem box36653_15_gram681_run8_eq : (box36653_15_gram681_run0.bind (run row36653Orientation.signs 2 0x61846483)) = box36653_15_gram681_run8 := by decide +kernel

private theorem box36653_15_gram681_run : box36653_15_gram677_right.bind (run row36653Orientation.signs 10 0x6184648343805320612031203210318081502150) = box36653_15_gram681_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6184648343805320612031203210318081502150 box36653_15_gram681_run0_eq (box36653_15_gram681_run8_eq)

private def box36653_15_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram681_run8 0 0 0 8 (115145091884018) false).map Grid.toRows)
private def box36653_15_gram681_left : Option (Grid 11) := box36653_15_gram681_leftRows.map Grid.ofRows
private theorem box36653_15_gram681_left_eq : splitChild? row36653Orientation.signs box36653_15_gram681_run8 0 0 0 8 (115145091884018) false = box36653_15_gram681_left := by decide +kernel

private def box36653_15_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram681_run8 0 0 0 8 (115145091884018) true).map Grid.toRows)
private def box36653_15_gram681_right : Option (Grid 11) := box36653_15_gram681_rightRows.map Grid.ofRows
private theorem box36653_15_gram681_right_eq : splitChild? row36653Orientation.signs box36653_15_gram681_run8 0 0 0 8 (115145091884018) true = box36653_15_gram681_right := by decide +kernel

private def box36653_15_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram681_left.bind (run row36653Orientation.signs 8 0x40866453605240524051653154316520612053a86184a3546052a342653164315431423153a84286a285a3846184643153804380318082508150))).map Grid.toRows)
private def box36653_15_gram682_run0 : Option (Grid 11) := box36653_15_gram682_run0Rows.map Grid.ofRows
private theorem box36653_15_gram682_run0_eq : (box36653_15_gram681_left.bind (run row36653Orientation.signs 8 0x40866453605240524051653154316520612053a86184a3546052a342653164315431423153a84286a285a3846184643153804380318082508150)) = box36653_15_gram682_run0 := by decide +kernel

private def box36653_15_gram682_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram682_run0.bind (run row36653Orientation.signs 8 0x40866453605240524051653154316520612053a86184a3546052a342653164315431423153a84286a285))).map Grid.toRows)
private def box36653_15_gram682_run8 : Option (Grid 11) := box36653_15_gram682_run8Rows.map Grid.ofRows
private theorem box36653_15_gram682_run8_eq : (box36653_15_gram682_run0.bind (run row36653Orientation.signs 8 0x40866453605240524051653154316520612053a86184a3546052a342653164315431423153a84286a285)) = box36653_15_gram682_run8 := by decide +kernel

private def box36653_15_gram682_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram682_run8.bind (run row36653Orientation.signs 8 0x40866453605240524051653154316520612053a86184a3546052))).map Grid.toRows)
private def box36653_15_gram682_run16 : Option (Grid 11) := box36653_15_gram682_run16Rows.map Grid.ofRows
private theorem box36653_15_gram682_run16_eq : (box36653_15_gram682_run8.bind (run row36653Orientation.signs 8 0x40866453605240524051653154316520612053a86184a3546052)) = box36653_15_gram682_run16 := by decide +kernel

private def box36653_15_gram682_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram682_run16.bind (run row36653Orientation.signs 5 0x40866453605240524051))).map Grid.toRows)
private def box36653_15_gram682_run24 : Option (Grid 11) := box36653_15_gram682_run24Rows.map Grid.ofRows
private theorem box36653_15_gram682_run24_eq : (box36653_15_gram682_run16.bind (run row36653Orientation.signs 5 0x40866453605240524051)) = box36653_15_gram682_run24 := by decide +kernel

private theorem box36653_15_gram682_run : box36653_15_gram681_left.bind (run row36653Orientation.signs 29 0x40866453605240524051653154316520612053a86184a3546052a342653164315431423153a84286a285a3846184643153804380318082508150) = box36653_15_gram682_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x40866453605240524051653154316520612053a86184a3546052a342653164315431423153a84286a285a3846184643153804380318082508150 box36653_15_gram682_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x40866453605240524051653154316520612053a86184a3546052a342653164315431423153a84286a285 box36653_15_gram682_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x40866453605240524051653154316520612053a86184a3546052 box36653_15_gram682_run16_eq (box36653_15_gram682_run24_eq)))

def box36653_15_gram682 : Tree 11 := .close 29 0x40866453605240524051653154316520612053a86184a3546052a342653164315431423153a84286a285a3846184643153804380318082508150
private theorem box36653_15_gram682_checked : box36653_15_gram682.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram681_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram682_run (by decide +kernel)

private def box36653_15_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram681_right.bind (run row36653Orientation.signs 8 0x60526542604165206120651054104210428640866184406360526531643143806520612053a84085a38461846052405164315431658053804380318082508150))).map Grid.toRows)
private def box36653_15_gram683_run0 : Option (Grid 11) := box36653_15_gram683_run0Rows.map Grid.ofRows
private theorem box36653_15_gram683_run0_eq : (box36653_15_gram681_right.bind (run row36653Orientation.signs 8 0x60526542604165206120651054104210428640866184406360526531643143806520612053a84085a38461846052405164315431658053804380318082508150)) = box36653_15_gram683_run0 := by decide +kernel

private def box36653_15_gram683_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram683_run0.bind (run row36653Orientation.signs 8 0x60526542604165206120651054104210428640866184406360526531643143806520612053a84085a384618460524051))).map Grid.toRows)
private def box36653_15_gram683_run8 : Option (Grid 11) := box36653_15_gram683_run8Rows.map Grid.ofRows
private theorem box36653_15_gram683_run8_eq : (box36653_15_gram683_run0.bind (run row36653Orientation.signs 8 0x60526542604165206120651054104210428640866184406360526531643143806520612053a84085a384618460524051)) = box36653_15_gram683_run8 := by decide +kernel

private def box36653_15_gram683_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram683_run8.bind (run row36653Orientation.signs 8 0x6052654260416520612065105410421042864086618440636052653164314380))).map Grid.toRows)
private def box36653_15_gram683_run16 : Option (Grid 11) := box36653_15_gram683_run16Rows.map Grid.ofRows
private theorem box36653_15_gram683_run16_eq : (box36653_15_gram683_run8.bind (run row36653Orientation.signs 8 0x6052654260416520612065105410421042864086618440636052653164314380)) = box36653_15_gram683_run16 := by decide +kernel

private def box36653_15_gram683_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram683_run16.bind (run row36653Orientation.signs 8 0x60526542604165206120651054104210))).map Grid.toRows)
private def box36653_15_gram683_run24 : Option (Grid 11) := box36653_15_gram683_run24Rows.map Grid.ofRows
private theorem box36653_15_gram683_run24_eq : (box36653_15_gram683_run16.bind (run row36653Orientation.signs 8 0x60526542604165206120651054104210)) = box36653_15_gram683_run24 := by decide +kernel

private theorem box36653_15_gram683_run : box36653_15_gram681_right.bind (run row36653Orientation.signs 32 0x60526542604165206120651054104210428640866184406360526531643143806520612053a84085a38461846052405164315431658053804380318082508150) = box36653_15_gram683_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x60526542604165206120651054104210428640866184406360526531643143806520612053a84085a38461846052405164315431658053804380318082508150 box36653_15_gram683_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x60526542604165206120651054104210428640866184406360526531643143806520612053a84085a384618460524051 box36653_15_gram683_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x6052654260416520612065105410421042864086618440636052653164314380 box36653_15_gram683_run16_eq (box36653_15_gram683_run24_eq)))

def box36653_15_gram683 : Tree 11 := .close 32 0x60526542604165206120651054104210428640866184406360526531643143806520612053a84085a38461846052405164315431658053804380318082508150
private theorem box36653_15_gram683_checked : box36653_15_gram683.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram681_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram683_run (by decide +kernel)

def box36653_15_gram681 : Tree 11 := .split 10 0x6184648343805320612031203210318081502150 0 8 (115145091884018) box36653_15_gram682 box36653_15_gram683
private theorem box36653_15_gram681_checked : box36653_15_gram681.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram677_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram681_run box36653_15_gram681_left_eq box36653_15_gram681_right_eq box36653_15_gram682_checked box36653_15_gram683_checked

def box36653_15_gram677 : Tree 11 := .split 0 0x0 0 5 (164259653656738) box36653_15_gram678 box36653_15_gram681
private theorem box36653_15_gram677_checked : box36653_15_gram677.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram676_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram677_run box36653_15_gram677_left_eq box36653_15_gram677_right_eq box36653_15_gram678_checked box36653_15_gram681_checked

private def box36653_15_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram676_right.bind (run row36653Orientation.signs 4 0xa384438031808150))).map Grid.toRows)
private def box36653_15_gram684_run0 : Option (Grid 11) := box36653_15_gram684_run0Rows.map Grid.ofRows
private theorem box36653_15_gram684_run0_eq : (box36653_15_gram676_right.bind (run row36653Orientation.signs 4 0xa384438031808150)) = box36653_15_gram684_run0 := by decide +kernel

private theorem box36653_15_gram684_run : box36653_15_gram676_right.bind (run row36653Orientation.signs 4 0xa384438031808150) = box36653_15_gram684_run0 :=
  box36653_15_gram684_run0_eq

private def box36653_15_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram684_run0 0 0 0 5 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram684_left : Option (Grid 11) := box36653_15_gram684_leftRows.map Grid.ofRows
private theorem box36653_15_gram684_left_eq : splitChild? row36653Orientation.signs box36653_15_gram684_run0 0 0 0 5 (164259653656738) false = box36653_15_gram684_left := by decide +kernel

private def box36653_15_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram684_run0 0 0 0 5 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram684_right : Option (Grid 11) := box36653_15_gram684_rightRows.map Grid.ofRows
private theorem box36653_15_gram684_right_eq : splitChild? row36653Orientation.signs box36653_15_gram684_run0 0 0 0 5 (164259653656738) true = box36653_15_gram684_right := by decide +kernel

private def box36653_15_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram684_left.bind (run row36653Orientation.signs 8 0x53a8a340a0834380a340a0834051a05254a1a285a1858250815021505310))).map Grid.toRows)
private def box36653_15_gram685_run0 : Option (Grid 11) := box36653_15_gram685_run0Rows.map Grid.ofRows
private theorem box36653_15_gram685_run0_eq : (box36653_15_gram684_left.bind (run row36653Orientation.signs 8 0x53a8a340a0834380a340a0834051a05254a1a285a1858250815021505310)) = box36653_15_gram685_run0 := by decide +kernel

private def box36653_15_gram685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram685_run0.bind (run row36653Orientation.signs 7 0x53a8a340a0834380a340a0834051))).map Grid.toRows)
private def box36653_15_gram685_run8 : Option (Grid 11) := box36653_15_gram685_run8Rows.map Grid.ofRows
private theorem box36653_15_gram685_run8_eq : (box36653_15_gram685_run0.bind (run row36653Orientation.signs 7 0x53a8a340a0834380a340a0834051)) = box36653_15_gram685_run8 := by decide +kernel

private theorem box36653_15_gram685_run : box36653_15_gram684_left.bind (run row36653Orientation.signs 15 0x53a8a340a0834380a340a0834051a05254a1a285a1858250815021505310) = box36653_15_gram685_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x53a8a340a0834380a340a0834051a05254a1a285a1858250815021505310 box36653_15_gram685_run0_eq (box36653_15_gram685_run8_eq)

private def box36653_15_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram685_run8 0 0 0 8 (115145091884018) false).map Grid.toRows)
private def box36653_15_gram685_left : Option (Grid 11) := box36653_15_gram685_leftRows.map Grid.ofRows
private theorem box36653_15_gram685_left_eq : splitChild? row36653Orientation.signs box36653_15_gram685_run8 0 0 0 8 (115145091884018) false = box36653_15_gram685_left := by decide +kernel

private def box36653_15_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram685_run8 0 0 0 8 (115145091884018) true).map Grid.toRows)
private def box36653_15_gram685_right : Option (Grid 11) := box36653_15_gram685_rightRows.map Grid.ofRows
private theorem box36653_15_gram685_right_eq : splitChild? row36653Orientation.signs box36653_15_gram685_run8 0 0 0 8 (115145091884018) true = box36653_15_gram685_right := by decide +kernel

private def box36653_15_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram685_left.bind (run row36653Orientation.signs 8 0x31828142314282413241423143803210428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_15_gram686_run0 : Option (Grid 11) := box36653_15_gram686_run0Rows.map Grid.ofRows
private theorem box36653_15_gram686_run0_eq : (box36653_15_gram685_left.bind (run row36653Orientation.signs 8 0x31828142314282413241423143803210428664536582408153804380318082508150)) = box36653_15_gram686_run0 := by decide +kernel

private def box36653_15_gram686_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram686_run0.bind (run row36653Orientation.signs 8 0x318281423142824132414231438032104286))).map Grid.toRows)
private def box36653_15_gram686_run8 : Option (Grid 11) := box36653_15_gram686_run8Rows.map Grid.ofRows
private theorem box36653_15_gram686_run8_eq : (box36653_15_gram686_run0.bind (run row36653Orientation.signs 8 0x318281423142824132414231438032104286)) = box36653_15_gram686_run8 := by decide +kernel

private def box36653_15_gram686_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram686_run8.bind (run row36653Orientation.signs 1 0x3182))).map Grid.toRows)
private def box36653_15_gram686_run16 : Option (Grid 11) := box36653_15_gram686_run16Rows.map Grid.ofRows
private theorem box36653_15_gram686_run16_eq : (box36653_15_gram686_run8.bind (run row36653Orientation.signs 1 0x3182)) = box36653_15_gram686_run16 := by decide +kernel

private theorem box36653_15_gram686_run : box36653_15_gram685_left.bind (run row36653Orientation.signs 17 0x31828142314282413241423143803210428664536582408153804380318082508150) = box36653_15_gram686_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x31828142314282413241423143803210428664536582408153804380318082508150 box36653_15_gram686_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x318281423142824132414231438032104286 box36653_15_gram686_run8_eq (box36653_15_gram686_run16_eq))

def box36653_15_gram686 : Tree 11 := .close 17 0x31828142314282413241423143803210428664536582408153804380318082508150
private theorem box36653_15_gram686_checked : box36653_15_gram686.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram685_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram686_run (by decide +kernel)

private def box36653_15_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram685_right.bind (run row36653Orientation.signs 8 0x10844083814282414231432143803210428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_15_gram687_run0 : Option (Grid 11) := box36653_15_gram687_run0Rows.map Grid.ofRows
private theorem box36653_15_gram687_run0_eq : (box36653_15_gram685_right.bind (run row36653Orientation.signs 8 0x10844083814282414231432143803210428664536582408153804380318082508150)) = box36653_15_gram687_run0 := by decide +kernel

private def box36653_15_gram687_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram687_run0.bind (run row36653Orientation.signs 8 0x108440838142824142314321438032104286))).map Grid.toRows)
private def box36653_15_gram687_run8 : Option (Grid 11) := box36653_15_gram687_run8Rows.map Grid.ofRows
private theorem box36653_15_gram687_run8_eq : (box36653_15_gram687_run0.bind (run row36653Orientation.signs 8 0x108440838142824142314321438032104286)) = box36653_15_gram687_run8 := by decide +kernel

private def box36653_15_gram687_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram687_run8.bind (run row36653Orientation.signs 1 0x1084))).map Grid.toRows)
private def box36653_15_gram687_run16 : Option (Grid 11) := box36653_15_gram687_run16Rows.map Grid.ofRows
private theorem box36653_15_gram687_run16_eq : (box36653_15_gram687_run8.bind (run row36653Orientation.signs 1 0x1084)) = box36653_15_gram687_run16 := by decide +kernel

private theorem box36653_15_gram687_run : box36653_15_gram685_right.bind (run row36653Orientation.signs 17 0x10844083814282414231432143803210428664536582408153804380318082508150) = box36653_15_gram687_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x10844083814282414231432143803210428664536582408153804380318082508150 box36653_15_gram687_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x108440838142824142314321438032104286 box36653_15_gram687_run8_eq (box36653_15_gram687_run16_eq))

def box36653_15_gram687 : Tree 11 := .close 17 0x10844083814282414231432143803210428664536582408153804380318082508150
private theorem box36653_15_gram687_checked : box36653_15_gram687.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram685_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram687_run (by decide +kernel)

def box36653_15_gram685 : Tree 11 := .split 15 0x53a8a340a0834380a340a0834051a05254a1a285a1858250815021505310 0 8 (115145091884018) box36653_15_gram686 box36653_15_gram687
private theorem box36653_15_gram685_checked : box36653_15_gram685.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram684_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram685_run box36653_15_gram685_left_eq box36653_15_gram685_right_eq box36653_15_gram686_checked box36653_15_gram687_checked

private def box36653_15_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram684_right.bind (run row36653Orientation.signs 7 0x6120603253103210318081502150))).map Grid.toRows)
private def box36653_15_gram688_run0 : Option (Grid 11) := box36653_15_gram688_run0Rows.map Grid.ofRows
private theorem box36653_15_gram688_run0_eq : (box36653_15_gram684_right.bind (run row36653Orientation.signs 7 0x6120603253103210318081502150)) = box36653_15_gram688_run0 := by decide +kernel

private theorem box36653_15_gram688_run : box36653_15_gram684_right.bind (run row36653Orientation.signs 7 0x6120603253103210318081502150) = box36653_15_gram688_run0 :=
  box36653_15_gram688_run0_eq

private def box36653_15_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram688_run0 0 0 0 8 (115145091884018) false).map Grid.toRows)
private def box36653_15_gram688_left : Option (Grid 11) := box36653_15_gram688_leftRows.map Grid.ofRows
private theorem box36653_15_gram688_left_eq : splitChild? row36653Orientation.signs box36653_15_gram688_run0 0 0 0 8 (115145091884018) false = box36653_15_gram688_left := by decide +kernel

private def box36653_15_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram688_run0 0 0 0 8 (115145091884018) true).map Grid.toRows)
private def box36653_15_gram688_right : Option (Grid 11) := box36653_15_gram688_rightRows.map Grid.ofRows
private theorem box36653_15_gram688_right_eq : splitChild? row36653Orientation.signs box36653_15_gram688_run0 0 0 0 8 (115145091884018) true = box36653_15_gram688_right := by decide +kernel

private def box36653_15_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram688_left.bind (run row36653Orientation.signs 8 0x32414321324031204286645365828241324142314380428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_15_gram689_run0 : Option (Grid 11) := box36653_15_gram689_run0Rows.map Grid.ofRows
private theorem box36653_15_gram689_run0_eq : (box36653_15_gram688_left.bind (run row36653Orientation.signs 8 0x32414321324031204286645365828241324142314380428664536582408153804380318082508150)) = box36653_15_gram689_run0 := by decide +kernel

private def box36653_15_gram689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram689_run0.bind (run row36653Orientation.signs 8 0x324143213240312042866453658282413241423143804286))).map Grid.toRows)
private def box36653_15_gram689_run8 : Option (Grid 11) := box36653_15_gram689_run8Rows.map Grid.ofRows
private theorem box36653_15_gram689_run8_eq : (box36653_15_gram689_run0.bind (run row36653Orientation.signs 8 0x324143213240312042866453658282413241423143804286)) = box36653_15_gram689_run8 := by decide +kernel

private def box36653_15_gram689_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram689_run8.bind (run row36653Orientation.signs 4 0x3241432132403120))).map Grid.toRows)
private def box36653_15_gram689_run16 : Option (Grid 11) := box36653_15_gram689_run16Rows.map Grid.ofRows
private theorem box36653_15_gram689_run16_eq : (box36653_15_gram689_run8.bind (run row36653Orientation.signs 4 0x3241432132403120)) = box36653_15_gram689_run16 := by decide +kernel

private theorem box36653_15_gram689_run : box36653_15_gram688_left.bind (run row36653Orientation.signs 20 0x32414321324031204286645365828241324142314380428664536582408153804380318082508150) = box36653_15_gram689_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x32414321324031204286645365828241324142314380428664536582408153804380318082508150 box36653_15_gram689_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x324143213240312042866453658282413241423143804286 box36653_15_gram689_run8_eq (box36653_15_gram689_run16_eq))

def box36653_15_gram689 : Tree 11 := .close 20 0x32414321324031204286645365828241324142314380428664536582408153804380318082508150
private theorem box36653_15_gram689_checked : box36653_15_gram689.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram688_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram689_run (by decide +kernel)

private def box36653_15_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram688_right.bind (run row36653Orientation.signs 8 0x4210428640836453658240518241543142314321438042864051643154314380321053a8a3846184648340814380318082508150))).map Grid.toRows)
private def box36653_15_gram690_run0 : Option (Grid 11) := box36653_15_gram690_run0Rows.map Grid.ofRows
private theorem box36653_15_gram690_run0_eq : (box36653_15_gram688_right.bind (run row36653Orientation.signs 8 0x4210428640836453658240518241543142314321438042864051643154314380321053a8a3846184648340814380318082508150)) = box36653_15_gram690_run0 := by decide +kernel

private def box36653_15_gram690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram690_run0.bind (run row36653Orientation.signs 8 0x4210428640836453658240518241543142314321438042864051643154314380321053a8))).map Grid.toRows)
private def box36653_15_gram690_run8 : Option (Grid 11) := box36653_15_gram690_run8Rows.map Grid.ofRows
private theorem box36653_15_gram690_run8_eq : (box36653_15_gram690_run0.bind (run row36653Orientation.signs 8 0x4210428640836453658240518241543142314321438042864051643154314380321053a8)) = box36653_15_gram690_run8 := by decide +kernel

private def box36653_15_gram690_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram690_run8.bind (run row36653Orientation.signs 8 0x4210428640836453658240518241543142314321))).map Grid.toRows)
private def box36653_15_gram690_run16 : Option (Grid 11) := box36653_15_gram690_run16Rows.map Grid.ofRows
private theorem box36653_15_gram690_run16_eq : (box36653_15_gram690_run8.bind (run row36653Orientation.signs 8 0x4210428640836453658240518241543142314321)) = box36653_15_gram690_run16 := by decide +kernel

private def box36653_15_gram690_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram690_run16.bind (run row36653Orientation.signs 2 0x42104286))).map Grid.toRows)
private def box36653_15_gram690_run24 : Option (Grid 11) := box36653_15_gram690_run24Rows.map Grid.ofRows
private theorem box36653_15_gram690_run24_eq : (box36653_15_gram690_run16.bind (run row36653Orientation.signs 2 0x42104286)) = box36653_15_gram690_run24 := by decide +kernel

private theorem box36653_15_gram690_run : box36653_15_gram688_right.bind (run row36653Orientation.signs 26 0x4210428640836453658240518241543142314321438042864051643154314380321053a8a3846184648340814380318082508150) = box36653_15_gram690_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x4210428640836453658240518241543142314321438042864051643154314380321053a8a3846184648340814380318082508150 box36653_15_gram690_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x4210428640836453658240518241543142314321438042864051643154314380321053a8 box36653_15_gram690_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x4210428640836453658240518241543142314321 box36653_15_gram690_run16_eq (box36653_15_gram690_run24_eq)))

def box36653_15_gram690 : Tree 11 := .close 26 0x4210428640836453658240518241543142314321438042864051643154314380321053a8a3846184648340814380318082508150
private theorem box36653_15_gram690_checked : box36653_15_gram690.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram688_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram690_run (by decide +kernel)

def box36653_15_gram688 : Tree 11 := .split 7 0x6120603253103210318081502150 0 8 (115145091884018) box36653_15_gram689 box36653_15_gram690
private theorem box36653_15_gram688_checked : box36653_15_gram688.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram684_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram688_run box36653_15_gram688_left_eq box36653_15_gram688_right_eq box36653_15_gram689_checked box36653_15_gram690_checked

def box36653_15_gram684 : Tree 11 := .split 4 0xa384438031808150 0 5 (164259653656738) box36653_15_gram685 box36653_15_gram688
private theorem box36653_15_gram684_checked : box36653_15_gram684.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram676_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram684_run box36653_15_gram684_left_eq box36653_15_gram684_right_eq box36653_15_gram685_checked box36653_15_gram688_checked

def box36653_15_gram676 : Tree 11 := .split 0 0x0 5 8 (-78309170554478) box36653_15_gram677 box36653_15_gram684
private theorem box36653_15_gram676_checked : box36653_15_gram676.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram675_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram676_run box36653_15_gram676_left_eq box36653_15_gram676_right_eq box36653_15_gram677_checked box36653_15_gram684_checked

private def box36653_15_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram675_right.bind (run row36653Orientation.signs 3 0x648340834380))).map Grid.toRows)
private def box36653_15_gram691_run0 : Option (Grid 11) := box36653_15_gram691_run0Rows.map Grid.ofRows
private theorem box36653_15_gram691_run0_eq : (box36653_15_gram675_right.bind (run row36653Orientation.signs 3 0x648340834380)) = box36653_15_gram691_run0 := by decide +kernel

private theorem box36653_15_gram691_run : box36653_15_gram675_right.bind (run row36653Orientation.signs 3 0x648340834380) = box36653_15_gram691_run0 :=
  box36653_15_gram691_run0_eq

private def box36653_15_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram691_run0 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram691_left : Option (Grid 11) := box36653_15_gram691_leftRows.map Grid.ofRows
private theorem box36653_15_gram691_left_eq : splitChild? row36653Orientation.signs box36653_15_gram691_run0 0 0 5 8 (-78309170554478) false = box36653_15_gram691_left := by decide +kernel

private def box36653_15_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram691_run0 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram691_right : Option (Grid 11) := box36653_15_gram691_rightRows.map Grid.ofRows
private theorem box36653_15_gram691_right_eq : splitChild? row36653Orientation.signs box36653_15_gram691_run0 0 0 5 8 (-78309170554478) true = box36653_15_gram691_right := by decide +kernel

private def box36653_15_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram691_left.bind (run row36653Orientation.signs 8 0x312053a8a384605243803260652053104085605265803180))).map Grid.toRows)
private def box36653_15_gram692_run0 : Option (Grid 11) := box36653_15_gram692_run0Rows.map Grid.ofRows
private theorem box36653_15_gram692_run0_eq : (box36653_15_gram691_left.bind (run row36653Orientation.signs 8 0x312053a8a384605243803260652053104085605265803180)) = box36653_15_gram692_run0 := by decide +kernel

private def box36653_15_gram692_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram692_run0.bind (run row36653Orientation.signs 4 0x312053a8a3846052))).map Grid.toRows)
private def box36653_15_gram692_run8 : Option (Grid 11) := box36653_15_gram692_run8Rows.map Grid.ofRows
private theorem box36653_15_gram692_run8_eq : (box36653_15_gram692_run0.bind (run row36653Orientation.signs 4 0x312053a8a3846052)) = box36653_15_gram692_run8 := by decide +kernel

private theorem box36653_15_gram692_run : box36653_15_gram691_left.bind (run row36653Orientation.signs 12 0x312053a8a384605243803260652053104085605265803180) = box36653_15_gram692_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x312053a8a384605243803260652053104085605265803180 box36653_15_gram692_run0_eq (box36653_15_gram692_run8_eq)

private def box36653_15_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram692_run8 0 0 0 5 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram692_left : Option (Grid 11) := box36653_15_gram692_leftRows.map Grid.ofRows
private theorem box36653_15_gram692_left_eq : splitChild? row36653Orientation.signs box36653_15_gram692_run8 0 0 0 5 (164259653656738) false = box36653_15_gram692_left := by decide +kernel

private def box36653_15_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram692_run8 0 0 0 5 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram692_right : Option (Grid 11) := box36653_15_gram692_rightRows.map Grid.ofRows
private theorem box36653_15_gram692_right_eq : splitChild? row36653Orientation.signs box36653_15_gram692_run8 0 0 0 5 (164259653656738) true = box36653_15_gram692_right := by decide +kernel

private def box36653_15_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram692_left.bind (run row36653Orientation.signs 8 0x614061204086406361436152605264313150653053a8a354654360525431438031805360813065206120312053a86184a35460524051543131805360815021506520))).map Grid.toRows)
private def box36653_15_gram693_run0 : Option (Grid 11) := box36653_15_gram693_run0Rows.map Grid.ofRows
private theorem box36653_15_gram693_run0_eq : (box36653_15_gram692_left.bind (run row36653Orientation.signs 8 0x614061204086406361436152605264313150653053a8a354654360525431438031805360813065206120312053a86184a35460524051543131805360815021506520)) = box36653_15_gram693_run0 := by decide +kernel

private def box36653_15_gram693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram693_run0.bind (run row36653Orientation.signs 8 0x614061204086406361436152605264313150653053a8a354654360525431438031805360813065206120312053a86184a354))).map Grid.toRows)
private def box36653_15_gram693_run8 : Option (Grid 11) := box36653_15_gram693_run8Rows.map Grid.ofRows
private theorem box36653_15_gram693_run8_eq : (box36653_15_gram693_run0.bind (run row36653Orientation.signs 8 0x614061204086406361436152605264313150653053a8a354654360525431438031805360813065206120312053a86184a354)) = box36653_15_gram693_run8 := by decide +kernel

private def box36653_15_gram693_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram693_run8.bind (run row36653Orientation.signs 8 0x614061204086406361436152605264313150653053a8a35465436052543143803180))).map Grid.toRows)
private def box36653_15_gram693_run16 : Option (Grid 11) := box36653_15_gram693_run16Rows.map Grid.ofRows
private theorem box36653_15_gram693_run16_eq : (box36653_15_gram693_run8.bind (run row36653Orientation.signs 8 0x614061204086406361436152605264313150653053a8a35465436052543143803180)) = box36653_15_gram693_run16 := by decide +kernel

private def box36653_15_gram693_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram693_run16.bind (run row36653Orientation.signs 8 0x614061204086406361436152605264313150))).map Grid.toRows)
private def box36653_15_gram693_run24 : Option (Grid 11) := box36653_15_gram693_run24Rows.map Grid.ofRows
private theorem box36653_15_gram693_run24_eq : (box36653_15_gram693_run16.bind (run row36653Orientation.signs 8 0x614061204086406361436152605264313150)) = box36653_15_gram693_run24 := by decide +kernel

private def box36653_15_gram693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram693_run24.bind (run row36653Orientation.signs 1 0x6140))).map Grid.toRows)
private def box36653_15_gram693_run32 : Option (Grid 11) := box36653_15_gram693_run32Rows.map Grid.ofRows
private theorem box36653_15_gram693_run32_eq : (box36653_15_gram693_run24.bind (run row36653Orientation.signs 1 0x6140)) = box36653_15_gram693_run32 := by decide +kernel

private theorem box36653_15_gram693_run : box36653_15_gram692_left.bind (run row36653Orientation.signs 33 0x614061204086406361436152605264313150653053a8a354654360525431438031805360813065206120312053a86184a35460524051543131805360815021506520) = box36653_15_gram693_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x614061204086406361436152605264313150653053a8a354654360525431438031805360813065206120312053a86184a35460524051543131805360815021506520 box36653_15_gram693_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x614061204086406361436152605264313150653053a8a354654360525431438031805360813065206120312053a86184a354 box36653_15_gram693_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x614061204086406361436152605264313150653053a8a35465436052543143803180 box36653_15_gram693_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x614061204086406361436152605264313150 box36653_15_gram693_run24_eq (box36653_15_gram693_run32_eq))))

def box36653_15_gram693 : Tree 11 := .close 33 0x614061204086406361436152605264313150653053a8a354654360525431438031805360813065206120312053a86184a35460524051543131805360815021506520
private theorem box36653_15_gram693_checked : box36653_15_gram693.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram692_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram693_run (by decide +kernel)

private def box36653_15_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram692_right.bind (run row36653Orientation.signs 8 0x4086605240516531543153603160652061436052643143803180813065206120312053a840856184a354605240515431658031805360815021506520))).map Grid.toRows)
private def box36653_15_gram694_run0 : Option (Grid 11) := box36653_15_gram694_run0Rows.map Grid.ofRows
private theorem box36653_15_gram694_run0_eq : (box36653_15_gram692_right.bind (run row36653Orientation.signs 8 0x4086605240516531543153603160652061436052643143803180813065206120312053a840856184a354605240515431658031805360815021506520)) = box36653_15_gram694_run0 := by decide +kernel

private def box36653_15_gram694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram694_run0.bind (run row36653Orientation.signs 8 0x4086605240516531543153603160652061436052643143803180813065206120312053a840856184a3546052))).map Grid.toRows)
private def box36653_15_gram694_run8 : Option (Grid 11) := box36653_15_gram694_run8Rows.map Grid.ofRows
private theorem box36653_15_gram694_run8_eq : (box36653_15_gram694_run0.bind (run row36653Orientation.signs 8 0x4086605240516531543153603160652061436052643143803180813065206120312053a840856184a3546052)) = box36653_15_gram694_run8 := by decide +kernel

private def box36653_15_gram694_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram694_run8.bind (run row36653Orientation.signs 8 0x40866052405165315431536031606520614360526431438031808130))).map Grid.toRows)
private def box36653_15_gram694_run16 : Option (Grid 11) := box36653_15_gram694_run16Rows.map Grid.ofRows
private theorem box36653_15_gram694_run16_eq : (box36653_15_gram694_run8.bind (run row36653Orientation.signs 8 0x40866052405165315431536031606520614360526431438031808130)) = box36653_15_gram694_run16 := by decide +kernel

private def box36653_15_gram694_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram694_run16.bind (run row36653Orientation.signs 6 0x408660524051653154315360))).map Grid.toRows)
private def box36653_15_gram694_run24 : Option (Grid 11) := box36653_15_gram694_run24Rows.map Grid.ofRows
private theorem box36653_15_gram694_run24_eq : (box36653_15_gram694_run16.bind (run row36653Orientation.signs 6 0x408660524051653154315360)) = box36653_15_gram694_run24 := by decide +kernel

private theorem box36653_15_gram694_run : box36653_15_gram692_right.bind (run row36653Orientation.signs 30 0x4086605240516531543153603160652061436052643143803180813065206120312053a840856184a354605240515431658031805360815021506520) = box36653_15_gram694_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x4086605240516531543153603160652061436052643143803180813065206120312053a840856184a354605240515431658031805360815021506520 box36653_15_gram694_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x4086605240516531543153603160652061436052643143803180813065206120312053a840856184a3546052 box36653_15_gram694_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x40866052405165315431536031606520614360526431438031808130 box36653_15_gram694_run16_eq (box36653_15_gram694_run24_eq)))

def box36653_15_gram694 : Tree 11 := .close 30 0x4086605240516531543153603160652061436052643143803180813065206120312053a840856184a354605240515431658031805360815021506520
private theorem box36653_15_gram694_checked : box36653_15_gram694.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram692_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram694_run (by decide +kernel)

def box36653_15_gram692 : Tree 11 := .split 12 0x312053a8a384605243803260652053104085605265803180 0 5 (164259653656738) box36653_15_gram693 box36653_15_gram694
private theorem box36653_15_gram692_checked : box36653_15_gram692.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram691_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram692_run box36653_15_gram692_left_eq box36653_15_gram692_right_eq box36653_15_gram693_checked box36653_15_gram694_checked

private theorem box36653_15_gram695_run : box36653_15_gram691_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram691_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram691_right

private def box36653_15_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram691_right 0 0 0 5 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram695_left : Option (Grid 11) := box36653_15_gram695_leftRows.map Grid.ofRows
private theorem box36653_15_gram695_left_eq : splitChild? row36653Orientation.signs box36653_15_gram691_right 0 0 0 5 (164259653656738) false = box36653_15_gram695_left := by decide +kernel

private def box36653_15_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram691_right 0 0 0 5 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram695_right : Option (Grid 11) := box36653_15_gram695_rightRows.map Grid.ofRows
private theorem box36653_15_gram695_right_eq : splitChild? row36653Orientation.signs box36653_15_gram691_right 0 0 0 5 (164259653656738) true = box36653_15_gram695_right := by decide +kernel

private def box36653_15_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram695_left.bind (run row36653Orientation.signs 8 0x618453a8a38443805320612031203210318081502150))).map Grid.toRows)
private def box36653_15_gram696_run0 : Option (Grid 11) := box36653_15_gram696_run0Rows.map Grid.ofRows
private theorem box36653_15_gram696_run0_eq : (box36653_15_gram695_left.bind (run row36653Orientation.signs 8 0x618453a8a38443805320612031203210318081502150)) = box36653_15_gram696_run0 := by decide +kernel

private def box36653_15_gram696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram696_run0.bind (run row36653Orientation.signs 3 0x618453a8a384))).map Grid.toRows)
private def box36653_15_gram696_run8 : Option (Grid 11) := box36653_15_gram696_run8Rows.map Grid.ofRows
private theorem box36653_15_gram696_run8_eq : (box36653_15_gram696_run0.bind (run row36653Orientation.signs 3 0x618453a8a384)) = box36653_15_gram696_run8 := by decide +kernel

private theorem box36653_15_gram696_run : box36653_15_gram695_left.bind (run row36653Orientation.signs 11 0x618453a8a38443805320612031203210318081502150) = box36653_15_gram696_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x618453a8a38443805320612031203210318081502150 box36653_15_gram696_run0_eq (box36653_15_gram696_run8_eq)

private def box36653_15_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram696_run8 0 0 0 8 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram696_left : Option (Grid 11) := box36653_15_gram696_leftRows.map Grid.ofRows
private theorem box36653_15_gram696_left_eq : splitChild? row36653Orientation.signs box36653_15_gram696_run8 0 0 0 8 (139702372770378) false = box36653_15_gram696_left := by decide +kernel

private def box36653_15_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram696_run8 0 0 0 8 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram696_right : Option (Grid 11) := box36653_15_gram696_rightRows.map Grid.ofRows
private theorem box36653_15_gram696_right_eq : splitChild? row36653Orientation.signs box36653_15_gram696_run8 0 0 0 8 (139702372770378) true = box36653_15_gram696_right := by decide +kernel

private def box36653_15_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram696_left.bind (run row36653Orientation.signs 8 0x8350853053a8a35454315380438031808150))).map Grid.toRows)
private def box36653_15_gram697_run0 : Option (Grid 11) := box36653_15_gram697_run0Rows.map Grid.ofRows
private theorem box36653_15_gram697_run0_eq : (box36653_15_gram696_left.bind (run row36653Orientation.signs 8 0x8350853053a8a35454315380438031808150)) = box36653_15_gram697_run0 := by decide +kernel

private def box36653_15_gram697_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram697_run0.bind (run row36653Orientation.signs 1 0x8350))).map Grid.toRows)
private def box36653_15_gram697_run8 : Option (Grid 11) := box36653_15_gram697_run8Rows.map Grid.ofRows
private theorem box36653_15_gram697_run8_eq : (box36653_15_gram697_run0.bind (run row36653Orientation.signs 1 0x8350)) = box36653_15_gram697_run8 := by decide +kernel

private theorem box36653_15_gram697_run : box36653_15_gram696_left.bind (run row36653Orientation.signs 9 0x8350853053a8a35454315380438031808150) = box36653_15_gram697_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x8350853053a8a35454315380438031808150 box36653_15_gram697_run0_eq (box36653_15_gram697_run8_eq)

def box36653_15_gram697 : Tree 11 := .close 9 0x8350853053a8a35454315380438031808150
private theorem box36653_15_gram697_checked : box36653_15_gram697.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram696_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram697_run (by decide +kernel)

private def box36653_15_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram696_right.bind (run row36653Orientation.signs 8 0x40866485408560526531643154313150652053a843856184a35460526431543165805380438031808150))).map Grid.toRows)
private def box36653_15_gram698_run0 : Option (Grid 11) := box36653_15_gram698_run0Rows.map Grid.ofRows
private theorem box36653_15_gram698_run0_eq : (box36653_15_gram696_right.bind (run row36653Orientation.signs 8 0x40866485408560526531643154313150652053a843856184a35460526431543165805380438031808150)) = box36653_15_gram698_run0 := by decide +kernel

private def box36653_15_gram698_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram698_run0.bind (run row36653Orientation.signs 8 0x40866485408560526531643154313150652053a843856184a354))).map Grid.toRows)
private def box36653_15_gram698_run8 : Option (Grid 11) := box36653_15_gram698_run8Rows.map Grid.ofRows
private theorem box36653_15_gram698_run8_eq : (box36653_15_gram698_run0.bind (run row36653Orientation.signs 8 0x40866485408560526531643154313150652053a843856184a354)) = box36653_15_gram698_run8 := by decide +kernel

private def box36653_15_gram698_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram698_run8.bind (run row36653Orientation.signs 5 0x40866485408560526531))).map Grid.toRows)
private def box36653_15_gram698_run16 : Option (Grid 11) := box36653_15_gram698_run16Rows.map Grid.ofRows
private theorem box36653_15_gram698_run16_eq : (box36653_15_gram698_run8.bind (run row36653Orientation.signs 5 0x40866485408560526531)) = box36653_15_gram698_run16 := by decide +kernel

private theorem box36653_15_gram698_run : box36653_15_gram696_right.bind (run row36653Orientation.signs 21 0x40866485408560526531643154313150652053a843856184a35460526431543165805380438031808150) = box36653_15_gram698_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x40866485408560526531643154313150652053a843856184a35460526431543165805380438031808150 box36653_15_gram698_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x40866485408560526531643154313150652053a843856184a354 box36653_15_gram698_run8_eq (box36653_15_gram698_run16_eq))

def box36653_15_gram698 : Tree 11 := .close 21 0x40866485408560526531643154313150652053a843856184a35460526431543165805380438031808150
private theorem box36653_15_gram698_checked : box36653_15_gram698.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram696_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram698_run (by decide +kernel)

def box36653_15_gram696 : Tree 11 := .split 11 0x618453a8a38443805320612031203210318081502150 0 8 (139702372770378) box36653_15_gram697 box36653_15_gram698
private theorem box36653_15_gram696_checked : box36653_15_gram696.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram695_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram696_run box36653_15_gram696_left_eq box36653_15_gram696_right_eq box36653_15_gram697_checked box36653_15_gram698_checked

private def box36653_15_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram695_right.bind (run row36653Orientation.signs 8 0x6184643161846431652053a8a38461846483605243803180815081306520532061203120321060524051658031802150))).map Grid.toRows)
private def box36653_15_gram699_run0 : Option (Grid 11) := box36653_15_gram699_run0Rows.map Grid.ofRows
private theorem box36653_15_gram699_run0_eq : (box36653_15_gram695_right.bind (run row36653Orientation.signs 8 0x6184643161846431652053a8a38461846483605243803180815081306520532061203120321060524051658031802150)) = box36653_15_gram699_run0 := by decide +kernel

private def box36653_15_gram699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram699_run0.bind (run row36653Orientation.signs 8 0x6184643161846431652053a8a384618464836052438031808150813065205320))).map Grid.toRows)
private def box36653_15_gram699_run8 : Option (Grid 11) := box36653_15_gram699_run8Rows.map Grid.ofRows
private theorem box36653_15_gram699_run8_eq : (box36653_15_gram699_run0.bind (run row36653Orientation.signs 8 0x6184643161846431652053a8a384618464836052438031808150813065205320)) = box36653_15_gram699_run8 := by decide +kernel

private def box36653_15_gram699_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram699_run8.bind (run row36653Orientation.signs 8 0x6184643161846431652053a8a3846184))).map Grid.toRows)
private def box36653_15_gram699_run16 : Option (Grid 11) := box36653_15_gram699_run16Rows.map Grid.ofRows
private theorem box36653_15_gram699_run16_eq : (box36653_15_gram699_run8.bind (run row36653Orientation.signs 8 0x6184643161846431652053a8a3846184)) = box36653_15_gram699_run16 := by decide +kernel

private theorem box36653_15_gram699_run : box36653_15_gram695_right.bind (run row36653Orientation.signs 24 0x6184643161846431652053a8a38461846483605243803180815081306520532061203120321060524051658031802150) = box36653_15_gram699_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x6184643161846431652053a8a38461846483605243803180815081306520532061203120321060524051658031802150 box36653_15_gram699_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x6184643161846431652053a8a384618464836052438031808150813065205320 box36653_15_gram699_run8_eq (box36653_15_gram699_run16_eq))

private def box36653_15_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram699_run16 0 0 0 8 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram699_left : Option (Grid 11) := box36653_15_gram699_leftRows.map Grid.ofRows
private theorem box36653_15_gram699_left_eq : splitChild? row36653Orientation.signs box36653_15_gram699_run16 0 0 0 8 (139702372770378) false = box36653_15_gram699_left := by decide +kernel

private def box36653_15_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram699_run16 0 0 0 8 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram699_right : Option (Grid 11) := box36653_15_gram699_rightRows.map Grid.ofRows
private theorem box36653_15_gram699_right_eq : splitChild? row36653Orientation.signs box36653_15_gram699_run16 0 0 0 8 (139702372770378) true = box36653_15_gram699_right := by decide +kernel

private def box36653_15_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram699_left.bind (run row36653Orientation.signs 8 0x61406120408664856052405240516531643154314321438032606520321053a842866184a3546052405165316431543153804380318082508150))).map Grid.toRows)
private def box36653_15_gram700_run0 : Option (Grid 11) := box36653_15_gram700_run0Rows.map Grid.ofRows
private theorem box36653_15_gram700_run0_eq : (box36653_15_gram699_left.bind (run row36653Orientation.signs 8 0x61406120408664856052405240516531643154314321438032606520321053a842866184a3546052405165316431543153804380318082508150)) = box36653_15_gram700_run0 := by decide +kernel

private def box36653_15_gram700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram700_run0.bind (run row36653Orientation.signs 8 0x61406120408664856052405240516531643154314321438032606520321053a842866184a35460524051))).map Grid.toRows)
private def box36653_15_gram700_run8 : Option (Grid 11) := box36653_15_gram700_run8Rows.map Grid.ofRows
private theorem box36653_15_gram700_run8_eq : (box36653_15_gram700_run0.bind (run row36653Orientation.signs 8 0x61406120408664856052405240516531643154314321438032606520321053a842866184a35460524051)) = box36653_15_gram700_run8 := by decide +kernel

private def box36653_15_gram700_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram700_run8.bind (run row36653Orientation.signs 8 0x6140612040866485605240524051653164315431432143803260))).map Grid.toRows)
private def box36653_15_gram700_run16 : Option (Grid 11) := box36653_15_gram700_run16Rows.map Grid.ofRows
private theorem box36653_15_gram700_run16_eq : (box36653_15_gram700_run8.bind (run row36653Orientation.signs 8 0x6140612040866485605240524051653164315431432143803260)) = box36653_15_gram700_run16 := by decide +kernel

private def box36653_15_gram700_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram700_run16.bind (run row36653Orientation.signs 5 0x61406120408664856052))).map Grid.toRows)
private def box36653_15_gram700_run24 : Option (Grid 11) := box36653_15_gram700_run24Rows.map Grid.ofRows
private theorem box36653_15_gram700_run24_eq : (box36653_15_gram700_run16.bind (run row36653Orientation.signs 5 0x61406120408664856052)) = box36653_15_gram700_run24 := by decide +kernel

private theorem box36653_15_gram700_run : box36653_15_gram699_left.bind (run row36653Orientation.signs 29 0x61406120408664856052405240516531643154314321438032606520321053a842866184a3546052405165316431543153804380318082508150) = box36653_15_gram700_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x61406120408664856052405240516531643154314321438032606520321053a842866184a3546052405165316431543153804380318082508150 box36653_15_gram700_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x61406120408664856052405240516531643154314321438032606520321053a842866184a35460524051 box36653_15_gram700_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x6140612040866485605240524051653164315431432143803260 box36653_15_gram700_run16_eq (box36653_15_gram700_run24_eq)))

def box36653_15_gram700 : Tree 11 := .close 29 0x61406120408664856052405240516531643154314321438032606520321053a842866184a3546052405165316431543153804380318082508150
private theorem box36653_15_gram700_checked : box36653_15_gram700.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram699_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram700_run (by decide +kernel)

private def box36653_15_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram699_right.bind (run row36653Orientation.signs 8 0x5410548640866584406360524051653154314380652053a86184a354605240516431543165805380438031808150))).map Grid.toRows)
private def box36653_15_gram701_run0 : Option (Grid 11) := box36653_15_gram701_run0Rows.map Grid.ofRows
private theorem box36653_15_gram701_run0_eq : (box36653_15_gram699_right.bind (run row36653Orientation.signs 8 0x5410548640866584406360524051653154314380652053a86184a354605240516431543165805380438031808150)) = box36653_15_gram701_run0 := by decide +kernel

private def box36653_15_gram701_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram701_run0.bind (run row36653Orientation.signs 8 0x5410548640866584406360524051653154314380652053a86184a3546052))).map Grid.toRows)
private def box36653_15_gram701_run8 : Option (Grid 11) := box36653_15_gram701_run8Rows.map Grid.ofRows
private theorem box36653_15_gram701_run8_eq : (box36653_15_gram701_run0.bind (run row36653Orientation.signs 8 0x5410548640866584406360524051653154314380652053a86184a3546052)) = box36653_15_gram701_run8 := by decide +kernel

private def box36653_15_gram701_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram701_run8.bind (run row36653Orientation.signs 7 0x5410548640866584406360524051))).map Grid.toRows)
private def box36653_15_gram701_run16 : Option (Grid 11) := box36653_15_gram701_run16Rows.map Grid.ofRows
private theorem box36653_15_gram701_run16_eq : (box36653_15_gram701_run8.bind (run row36653Orientation.signs 7 0x5410548640866584406360524051)) = box36653_15_gram701_run16 := by decide +kernel

private theorem box36653_15_gram701_run : box36653_15_gram699_right.bind (run row36653Orientation.signs 23 0x5410548640866584406360524051653154314380652053a86184a354605240516431543165805380438031808150) = box36653_15_gram701_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x5410548640866584406360524051653154314380652053a86184a354605240516431543165805380438031808150 box36653_15_gram701_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x5410548640866584406360524051653154314380652053a86184a3546052 box36653_15_gram701_run8_eq (box36653_15_gram701_run16_eq))

def box36653_15_gram701 : Tree 11 := .close 23 0x5410548640866584406360524051653154314380652053a86184a354605240516431543165805380438031808150
private theorem box36653_15_gram701_checked : box36653_15_gram701.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram699_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram701_run (by decide +kernel)

def box36653_15_gram699 : Tree 11 := .split 24 0x6184643161846431652053a8a38461846483605243803180815081306520532061203120321060524051658031802150 0 8 (139702372770378) box36653_15_gram700 box36653_15_gram701
private theorem box36653_15_gram699_checked : box36653_15_gram699.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram695_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram699_run box36653_15_gram699_left_eq box36653_15_gram699_right_eq box36653_15_gram700_checked box36653_15_gram701_checked

def box36653_15_gram695 : Tree 11 := .split 0 0x0 0 5 (164259653656738) box36653_15_gram696 box36653_15_gram699
private theorem box36653_15_gram695_checked : box36653_15_gram695.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram691_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram695_run box36653_15_gram695_left_eq box36653_15_gram695_right_eq box36653_15_gram696_checked box36653_15_gram699_checked

def box36653_15_gram691 : Tree 11 := .split 3 0x648340834380 5 8 (-78309170554478) box36653_15_gram692 box36653_15_gram695
private theorem box36653_15_gram691_checked : box36653_15_gram691.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram675_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram691_run box36653_15_gram691_left_eq box36653_15_gram691_right_eq box36653_15_gram692_checked box36653_15_gram695_checked

def box36653_15_gram675 : Tree 11 := .split 2 0x42512150 0 8 (127423732327198) box36653_15_gram676 box36653_15_gram691
theorem box36653_15_gram675_checked : box36653_15_gram675.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram674_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram675_run box36653_15_gram675_left_eq box36653_15_gram675_right_eq box36653_15_gram676_checked box36653_15_gram691_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
