module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_26_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram738_left.bind (run row12112Orientation.signs 5 0x50635162653261326032))).map Grid.toRows)
private def box12112_26_gram739_run0 : Option (Grid 12) := box12112_26_gram739_run0Rows.map Grid.ofRows
private theorem box12112_26_gram739_run0_eq : (box12112_26_gram738_left.bind (run row12112Orientation.signs 5 0x50635162653261326032)) = box12112_26_gram739_run0 := by decide +kernel

private theorem box12112_26_gram739_run : box12112_26_gram738_left.bind (run row12112Orientation.signs 5 0x50635162653261326032) = box12112_26_gram739_run0 :=
  box12112_26_gram739_run0_eq

private def box12112_26_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram739_run0 0 0 2 8 (-140865401964690) false).map Grid.toRows)
private def box12112_26_gram739_left : Option (Grid 12) := box12112_26_gram739_leftRows.map Grid.ofRows
private theorem box12112_26_gram739_left_eq : splitChild? row12112Orientation.signs box12112_26_gram739_run0 0 0 2 8 (-140865401964690) false = box12112_26_gram739_left := by decide +kernel

private def box12112_26_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram739_run0 0 0 2 8 (-140865401964690) true).map Grid.toRows)
private def box12112_26_gram739_right : Option (Grid 12) := box12112_26_gram739_rightRows.map Grid.ofRows
private theorem box12112_26_gram739_right_eq : splitChild? row12112Orientation.signs box12112_26_gram739_run0 0 0 2 8 (-140865401964690) true = box12112_26_gram739_right := by decide +kernel

private def box12112_26_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram739_left.bind (run row12112Orientation.signs 3 0xb1627285b263))).map Grid.toRows)
private def box12112_26_gram740_run0 : Option (Grid 12) := box12112_26_gram740_run0Rows.map Grid.ofRows
private theorem box12112_26_gram740_run0_eq : (box12112_26_gram739_left.bind (run row12112Orientation.signs 3 0xb1627285b263)) = box12112_26_gram740_run0 := by decide +kernel

private theorem box12112_26_gram740_run : box12112_26_gram739_left.bind (run row12112Orientation.signs 3 0xb1627285b263) = box12112_26_gram740_run0 :=
  box12112_26_gram740_run0_eq

private def box12112_26_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram740_run0 0 0 2 3 (65247151483607) false).map Grid.toRows)
private def box12112_26_gram740_left : Option (Grid 12) := box12112_26_gram740_leftRows.map Grid.ofRows
private theorem box12112_26_gram740_left_eq : splitChild? row12112Orientation.signs box12112_26_gram740_run0 0 0 2 3 (65247151483607) false = box12112_26_gram740_left := by decide +kernel

private def box12112_26_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram740_run0 0 0 2 3 (65247151483607) true).map Grid.toRows)
private def box12112_26_gram740_right : Option (Grid 12) := box12112_26_gram740_rightRows.map Grid.ofRows
private theorem box12112_26_gram740_right_eq : splitChild? row12112Orientation.signs box12112_26_gram740_run0 0 0 2 3 (65247151483607) true = box12112_26_gram740_right := by decide +kernel

private def box12112_26_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram740_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37290714031b263b3727032439192717285918375217285b263936292717521b38772839183718386739362906281528052b83281325132503292712130))).map Grid.toRows)
private def box12112_26_gram741_run0 : Option (Grid 12) := box12112_26_gram741_run0Rows.map Grid.ofRows
private theorem box12112_26_gram741_run0_eq : (box12112_26_gram740_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37290714031b263b3727032439192717285918375217285b263936292717521b38772839183718386739362906281528052b83281325132503292712130)) = box12112_26_gram741_run0 := by decide +kernel

private def box12112_26_gram741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram741_run0.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b372b263b372))).map Grid.toRows)
private def box12112_26_gram741_run32 : Option (Grid 12) := box12112_26_gram741_run32Rows.map Grid.ofRows
private theorem box12112_26_gram741_run32_eq : (box12112_26_gram741_run0.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b372b263b372)) = box12112_26_gram741_run32 := by decide +kernel

private theorem box12112_26_gram741_run : box12112_26_gram740_left.bind (run row12112Orientation.signs 44 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37290714031b263b3727032439192717285918375217285b263936292717521b38772839183718386739362906281528052b83281325132503292712130) = box12112_26_gram741_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37290714031b263b3727032439192717285918375217285b263936292717521b38772839183718386739362906281528052b83281325132503292712130 box12112_26_gram741_run0_eq (box12112_26_gram741_run32_eq)

private def box12112_26_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram741_run32 0 0 3 6 (31898843939491) false).map Grid.toRows)
private def box12112_26_gram741_left : Option (Grid 12) := box12112_26_gram741_leftRows.map Grid.ofRows
private theorem box12112_26_gram741_left_eq : splitChild? row12112Orientation.signs box12112_26_gram741_run32 0 0 3 6 (31898843939491) false = box12112_26_gram741_left := by decide +kernel

private def box12112_26_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram741_run32 0 0 3 6 (31898843939491) true).map Grid.toRows)
private def box12112_26_gram741_right : Option (Grid 12) := box12112_26_gram741_rightRows.map Grid.ofRows
private theorem box12112_26_gram741_right_eq : splitChild? row12112Orientation.signs box12112_26_gram741_run32 0 0 3 6 (31898843939491) true = box12112_26_gram741_right := by decide +kernel

private def box12112_26_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram741_left.bind (run row12112Orientation.signs 32 0xb142b432428184618231432142968196928661948193b1729362648186908490648092869086b263b37284919071903186909183b2637063b372936290628632763261326032))).map Grid.toRows)
private def box12112_26_gram742_run0 : Option (Grid 12) := box12112_26_gram742_run0Rows.map Grid.ofRows
private theorem box12112_26_gram742_run0_eq : (box12112_26_gram741_left.bind (run row12112Orientation.signs 32 0xb142b432428184618231432142968196928661948193b1729362648186908490648092869086b263b37284919071903186909183b2637063b372936290628632763261326032)) = box12112_26_gram742_run0 := by decide +kernel

private def box12112_26_gram742_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram742_run0.bind (run row12112Orientation.signs 3 0xb142b4324281))).map Grid.toRows)
private def box12112_26_gram742_run32 : Option (Grid 12) := box12112_26_gram742_run32Rows.map Grid.ofRows
private theorem box12112_26_gram742_run32_eq : (box12112_26_gram742_run0.bind (run row12112Orientation.signs 3 0xb142b4324281)) = box12112_26_gram742_run32 := by decide +kernel

private theorem box12112_26_gram742_run : box12112_26_gram741_left.bind (run row12112Orientation.signs 35 0xb142b432428184618231432142968196928661948193b1729362648186908490648092869086b263b37284919071903186909183b2637063b372936290628632763261326032) = box12112_26_gram742_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb142b432428184618231432142968196928661948193b1729362648186908490648092869086b263b37284919071903186909183b2637063b372936290628632763261326032 box12112_26_gram742_run0_eq (box12112_26_gram742_run32_eq)

def box12112_26_gram742 : Tree 12 := .close 35 0xb142b432428184618231432142968196928661948193b1729362648186908490648092869086b263b37284919071903186909183b2637063b372936290628632763261326032
private theorem box12112_26_gram742_checked : box12112_26_gram742.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram741_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram742_run (by decide +kernel)

private def box12112_26_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram741_right.bind (run row12112Orientation.signs 32 0xb142b432b132425154ba42636453b432432154ba4296b43264514251643054bab563b372b4324210b263b3724031b263b37243919183b263b3729362653261326032))).map Grid.toRows)
private def box12112_26_gram743_run0 : Option (Grid 12) := box12112_26_gram743_run0Rows.map Grid.ofRows
private theorem box12112_26_gram743_run0_eq : (box12112_26_gram741_right.bind (run row12112Orientation.signs 32 0xb142b432b132425154ba42636453b432432154ba4296b43264514251643054bab563b372b4324210b263b3724031b263b37243919183b263b3729362653261326032)) = box12112_26_gram743_run0 := by decide +kernel

private def box12112_26_gram743_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram743_run0.bind (run row12112Orientation.signs 1 0xb142))).map Grid.toRows)
private def box12112_26_gram743_run32 : Option (Grid 12) := box12112_26_gram743_run32Rows.map Grid.ofRows
private theorem box12112_26_gram743_run32_eq : (box12112_26_gram743_run0.bind (run row12112Orientation.signs 1 0xb142)) = box12112_26_gram743_run32 := by decide +kernel

private theorem box12112_26_gram743_run : box12112_26_gram741_right.bind (run row12112Orientation.signs 33 0xb142b432b132425154ba42636453b432432154ba4296b43264514251643054bab563b372b4324210b263b3724031b263b37243919183b263b3729362653261326032) = box12112_26_gram743_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb142b432b132425154ba42636453b432432154ba4296b43264514251643054bab563b372b4324210b263b3724031b263b37243919183b263b3729362653261326032 box12112_26_gram743_run0_eq (box12112_26_gram743_run32_eq)

def box12112_26_gram743 : Tree 12 := .close 33 0xb142b432b132425154ba42636453b432432154ba4296b43264514251643054bab563b372b4324210b263b3724031b263b37243919183b263b3729362653261326032
private theorem box12112_26_gram743_checked : box12112_26_gram743.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram741_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram743_run (by decide +kernel)

def box12112_26_gram741 : Tree 12 := .split 44 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37290714031b263b3727032439192717285918375217285b263936292717521b38772839183718386739362906281528052b83281325132503292712130 3 6 (31898843939491) box12112_26_gram742 box12112_26_gram743
private theorem box12112_26_gram741_checked : box12112_26_gram741.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram740_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram741_run box12112_26_gram741_left_eq box12112_26_gram741_right_eq box12112_26_gram742_checked box12112_26_gram743_checked

private def box12112_26_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram740_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram744_run0 : Option (Grid 12) := box12112_26_gram744_run0Rows.map Grid.ofRows
private theorem box12112_26_gram744_run0_eq : (box12112_26_gram740_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram744_run0 := by decide +kernel

private theorem box12112_26_gram744_run : box12112_26_gram740_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram744_run0 :=
  box12112_26_gram744_run0_eq

def box12112_26_gram744 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram744_checked : box12112_26_gram744.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram740_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram744_run (by decide +kernel)

def box12112_26_gram740 : Tree 12 := .split 3 0xb1627285b263 2 3 (65247151483607) box12112_26_gram741 box12112_26_gram744
private theorem box12112_26_gram740_checked : box12112_26_gram740.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram739_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram740_run box12112_26_gram740_left_eq box12112_26_gram740_right_eq box12112_26_gram741_checked box12112_26_gram744_checked

private theorem box12112_26_gram745_run : box12112_26_gram739_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram739_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram739_right

private def box12112_26_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram739_right 0 0 2 3 (65247151483607) false).map Grid.toRows)
private def box12112_26_gram745_left : Option (Grid 12) := box12112_26_gram745_leftRows.map Grid.ofRows
private theorem box12112_26_gram745_left_eq : splitChild? row12112Orientation.signs box12112_26_gram739_right 0 0 2 3 (65247151483607) false = box12112_26_gram745_left := by decide +kernel

private def box12112_26_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram739_right 0 0 2 3 (65247151483607) true).map Grid.toRows)
private def box12112_26_gram745_right : Option (Grid 12) := box12112_26_gram745_rightRows.map Grid.ofRows
private theorem box12112_26_gram745_right_eq : splitChild? row12112Orientation.signs box12112_26_gram739_right 0 0 2 3 (65247151483607) true = box12112_26_gram745_right := by decide +kernel

private def box12112_26_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram745_left.bind (run row12112Orientation.signs 9 0x728575217285752172857283b16251322130))).map Grid.toRows)
private def box12112_26_gram746_run0 : Option (Grid 12) := box12112_26_gram746_run0Rows.map Grid.ofRows
private theorem box12112_26_gram746_run0_eq : (box12112_26_gram745_left.bind (run row12112Orientation.signs 9 0x728575217285752172857283b16251322130)) = box12112_26_gram746_run0 := by decide +kernel

private theorem box12112_26_gram746_run : box12112_26_gram745_left.bind (run row12112Orientation.signs 9 0x728575217285752172857283b16251322130) = box12112_26_gram746_run0 :=
  box12112_26_gram746_run0_eq

private def box12112_26_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram746_run0 0 0 3 6 (31898843939491) false).map Grid.toRows)
private def box12112_26_gram746_left : Option (Grid 12) := box12112_26_gram746_leftRows.map Grid.ofRows
private theorem box12112_26_gram746_left_eq : splitChild? row12112Orientation.signs box12112_26_gram746_run0 0 0 3 6 (31898843939491) false = box12112_26_gram746_left := by decide +kernel

private def box12112_26_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram746_run0 0 0 3 6 (31898843939491) true).map Grid.toRows)
private def box12112_26_gram746_right : Option (Grid 12) := box12112_26_gram746_rightRows.map Grid.ofRows
private theorem box12112_26_gram746_right_eq : splitChild? row12112Orientation.signs box12112_26_gram746_run0 0 0 3 6 (31898843939491) true = box12112_26_gram746_right := by decide +kernel

private theorem box12112_26_gram747_run : box12112_26_gram746_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram746_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram746_left

private def box12112_26_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram746_left 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram747_left : Option (Grid 12) := box12112_26_gram747_leftRows.map Grid.ofRows
private theorem box12112_26_gram747_left_eq : splitChild? row12112Orientation.signs box12112_26_gram746_left 0 0 2 8 (-129547090978454) false = box12112_26_gram747_left := by decide +kernel

private def box12112_26_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram746_left 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram747_right : Option (Grid 12) := box12112_26_gram747_rightRows.map Grid.ofRows
private theorem box12112_26_gram747_right_eq : splitChild? row12112Orientation.signs box12112_26_gram746_left 0 0 2 8 (-129547090978454) true = box12112_26_gram747_right := by decide +kernel

private def box12112_26_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram747_left.bind (run row12112Orientation.signs 32 0x7285b263b3727521b263b37271327285b263b37275217285b263b372713275217285b263b372b263b372713275217285b263b372713275217285b263752172857283718381528132))).map Grid.toRows)
private def box12112_26_gram748_run0 : Option (Grid 12) := box12112_26_gram748_run0Rows.map Grid.ofRows
private theorem box12112_26_gram748_run0_eq : (box12112_26_gram747_left.bind (run row12112Orientation.signs 32 0x7285b263b3727521b263b37271327285b263b37275217285b263b372713275217285b263b372b263b372713275217285b263b372713275217285b263752172857283718381528132)) = box12112_26_gram748_run0 := by decide +kernel

private def box12112_26_gram748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram748_run0.bind (run row12112Orientation.signs 4 0x7285b263b3727521))).map Grid.toRows)
private def box12112_26_gram748_run32 : Option (Grid 12) := box12112_26_gram748_run32Rows.map Grid.ofRows
private theorem box12112_26_gram748_run32_eq : (box12112_26_gram748_run0.bind (run row12112Orientation.signs 4 0x7285b263b3727521)) = box12112_26_gram748_run32 := by decide +kernel

private theorem box12112_26_gram748_run : box12112_26_gram747_left.bind (run row12112Orientation.signs 36 0x7285b263b3727521b263b37271327285b263b37275217285b263b372713275217285b263b372b263b372713275217285b263b372713275217285b263752172857283718381528132) = box12112_26_gram748_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x7285b263b3727521b263b37271327285b263b37275217285b263b372713275217285b263b372b263b372713275217285b263b372713275217285b263752172857283718381528132 box12112_26_gram748_run0_eq (box12112_26_gram748_run32_eq)

private def box12112_26_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram748_run32 0 0 2 3 (58986341586727) false).map Grid.toRows)
private def box12112_26_gram748_left : Option (Grid 12) := box12112_26_gram748_leftRows.map Grid.ofRows
private theorem box12112_26_gram748_left_eq : splitChild? row12112Orientation.signs box12112_26_gram748_run32 0 0 2 3 (58986341586727) false = box12112_26_gram748_left := by decide +kernel

private def box12112_26_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram748_run32 0 0 2 3 (58986341586727) true).map Grid.toRows)
private def box12112_26_gram748_right : Option (Grid 12) := box12112_26_gram748_rightRows.map Grid.ofRows
private theorem box12112_26_gram748_right_eq : splitChild? row12112Orientation.signs box12112_26_gram748_run32 0 0 2 3 (58986341586727) true = box12112_26_gram748_right := by decide +kernel

private def box12112_26_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram748_left.bind (run row12112Orientation.signs 19 0xa0525032a2b1a051532151bab1a5a1949183b563b263b37293626532b1325132503292712130))).map Grid.toRows)
private def box12112_26_gram749_run0 : Option (Grid 12) := box12112_26_gram749_run0Rows.map Grid.ofRows
private theorem box12112_26_gram749_run0_eq : (box12112_26_gram748_left.bind (run row12112Orientation.signs 19 0xa0525032a2b1a051532151bab1a5a1949183b563b263b37293626532b1325132503292712130)) = box12112_26_gram749_run0 := by decide +kernel

private theorem box12112_26_gram749_run : box12112_26_gram748_left.bind (run row12112Orientation.signs 19 0xa0525032a2b1a051532151bab1a5a1949183b563b263b37293626532b1325132503292712130) = box12112_26_gram749_run0 :=
  box12112_26_gram749_run0_eq

def box12112_26_gram749 : Tree 12 := .close 19 0xa0525032a2b1a051532151bab1a5a1949183b563b263b37293626532b1325132503292712130
private theorem box12112_26_gram749_checked : box12112_26_gram749.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram748_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram749_run (by decide +kernel)

private def box12112_26_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram748_right.bind (run row12112Orientation.signs 25 0x51bab1a4a194b563a982a152b432a2b143919271a251b3214210b1a5a19472839183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_26_gram750_run0 : Option (Grid 12) := box12112_26_gram750_run0Rows.map Grid.ofRows
private theorem box12112_26_gram750_run0_eq : (box12112_26_gram748_right.bind (run row12112Orientation.signs 25 0x51bab1a4a194b563a982a152b432a2b143919271a251b3214210b1a5a19472839183b56393626532b1328132513292712130)) = box12112_26_gram750_run0 := by decide +kernel

private theorem box12112_26_gram750_run : box12112_26_gram748_right.bind (run row12112Orientation.signs 25 0x51bab1a4a194b563a982a152b432a2b143919271a251b3214210b1a5a19472839183b56393626532b1328132513292712130) = box12112_26_gram750_run0 :=
  box12112_26_gram750_run0_eq

def box12112_26_gram750 : Tree 12 := .close 25 0x51bab1a4a194b563a982a152b432a2b143919271a251b3214210b1a5a19472839183b56393626532b1328132513292712130
private theorem box12112_26_gram750_checked : box12112_26_gram750.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram748_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram750_run (by decide +kernel)

def box12112_26_gram748 : Tree 12 := .split 36 0x7285b263b3727521b263b37271327285b263b37275217285b263b372713275217285b263b372b263b372713275217285b263b372713275217285b263752172857283718381528132 2 3 (58986341586727) box12112_26_gram749 box12112_26_gram750
private theorem box12112_26_gram748_checked : box12112_26_gram748.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram747_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram748_run box12112_26_gram748_left_eq box12112_26_gram748_right_eq box12112_26_gram749_checked box12112_26_gram750_checked

private def box12112_26_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram747_right.bind (run row12112Orientation.signs 7 0xb372b263b372b263815272835382))).map Grid.toRows)
private def box12112_26_gram751_run0 : Option (Grid 12) := box12112_26_gram751_run0Rows.map Grid.ofRows
private theorem box12112_26_gram751_run0_eq : (box12112_26_gram747_right.bind (run row12112Orientation.signs 7 0xb372b263b372b263815272835382)) = box12112_26_gram751_run0 := by decide +kernel

private theorem box12112_26_gram751_run : box12112_26_gram747_right.bind (run row12112Orientation.signs 7 0xb372b263b372b263815272835382) = box12112_26_gram751_run0 :=
  box12112_26_gram751_run0_eq

private def box12112_26_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram751_run0 0 0 2 3 (58986341586727) false).map Grid.toRows)
private def box12112_26_gram751_left : Option (Grid 12) := box12112_26_gram751_leftRows.map Grid.ofRows
private theorem box12112_26_gram751_left_eq : splitChild? row12112Orientation.signs box12112_26_gram751_run0 0 0 2 3 (58986341586727) false = box12112_26_gram751_left := by decide +kernel

private def box12112_26_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram751_run0 0 0 2 3 (58986341586727) true).map Grid.toRows)
private def box12112_26_gram751_right : Option (Grid 12) := box12112_26_gram751_rightRows.map Grid.ofRows
private theorem box12112_26_gram751_right_eq : splitChild? row12112Orientation.signs box12112_26_gram751_run0 0 0 2 3 (58986341586727) true = box12112_26_gram751_right := by decide +kernel

private def box12112_26_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram751_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563518293626532b132813292712130))).map Grid.toRows)
private def box12112_26_gram752_run0 : Option (Grid 12) := box12112_26_gram752_run0Rows.map Grid.ofRows
private theorem box12112_26_gram752_run0_eq : (box12112_26_gram751_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563518293626532b132813292712130)) = box12112_26_gram752_run0 := by decide +kernel

private theorem box12112_26_gram752_run : box12112_26_gram751_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563518293626532b132813292712130) = box12112_26_gram752_run0 :=
  box12112_26_gram752_run0_eq

def box12112_26_gram752 : Tree 12 := .close 11 0xb1a5a1949183b563518293626532b132813292712130
private theorem box12112_26_gram752_checked : box12112_26_gram752.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram751_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram752_run (by decide +kernel)

private def box12112_26_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram751_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_26_gram753_run0 : Option (Grid 12) := box12112_26_gram753_run0Rows.map Grid.ofRows
private theorem box12112_26_gram753_run0_eq : (box12112_26_gram751_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130)) = box12112_26_gram753_run0 := by decide +kernel

private theorem box12112_26_gram753_run : box12112_26_gram751_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130) = box12112_26_gram753_run0 :=
  box12112_26_gram753_run0_eq

def box12112_26_gram753 : Tree 12 := .close 11 0xb1a5a1949183b56393626532b1328132513292712130
private theorem box12112_26_gram753_checked : box12112_26_gram753.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram751_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram753_run (by decide +kernel)

def box12112_26_gram751 : Tree 12 := .split 7 0xb372b263b372b263815272835382 2 3 (58986341586727) box12112_26_gram752 box12112_26_gram753
private theorem box12112_26_gram751_checked : box12112_26_gram751.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram747_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram751_run box12112_26_gram751_left_eq box12112_26_gram751_right_eq box12112_26_gram752_checked box12112_26_gram753_checked

def box12112_26_gram747 : Tree 12 := .split 0 0x0 2 8 (-129547090978454) box12112_26_gram748 box12112_26_gram751
private theorem box12112_26_gram747_checked : box12112_26_gram747.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram746_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram747_run box12112_26_gram747_left_eq box12112_26_gram747_right_eq box12112_26_gram748_checked box12112_26_gram751_checked

private theorem box12112_26_gram754_run : box12112_26_gram746_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram746_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram746_right

private def box12112_26_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram746_right 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram754_left : Option (Grid 12) := box12112_26_gram754_leftRows.map Grid.ofRows
private theorem box12112_26_gram754_left_eq : splitChild? row12112Orientation.signs box12112_26_gram746_right 0 0 2 8 (-129547090978454) false = box12112_26_gram754_left := by decide +kernel

private def box12112_26_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram746_right 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram754_right : Option (Grid 12) := box12112_26_gram754_rightRows.map Grid.ofRows
private theorem box12112_26_gram754_right_eq : splitChild? row12112Orientation.signs box12112_26_gram746_right 0 0 2 8 (-129547090978454) true = box12112_26_gram754_right := by decide +kernel

private def box12112_26_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram754_left.bind (run row12112Orientation.signs 19 0xb263b3727285b263b3727521b263b37271327285b263b3727521728572837183b26381528132))).map Grid.toRows)
private def box12112_26_gram755_run0 : Option (Grid 12) := box12112_26_gram755_run0Rows.map Grid.ofRows
private theorem box12112_26_gram755_run0_eq : (box12112_26_gram754_left.bind (run row12112Orientation.signs 19 0xb263b3727285b263b3727521b263b37271327285b263b3727521728572837183b26381528132)) = box12112_26_gram755_run0 := by decide +kernel

private theorem box12112_26_gram755_run : box12112_26_gram754_left.bind (run row12112Orientation.signs 19 0xb263b3727285b263b3727521b263b37271327285b263b3727521728572837183b26381528132) = box12112_26_gram755_run0 :=
  box12112_26_gram755_run0_eq

private def box12112_26_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram755_run0 0 0 2 3 (58986341586727) false).map Grid.toRows)
private def box12112_26_gram755_left : Option (Grid 12) := box12112_26_gram755_leftRows.map Grid.ofRows
private theorem box12112_26_gram755_left_eq : splitChild? row12112Orientation.signs box12112_26_gram755_run0 0 0 2 3 (58986341586727) false = box12112_26_gram755_left := by decide +kernel

private def box12112_26_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram755_run0 0 0 2 3 (58986341586727) true).map Grid.toRows)
private def box12112_26_gram755_right : Option (Grid 12) := box12112_26_gram755_rightRows.map Grid.ofRows
private theorem box12112_26_gram755_right_eq : splitChild? row12112Orientation.signs box12112_26_gram755_run0 0 0 2 3 (58986341586727) true = box12112_26_gram755_right := by decide +kernel

private def box12112_26_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram755_left.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b563b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_26_gram756_run0 : Option (Grid 12) := box12112_26_gram756_run0Rows.map Grid.ofRows
private theorem box12112_26_gram756_run0_eq : (box12112_26_gram755_left.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b563b37293626532b1328132513292712130)) = box12112_26_gram756_run0 := by decide +kernel

private theorem box12112_26_gram756_run : box12112_26_gram755_left.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b563b37293626532b1328132513292712130) = box12112_26_gram756_run0 :=
  box12112_26_gram756_run0_eq

def box12112_26_gram756 : Tree 12 := .close 13 0x51bab1a5a1949183b563b37293626532b1328132513292712130
private theorem box12112_26_gram756_checked : box12112_26_gram756.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram755_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram756_run (by decide +kernel)

private def box12112_26_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram755_right.bind (run row12112Orientation.signs 28 0xb1a4a194a982a152b432b132a2b143919271a251b321b1a5a194728391837183b563b2634253b37293626532b13281325132927121304210))).map Grid.toRows)
private def box12112_26_gram757_run0 : Option (Grid 12) := box12112_26_gram757_run0Rows.map Grid.ofRows
private theorem box12112_26_gram757_run0_eq : (box12112_26_gram755_right.bind (run row12112Orientation.signs 28 0xb1a4a194a982a152b432b132a2b143919271a251b321b1a5a194728391837183b563b2634253b37293626532b13281325132927121304210)) = box12112_26_gram757_run0 := by decide +kernel

private theorem box12112_26_gram757_run : box12112_26_gram755_right.bind (run row12112Orientation.signs 28 0xb1a4a194a982a152b432b132a2b143919271a251b321b1a5a194728391837183b563b2634253b37293626532b13281325132927121304210) = box12112_26_gram757_run0 :=
  box12112_26_gram757_run0_eq

def box12112_26_gram757 : Tree 12 := .close 28 0xb1a4a194a982a152b432b132a2b143919271a251b321b1a5a194728391837183b563b2634253b37293626532b13281325132927121304210
private theorem box12112_26_gram757_checked : box12112_26_gram757.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram755_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram757_run (by decide +kernel)

def box12112_26_gram755 : Tree 12 := .split 19 0xb263b3727285b263b3727521b263b37271327285b263b3727521728572837183b26381528132 2 3 (58986341586727) box12112_26_gram756 box12112_26_gram757
private theorem box12112_26_gram755_checked : box12112_26_gram755.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram754_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram755_run box12112_26_gram755_left_eq box12112_26_gram755_right_eq box12112_26_gram756_checked box12112_26_gram757_checked

private def box12112_26_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram754_right.bind (run row12112Orientation.signs 10 0x9183b372b263b372936292717283b26353828152))).map Grid.toRows)
private def box12112_26_gram758_run0 : Option (Grid 12) := box12112_26_gram758_run0Rows.map Grid.ofRows
private theorem box12112_26_gram758_run0_eq : (box12112_26_gram754_right.bind (run row12112Orientation.signs 10 0x9183b372b263b372936292717283b26353828152)) = box12112_26_gram758_run0 := by decide +kernel

private theorem box12112_26_gram758_run : box12112_26_gram754_right.bind (run row12112Orientation.signs 10 0x9183b372b263b372936292717283b26353828152) = box12112_26_gram758_run0 :=
  box12112_26_gram758_run0_eq

private def box12112_26_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram758_run0 0 0 2 3 (58986341586727) false).map Grid.toRows)
private def box12112_26_gram758_left : Option (Grid 12) := box12112_26_gram758_leftRows.map Grid.ofRows
private theorem box12112_26_gram758_left_eq : splitChild? row12112Orientation.signs box12112_26_gram758_run0 0 0 2 3 (58986341586727) false = box12112_26_gram758_left := by decide +kernel

private def box12112_26_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram758_run0 0 0 2 3 (58986341586727) true).map Grid.toRows)
private def box12112_26_gram758_right : Option (Grid 12) := box12112_26_gram758_rightRows.map Grid.ofRows
private theorem box12112_26_gram758_right_eq : splitChild? row12112Orientation.signs box12112_26_gram758_run0 0 0 2 3 (58986341586727) true = box12112_26_gram758_right := by decide +kernel

private def box12112_26_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram758_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563518291626532b132813261322130))).map Grid.toRows)
private def box12112_26_gram759_run0 : Option (Grid 12) := box12112_26_gram759_run0Rows.map Grid.ofRows
private theorem box12112_26_gram759_run0_eq : (box12112_26_gram758_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563518291626532b132813261322130)) = box12112_26_gram759_run0 := by decide +kernel

private theorem box12112_26_gram759_run : box12112_26_gram758_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563518291626532b132813261322130) = box12112_26_gram759_run0 :=
  box12112_26_gram759_run0_eq

def box12112_26_gram759 : Tree 12 := .close 10 0xb1a5a194b563518291626532b132813261322130
private theorem box12112_26_gram759_checked : box12112_26_gram759.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram758_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram759_run (by decide +kernel)

private def box12112_26_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram758_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56393626532b132813251322130))).map Grid.toRows)
private def box12112_26_gram760_run0 : Option (Grid 12) := box12112_26_gram760_run0Rows.map Grid.ofRows
private theorem box12112_26_gram760_run0_eq : (box12112_26_gram758_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56393626532b132813251322130)) = box12112_26_gram760_run0 := by decide +kernel

private theorem box12112_26_gram760_run : box12112_26_gram758_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56393626532b132813251322130) = box12112_26_gram760_run0 :=
  box12112_26_gram760_run0_eq

def box12112_26_gram760 : Tree 12 := .close 10 0xb1a5a1949183b56393626532b132813251322130
private theorem box12112_26_gram760_checked : box12112_26_gram760.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram758_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram760_run (by decide +kernel)

def box12112_26_gram758 : Tree 12 := .split 10 0x9183b372b263b372936292717283b26353828152 2 3 (58986341586727) box12112_26_gram759 box12112_26_gram760
private theorem box12112_26_gram758_checked : box12112_26_gram758.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram754_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram758_run box12112_26_gram758_left_eq box12112_26_gram758_right_eq box12112_26_gram759_checked box12112_26_gram760_checked

def box12112_26_gram754 : Tree 12 := .split 0 0x0 2 8 (-129547090978454) box12112_26_gram755 box12112_26_gram758
private theorem box12112_26_gram754_checked : box12112_26_gram754.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram746_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram754_run box12112_26_gram754_left_eq box12112_26_gram754_right_eq box12112_26_gram755_checked box12112_26_gram758_checked

def box12112_26_gram746 : Tree 12 := .split 9 0x728575217285752172857283b16251322130 3 6 (31898843939491) box12112_26_gram747 box12112_26_gram754
private theorem box12112_26_gram746_checked : box12112_26_gram746.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram745_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram746_run box12112_26_gram746_left_eq box12112_26_gram746_right_eq box12112_26_gram747_checked box12112_26_gram754_checked

private def box12112_26_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram745_right.bind (run row12112Orientation.signs 8 0x72859271752172857521728351322130))).map Grid.toRows)
private def box12112_26_gram761_run0 : Option (Grid 12) := box12112_26_gram761_run0Rows.map Grid.ofRows
private theorem box12112_26_gram761_run0_eq : (box12112_26_gram745_right.bind (run row12112Orientation.signs 8 0x72859271752172857521728351322130)) = box12112_26_gram761_run0 := by decide +kernel

private theorem box12112_26_gram761_run : box12112_26_gram745_right.bind (run row12112Orientation.signs 8 0x72859271752172857521728351322130) = box12112_26_gram761_run0 :=
  box12112_26_gram761_run0_eq

private def box12112_26_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram761_run0 0 0 3 6 (31898843939491) false).map Grid.toRows)
private def box12112_26_gram761_left : Option (Grid 12) := box12112_26_gram761_leftRows.map Grid.ofRows
private theorem box12112_26_gram761_left_eq : splitChild? row12112Orientation.signs box12112_26_gram761_run0 0 0 3 6 (31898843939491) false = box12112_26_gram761_left := by decide +kernel

private def box12112_26_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram761_run0 0 0 3 6 (31898843939491) true).map Grid.toRows)
private def box12112_26_gram761_right : Option (Grid 12) := box12112_26_gram761_rightRows.map Grid.ofRows
private theorem box12112_26_gram761_right_eq : splitChild? row12112Orientation.signs box12112_26_gram761_run0 0 0 3 6 (31898843939491) true = box12112_26_gram761_right := by decide +kernel

private def box12112_26_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram761_left.bind (run row12112Orientation.signs 7 0x8673706393629062763261326032))).map Grid.toRows)
private def box12112_26_gram762_run0 : Option (Grid 12) := box12112_26_gram762_run0Rows.map Grid.ofRows
private theorem box12112_26_gram762_run0_eq : (box12112_26_gram761_left.bind (run row12112Orientation.signs 7 0x8673706393629062763261326032)) = box12112_26_gram762_run0 := by decide +kernel

private theorem box12112_26_gram762_run : box12112_26_gram761_left.bind (run row12112Orientation.signs 7 0x8673706393629062763261326032) = box12112_26_gram762_run0 :=
  box12112_26_gram762_run0_eq

private def box12112_26_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram762_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram762_left : Option (Grid 12) := box12112_26_gram762_leftRows.map Grid.ofRows
private theorem box12112_26_gram762_left_eq : splitChild? row12112Orientation.signs box12112_26_gram762_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram762_left := by decide +kernel

private def box12112_26_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram762_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram762_right : Option (Grid 12) := box12112_26_gram762_rightRows.map Grid.ofRows
private theorem box12112_26_gram762_right_eq : splitChild? row12112Orientation.signs box12112_26_gram762_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram762_right := by decide +kernel

private def box12112_26_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram762_left.bind (run row12112Orientation.signs 14 0x61988196819391838692936292719286728391837183815286328132))).map Grid.toRows)
private def box12112_26_gram763_run0 : Option (Grid 12) := box12112_26_gram763_run0Rows.map Grid.ofRows
private theorem box12112_26_gram763_run0_eq : (box12112_26_gram762_left.bind (run row12112Orientation.signs 14 0x61988196819391838692936292719286728391837183815286328132)) = box12112_26_gram763_run0 := by decide +kernel

private theorem box12112_26_gram763_run : box12112_26_gram762_left.bind (run row12112Orientation.signs 14 0x61988196819391838692936292719286728391837183815286328132) = box12112_26_gram763_run0 :=
  box12112_26_gram763_run0_eq

def box12112_26_gram763 : Tree 12 := .close 14 0x61988196819391838692936292719286728391837183815286328132
private theorem box12112_26_gram763_checked : box12112_26_gram763.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram762_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram763_run (by decide +kernel)

private def box12112_26_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram762_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b37240317285b2634391907175219183718381528132))).map Grid.toRows)
private def box12112_26_gram764_run0 : Option (Grid 12) := box12112_26_gram764_run0Rows.map Grid.ofRows
private theorem box12112_26_gram764_run0_eq : (box12112_26_gram762_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b37240317285b2634391907175219183718381528132)) = box12112_26_gram764_run0 := by decide +kernel

private theorem box12112_26_gram764_run : box12112_26_gram762_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b37240317285b2634391907175219183718381528132) = box12112_26_gram764_run0 :=
  box12112_26_gram764_run0_eq

private def box12112_26_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram764_run0 0 0 2 3 (71507961380487) false).map Grid.toRows)
private def box12112_26_gram764_left : Option (Grid 12) := box12112_26_gram764_leftRows.map Grid.ofRows
private theorem box12112_26_gram764_left_eq : splitChild? row12112Orientation.signs box12112_26_gram764_run0 0 0 2 3 (71507961380487) false = box12112_26_gram764_left := by decide +kernel

private def box12112_26_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram764_run0 0 0 2 3 (71507961380487) true).map Grid.toRows)
private def box12112_26_gram764_right : Option (Grid 12) := box12112_26_gram764_rightRows.map Grid.ofRows
private theorem box12112_26_gram764_right_eq : splitChild? row12112Orientation.signs box12112_26_gram764_run0 0 0 2 3 (71507961380487) true = box12112_26_gram764_right := by decide +kernel

private def box12112_26_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram764_left.bind (run row12112Orientation.signs 24 0x6194645154bab563b372b4324321b2634253b372439154614210728572839183b263b372936265326132513275212130))).map Grid.toRows)
private def box12112_26_gram765_run0 : Option (Grid 12) := box12112_26_gram765_run0Rows.map Grid.ofRows
private theorem box12112_26_gram765_run0_eq : (box12112_26_gram764_left.bind (run row12112Orientation.signs 24 0x6194645154bab563b372b4324321b2634253b372439154614210728572839183b263b372936265326132513275212130)) = box12112_26_gram765_run0 := by decide +kernel

private theorem box12112_26_gram765_run : box12112_26_gram764_left.bind (run row12112Orientation.signs 24 0x6194645154bab563b372b4324321b2634253b372439154614210728572839183b263b372936265326132513275212130) = box12112_26_gram765_run0 :=
  box12112_26_gram765_run0_eq

def box12112_26_gram765 : Tree 12 := .close 24 0x6194645154bab563b372b4324321b2634253b372439154614210728572839183b263b372936265326132513275212130
private theorem box12112_26_gram765_checked : box12112_26_gram765.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram764_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram765_run (by decide +kernel)

private def box12112_26_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram764_right.bind (run row12112Orientation.signs 32 0x86418690849061988196908684938193918381639362906240318690928643919271907190318690918371837063936290628152805286327632813261326032503292712130))).map Grid.toRows)
private def box12112_26_gram766_run0 : Option (Grid 12) := box12112_26_gram766_run0Rows.map Grid.ofRows
private theorem box12112_26_gram766_run0_eq : (box12112_26_gram764_right.bind (run row12112Orientation.signs 32 0x86418690849061988196908684938193918381639362906240318690928643919271907190318690918371837063936290628152805286327632813261326032503292712130)) = box12112_26_gram766_run0 := by decide +kernel

private def box12112_26_gram766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram766_run0.bind (run row12112Orientation.signs 3 0x864186908490))).map Grid.toRows)
private def box12112_26_gram766_run32 : Option (Grid 12) := box12112_26_gram766_run32Rows.map Grid.ofRows
private theorem box12112_26_gram766_run32_eq : (box12112_26_gram766_run0.bind (run row12112Orientation.signs 3 0x864186908490)) = box12112_26_gram766_run32 := by decide +kernel

private theorem box12112_26_gram766_run : box12112_26_gram764_right.bind (run row12112Orientation.signs 35 0x86418690849061988196908684938193918381639362906240318690928643919271907190318690918371837063936290628152805286327632813261326032503292712130) = box12112_26_gram766_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x86418690849061988196908684938193918381639362906240318690928643919271907190318690918371837063936290628152805286327632813261326032503292712130 box12112_26_gram766_run0_eq (box12112_26_gram766_run32_eq)

def box12112_26_gram766 : Tree 12 := .close 35 0x86418690849061988196908684938193918381639362906240318690928643919271907190318690918371837063936290628152805286327632813261326032503292712130
private theorem box12112_26_gram766_checked : box12112_26_gram766.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram764_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram766_run (by decide +kernel)

def box12112_26_gram764 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b372b263b37240317285b2634391907175219183718381528132 2 3 (71507961380487) box12112_26_gram765 box12112_26_gram766
private theorem box12112_26_gram764_checked : box12112_26_gram764.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram762_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram764_run box12112_26_gram764_left_eq box12112_26_gram764_right_eq box12112_26_gram765_checked box12112_26_gram766_checked

def box12112_26_gram762 : Tree 12 := .split 7 0x8673706393629062763261326032 2 8 (-129547090978454) box12112_26_gram763 box12112_26_gram764
private theorem box12112_26_gram762_checked : box12112_26_gram762.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram761_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram762_run box12112_26_gram762_left_eq box12112_26_gram762_right_eq box12112_26_gram763_checked box12112_26_gram764_checked

private def box12112_26_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram761_right.bind (run row12112Orientation.signs 5 0x86739362763261326032))).map Grid.toRows)
private def box12112_26_gram767_run0 : Option (Grid 12) := box12112_26_gram767_run0Rows.map Grid.ofRows
private theorem box12112_26_gram767_run0_eq : (box12112_26_gram761_right.bind (run row12112Orientation.signs 5 0x86739362763261326032)) = box12112_26_gram767_run0 := by decide +kernel

private theorem box12112_26_gram767_run : box12112_26_gram761_right.bind (run row12112Orientation.signs 5 0x86739362763261326032) = box12112_26_gram767_run0 :=
  box12112_26_gram767_run0_eq

private def box12112_26_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram767_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram767_left : Option (Grid 12) := box12112_26_gram767_leftRows.map Grid.ofRows
private theorem box12112_26_gram767_left_eq : splitChild? row12112Orientation.signs box12112_26_gram767_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram767_left := by decide +kernel

private def box12112_26_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram767_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram767_right : Option (Grid 12) := box12112_26_gram767_rightRows.map Grid.ofRows
private theorem box12112_26_gram767_right_eq : splitChild? row12112Orientation.signs box12112_26_gram767_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram767_right := by decide +kernel

private def box12112_26_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram767_left.bind (run row12112Orientation.signs 18 0x619464916430406343914031918393624391927192867285728391837183815286328132))).map Grid.toRows)
private def box12112_26_gram768_run0 : Option (Grid 12) := box12112_26_gram768_run0Rows.map Grid.ofRows
private theorem box12112_26_gram768_run0_eq : (box12112_26_gram767_left.bind (run row12112Orientation.signs 18 0x619464916430406343914031918393624391927192867285728391837183815286328132)) = box12112_26_gram768_run0 := by decide +kernel

private theorem box12112_26_gram768_run : box12112_26_gram767_left.bind (run row12112Orientation.signs 18 0x619464916430406343914031918393624391927192867285728391837183815286328132) = box12112_26_gram768_run0 :=
  box12112_26_gram768_run0_eq

def box12112_26_gram768 : Tree 12 := .close 18 0x619464916430406343914031918393624391927192867285728391837183815286328132
private theorem box12112_26_gram768_checked : box12112_26_gram768.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram767_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram768_run (by decide +kernel)

private def box12112_26_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram767_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b2634391728575219183718381528132))).map Grid.toRows)
private def box12112_26_gram769_run0 : Option (Grid 12) := box12112_26_gram769_run0Rows.map Grid.ofRows
private theorem box12112_26_gram769_run0_eq : (box12112_26_gram767_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b2634391728575219183718381528132)) = box12112_26_gram769_run0 := by decide +kernel

private theorem box12112_26_gram769_run : box12112_26_gram767_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b2634391728575219183718381528132) = box12112_26_gram769_run0 :=
  box12112_26_gram769_run0_eq

private def box12112_26_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram769_run0 0 0 2 3 (71507961380487) false).map Grid.toRows)
private def box12112_26_gram769_left : Option (Grid 12) := box12112_26_gram769_leftRows.map Grid.ofRows
private theorem box12112_26_gram769_left_eq : splitChild? row12112Orientation.signs box12112_26_gram769_run0 0 0 2 3 (71507961380487) false = box12112_26_gram769_left := by decide +kernel

private def box12112_26_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram769_run0 0 0 2 3 (71507961380487) true).map Grid.toRows)
private def box12112_26_gram769_right : Option (Grid 12) := box12112_26_gram769_rightRows.map Grid.ofRows
private theorem box12112_26_gram769_right_eq : splitChild? row12112Orientation.signs box12112_26_gram769_run0 0 0 2 3 (71507961380487) true = box12112_26_gram769_right := by decide +kernel

private def box12112_26_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram769_left.bind (run row12112Orientation.signs 28 0x42b3b4634263b37243616451425154bab563b263b372b4324321b2634253b372439154614210728572839183936265326132513275212130))).map Grid.toRows)
private def box12112_26_gram770_run0 : Option (Grid 12) := box12112_26_gram770_run0Rows.map Grid.ofRows
private theorem box12112_26_gram770_run0_eq : (box12112_26_gram769_left.bind (run row12112Orientation.signs 28 0x42b3b4634263b37243616451425154bab563b263b372b4324321b2634253b372439154614210728572839183936265326132513275212130)) = box12112_26_gram770_run0 := by decide +kernel

private theorem box12112_26_gram770_run : box12112_26_gram769_left.bind (run row12112Orientation.signs 28 0x42b3b4634263b37243616451425154bab563b263b372b4324321b2634253b372439154614210728572839183936265326132513275212130) = box12112_26_gram770_run0 :=
  box12112_26_gram770_run0_eq

def box12112_26_gram770 : Tree 12 := .close 28 0x42b3b4634263b37243616451425154bab563b263b372b4324321b2634253b372439154614210728572839183936265326132513275212130
private theorem box12112_26_gram770_checked : box12112_26_gram770.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram769_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram770_run (by decide +kernel)

private def box12112_26_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram769_right.bind (run row12112Orientation.signs 32 0x42b3426343b2b372b342b43243616451425154ba42966194b563b263b372b432645142514321643054bab563b263b372b43243914210728572839183b2634253b372936281526532813261325132927175212130))).map Grid.toRows)
private def box12112_26_gram771_run0 : Option (Grid 12) := box12112_26_gram771_run0Rows.map Grid.ofRows
private theorem box12112_26_gram771_run0_eq : (box12112_26_gram769_right.bind (run row12112Orientation.signs 32 0x42b3426343b2b372b342b43243616451425154ba42966194b563b263b372b432645142514321643054bab563b263b372b43243914210728572839183b2634253b372936281526532813261325132927175212130)) = box12112_26_gram771_run0 := by decide +kernel

private def box12112_26_gram771_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram771_run0.bind (run row12112Orientation.signs 10 0x42b3426343b2b372b342b43243616451425154ba))).map Grid.toRows)
private def box12112_26_gram771_run32 : Option (Grid 12) := box12112_26_gram771_run32Rows.map Grid.ofRows
private theorem box12112_26_gram771_run32_eq : (box12112_26_gram771_run0.bind (run row12112Orientation.signs 10 0x42b3426343b2b372b342b43243616451425154ba)) = box12112_26_gram771_run32 := by decide +kernel

private theorem box12112_26_gram771_run : box12112_26_gram769_right.bind (run row12112Orientation.signs 42 0x42b3426343b2b372b342b43243616451425154ba42966194b563b263b372b432645142514321643054bab563b263b372b43243914210728572839183b2634253b372936281526532813261325132927175212130) = box12112_26_gram771_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x42b3426343b2b372b342b43243616451425154ba42966194b563b263b372b432645142514321643054bab563b263b372b43243914210728572839183b2634253b372936281526532813261325132927175212130 box12112_26_gram771_run0_eq (box12112_26_gram771_run32_eq)

def box12112_26_gram771 : Tree 12 := .close 42 0x42b3426343b2b372b342b43243616451425154ba42966194b563b263b372b432645142514321643054bab563b263b372b43243914210728572839183b2634253b372936281526532813261325132927175212130
private theorem box12112_26_gram771_checked : box12112_26_gram771.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram769_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram771_run (by decide +kernel)

def box12112_26_gram769 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b2634391728575219183718381528132 2 3 (71507961380487) box12112_26_gram770 box12112_26_gram771
private theorem box12112_26_gram769_checked : box12112_26_gram769.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram767_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram769_run box12112_26_gram769_left_eq box12112_26_gram769_right_eq box12112_26_gram770_checked box12112_26_gram771_checked

def box12112_26_gram767 : Tree 12 := .split 5 0x86739362763261326032 2 8 (-129547090978454) box12112_26_gram768 box12112_26_gram769
private theorem box12112_26_gram767_checked : box12112_26_gram767.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram761_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram767_run box12112_26_gram767_left_eq box12112_26_gram767_right_eq box12112_26_gram768_checked box12112_26_gram769_checked

def box12112_26_gram761 : Tree 12 := .split 8 0x72859271752172857521728351322130 3 6 (31898843939491) box12112_26_gram762 box12112_26_gram767
private theorem box12112_26_gram761_checked : box12112_26_gram761.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram745_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram761_run box12112_26_gram761_left_eq box12112_26_gram761_right_eq box12112_26_gram762_checked box12112_26_gram767_checked

def box12112_26_gram745 : Tree 12 := .split 0 0x0 2 3 (65247151483607) box12112_26_gram746 box12112_26_gram761
private theorem box12112_26_gram745_checked : box12112_26_gram745.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram739_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram745_run box12112_26_gram745_left_eq box12112_26_gram745_right_eq box12112_26_gram746_checked box12112_26_gram761_checked

def box12112_26_gram739 : Tree 12 := .split 5 0x50635162653261326032 2 8 (-140865401964690) box12112_26_gram740 box12112_26_gram745
theorem box12112_26_gram739_checked : box12112_26_gram739.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram738_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram739_run box12112_26_gram739_left_eq box12112_26_gram739_right_eq box12112_26_gram740_checked box12112_26_gram745_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
