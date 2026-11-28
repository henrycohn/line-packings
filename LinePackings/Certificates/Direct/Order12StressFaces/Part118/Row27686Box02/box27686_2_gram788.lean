module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram787_left.bind (run row27686Orientation.signs 6 0xa287a08770838273807387a1))).map Grid.toRows)
private def box27686_2_gram788_run0 : Option (Grid 12) := box27686_2_gram788_run0Rows.map Grid.ofRows
private theorem box27686_2_gram788_run0_eq : (box27686_2_gram787_left.bind (run row27686Orientation.signs 6 0xa287a08770838273807387a1)) = box27686_2_gram788_run0 := by decide +kernel

private theorem box27686_2_gram788_run : box27686_2_gram787_left.bind (run row27686Orientation.signs 6 0xa287a08770838273807387a1) = box27686_2_gram788_run0 :=
  box27686_2_gram788_run0_eq

private def box27686_2_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram788_run0 0 0 1 7 (-33610235685000) false).map Grid.toRows)
private def box27686_2_gram788_left : Option (Grid 12) := box27686_2_gram788_leftRows.map Grid.ofRows
private theorem box27686_2_gram788_left_eq : splitChild? row27686Orientation.signs box27686_2_gram788_run0 0 0 1 7 (-33610235685000) false = box27686_2_gram788_left := by decide +kernel

private def box27686_2_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram788_run0 0 0 1 7 (-33610235685000) true).map Grid.toRows)
private def box27686_2_gram788_right : Option (Grid 12) := box27686_2_gram788_rightRows.map Grid.ofRows
private theorem box27686_2_gram788_right_eq : splitChild? row27686Orientation.signs box27686_2_gram788_run0 0 0 1 7 (-33610235685000) true = box27686_2_gram788_right := by decide +kernel

private def box27686_2_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram788_left.bind (run row27686Orientation.signs 12 0x8174817387a18490984084a78173807387a1a47187317031))).map Grid.toRows)
private def box27686_2_gram789_run0 : Option (Grid 12) := box27686_2_gram789_run0Rows.map Grid.ofRows
private theorem box27686_2_gram789_run0_eq : (box27686_2_gram788_left.bind (run row27686Orientation.signs 12 0x8174817387a18490984084a78173807387a1a47187317031)) = box27686_2_gram789_run0 := by decide +kernel

private theorem box27686_2_gram789_run : box27686_2_gram788_left.bind (run row27686Orientation.signs 12 0x8174817387a18490984084a78173807387a1a47187317031) = box27686_2_gram789_run0 :=
  box27686_2_gram789_run0_eq

def box27686_2_gram789 : Tree 12 := .close 12 0x8174817387a18490984084a78173807387a1a47187317031
private theorem box27686_2_gram789_checked : box27686_2_gram789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram788_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram789_run (by decide +kernel)

private def box27686_2_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram788_right.bind (run row27686Orientation.signs 8 0x9230a081765132708073914375a14371))).map Grid.toRows)
private def box27686_2_gram790_run0 : Option (Grid 12) := box27686_2_gram790_run0Rows.map Grid.ofRows
private theorem box27686_2_gram790_run0_eq : (box27686_2_gram788_right.bind (run row27686Orientation.signs 8 0x9230a081765132708073914375a14371)) = box27686_2_gram790_run0 := by decide +kernel

private theorem box27686_2_gram790_run : box27686_2_gram788_right.bind (run row27686Orientation.signs 8 0x9230a081765132708073914375a14371) = box27686_2_gram790_run0 :=
  box27686_2_gram790_run0_eq

private def box27686_2_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram790_run0 0 0 3 7 (119430307908637) false).map Grid.toRows)
private def box27686_2_gram790_left : Option (Grid 12) := box27686_2_gram790_leftRows.map Grid.ofRows
private theorem box27686_2_gram790_left_eq : splitChild? row27686Orientation.signs box27686_2_gram790_run0 0 0 3 7 (119430307908637) false = box27686_2_gram790_left := by decide +kernel

private def box27686_2_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram790_run0 0 0 3 7 (119430307908637) true).map Grid.toRows)
private def box27686_2_gram790_right : Option (Grid 12) := box27686_2_gram790_rightRows.map Grid.ofRows
private theorem box27686_2_gram790_right_eq : splitChild? row27686Orientation.signs box27686_2_gram790_run0 0 0 3 7 (119430307908637) true = box27686_2_gram790_right := by decide +kernel

private def box27686_2_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram790_left.bind (run row27686Orientation.signs 4 0x2173327098307031))).map Grid.toRows)
private def box27686_2_gram791_run0 : Option (Grid 12) := box27686_2_gram791_run0Rows.map Grid.ofRows
private theorem box27686_2_gram791_run0_eq : (box27686_2_gram790_left.bind (run row27686Orientation.signs 4 0x2173327098307031)) = box27686_2_gram791_run0 := by decide +kernel

private theorem box27686_2_gram791_run : box27686_2_gram790_left.bind (run row27686Orientation.signs 4 0x2173327098307031) = box27686_2_gram791_run0 :=
  box27686_2_gram791_run0_eq

private def box27686_2_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram791_run0 0 0 1 10 (73949891345037) false).map Grid.toRows)
private def box27686_2_gram791_left : Option (Grid 12) := box27686_2_gram791_leftRows.map Grid.ofRows
private theorem box27686_2_gram791_left_eq : splitChild? row27686Orientation.signs box27686_2_gram791_run0 0 0 1 10 (73949891345037) false = box27686_2_gram791_left := by decide +kernel

private def box27686_2_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram791_run0 0 0 1 10 (73949891345037) true).map Grid.toRows)
private def box27686_2_gram791_right : Option (Grid 12) := box27686_2_gram791_rightRows.map Grid.ofRows
private theorem box27686_2_gram791_right_eq : splitChild? row27686Orientation.signs box27686_2_gram791_run0 0 0 1 10 (73949891345037) true = box27686_2_gram791_right := by decide +kernel

private def box27686_2_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram791_left.bind (run row27686Orientation.signs 32 0x607292a08490b193b1837653408132706320b39861a5a685a974978384a1a0817081645198319031918381738073607287a185a184909830a983b783857384738173807387a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_2_gram792_run0 : Option (Grid 12) := box27686_2_gram792_run0Rows.map Grid.ofRows
private theorem box27686_2_gram792_run0_eq : (box27686_2_gram791_left.bind (run row27686Orientation.signs 32 0x607292a08490b193b1837653408132706320b39861a5a685a974978384a1a0817081645198319031918381738073607287a185a184909830a983b783857384738173807387a175a154a1a471a371a271)) = box27686_2_gram792_run0 := by decide +kernel

private def box27686_2_gram792_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram792_run0.bind (run row27686Orientation.signs 8 0x607292a08490b193b183765340813270))).map Grid.toRows)
private def box27686_2_gram792_run32 : Option (Grid 12) := box27686_2_gram792_run32Rows.map Grid.ofRows
private theorem box27686_2_gram792_run32_eq : (box27686_2_gram792_run0.bind (run row27686Orientation.signs 8 0x607292a08490b193b183765340813270)) = box27686_2_gram792_run32 := by decide +kernel

private theorem box27686_2_gram792_run : box27686_2_gram791_left.bind (run row27686Orientation.signs 40 0x607292a08490b193b1837653408132706320b39861a5a685a974978384a1a0817081645198319031918381738073607287a185a184909830a983b783857384738173807387a175a154a1a471a371a271) = box27686_2_gram792_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x607292a08490b193b1837653408132706320b39861a5a685a974978384a1a0817081645198319031918381738073607287a185a184909830a983b783857384738173807387a175a154a1a471a371a271 box27686_2_gram792_run0_eq (box27686_2_gram792_run32_eq)

private def box27686_2_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram792_run32 0 0 1 7 (-24145484957320) false).map Grid.toRows)
private def box27686_2_gram792_left : Option (Grid 12) := box27686_2_gram792_leftRows.map Grid.ofRows
private theorem box27686_2_gram792_left_eq : splitChild? row27686Orientation.signs box27686_2_gram792_run32 0 0 1 7 (-24145484957320) false = box27686_2_gram792_left := by decide +kernel

private def box27686_2_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram792_run32 0 0 1 7 (-24145484957320) true).map Grid.toRows)
private def box27686_2_gram792_right : Option (Grid 12) := box27686_2_gram792_rightRows.map Grid.ofRows
private theorem box27686_2_gram792_right_eq : splitChild? row27686Orientation.signs box27686_2_gram792_run32 0 0 1 7 (-24145484957320) true = box27686_2_gram792_right := by decide +kernel

private def box27686_2_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram792_left.bind (run row27686Orientation.signs 6 0xa1848174817387a184a1a471))).map Grid.toRows)
private def box27686_2_gram793_run0 : Option (Grid 12) := box27686_2_gram793_run0Rows.map Grid.ofRows
private theorem box27686_2_gram793_run0_eq : (box27686_2_gram792_left.bind (run row27686Orientation.signs 6 0xa1848174817387a184a1a471)) = box27686_2_gram793_run0 := by decide +kernel

private theorem box27686_2_gram793_run : box27686_2_gram792_left.bind (run row27686Orientation.signs 6 0xa1848174817387a184a1a471) = box27686_2_gram793_run0 :=
  box27686_2_gram793_run0_eq

def box27686_2_gram793 : Tree 12 := .close 6 0xa1848174817387a184a1a471
private theorem box27686_2_gram793_checked : box27686_2_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram792_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram793_run (by decide +kernel)

private def box27686_2_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram792_right.bind (run row27686Orientation.signs 32 0x82b686a5856252a1b2818271a6902180864086b996b8b29782b682735273645396726072b7814081857154716371537192a08640b297b19764a561a5a685a974a9839783a073807376536453607287a175a184a1b7818571a4715471a37163715371437176519731703186406320))).map Grid.toRows)
private def box27686_2_gram794_run0 : Option (Grid 12) := box27686_2_gram794_run0Rows.map Grid.ofRows
private theorem box27686_2_gram794_run0_eq : (box27686_2_gram792_right.bind (run row27686Orientation.signs 32 0x82b686a5856252a1b2818271a6902180864086b996b8b29782b682735273645396726072b7814081857154716371537192a08640b297b19764a561a5a685a974a9839783a073807376536453607287a175a184a1b7818571a4715471a37163715371437176519731703186406320)) = box27686_2_gram794_run0 := by decide +kernel

private def box27686_2_gram794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram794_run0.bind (run row27686Orientation.signs 23 0x82b686a5856252a1b2818271a6902180864086b996b8b29782b682735273645396726072b7814081857154716371))).map Grid.toRows)
private def box27686_2_gram794_run32 : Option (Grid 12) := box27686_2_gram794_run32Rows.map Grid.ofRows
private theorem box27686_2_gram794_run32_eq : (box27686_2_gram794_run0.bind (run row27686Orientation.signs 23 0x82b686a5856252a1b2818271a6902180864086b996b8b29782b682735273645396726072b7814081857154716371)) = box27686_2_gram794_run32 := by decide +kernel

private theorem box27686_2_gram794_run : box27686_2_gram792_right.bind (run row27686Orientation.signs 55 0x82b686a5856252a1b2818271a6902180864086b996b8b29782b682735273645396726072b7814081857154716371537192a08640b297b19764a561a5a685a974a9839783a073807376536453607287a175a184a1b7818571a4715471a37163715371437176519731703186406320) = box27686_2_gram794_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x82b686a5856252a1b2818271a6902180864086b996b8b29782b682735273645396726072b7814081857154716371537192a08640b297b19764a561a5a685a974a9839783a073807376536453607287a175a184a1b7818571a4715471a37163715371437176519731703186406320 box27686_2_gram794_run0_eq (box27686_2_gram794_run32_eq)

def box27686_2_gram794 : Tree 12 := .close 55 0x82b686a5856252a1b2818271a6902180864086b996b8b29782b682735273645396726072b7814081857154716371537192a08640b297b19764a561a5a685a974a9839783a073807376536453607287a175a184a1b7818571a4715471a37163715371437176519731703186406320
private theorem box27686_2_gram794_checked : box27686_2_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram792_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram794_run (by decide +kernel)

def box27686_2_gram792 : Tree 12 := .split 40 0x607292a08490b193b1837653408132706320b39861a5a685a974978384a1a0817081645198319031918381738073607287a185a184909830a983b783857384738173807387a175a154a1a471a371a271 1 7 (-24145484957320) box27686_2_gram793 box27686_2_gram794
private theorem box27686_2_gram792_checked : box27686_2_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram791_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram792_run box27686_2_gram792_left_eq box27686_2_gram792_right_eq box27686_2_gram793_checked box27686_2_gram794_checked

private def box27686_2_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram791_right.bind (run row27686Orientation.signs 11 0x6320847360724051849081738073507375a154a1a471))).map Grid.toRows)
private def box27686_2_gram795_run0 : Option (Grid 12) := box27686_2_gram795_run0Rows.map Grid.ofRows
private theorem box27686_2_gram795_run0_eq : (box27686_2_gram791_right.bind (run row27686Orientation.signs 11 0x6320847360724051849081738073507375a154a1a471)) = box27686_2_gram795_run0 := by decide +kernel

private theorem box27686_2_gram795_run : box27686_2_gram791_right.bind (run row27686Orientation.signs 11 0x6320847360724051849081738073507375a154a1a471) = box27686_2_gram795_run0 :=
  box27686_2_gram795_run0_eq

private def box27686_2_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram795_run0 0 0 1 7 (-24145484957320) false).map Grid.toRows)
private def box27686_2_gram795_left : Option (Grid 12) := box27686_2_gram795_leftRows.map Grid.ofRows
private theorem box27686_2_gram795_left_eq : splitChild? row27686Orientation.signs box27686_2_gram795_run0 0 0 1 7 (-24145484957320) false = box27686_2_gram795_left := by decide +kernel

private def box27686_2_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram795_run0 0 0 1 7 (-24145484957320) true).map Grid.toRows)
private def box27686_2_gram795_right : Option (Grid 12) := box27686_2_gram795_rightRows.map Grid.ofRows
private theorem box27686_2_gram795_right_eq : splitChild? row27686Orientation.signs box27686_2_gram795_run0 0 0 1 7 (-24145484957320) true = box27686_2_gram795_right := by decide +kernel

private def box27686_2_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram795_left.bind (run row27686Orientation.signs 32 0x6431648061806370762086b960a996b861a5a685984396726472607242a1857184714371a2717651a9419741854192a021a08490a9409840864043a764a5a685a9839783918385738173a07380736453607287a175a184a154a198718571a471a371637153714371a271765197317031))).map Grid.toRows)
private def box27686_2_gram796_run0 : Option (Grid 12) := box27686_2_gram796_run0Rows.map Grid.ofRows
private theorem box27686_2_gram796_run0_eq : (box27686_2_gram795_left.bind (run row27686Orientation.signs 32 0x6431648061806370762086b960a996b861a5a685984396726472607242a1857184714371a2717651a9419741854192a021a08490a9409840864043a764a5a685a9839783918385738173a07380736453607287a175a184a154a198718571a471a371637153714371a271765197317031)) = box27686_2_gram796_run0 := by decide +kernel

private def box27686_2_gram796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram796_run0.bind (run row27686Orientation.signs 24 0x6431648061806370762086b960a996b861a5a685984396726472607242a1857184714371a2717651a9419741854192a0))).map Grid.toRows)
private def box27686_2_gram796_run32 : Option (Grid 12) := box27686_2_gram796_run32Rows.map Grid.ofRows
private theorem box27686_2_gram796_run32_eq : (box27686_2_gram796_run0.bind (run row27686Orientation.signs 24 0x6431648061806370762086b960a996b861a5a685984396726472607242a1857184714371a2717651a9419741854192a0)) = box27686_2_gram796_run32 := by decide +kernel

private theorem box27686_2_gram796_run : box27686_2_gram795_left.bind (run row27686Orientation.signs 56 0x6431648061806370762086b960a996b861a5a685984396726472607242a1857184714371a2717651a9419741854192a021a08490a9409840864043a764a5a685a9839783918385738173a07380736453607287a175a184a154a198718571a471a371637153714371a271765197317031) = box27686_2_gram796_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x6431648061806370762086b960a996b861a5a685984396726472607242a1857184714371a2717651a9419741854192a021a08490a9409840864043a764a5a685a9839783918385738173a07380736453607287a175a184a154a198718571a471a371637153714371a271765197317031 box27686_2_gram796_run0_eq (box27686_2_gram796_run32_eq)

def box27686_2_gram796 : Tree 12 := .close 56 0x6431648061806370762086b960a996b861a5a685984396726472607242a1857184714371a2717651a9419741854192a021a08490a9409840864043a764a5a685a9839783918385738173a07380736453607287a175a184a154a198718571a471a371637153714371a271765197317031
private theorem box27686_2_gram796_checked : box27686_2_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram795_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram796_run (by decide +kernel)

private def box27686_2_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram795_right.bind (run row27686Orientation.signs 32 0x96b8864063206453607276929840632096b897839672405192a0439098408640a974978380739753a072607287a184a150a16371a2717651405195419831503121a764a561a5a685918381732173a07250a1857154715371a27121a0327098408640a983a0736453a07287a175a184a1a4715471a37163714371a2717031))).map Grid.toRows)
private def box27686_2_gram797_run0 : Option (Grid 12) := box27686_2_gram797_run0Rows.map Grid.ofRows
private theorem box27686_2_gram797_run0_eq : (box27686_2_gram795_right.bind (run row27686Orientation.signs 32 0x96b8864063206453607276929840632096b897839672405192a0439098408640a974978380739753a072607287a184a150a16371a2717651405195419831503121a764a561a5a685918381732173a07250a1857154715371a27121a0327098408640a983a0736453a07287a175a184a1a4715471a37163714371a2717031)) = box27686_2_gram797_run0 := by decide +kernel

private def box27686_2_gram797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram797_run0.bind (run row27686Orientation.signs 31 0x96b8864063206453607276929840632096b897839672405192a0439098408640a974978380739753a072607287a184a150a16371a2717651405195419831))).map Grid.toRows)
private def box27686_2_gram797_run32 : Option (Grid 12) := box27686_2_gram797_run32Rows.map Grid.ofRows
private theorem box27686_2_gram797_run32_eq : (box27686_2_gram797_run0.bind (run row27686Orientation.signs 31 0x96b8864063206453607276929840632096b897839672405192a0439098408640a974978380739753a072607287a184a150a16371a2717651405195419831)) = box27686_2_gram797_run32 := by decide +kernel

private theorem box27686_2_gram797_run : box27686_2_gram795_right.bind (run row27686Orientation.signs 63 0x96b8864063206453607276929840632096b897839672405192a0439098408640a974978380739753a072607287a184a150a16371a2717651405195419831503121a764a561a5a685918381732173a07250a1857154715371a27121a0327098408640a983a0736453a07287a175a184a1a4715471a37163714371a2717031) = box27686_2_gram797_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x96b8864063206453607276929840632096b897839672405192a0439098408640a974978380739753a072607287a184a150a16371a2717651405195419831503121a764a561a5a685918381732173a07250a1857154715371a27121a0327098408640a983a0736453a07287a175a184a1a4715471a37163714371a2717031 box27686_2_gram797_run0_eq (box27686_2_gram797_run32_eq)

private def box27686_2_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram797_run32 0 0 3 7 (113365184402189) false).map Grid.toRows)
private def box27686_2_gram797_left : Option (Grid 12) := box27686_2_gram797_leftRows.map Grid.ofRows
private theorem box27686_2_gram797_left_eq : splitChild? row27686Orientation.signs box27686_2_gram797_run32 0 0 3 7 (113365184402189) false = box27686_2_gram797_left := by decide +kernel

private def box27686_2_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram797_run32 0 0 3 7 (113365184402189) true).map Grid.toRows)
private def box27686_2_gram797_right : Option (Grid 12) := box27686_2_gram797_rightRows.map Grid.ofRows
private theorem box27686_2_gram797_right_eq : splitChild? row27686Orientation.signs box27686_2_gram797_run32 0 0 3 7 (113365184402189) true = box27686_2_gram797_right := by decide +kernel

private def box27686_2_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram797_left.bind (run row27686Orientation.signs 32 0x7641649096806480762086b960a996b864a5a68580739672607287a184a1857140519831503192a0a69084908640762060a9a685a974a9839783918385738173a073807397536453a0726072a37153717031))).map Grid.toRows)
private def box27686_2_gram798_run0 : Option (Grid 12) := box27686_2_gram798_run0Rows.map Grid.ofRows
private theorem box27686_2_gram798_run0_eq : (box27686_2_gram797_left.bind (run row27686Orientation.signs 32 0x7641649096806480762086b960a996b864a5a68580739672607287a184a1857140519831503192a0a69084908640762060a9a685a974a9839783918385738173a073807397536453a0726072a37153717031)) = box27686_2_gram798_run0 := by decide +kernel

private def box27686_2_gram798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram798_run0.bind (run row27686Orientation.signs 9 0x7641649096806480762086b960a996b864a5))).map Grid.toRows)
private def box27686_2_gram798_run32 : Option (Grid 12) := box27686_2_gram798_run32Rows.map Grid.ofRows
private theorem box27686_2_gram798_run32_eq : (box27686_2_gram798_run0.bind (run row27686Orientation.signs 9 0x7641649096806480762086b960a996b864a5)) = box27686_2_gram798_run32 := by decide +kernel

private theorem box27686_2_gram798_run : box27686_2_gram797_left.bind (run row27686Orientation.signs 41 0x7641649096806480762086b960a996b864a5a68580739672607287a184a1857140519831503192a0a69084908640762060a9a685a974a9839783918385738173a073807397536453a0726072a37153717031) = box27686_2_gram798_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x7641649096806480762086b960a996b864a5a68580739672607287a184a1857140519831503192a0a69084908640762060a9a685a974a9839783918385738173a073807397536453a0726072a37153717031 box27686_2_gram798_run0_eq (box27686_2_gram798_run32_eq)

def box27686_2_gram798 : Tree 12 := .close 41 0x7641649096806480762086b960a996b864a5a68580739672607287a184a1857140519831503192a0a69084908640762060a9a685a974a9839783918385738173a073807397536453a0726072a37153717031
private theorem box27686_2_gram798_checked : box27686_2_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram797_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram798_run (by decide +kernel)

private def box27686_2_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram797_right.bind (run row27686Orientation.signs 26 0x86b996b898b6867576929672983192a0864086b9918385738173a0738073975364539672a072a971a37163715371437197317031))).map Grid.toRows)
private def box27686_2_gram799_run0 : Option (Grid 12) := box27686_2_gram799_run0Rows.map Grid.ofRows
private theorem box27686_2_gram799_run0_eq : (box27686_2_gram797_right.bind (run row27686Orientation.signs 26 0x86b996b898b6867576929672983192a0864086b9918385738173a0738073975364539672a072a971a37163715371437197317031)) = box27686_2_gram799_run0 := by decide +kernel

private theorem box27686_2_gram799_run : box27686_2_gram797_right.bind (run row27686Orientation.signs 26 0x86b996b898b6867576929672983192a0864086b9918385738173a0738073975364539672a072a971a37163715371437197317031) = box27686_2_gram799_run0 :=
  box27686_2_gram799_run0_eq

def box27686_2_gram799 : Tree 12 := .close 26 0x86b996b898b6867576929672983192a0864086b9918385738173a0738073975364539672a072a971a37163715371437197317031
private theorem box27686_2_gram799_checked : box27686_2_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram797_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram799_run (by decide +kernel)

def box27686_2_gram797 : Tree 12 := .split 63 0x96b8864063206453607276929840632096b897839672405192a0439098408640a974978380739753a072607287a184a150a16371a2717651405195419831503121a764a561a5a685918381732173a07250a1857154715371a27121a0327098408640a983a0736453a07287a175a184a1a4715471a37163714371a2717031 3 7 (113365184402189) box27686_2_gram798 box27686_2_gram799
private theorem box27686_2_gram797_checked : box27686_2_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram795_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram797_run box27686_2_gram797_left_eq box27686_2_gram797_right_eq box27686_2_gram798_checked box27686_2_gram799_checked

def box27686_2_gram795 : Tree 12 := .split 11 0x6320847360724051849081738073507375a154a1a471 1 7 (-24145484957320) box27686_2_gram796 box27686_2_gram797
private theorem box27686_2_gram795_checked : box27686_2_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram791_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram795_run box27686_2_gram795_left_eq box27686_2_gram795_right_eq box27686_2_gram796_checked box27686_2_gram797_checked

def box27686_2_gram791 : Tree 12 := .split 4 0x2173327098307031 1 10 (73949891345037) box27686_2_gram792 box27686_2_gram795
private theorem box27686_2_gram791_checked : box27686_2_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram790_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram791_run box27686_2_gram791_left_eq box27686_2_gram791_right_eq box27686_2_gram792_checked box27686_2_gram795_checked

private def box27686_2_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram790_right.bind (run row27686Orientation.signs 32 0x84732173b78198319731903192a04390a98032706320b1979783b18391838173807387a1b781a08170814081a9718571a2718490a980b1803270b398b09881732173607287a170819831973190313270b0a882a7b197b7839783918381738073987163714371973187317031))).map Grid.toRows)
private def box27686_2_gram800_run0 : Option (Grid 12) := box27686_2_gram800_run0Rows.map Grid.ofRows
private theorem box27686_2_gram800_run0_eq : (box27686_2_gram790_right.bind (run row27686Orientation.signs 32 0x84732173b78198319731903192a04390a98032706320b1979783b18391838173807387a1b781a08170814081a9718571a2718490a980b1803270b398b09881732173607287a170819831973190313270b0a882a7b197b7839783918381738073987163714371973187317031)) = box27686_2_gram800_run0 := by decide +kernel

private def box27686_2_gram800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram800_run0.bind (run row27686Orientation.signs 22 0x84732173b78198319731903192a04390a98032706320b1979783b18391838173807387a1b781a08170814081))).map Grid.toRows)
private def box27686_2_gram800_run32 : Option (Grid 12) := box27686_2_gram800_run32Rows.map Grid.ofRows
private theorem box27686_2_gram800_run32_eq : (box27686_2_gram800_run0.bind (run row27686Orientation.signs 22 0x84732173b78198319731903192a04390a98032706320b1979783b18391838173807387a1b781a08170814081)) = box27686_2_gram800_run32 := by decide +kernel

private theorem box27686_2_gram800_run : box27686_2_gram790_right.bind (run row27686Orientation.signs 54 0x84732173b78198319731903192a04390a98032706320b1979783b18391838173807387a1b781a08170814081a9718571a2718490a980b1803270b398b09881732173607287a170819831973190313270b0a882a7b197b7839783918381738073987163714371973187317031) = box27686_2_gram800_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x84732173b78198319731903192a04390a98032706320b1979783b18391838173807387a1b781a08170814081a9718571a2718490a980b1803270b398b09881732173607287a170819831973190313270b0a882a7b197b7839783918381738073987163714371973187317031 box27686_2_gram800_run0_eq (box27686_2_gram800_run32_eq)

private def box27686_2_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram800_run32 0 0 1 10 (73949891345037) false).map Grid.toRows)
private def box27686_2_gram800_left : Option (Grid 12) := box27686_2_gram800_leftRows.map Grid.ofRows
private theorem box27686_2_gram800_left_eq : splitChild? row27686Orientation.signs box27686_2_gram800_run32 0 0 1 10 (73949891345037) false = box27686_2_gram800_left := by decide +kernel

private def box27686_2_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram800_run32 0 0 1 10 (73949891345037) true).map Grid.toRows)
private def box27686_2_gram800_right : Option (Grid 12) := box27686_2_gram800_rightRows.map Grid.ofRows
private theorem box27686_2_gram800_right_eq : splitChild? row27686Orientation.signs box27686_2_gram800_run32 0 0 1 10 (73949891345037) true = box27686_2_gram800_right := by decide +kernel

private def box27686_2_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram800_left.bind (run row27686Orientation.signs 32 0x763263717680618063703270762086b976b960a996b861a5a685a9839783b7929672607287a185a1b781a381a0817081a971983197318031703192a0a9808640b297b19791837183817380737653645387a175a184a154a1a481a0814081a971a471a371a2718490))).map Grid.toRows)
private def box27686_2_gram801_run0 : Option (Grid 12) := box27686_2_gram801_run0Rows.map Grid.ofRows
private theorem box27686_2_gram801_run0_eq : (box27686_2_gram800_left.bind (run row27686Orientation.signs 32 0x763263717680618063703270762086b976b960a996b861a5a685a9839783b7929672607287a185a1b781a381a0817081a971983197318031703192a0a9808640b297b19791837183817380737653645387a175a184a154a1a481a0814081a971a471a371a2718490)) = box27686_2_gram801_run0 := by decide +kernel

private def box27686_2_gram801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram801_run0.bind (run row27686Orientation.signs 20 0x763263717680618063703270762086b976b960a996b861a5a685a9839783b7929672607287a185a1))).map Grid.toRows)
private def box27686_2_gram801_run32 : Option (Grid 12) := box27686_2_gram801_run32Rows.map Grid.ofRows
private theorem box27686_2_gram801_run32_eq : (box27686_2_gram801_run0.bind (run row27686Orientation.signs 20 0x763263717680618063703270762086b976b960a996b861a5a685a9839783b7929672607287a185a1)) = box27686_2_gram801_run32 := by decide +kernel

private theorem box27686_2_gram801_run : box27686_2_gram800_left.bind (run row27686Orientation.signs 52 0x763263717680618063703270762086b976b960a996b861a5a685a9839783b7929672607287a185a1b781a381a0817081a971983197318031703192a0a9808640b297b19791837183817380737653645387a175a184a154a1a481a0814081a971a471a371a2718490) = box27686_2_gram801_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x763263717680618063703270762086b976b960a996b861a5a685a9839783b7929672607287a185a1b781a381a0817081a971983197318031703192a0a9808640b297b19791837183817380737653645387a175a184a154a1a481a0814081a971a471a371a2718490 box27686_2_gram801_run0_eq (box27686_2_gram801_run32_eq)

def box27686_2_gram801 : Tree 12 := .close 52 0x763263717680618063703270762086b976b960a996b861a5a685a9839783b7929672607287a185a1b781a381a0817081a971983197318031703192a0a9808640b297b19791837183817380737653645387a175a184a154a1a481a0814081a971a471a371a2718490
private theorem box27686_2_gram801_checked : box27686_2_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram800_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram801_run (by decide +kernel)

private def box27686_2_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram800_right.bind (run row27686Orientation.signs 32 0x621060b990b8b09896b7b79276929672b0726072b781b281b271827176519831973192a021a0a98076b9b297b19761a5a685978391838173b792967287a1b781a081a971a27198319731903192a021a0a9808640b297b1979783918381738073645387a185a175a184a154a1a0814081a971a471a271))).map Grid.toRows)
private def box27686_2_gram802_run0 : Option (Grid 12) := box27686_2_gram802_run0Rows.map Grid.ofRows
private theorem box27686_2_gram802_run0_eq : (box27686_2_gram800_right.bind (run row27686Orientation.signs 32 0x621060b990b8b09896b7b79276929672b0726072b781b281b271827176519831973192a021a0a98076b9b297b19761a5a685978391838173b792967287a1b781a081a971a27198319731903192a021a0a9808640b297b1979783918381738073645387a185a175a184a154a1a0814081a971a471a271)) = box27686_2_gram802_run0 := by decide +kernel

private def box27686_2_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram802_run0.bind (run row27686Orientation.signs 27 0x621060b990b8b09896b7b79276929672b0726072b781b281b271827176519831973192a021a0a98076b9b297b19761a5a68597839183))).map Grid.toRows)
private def box27686_2_gram802_run32 : Option (Grid 12) := box27686_2_gram802_run32Rows.map Grid.ofRows
private theorem box27686_2_gram802_run32_eq : (box27686_2_gram802_run0.bind (run row27686Orientation.signs 27 0x621060b990b8b09896b7b79276929672b0726072b781b281b271827176519831973192a021a0a98076b9b297b19761a5a68597839183)) = box27686_2_gram802_run32 := by decide +kernel

private theorem box27686_2_gram802_run : box27686_2_gram800_right.bind (run row27686Orientation.signs 59 0x621060b990b8b09896b7b79276929672b0726072b781b281b271827176519831973192a021a0a98076b9b297b19761a5a685978391838173b792967287a1b781a081a971a27198319731903192a021a0a9808640b297b1979783918381738073645387a185a175a184a154a1a0814081a971a471a271) = box27686_2_gram802_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x621060b990b8b09896b7b79276929672b0726072b781b281b271827176519831973192a021a0a98076b9b297b19761a5a685978391838173b792967287a1b781a081a971a27198319731903192a021a0a9808640b297b1979783918381738073645387a185a175a184a154a1a0814081a971a471a271 box27686_2_gram802_run0_eq (box27686_2_gram802_run32_eq)

def box27686_2_gram802 : Tree 12 := .close 59 0x621060b990b8b09896b7b79276929672b0726072b781b281b271827176519831973192a021a0a98076b9b297b19761a5a685978391838173b792967287a1b781a081a971a27198319731903192a021a0a9808640b297b1979783918381738073645387a185a175a184a154a1a0814081a971a471a271
private theorem box27686_2_gram802_checked : box27686_2_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram800_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram802_run (by decide +kernel)

def box27686_2_gram800 : Tree 12 := .split 54 0x84732173b78198319731903192a04390a98032706320b1979783b18391838173807387a1b781a08170814081a9718571a2718490a980b1803270b398b09881732173607287a170819831973190313270b0a882a7b197b7839783918381738073987163714371973187317031 1 10 (73949891345037) box27686_2_gram801 box27686_2_gram802
private theorem box27686_2_gram800_checked : box27686_2_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram790_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram800_run box27686_2_gram800_left_eq box27686_2_gram800_right_eq box27686_2_gram801_checked box27686_2_gram802_checked

def box27686_2_gram790 : Tree 12 := .split 8 0x9230a081765132708073914375a14371 3 7 (119430307908637) box27686_2_gram791 box27686_2_gram800
private theorem box27686_2_gram790_checked : box27686_2_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram788_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram790_run box27686_2_gram790_left_eq box27686_2_gram790_right_eq box27686_2_gram791_checked box27686_2_gram800_checked

def box27686_2_gram788 : Tree 12 := .split 6 0xa287a08770838273807387a1 1 7 (-33610235685000) box27686_2_gram789 box27686_2_gram790
theorem box27686_2_gram788_checked : box27686_2_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram787_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram788_run box27686_2_gram788_left_eq box27686_2_gram788_right_eq box27686_2_gram789_checked box27686_2_gram790_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
