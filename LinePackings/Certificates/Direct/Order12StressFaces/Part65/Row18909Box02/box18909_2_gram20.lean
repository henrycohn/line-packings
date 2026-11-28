module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.Bounds

/-! # Gram checks for row 18909 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram19_left.bind (run row18909Orientation.signs 2 0x61949051))).map Grid.toRows)
private def box18909_2_gram20_run0 : Option (Grid 12) := box18909_2_gram20_run0Rows.map Grid.ofRows
private theorem box18909_2_gram20_run0_eq : (box18909_2_gram19_left.bind (run row18909Orientation.signs 2 0x61949051)) = box18909_2_gram20_run0 := by decide +kernel

private theorem box18909_2_gram20_run : box18909_2_gram19_left.bind (run row18909Orientation.signs 2 0x61949051) = box18909_2_gram20_run0 :=
  box18909_2_gram20_run0_eq

private def box18909_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram20_run0 0 0 5 9 (-4945046327338) false).map Grid.toRows)
private def box18909_2_gram20_left : Option (Grid 12) := box18909_2_gram20_leftRows.map Grid.ofRows
private theorem box18909_2_gram20_left_eq : splitChild? row18909Orientation.signs box18909_2_gram20_run0 0 0 5 9 (-4945046327338) false = box18909_2_gram20_left := by decide +kernel

private def box18909_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram20_run0 0 0 5 9 (-4945046327338) true).map Grid.toRows)
private def box18909_2_gram20_right : Option (Grid 12) := box18909_2_gram20_rightRows.map Grid.ofRows
private theorem box18909_2_gram20_right_eq : splitChild? row18909Orientation.signs box18909_2_gram20_run0 0 0 5 9 (-4945046327338) true = box18909_2_gram20_right := by decide +kernel

private def box18909_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram20_left.bind (run row18909Orientation.signs 3 0x435193755491))).map Grid.toRows)
private def box18909_2_gram21_run0 : Option (Grid 12) := box18909_2_gram21_run0Rows.map Grid.ofRows
private theorem box18909_2_gram21_run0_eq : (box18909_2_gram20_left.bind (run row18909Orientation.signs 3 0x435193755491)) = box18909_2_gram21_run0 := by decide +kernel

private theorem box18909_2_gram21_run : box18909_2_gram20_left.bind (run row18909Orientation.signs 3 0x435193755491) = box18909_2_gram21_run0 :=
  box18909_2_gram21_run0_eq

private def box18909_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram21_run0 0 0 3 9 (-57722080603134) false).map Grid.toRows)
private def box18909_2_gram21_left : Option (Grid 12) := box18909_2_gram21_leftRows.map Grid.ofRows
private theorem box18909_2_gram21_left_eq : splitChild? row18909Orientation.signs box18909_2_gram21_run0 0 0 3 9 (-57722080603134) false = box18909_2_gram21_left := by decide +kernel

private def box18909_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram21_run0 0 0 3 9 (-57722080603134) true).map Grid.toRows)
private def box18909_2_gram21_right : Option (Grid 12) := box18909_2_gram21_rightRows.map Grid.ofRows
private theorem box18909_2_gram21_right_eq : splitChild? row18909Orientation.signs box18909_2_gram21_run0 0 0 3 9 (-57722080603134) true = box18909_2_gram21_right := by decide +kernel

private def box18909_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram21_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_2_gram22_run0 : Option (Grid 12) := box18909_2_gram22_run0Rows.map Grid.ofRows
private theorem box18909_2_gram22_run0_eq : (box18909_2_gram21_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_2_gram22_run0 := by decide +kernel

private theorem box18909_2_gram22_run : box18909_2_gram21_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_2_gram22_run0 :=
  box18909_2_gram22_run0_eq

private def box18909_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram22_run0 0 0 1 9 (47618811500444) false).map Grid.toRows)
private def box18909_2_gram22_left : Option (Grid 12) := box18909_2_gram22_leftRows.map Grid.ofRows
private theorem box18909_2_gram22_left_eq : splitChild? row18909Orientation.signs box18909_2_gram22_run0 0 0 1 9 (47618811500444) false = box18909_2_gram22_left := by decide +kernel

private def box18909_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram22_run0 0 0 1 9 (47618811500444) true).map Grid.toRows)
private def box18909_2_gram22_right : Option (Grid 12) := box18909_2_gram22_rightRows.map Grid.ofRows
private theorem box18909_2_gram22_right_eq : splitChild? row18909Orientation.signs box18909_2_gram22_run0 0 0 1 9 (47618811500444) true = box18909_2_gram22_right := by decide +kernel

private def box18909_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram22_left.bind (run row18909Orientation.signs 13 0x2130321021536092925395327291503161949253539143919031))).map Grid.toRows)
private def box18909_2_gram23_run0 : Option (Grid 12) := box18909_2_gram23_run0Rows.map Grid.ofRows
private theorem box18909_2_gram23_run0_eq : (box18909_2_gram22_left.bind (run row18909Orientation.signs 13 0x2130321021536092925395327291503161949253539143919031)) = box18909_2_gram23_run0 := by decide +kernel

private theorem box18909_2_gram23_run : box18909_2_gram22_left.bind (run row18909Orientation.signs 13 0x2130321021536092925395327291503161949253539143919031) = box18909_2_gram23_run0 :=
  box18909_2_gram23_run0_eq

private def box18909_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram23_run0 0 0 5 9 (-31605239992665) false).map Grid.toRows)
private def box18909_2_gram23_left : Option (Grid 12) := box18909_2_gram23_leftRows.map Grid.ofRows
private theorem box18909_2_gram23_left_eq : splitChild? row18909Orientation.signs box18909_2_gram23_run0 0 0 5 9 (-31605239992665) false = box18909_2_gram23_left := by decide +kernel

private def box18909_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram23_run0 0 0 5 9 (-31605239992665) true).map Grid.toRows)
private def box18909_2_gram23_right : Option (Grid 12) := box18909_2_gram23_rightRows.map Grid.ofRows
private theorem box18909_2_gram23_right_eq : splitChild? row18909Orientation.signs box18909_2_gram23_run0 0 0 5 9 (-31605239992665) true = box18909_2_gram23_right := by decide +kernel

private def box18909_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram23_left.bind (run row18909Orientation.signs 15 0x965295326532659132102196219561727691612072966392609263909253))).map Grid.toRows)
private def box18909_2_gram24_run0 : Option (Grid 12) := box18909_2_gram24_run0Rows.map Grid.ofRows
private theorem box18909_2_gram24_run0_eq : (box18909_2_gram23_left.bind (run row18909Orientation.signs 15 0x965295326532659132102196219561727691612072966392609263909253)) = box18909_2_gram24_run0 := by decide +kernel

private theorem box18909_2_gram24_run : box18909_2_gram23_left.bind (run row18909Orientation.signs 15 0x965295326532659132102196219561727691612072966392609263909253) = box18909_2_gram24_run0 :=
  box18909_2_gram24_run0_eq

def box18909_2_gram24 : Tree 12 := .close 15 0x965295326532659132102196219561727691612072966392609263909253
private theorem box18909_2_gram24_checked : box18909_2_gram24.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram24_run (by decide +kernel)

private def box18909_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram23_right.bind (run row18909Orientation.signs 32 0x61846183867381436352874274327691425143218760824082302130321082b65496b29672964296219664956195729364539253635260526532769165912130321021966372617276916120729670936052659154916120))).map Grid.toRows)
private def box18909_2_gram25_run0 : Option (Grid 12) := box18909_2_gram25_run0Rows.map Grid.ofRows
private theorem box18909_2_gram25_run0_eq : (box18909_2_gram23_right.bind (run row18909Orientation.signs 32 0x61846183867381436352874274327691425143218760824082302130321082b65496b29672964296219664956195729364539253635260526532769165912130321021966372617276916120729670936052659154916120)) = box18909_2_gram25_run0 := by decide +kernel

private def box18909_2_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram25_run0.bind (run row18909Orientation.signs 12 0x618461838673814363528742743276914251432187608240))).map Grid.toRows)
private def box18909_2_gram25_run32 : Option (Grid 12) := box18909_2_gram25_run32Rows.map Grid.ofRows
private theorem box18909_2_gram25_run32_eq : (box18909_2_gram25_run0.bind (run row18909Orientation.signs 12 0x618461838673814363528742743276914251432187608240)) = box18909_2_gram25_run32 := by decide +kernel

private theorem box18909_2_gram25_run : box18909_2_gram23_right.bind (run row18909Orientation.signs 44 0x61846183867381436352874274327691425143218760824082302130321082b65496b29672964296219664956195729364539253635260526532769165912130321021966372617276916120729670936052659154916120) = box18909_2_gram25_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0x61846183867381436352874274327691425143218760824082302130321082b65496b29672964296219664956195729364539253635260526532769165912130321021966372617276916120729670936052659154916120 box18909_2_gram25_run0_eq (box18909_2_gram25_run32_eq)

def box18909_2_gram25 : Tree 12 := .close 44 0x61846183867381436352874274327691425143218760824082302130321082b65496b29672964296219664956195729364539253635260526532769165912130321021966372617276916120729670936052659154916120
private theorem box18909_2_gram25_checked : box18909_2_gram25.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram25_run (by decide +kernel)

def box18909_2_gram23 : Tree 12 := .split 13 0x2130321021536092925395327291503161949253539143919031 5 9 (-31605239992665) box18909_2_gram24 box18909_2_gram25
private theorem box18909_2_gram23_checked : box18909_2_gram23.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram23_run box18909_2_gram23_left_eq box18909_2_gram23_right_eq box18909_2_gram24_checked box18909_2_gram25_checked

private def box18909_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram22_right.bind (run row18909Orientation.signs 22 0x7631762163212130321072962196619476936493619363924351639092537253905354915391935195319031))).map Grid.toRows)
private def box18909_2_gram26_run0 : Option (Grid 12) := box18909_2_gram26_run0Rows.map Grid.ofRows
private theorem box18909_2_gram26_run0_eq : (box18909_2_gram22_right.bind (run row18909Orientation.signs 22 0x7631762163212130321072962196619476936493619363924351639092537253905354915391935195319031)) = box18909_2_gram26_run0 := by decide +kernel

private theorem box18909_2_gram26_run : box18909_2_gram22_right.bind (run row18909Orientation.signs 22 0x7631762163212130321072962196619476936493619363924351639092537253905354915391935195319031) = box18909_2_gram26_run0 :=
  box18909_2_gram26_run0_eq

def box18909_2_gram26 : Tree 12 := .close 22 0x7631762163212130321072962196619476936493619363924351639092537253905354915391935195319031
private theorem box18909_2_gram26_checked : box18909_2_gram26.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram26_run (by decide +kernel)

def box18909_2_gram22 : Tree 12 := .split 1 0x6397 1 9 (47618811500444) box18909_2_gram23 box18909_2_gram26
private theorem box18909_2_gram22_checked : box18909_2_gram22.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram21_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram22_run box18909_2_gram22_left_eq box18909_2_gram22_right_eq box18909_2_gram23_checked box18909_2_gram26_checked

private def box18909_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram21_right.bind (run row18909Orientation.signs 19 0x6172769172966172769161727691769364936392639061207296925360929532925395329031))).map Grid.toRows)
private def box18909_2_gram27_run0 : Option (Grid 12) := box18909_2_gram27_run0Rows.map Grid.ofRows
private theorem box18909_2_gram27_run0_eq : (box18909_2_gram21_right.bind (run row18909Orientation.signs 19 0x6172769172966172769161727691769364936392639061207296925360929532925395329031)) = box18909_2_gram27_run0 := by decide +kernel

private theorem box18909_2_gram27_run : box18909_2_gram21_right.bind (run row18909Orientation.signs 19 0x6172769172966172769161727691769364936392639061207296925360929532925395329031) = box18909_2_gram27_run0 :=
  box18909_2_gram27_run0_eq

private def box18909_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram27_run0 0 0 1 9 (47618811500444) false).map Grid.toRows)
private def box18909_2_gram27_left : Option (Grid 12) := box18909_2_gram27_leftRows.map Grid.ofRows
private theorem box18909_2_gram27_left_eq : splitChild? row18909Orientation.signs box18909_2_gram27_run0 0 0 1 9 (47618811500444) false = box18909_2_gram27_left := by decide +kernel

private def box18909_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram27_run0 0 0 1 9 (47618811500444) true).map Grid.toRows)
private def box18909_2_gram27_right : Option (Grid 12) := box18909_2_gram27_rightRows.map Grid.ofRows
private theorem box18909_2_gram27_right_eq : splitChild? row18909Orientation.signs box18909_2_gram27_run0 0 0 1 9 (47618811500444) true = box18909_2_gram27_right := by decide +kernel

private def box18909_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram27_left.bind (run row18909Orientation.signs 23 0x72962130321021966172953276917291213032107296219692536172769172912130321021966194617276917291))).map Grid.toRows)
private def box18909_2_gram28_run0 : Option (Grid 12) := box18909_2_gram28_run0Rows.map Grid.ofRows
private theorem box18909_2_gram28_run0_eq : (box18909_2_gram27_left.bind (run row18909Orientation.signs 23 0x72962130321021966172953276917291213032107296219692536172769172912130321021966194617276917291)) = box18909_2_gram28_run0 := by decide +kernel

private theorem box18909_2_gram28_run : box18909_2_gram27_left.bind (run row18909Orientation.signs 23 0x72962130321021966172953276917291213032107296219692536172769172912130321021966194617276917291) = box18909_2_gram28_run0 :=
  box18909_2_gram28_run0_eq

private def box18909_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram28_run0 0 0 3 9 (-38477109174441) false).map Grid.toRows)
private def box18909_2_gram28_left : Option (Grid 12) := box18909_2_gram28_leftRows.map Grid.ofRows
private theorem box18909_2_gram28_left_eq : splitChild? row18909Orientation.signs box18909_2_gram28_run0 0 0 3 9 (-38477109174441) false = box18909_2_gram28_left := by decide +kernel

private def box18909_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram28_run0 0 0 3 9 (-38477109174441) true).map Grid.toRows)
private def box18909_2_gram28_right : Option (Grid 12) := box18909_2_gram28_rightRows.map Grid.ofRows
private theorem box18909_2_gram28_right_eq : splitChild? row18909Orientation.signs box18909_2_gram28_run0 0 0 3 9 (-38477109174441) true = box18909_2_gram28_right := by decide +kernel

private def box18909_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram28_left.bind (run row18909Orientation.signs 32 0x829686949864869398318231814343214296649564729532653265914251213032105496729642962196639564757293617295326532769165917491213032106397729621967495759372937193925361729532769154915391729121303210))).map Grid.toRows)
private def box18909_2_gram29_run0 : Option (Grid 12) := box18909_2_gram29_run0Rows.map Grid.ofRows
private theorem box18909_2_gram29_run0_eq : (box18909_2_gram28_left.bind (run row18909Orientation.signs 32 0x829686949864869398318231814343214296649564729532653265914251213032105496729642962196639564757293617295326532769165917491213032106397729621967495759372937193925361729532769154915391729121303210)) = box18909_2_gram29_run0 := by decide +kernel

private def box18909_2_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram29_run0.bind (run row18909Orientation.signs 16 0x8296869498648693983182318143432142966495647295326532659142512130))).map Grid.toRows)
private def box18909_2_gram29_run32 : Option (Grid 12) := box18909_2_gram29_run32Rows.map Grid.ofRows
private theorem box18909_2_gram29_run32_eq : (box18909_2_gram29_run0.bind (run row18909Orientation.signs 16 0x8296869498648693983182318143432142966495647295326532659142512130)) = box18909_2_gram29_run32 := by decide +kernel

private theorem box18909_2_gram29_run : box18909_2_gram28_left.bind (run row18909Orientation.signs 48 0x829686949864869398318231814343214296649564729532653265914251213032105496729642962196639564757293617295326532769165917491213032106397729621967495759372937193925361729532769154915391729121303210) = box18909_2_gram29_run32 :=
  run_from_eq row18909Orientation.signs 32 16 0x829686949864869398318231814343214296649564729532653265914251213032105496729642962196639564757293617295326532769165917491213032106397729621967495759372937193925361729532769154915391729121303210 box18909_2_gram29_run0_eq (box18909_2_gram29_run32_eq)

def box18909_2_gram29 : Tree 12 := .close 48 0x829686949864869398318231814343214296649564729532653265914251213032105496729642962196639564757293617295326532769165917491213032106397729621967495759372937193925361729532769154915391729121303210
private theorem box18909_2_gram29_checked : box18909_2_gram29.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram29_run (by decide +kernel)

private def box18909_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram28_right.bind (run row18909Orientation.signs 4 0x2196619491736491))).map Grid.toRows)
private def box18909_2_gram30_run0 : Option (Grid 12) := box18909_2_gram30_run0Rows.map Grid.ofRows
private theorem box18909_2_gram30_run0_eq : (box18909_2_gram28_right.bind (run row18909Orientation.signs 4 0x2196619491736491)) = box18909_2_gram30_run0 := by decide +kernel

private theorem box18909_2_gram30_run : box18909_2_gram28_right.bind (run row18909Orientation.signs 4 0x2196619491736491) = box18909_2_gram30_run0 :=
  box18909_2_gram30_run0_eq

def box18909_2_gram30 : Tree 12 := .close 4 0x2196619491736491
private theorem box18909_2_gram30_checked : box18909_2_gram30.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram30_run (by decide +kernel)

def box18909_2_gram28 : Tree 12 := .split 23 0x72962130321021966172953276917291213032107296219692536172769172912130321021966194617276917291 3 9 (-38477109174441) box18909_2_gram29 box18909_2_gram30
private theorem box18909_2_gram28_checked : box18909_2_gram28.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram27_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram28_run box18909_2_gram28_left_eq box18909_2_gram28_right_eq box18909_2_gram29_checked box18909_2_gram30_checked

private def box18909_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram27_right.bind (run row18909Orientation.signs 15 0x312021966194649361936352659153913210219643959375619454915391))).map Grid.toRows)
private def box18909_2_gram31_run0 : Option (Grid 12) := box18909_2_gram31_run0Rows.map Grid.ofRows
private theorem box18909_2_gram31_run0_eq : (box18909_2_gram27_right.bind (run row18909Orientation.signs 15 0x312021966194649361936352659153913210219643959375619454915391)) = box18909_2_gram31_run0 := by decide +kernel

private theorem box18909_2_gram31_run : box18909_2_gram27_right.bind (run row18909Orientation.signs 15 0x312021966194649361936352659153913210219643959375619454915391) = box18909_2_gram31_run0 :=
  box18909_2_gram31_run0_eq

def box18909_2_gram31 : Tree 12 := .close 15 0x312021966194649361936352659153913210219643959375619454915391
private theorem box18909_2_gram31_checked : box18909_2_gram31.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram31_run (by decide +kernel)

def box18909_2_gram27 : Tree 12 := .split 19 0x6172769172966172769161727691769364936392639061207296925360929532925395329031 1 9 (47618811500444) box18909_2_gram28 box18909_2_gram31
private theorem box18909_2_gram27_checked : box18909_2_gram27.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram21_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram27_run box18909_2_gram27_left_eq box18909_2_gram27_right_eq box18909_2_gram28_checked box18909_2_gram31_checked

def box18909_2_gram21 : Tree 12 := .split 3 0x435193755491 3 9 (-57722080603134) box18909_2_gram22 box18909_2_gram27
private theorem box18909_2_gram21_checked : box18909_2_gram21.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram21_run box18909_2_gram21_left_eq box18909_2_gram21_right_eq box18909_2_gram22_checked box18909_2_gram27_checked

private theorem box18909_2_gram32_run : box18909_2_gram20_right.bind (run row18909Orientation.signs 0 0x0) = box18909_2_gram20_right :=
  run_from_zero row18909Orientation.signs 0 box18909_2_gram20_right

private def box18909_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram20_right 0 0 3 9 (-56027629920175) false).map Grid.toRows)
private def box18909_2_gram32_left : Option (Grid 12) := box18909_2_gram32_leftRows.map Grid.ofRows
private theorem box18909_2_gram32_left_eq : splitChild? row18909Orientation.signs box18909_2_gram20_right 0 0 3 9 (-56027629920175) false = box18909_2_gram32_left := by decide +kernel

private def box18909_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram20_right 0 0 3 9 (-56027629920175) true).map Grid.toRows)
private def box18909_2_gram32_right : Option (Grid 12) := box18909_2_gram32_rightRows.map Grid.ofRows
private theorem box18909_2_gram32_right_eq : splitChild? row18909Orientation.signs box18909_2_gram20_right 0 0 3 9 (-56027629920175) true = box18909_2_gram32_right := by decide +kernel

private def box18909_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram32_left.bind (run row18909Orientation.signs 2 0x63979253))).map Grid.toRows)
private def box18909_2_gram33_run0 : Option (Grid 12) := box18909_2_gram33_run0Rows.map Grid.ofRows
private theorem box18909_2_gram33_run0_eq : (box18909_2_gram32_left.bind (run row18909Orientation.signs 2 0x63979253)) = box18909_2_gram33_run0 := by decide +kernel

private theorem box18909_2_gram33_run : box18909_2_gram32_left.bind (run row18909Orientation.signs 2 0x63979253) = box18909_2_gram33_run0 :=
  box18909_2_gram33_run0_eq

private def box18909_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram33_run0 0 0 1 9 (47618811500444) false).map Grid.toRows)
private def box18909_2_gram33_left : Option (Grid 12) := box18909_2_gram33_leftRows.map Grid.ofRows
private theorem box18909_2_gram33_left_eq : splitChild? row18909Orientation.signs box18909_2_gram33_run0 0 0 1 9 (47618811500444) false = box18909_2_gram33_left := by decide +kernel

private def box18909_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram33_run0 0 0 1 9 (47618811500444) true).map Grid.toRows)
private def box18909_2_gram33_right : Option (Grid 12) := box18909_2_gram33_rightRows.map Grid.ofRows
private theorem box18909_2_gram33_right_eq : splitChild? row18909Orientation.signs box18909_2_gram33_run0 0 0 1 9 (47618811500444) true = box18909_2_gram33_right := by decide +kernel

private def box18909_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram33_left.bind (run row18909Orientation.signs 5 0x72916194725375917491))).map Grid.toRows)
private def box18909_2_gram34_run0 : Option (Grid 12) := box18909_2_gram34_run0Rows.map Grid.ofRows
private theorem box18909_2_gram34_run0_eq : (box18909_2_gram33_left.bind (run row18909Orientation.signs 5 0x72916194725375917491)) = box18909_2_gram34_run0 := by decide +kernel

private theorem box18909_2_gram34_run : box18909_2_gram33_left.bind (run row18909Orientation.signs 5 0x72916194725375917491) = box18909_2_gram34_run0 :=
  box18909_2_gram34_run0_eq

private def box18909_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram34_run0 0 0 5 9 (22632970936845) false).map Grid.toRows)
private def box18909_2_gram34_left : Option (Grid 12) := box18909_2_gram34_leftRows.map Grid.ofRows
private theorem box18909_2_gram34_left_eq : splitChild? row18909Orientation.signs box18909_2_gram34_run0 0 0 5 9 (22632970936845) false = box18909_2_gram34_left := by decide +kernel

private def box18909_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram34_run0 0 0 5 9 (22632970936845) true).map Grid.toRows)
private def box18909_2_gram34_right : Option (Grid 12) := box18909_2_gram34_rightRows.map Grid.ofRows
private theorem box18909_2_gram34_right_eq : splitChild? row18909Orientation.signs box18909_2_gram34_run0 0 0 5 9 (22632970936845) true = box18909_2_gram34_right := by decide +kernel

private def box18909_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram34_left.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_2_gram35_run0 : Option (Grid 12) := box18909_2_gram35_run0Rows.map Grid.ofRows
private theorem box18909_2_gram35_run0_eq : (box18909_2_gram34_left.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_2_gram35_run0 := by decide +kernel

private theorem box18909_2_gram35_run : box18909_2_gram34_left.bind (run row18909Orientation.signs 2 0x54919051) = box18909_2_gram35_run0 :=
  box18909_2_gram35_run0_eq

private def box18909_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram35_run0 0 0 3 9 (-76164679918319) false).map Grid.toRows)
private def box18909_2_gram35_left : Option (Grid 12) := box18909_2_gram35_leftRows.map Grid.ofRows
private theorem box18909_2_gram35_left_eq : splitChild? row18909Orientation.signs box18909_2_gram35_run0 0 0 3 9 (-76164679918319) false = box18909_2_gram35_left := by decide +kernel

private def box18909_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram35_run0 0 0 3 9 (-76164679918319) true).map Grid.toRows)
private def box18909_2_gram35_right : Option (Grid 12) := box18909_2_gram35_rightRows.map Grid.ofRows
private theorem box18909_2_gram35_right_eq : splitChild? row18909Orientation.signs box18909_2_gram35_run0 0 0 3 9 (-76164679918319) true = box18909_2_gram35_right := by decide +kernel

private def box18909_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram35_left.bind (run row18909Orientation.signs 32 0x816386538543814361724321213032105496729642962196649563956195729392636453925363726532769132102196926363726172769161207693729363902130321072966052905185415031639771939253215353914391))).map Grid.toRows)
private def box18909_2_gram36_run0 : Option (Grid 12) := box18909_2_gram36_run0Rows.map Grid.ofRows
private theorem box18909_2_gram36_run0_eq : (box18909_2_gram35_left.bind (run row18909Orientation.signs 32 0x816386538543814361724321213032105496729642962196649563956195729392636453925363726532769132102196926363726172769161207693729363902130321072966052905185415031639771939253215353914391)) = box18909_2_gram36_run0 := by decide +kernel

private def box18909_2_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram36_run0.bind (run row18909Orientation.signs 13 0x8163865385438143617243212130321054967296429621966495))).map Grid.toRows)
private def box18909_2_gram36_run32 : Option (Grid 12) := box18909_2_gram36_run32Rows.map Grid.ofRows
private theorem box18909_2_gram36_run32_eq : (box18909_2_gram36_run0.bind (run row18909Orientation.signs 13 0x8163865385438143617243212130321054967296429621966495)) = box18909_2_gram36_run32 := by decide +kernel

private theorem box18909_2_gram36_run : box18909_2_gram35_left.bind (run row18909Orientation.signs 45 0x816386538543814361724321213032105496729642962196649563956195729392636453925363726532769132102196926363726172769161207693729363902130321072966052905185415031639771939253215353914391) = box18909_2_gram36_run32 :=
  run_from_eq row18909Orientation.signs 32 13 0x816386538543814361724321213032105496729642962196649563956195729392636453925363726532769132102196926363726172769161207693729363902130321072966052905185415031639771939253215353914391 box18909_2_gram36_run0_eq (box18909_2_gram36_run32_eq)

def box18909_2_gram36 : Tree 12 := .close 45 0x816386538543814361724321213032105496729642962196649563956195729392636453925363726532769132102196926363726172769161207693729363902130321072966052905185415031639771939253215353914391
private theorem box18909_2_gram36_checked : box18909_2_gram36.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram35_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram36_run (by decide +kernel)

private def box18909_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram35_right.bind (run row18909Orientation.signs 32 0x6183867381438742743276914251432143808760824082302130321082b65496b29642962196649563956472617265326032769142514051603150212130321054967296429621966395729392536172653276916591649121303210729621967293925361727691321021966172769172936193765363926390213032107296215360922130925332107093215353919031))).map Grid.toRows)
private def box18909_2_gram37_run0 : Option (Grid 12) := box18909_2_gram37_run0Rows.map Grid.ofRows
private theorem box18909_2_gram37_run0_eq : (box18909_2_gram35_right.bind (run row18909Orientation.signs 32 0x6183867381438742743276914251432143808760824082302130321082b65496b29642962196649563956472617265326032769142514051603150212130321054967296429621966395729392536172653276916591649121303210729621967293925361727691321021966172769172936193765363926390213032107296215360922130925332107093215353919031)) = box18909_2_gram37_run0 := by decide +kernel

private def box18909_2_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram37_run0.bind (run row18909Orientation.signs 32 0x6183867381438742743276914251432143808760824082302130321082b65496b296429621966495639564726172653260327691425140516031502121303210549672964296219663957293925361726532))).map Grid.toRows)
private def box18909_2_gram37_run32 : Option (Grid 12) := box18909_2_gram37_run32Rows.map Grid.ofRows
private theorem box18909_2_gram37_run32_eq : (box18909_2_gram37_run0.bind (run row18909Orientation.signs 32 0x6183867381438742743276914251432143808760824082302130321082b65496b296429621966495639564726172653260327691425140516031502121303210549672964296219663957293925361726532)) = box18909_2_gram37_run32 := by decide +kernel

private def box18909_2_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram37_run32.bind (run row18909Orientation.signs 9 0x618386738143874274327691425143214380))).map Grid.toRows)
private def box18909_2_gram37_run64 : Option (Grid 12) := box18909_2_gram37_run64Rows.map Grid.ofRows
private theorem box18909_2_gram37_run64_eq : (box18909_2_gram37_run32.bind (run row18909Orientation.signs 9 0x618386738143874274327691425143214380)) = box18909_2_gram37_run64 := by decide +kernel

private theorem box18909_2_gram37_run : box18909_2_gram35_right.bind (run row18909Orientation.signs 73 0x6183867381438742743276914251432143808760824082302130321082b65496b29642962196649563956472617265326032769142514051603150212130321054967296429621966395729392536172653276916591649121303210729621967293925361727691321021966172769172936193765363926390213032107296215360922130925332107093215353919031) = box18909_2_gram37_run64 :=
  run_from_eq row18909Orientation.signs 32 41 0x6183867381438742743276914251432143808760824082302130321082b65496b29642962196649563956472617265326032769142514051603150212130321054967296429621966395729392536172653276916591649121303210729621967293925361727691321021966172769172936193765363926390213032107296215360922130925332107093215353919031 box18909_2_gram37_run0_eq (run_from_eq row18909Orientation.signs 32 9 0x6183867381438742743276914251432143808760824082302130321082b65496b296429621966495639564726172653260327691425140516031502121303210549672964296219663957293925361726532 box18909_2_gram37_run32_eq (box18909_2_gram37_run64_eq))

def box18909_2_gram37 : Tree 12 := .close 73 0x6183867381438742743276914251432143808760824082302130321082b65496b29642962196649563956472617265326032769142514051603150212130321054967296429621966395729392536172653276916591649121303210729621967293925361727691321021966172769172936193765363926390213032107296215360922130925332107093215353919031
private theorem box18909_2_gram37_checked : box18909_2_gram37.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram35_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram37_run (by decide +kernel)

def box18909_2_gram35 : Tree 12 := .split 2 0x54919051 3 9 (-76164679918319) box18909_2_gram36 box18909_2_gram37
private theorem box18909_2_gram35_checked : box18909_2_gram35.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram34_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram35_run box18909_2_gram35_left_eq box18909_2_gram35_right_eq box18909_2_gram36_checked box18909_2_gram37_checked

private def box18909_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram34_right.bind (run row18909Orientation.signs 16 0x21303210a195a971a1952153a971a195a971a195a971a1757591549153919051))).map Grid.toRows)
private def box18909_2_gram38_run0 : Option (Grid 12) := box18909_2_gram38_run0Rows.map Grid.ofRows
private theorem box18909_2_gram38_run0_eq : (box18909_2_gram34_right.bind (run row18909Orientation.signs 16 0x21303210a195a971a1952153a971a195a971a195a971a1757591549153919051)) = box18909_2_gram38_run0 := by decide +kernel

private theorem box18909_2_gram38_run : box18909_2_gram34_right.bind (run row18909Orientation.signs 16 0x21303210a195a971a1952153a971a195a971a195a971a1757591549153919051) = box18909_2_gram38_run0 :=
  box18909_2_gram38_run0_eq

private def box18909_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram38_run0 0 0 3 9 (-76164679918319) false).map Grid.toRows)
private def box18909_2_gram38_left : Option (Grid 12) := box18909_2_gram38_leftRows.map Grid.ofRows
private theorem box18909_2_gram38_left_eq : splitChild? row18909Orientation.signs box18909_2_gram38_run0 0 0 3 9 (-76164679918319) false = box18909_2_gram38_left := by decide +kernel

private def box18909_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram38_run0 0 0 3 9 (-76164679918319) true).map Grid.toRows)
private def box18909_2_gram38_right : Option (Grid 12) := box18909_2_gram38_rightRows.map Grid.ofRows
private theorem box18909_2_gram38_right_eq : splitChild? row18909Orientation.signs box18909_2_gram38_run0 0 0 3 9 (-76164679918319) true = box18909_2_gram38_right := by decide +kernel

private def box18909_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram38_left.bind (run row18909Orientation.signs 6 0x854163906397814343913210))).map Grid.toRows)
private def box18909_2_gram39_run0 : Option (Grid 12) := box18909_2_gram39_run0Rows.map Grid.ofRows
private theorem box18909_2_gram39_run0_eq : (box18909_2_gram38_left.bind (run row18909Orientation.signs 6 0x854163906397814343913210)) = box18909_2_gram39_run0 := by decide +kernel

private theorem box18909_2_gram39_run : box18909_2_gram38_left.bind (run row18909Orientation.signs 6 0x854163906397814343913210) = box18909_2_gram39_run0 :=
  box18909_2_gram39_run0_eq

private def box18909_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram39_run0 0 0 1 9 (31686170712165) false).map Grid.toRows)
private def box18909_2_gram39_left : Option (Grid 12) := box18909_2_gram39_leftRows.map Grid.ofRows
private theorem box18909_2_gram39_left_eq : splitChild? row18909Orientation.signs box18909_2_gram39_run0 0 0 1 9 (31686170712165) false = box18909_2_gram39_left := by decide +kernel

private def box18909_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram39_run0 0 0 1 9 (31686170712165) true).map Grid.toRows)
private def box18909_2_gram39_right : Option (Grid 12) := box18909_2_gram39_rightRows.map Grid.ofRows
private theorem box18909_2_gram39_right_eq : splitChild? row18909Orientation.signs box18909_2_gram39_run0 0 0 1 9 (31686170712165) true = box18909_2_gram39_right := by decide +kernel

private def box18909_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram39_left.bind (run row18909Orientation.signs 32 0xa198a8b6a195986585949853865363726532a69176917291a9719251854121303210729621966395619585946194719398539253814361526532859154915391439192519831))).map Grid.toRows)
private def box18909_2_gram40_run0 : Option (Grid 12) := box18909_2_gram40_run0Rows.map Grid.ofRows
private theorem box18909_2_gram40_run0_eq : (box18909_2_gram39_left.bind (run row18909Orientation.signs 32 0xa198a8b6a195986585949853865363726532a69176917291a9719251854121303210729621966395619585946194719398539253814361526532859154915391439192519831)) = box18909_2_gram40_run0 := by decide +kernel

private def box18909_2_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram40_run0.bind (run row18909Orientation.signs 3 0xa198a8b6a195))).map Grid.toRows)
private def box18909_2_gram40_run32 : Option (Grid 12) := box18909_2_gram40_run32Rows.map Grid.ofRows
private theorem box18909_2_gram40_run32_eq : (box18909_2_gram40_run0.bind (run row18909Orientation.signs 3 0xa198a8b6a195)) = box18909_2_gram40_run32 := by decide +kernel

private theorem box18909_2_gram40_run : box18909_2_gram39_left.bind (run row18909Orientation.signs 35 0xa198a8b6a195986585949853865363726532a69176917291a9719251854121303210729621966395619585946194719398539253814361526532859154915391439192519831) = box18909_2_gram40_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0xa198a8b6a195986585949853865363726532a69176917291a9719251854121303210729621966395619585946194719398539253814361526532859154915391439192519831 box18909_2_gram40_run0_eq (box18909_2_gram40_run32_eq)

def box18909_2_gram40 : Tree 12 := .close 35 0xa198a8b6a195986585949853865363726532a69176917291a9719251854121303210729621966395619585946194719398539253814361526532859154915391439192519831
private theorem box18909_2_gram40_checked : box18909_2_gram40.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram39_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram40_run (by decide +kernel)

private def box18909_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram39_right.bind (run row18909Orientation.signs 19 0x219692a561946453639261526532a971a2516390213032107193925321535491539190519031))).map Grid.toRows)
private def box18909_2_gram41_run0 : Option (Grid 12) := box18909_2_gram41_run0Rows.map Grid.ofRows
private theorem box18909_2_gram41_run0_eq : (box18909_2_gram39_right.bind (run row18909Orientation.signs 19 0x219692a561946453639261526532a971a2516390213032107193925321535491539190519031)) = box18909_2_gram41_run0 := by decide +kernel

private theorem box18909_2_gram41_run : box18909_2_gram39_right.bind (run row18909Orientation.signs 19 0x219692a561946453639261526532a971a2516390213032107193925321535491539190519031) = box18909_2_gram41_run0 :=
  box18909_2_gram41_run0_eq

def box18909_2_gram41 : Tree 12 := .close 19 0x219692a561946453639261526532a971a2516390213032107193925321535491539190519031
private theorem box18909_2_gram41_checked : box18909_2_gram41.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram39_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram41_run (by decide +kernel)

def box18909_2_gram39 : Tree 12 := .split 6 0x854163906397814343913210 1 9 (31686170712165) box18909_2_gram40 box18909_2_gram41
private theorem box18909_2_gram39_checked : box18909_2_gram39.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram38_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram39_run box18909_2_gram39_left_eq box18909_2_gram39_right_eq box18909_2_gram40_checked box18909_2_gram41_checked

private def box18909_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram38_right.bind (run row18909Orientation.signs 32 0x98539862853285418631923182312130321082b6b2962196b2a5b5639853925381436532a2519231432186508540853021303210549642962196639592536472653261326032769142519231603150212130321072964296219663956195649372939253639261526532438021303210925321536392405150315021639021303210a1956593925321535391a971903163903210))).map Grid.toRows)
private def box18909_2_gram42_run0 : Option (Grid 12) := box18909_2_gram42_run0Rows.map Grid.ofRows
private theorem box18909_2_gram42_run0_eq : (box18909_2_gram38_right.bind (run row18909Orientation.signs 32 0x98539862853285418631923182312130321082b6b2962196b2a5b5639853925381436532a2519231432186508540853021303210549642962196639592536472653261326032769142519231603150212130321072964296219663956195649372939253639261526532438021303210925321536392405150315021639021303210a1956593925321535391a971903163903210)) = box18909_2_gram42_run0 := by decide +kernel

private def box18909_2_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram42_run0.bind (run row18909Orientation.signs 32 0x98539862853285418631923182312130321082b6b2962196b2a5b5639853925381436532a25192314321865085408530213032105496429621966395925364726532613260327691425192316031502121303210))).map Grid.toRows)
private def box18909_2_gram42_run32 : Option (Grid 12) := box18909_2_gram42_run32Rows.map Grid.ofRows
private theorem box18909_2_gram42_run32_eq : (box18909_2_gram42_run0.bind (run row18909Orientation.signs 32 0x98539862853285418631923182312130321082b6b2962196b2a5b5639853925381436532a25192314321865085408530213032105496429621966395925364726532613260327691425192316031502121303210)) = box18909_2_gram42_run32 := by decide +kernel

private def box18909_2_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram42_run32.bind (run row18909Orientation.signs 10 0x98539862853285418631923182312130321082b6))).map Grid.toRows)
private def box18909_2_gram42_run64 : Option (Grid 12) := box18909_2_gram42_run64Rows.map Grid.ofRows
private theorem box18909_2_gram42_run64_eq : (box18909_2_gram42_run32.bind (run row18909Orientation.signs 10 0x98539862853285418631923182312130321082b6)) = box18909_2_gram42_run64 := by decide +kernel

private theorem box18909_2_gram42_run : box18909_2_gram38_right.bind (run row18909Orientation.signs 74 0x98539862853285418631923182312130321082b6b2962196b2a5b5639853925381436532a2519231432186508540853021303210549642962196639592536472653261326032769142519231603150212130321072964296219663956195649372939253639261526532438021303210925321536392405150315021639021303210a1956593925321535391a971903163903210) = box18909_2_gram42_run64 :=
  run_from_eq row18909Orientation.signs 32 42 0x98539862853285418631923182312130321082b6b2962196b2a5b5639853925381436532a2519231432186508540853021303210549642962196639592536472653261326032769142519231603150212130321072964296219663956195649372939253639261526532438021303210925321536392405150315021639021303210a1956593925321535391a971903163903210 box18909_2_gram42_run0_eq (run_from_eq row18909Orientation.signs 32 10 0x98539862853285418631923182312130321082b6b2962196b2a5b5639853925381436532a25192314321865085408530213032105496429621966395925364726532613260327691425192316031502121303210 box18909_2_gram42_run32_eq (box18909_2_gram42_run64_eq))

def box18909_2_gram42 : Tree 12 := .close 74 0x98539862853285418631923182312130321082b6b2962196b2a5b5639853925381436532a2519231432186508540853021303210549642962196639592536472653261326032769142519231603150212130321072964296219663956195649372939253639261526532438021303210925321536392405150315021639021303210a1956593925321535391a971903163903210
private theorem box18909_2_gram42_checked : box18909_2_gram42.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram38_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram42_run (by decide +kernel)

def box18909_2_gram38 : Tree 12 := .split 16 0x21303210a195a971a1952153a971a195a971a195a971a1757591549153919051 3 9 (-76164679918319) box18909_2_gram39 box18909_2_gram42
private theorem box18909_2_gram38_checked : box18909_2_gram38.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram34_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram38_run box18909_2_gram38_left_eq box18909_2_gram38_right_eq box18909_2_gram39_checked box18909_2_gram42_checked

def box18909_2_gram34 : Tree 12 := .split 5 0x72916194725375917491 5 9 (22632970936845) box18909_2_gram35 box18909_2_gram38
private theorem box18909_2_gram34_checked : box18909_2_gram34.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram33_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram34_run box18909_2_gram34_left_eq box18909_2_gram34_right_eq box18909_2_gram35_checked box18909_2_gram38_checked

private theorem box18909_2_gram43_run : box18909_2_gram33_right.bind (run row18909Orientation.signs 0 0x0) = box18909_2_gram33_right :=
  run_from_zero row18909Orientation.signs 0 box18909_2_gram33_right

private def box18909_2_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram33_right 0 0 5 9 (22632970936845) false).map Grid.toRows)
private def box18909_2_gram43_left : Option (Grid 12) := box18909_2_gram43_leftRows.map Grid.ofRows
private theorem box18909_2_gram43_left_eq : splitChild? row18909Orientation.signs box18909_2_gram33_right 0 0 5 9 (22632970936845) false = box18909_2_gram43_left := by decide +kernel

private def box18909_2_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram33_right 0 0 5 9 (22632970936845) true).map Grid.toRows)
private def box18909_2_gram43_right : Option (Grid 12) := box18909_2_gram43_rightRows.map Grid.ofRows
private theorem box18909_2_gram43_right_eq : splitChild? row18909Orientation.signs box18909_2_gram33_right 0 0 5 9 (22632970936845) true = box18909_2_gram43_right := by decide +kernel

private def box18909_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram43_left.bind (run row18909Orientation.signs 7 0x6092435190515031925354915391))).map Grid.toRows)
private def box18909_2_gram44_run0 : Option (Grid 12) := box18909_2_gram44_run0Rows.map Grid.ofRows
private theorem box18909_2_gram44_run0_eq : (box18909_2_gram43_left.bind (run row18909Orientation.signs 7 0x6092435190515031925354915391)) = box18909_2_gram44_run0 := by decide +kernel

private theorem box18909_2_gram44_run : box18909_2_gram43_left.bind (run row18909Orientation.signs 7 0x6092435190515031925354915391) = box18909_2_gram44_run0 :=
  box18909_2_gram44_run0_eq

private def box18909_2_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram44_run0 0 0 3 9 (-76164679918319) false).map Grid.toRows)
private def box18909_2_gram44_left : Option (Grid 12) := box18909_2_gram44_leftRows.map Grid.ofRows
private theorem box18909_2_gram44_left_eq : splitChild? row18909Orientation.signs box18909_2_gram44_run0 0 0 3 9 (-76164679918319) false = box18909_2_gram44_left := by decide +kernel

private def box18909_2_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram44_run0 0 0 3 9 (-76164679918319) true).map Grid.toRows)
private def box18909_2_gram44_right : Option (Grid 12) := box18909_2_gram44_rightRows.map Grid.ofRows
private theorem box18909_2_gram44_right_eq : splitChild? row18909Orientation.signs box18909_2_gram44_run0 0 0 3 9 (-76164679918319) true = box18909_2_gram44_right := by decide +kernel

private def box18909_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram44_left.bind (run row18909Orientation.signs 8 0x65326591639161946493619363926390))).map Grid.toRows)
private def box18909_2_gram45_run0 : Option (Grid 12) := box18909_2_gram45_run0Rows.map Grid.ofRows
private theorem box18909_2_gram45_run0_eq : (box18909_2_gram44_left.bind (run row18909Orientation.signs 8 0x65326591639161946493619363926390)) = box18909_2_gram45_run0 := by decide +kernel

private theorem box18909_2_gram45_run : box18909_2_gram44_left.bind (run row18909Orientation.signs 8 0x65326591639161946493619363926390) = box18909_2_gram45_run0 :=
  box18909_2_gram45_run0_eq

def box18909_2_gram45 : Tree 12 := .close 8 0x65326591639161946493619363926390
private theorem box18909_2_gram45_checked : box18909_2_gram45.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram44_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram45_run (by decide +kernel)

private def box18909_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram44_right.bind (run row18909Orientation.signs 13 0x1063635261526052653263916594619465936493639243916390))).map Grid.toRows)
private def box18909_2_gram46_run0 : Option (Grid 12) := box18909_2_gram46_run0Rows.map Grid.ofRows
private theorem box18909_2_gram46_run0_eq : (box18909_2_gram44_right.bind (run row18909Orientation.signs 13 0x1063635261526052653263916594619465936493639243916390)) = box18909_2_gram46_run0 := by decide +kernel

private theorem box18909_2_gram46_run : box18909_2_gram44_right.bind (run row18909Orientation.signs 13 0x1063635261526052653263916594619465936493639243916390) = box18909_2_gram46_run0 :=
  box18909_2_gram46_run0_eq

def box18909_2_gram46 : Tree 12 := .close 13 0x1063635261526052653263916594619465936493639243916390
private theorem box18909_2_gram46_checked : box18909_2_gram46.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram44_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram46_run (by decide +kernel)

def box18909_2_gram44 : Tree 12 := .split 7 0x6092435190515031925354915391 3 9 (-76164679918319) box18909_2_gram45 box18909_2_gram46
private theorem box18909_2_gram44_checked : box18909_2_gram44.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram43_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram44_run box18909_2_gram44_left_eq box18909_2_gram44_right_eq box18909_2_gram45_checked box18909_2_gram46_checked

private def box18909_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram43_right.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_2_gram47_run0 : Option (Grid 12) := box18909_2_gram47_run0Rows.map Grid.ofRows
private theorem box18909_2_gram47_run0_eq : (box18909_2_gram43_right.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_2_gram47_run0 := by decide +kernel

private theorem box18909_2_gram47_run : box18909_2_gram43_right.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_2_gram47_run0 :=
  box18909_2_gram47_run0_eq

private def box18909_2_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram47_run0 0 0 3 9 (-76164679918319) false).map Grid.toRows)
private def box18909_2_gram47_left : Option (Grid 12) := box18909_2_gram47_leftRows.map Grid.ofRows
private theorem box18909_2_gram47_left_eq : splitChild? row18909Orientation.signs box18909_2_gram47_run0 0 0 3 9 (-76164679918319) false = box18909_2_gram47_left := by decide +kernel

private def box18909_2_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram47_run0 0 0 3 9 (-76164679918319) true).map Grid.toRows)
private def box18909_2_gram47_right : Option (Grid 12) := box18909_2_gram47_rightRows.map Grid.ofRows
private theorem box18909_2_gram47_right_eq : splitChild? row18909Orientation.signs box18909_2_gram47_run0 0 0 3 9 (-76164679918319) true = box18909_2_gram47_right := by decide +kernel

private def box18909_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram47_left.bind (run row18909Orientation.signs 10 0x9165619464536152653263976593539143916390))).map Grid.toRows)
private def box18909_2_gram48_run0 : Option (Grid 12) := box18909_2_gram48_run0Rows.map Grid.ofRows
private theorem box18909_2_gram48_run0_eq : (box18909_2_gram47_left.bind (run row18909Orientation.signs 10 0x9165619464536152653263976593539143916390)) = box18909_2_gram48_run0 := by decide +kernel

private theorem box18909_2_gram48_run : box18909_2_gram47_left.bind (run row18909Orientation.signs 10 0x9165619464536152653263976593539143916390) = box18909_2_gram48_run0 :=
  box18909_2_gram48_run0_eq

def box18909_2_gram48 : Tree 12 := .close 10 0x9165619464536152653263976593539143916390
private theorem box18909_2_gram48_checked : box18909_2_gram48.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram47_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram48_run (by decide +kernel)

private def box18909_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram47_right.bind (run row18909Orientation.signs 17 0x21969165619464536152653265916391619465936493619363926390609292534391))).map Grid.toRows)
private def box18909_2_gram49_run0 : Option (Grid 12) := box18909_2_gram49_run0Rows.map Grid.ofRows
private theorem box18909_2_gram49_run0_eq : (box18909_2_gram47_right.bind (run row18909Orientation.signs 17 0x21969165619464536152653265916391619465936493619363926390609292534391)) = box18909_2_gram49_run0 := by decide +kernel

private theorem box18909_2_gram49_run : box18909_2_gram47_right.bind (run row18909Orientation.signs 17 0x21969165619464536152653265916391619465936493619363926390609292534391) = box18909_2_gram49_run0 :=
  box18909_2_gram49_run0_eq

def box18909_2_gram49 : Tree 12 := .close 17 0x21969165619464536152653265916391619465936493619363926390609292534391
private theorem box18909_2_gram49_checked : box18909_2_gram49.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram47_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram49_run (by decide +kernel)

def box18909_2_gram47 : Tree 12 := .split 3 0x435154919051 3 9 (-76164679918319) box18909_2_gram48 box18909_2_gram49
private theorem box18909_2_gram47_checked : box18909_2_gram47.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram43_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram47_run box18909_2_gram47_left_eq box18909_2_gram47_right_eq box18909_2_gram48_checked box18909_2_gram49_checked

def box18909_2_gram43 : Tree 12 := .split 0 0x0 5 9 (22632970936845) box18909_2_gram44 box18909_2_gram47
private theorem box18909_2_gram43_checked : box18909_2_gram43.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram33_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram43_run box18909_2_gram43_left_eq box18909_2_gram43_right_eq box18909_2_gram44_checked box18909_2_gram47_checked

def box18909_2_gram33 : Tree 12 := .split 2 0x63979253 1 9 (47618811500444) box18909_2_gram34 box18909_2_gram43
private theorem box18909_2_gram33_checked : box18909_2_gram33.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram32_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram33_run box18909_2_gram33_left_eq box18909_2_gram33_right_eq box18909_2_gram34_checked box18909_2_gram43_checked

private theorem box18909_2_gram50_run : box18909_2_gram32_right.bind (run row18909Orientation.signs 0 0x0) = box18909_2_gram32_right :=
  run_from_zero row18909Orientation.signs 0 box18909_2_gram32_right

private def box18909_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram32_right 0 0 1 9 (47618811500444) false).map Grid.toRows)
private def box18909_2_gram50_left : Option (Grid 12) := box18909_2_gram50_leftRows.map Grid.ofRows
private theorem box18909_2_gram50_left_eq : splitChild? row18909Orientation.signs box18909_2_gram32_right 0 0 1 9 (47618811500444) false = box18909_2_gram50_left := by decide +kernel

private def box18909_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram32_right 0 0 1 9 (47618811500444) true).map Grid.toRows)
private def box18909_2_gram50_right : Option (Grid 12) := box18909_2_gram50_rightRows.map Grid.ofRows
private theorem box18909_2_gram50_right_eq : splitChild? row18909Orientation.signs box18909_2_gram32_right 0 0 1 9 (47618811500444) true = box18909_2_gram50_right := by decide +kernel

private def box18909_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram50_left.bind (run row18909Orientation.signs 22 0x6172765321536392729192316390213061203210729621536092905192312130321061942153759174915391))).map Grid.toRows)
private def box18909_2_gram51_run0 : Option (Grid 12) := box18909_2_gram51_run0Rows.map Grid.ofRows
private theorem box18909_2_gram51_run0_eq : (box18909_2_gram50_left.bind (run row18909Orientation.signs 22 0x6172765321536392729192316390213061203210729621536092905192312130321061942153759174915391)) = box18909_2_gram51_run0 := by decide +kernel

private theorem box18909_2_gram51_run : box18909_2_gram50_left.bind (run row18909Orientation.signs 22 0x6172765321536392729192316390213061203210729621536092905192312130321061942153759174915391) = box18909_2_gram51_run0 :=
  box18909_2_gram51_run0_eq

private def box18909_2_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram51_run0 0 0 5 9 (22632970936845) false).map Grid.toRows)
private def box18909_2_gram51_left : Option (Grid 12) := box18909_2_gram51_leftRows.map Grid.ofRows
private theorem box18909_2_gram51_left_eq : splitChild? row18909Orientation.signs box18909_2_gram51_run0 0 0 5 9 (22632970936845) false = box18909_2_gram51_left := by decide +kernel

private def box18909_2_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram51_run0 0 0 5 9 (22632970936845) true).map Grid.toRows)
private def box18909_2_gram51_right : Option (Grid 12) := box18909_2_gram51_rightRows.map Grid.ofRows
private theorem box18909_2_gram51_right_eq : splitChild? row18909Orientation.signs box18909_2_gram51_run0 0 0 5 9 (22632970936845) true = box18909_2_gram51_right := by decide +kernel

private def box18909_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram51_left.bind (run row18909Orientation.signs 5 0x76914395617276915491))).map Grid.toRows)
private def box18909_2_gram52_run0 : Option (Grid 12) := box18909_2_gram52_run0Rows.map Grid.ofRows
private theorem box18909_2_gram52_run0_eq : (box18909_2_gram51_left.bind (run row18909Orientation.signs 5 0x76914395617276915491)) = box18909_2_gram52_run0 := by decide +kernel

private theorem box18909_2_gram52_run : box18909_2_gram51_left.bind (run row18909Orientation.signs 5 0x76914395617276915491) = box18909_2_gram52_run0 :=
  box18909_2_gram52_run0_eq

private def box18909_2_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram52_run0 0 0 3 9 (-35890579922031) false).map Grid.toRows)
private def box18909_2_gram52_left : Option (Grid 12) := box18909_2_gram52_leftRows.map Grid.ofRows
private theorem box18909_2_gram52_left_eq : splitChild? row18909Orientation.signs box18909_2_gram52_run0 0 0 3 9 (-35890579922031) false = box18909_2_gram52_left := by decide +kernel

private def box18909_2_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram52_run0 0 0 3 9 (-35890579922031) true).map Grid.toRows)
private def box18909_2_gram52_right : Option (Grid 12) := box18909_2_gram52_rightRows.map Grid.ofRows
private theorem box18909_2_gram52_right_eq : splitChild? row18909Orientation.signs box18909_2_gram52_run0 0 0 3 9 (-35890579922031) true = box18909_2_gram52_right := by decide +kernel

private def box18909_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram52_left.bind (run row18909Orientation.signs 14 0x21303210219661727293213032102196617263977296429692536491))).map Grid.toRows)
private def box18909_2_gram53_run0 : Option (Grid 12) := box18909_2_gram53_run0Rows.map Grid.ofRows
private theorem box18909_2_gram53_run0_eq : (box18909_2_gram52_left.bind (run row18909Orientation.signs 14 0x21303210219661727293213032102196617263977296429692536491)) = box18909_2_gram53_run0 := by decide +kernel

private theorem box18909_2_gram53_run : box18909_2_gram52_left.bind (run row18909Orientation.signs 14 0x21303210219661727293213032102196617263977296429692536491) = box18909_2_gram53_run0 :=
  box18909_2_gram53_run0_eq

private def box18909_2_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram53_run0 0 0 1 9 (31686170712165) false).map Grid.toRows)
private def box18909_2_gram53_left : Option (Grid 12) := box18909_2_gram53_leftRows.map Grid.ofRows
private theorem box18909_2_gram53_left_eq : splitChild? row18909Orientation.signs box18909_2_gram53_run0 0 0 1 9 (31686170712165) false = box18909_2_gram53_left := by decide +kernel

private def box18909_2_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram53_run0 0 0 1 9 (31686170712165) true).map Grid.toRows)
private def box18909_2_gram53_right : Option (Grid 12) := box18909_2_gram53_rightRows.map Grid.ofRows
private theorem box18909_2_gram53_right_eq : splitChild? row18909Orientation.signs box18909_2_gram53_run0 0 0 1 9 (31686170712165) true = box18909_2_gram53_right := by decide +kernel

private def box18909_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram53_left.bind (run row18909Orientation.signs 11 0x71627132729172612130321072962196619476919231))).map Grid.toRows)
private def box18909_2_gram54_run0 : Option (Grid 12) := box18909_2_gram54_run0Rows.map Grid.ofRows
private theorem box18909_2_gram54_run0_eq : (box18909_2_gram53_left.bind (run row18909Orientation.signs 11 0x71627132729172612130321072962196619476919231)) = box18909_2_gram54_run0 := by decide +kernel

private theorem box18909_2_gram54_run : box18909_2_gram53_left.bind (run row18909Orientation.signs 11 0x71627132729172612130321072962196619476919231) = box18909_2_gram54_run0 :=
  box18909_2_gram54_run0_eq

def box18909_2_gram54 : Tree 12 := .close 11 0x71627132729172612130321072962196619476919231
private theorem box18909_2_gram54_checked : box18909_2_gram54.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram53_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram54_run (by decide +kernel)

private def box18909_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram53_right.bind (run row18909Orientation.signs 13 0x2165659461946472617265327691659174915491539142313210))).map Grid.toRows)
private def box18909_2_gram55_run0 : Option (Grid 12) := box18909_2_gram55_run0Rows.map Grid.ofRows
private theorem box18909_2_gram55_run0_eq : (box18909_2_gram53_right.bind (run row18909Orientation.signs 13 0x2165659461946472617265327691659174915491539142313210)) = box18909_2_gram55_run0 := by decide +kernel

private theorem box18909_2_gram55_run : box18909_2_gram53_right.bind (run row18909Orientation.signs 13 0x2165659461946472617265327691659174915491539142313210) = box18909_2_gram55_run0 :=
  box18909_2_gram55_run0_eq

def box18909_2_gram55 : Tree 12 := .close 13 0x2165659461946472617265327691659174915491539142313210
private theorem box18909_2_gram55_checked : box18909_2_gram55.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram53_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram55_run (by decide +kernel)

def box18909_2_gram53 : Tree 12 := .split 14 0x21303210219661727293213032102196617263977296429692536491 1 9 (31686170712165) box18909_2_gram54 box18909_2_gram55
private theorem box18909_2_gram53_checked : box18909_2_gram53.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram52_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram53_run box18909_2_gram53_left_eq box18909_2_gram53_right_eq box18909_2_gram54_checked box18909_2_gram55_checked

private def box18909_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram52_right.bind (run row18909Orientation.signs 7 0x2176619472937193917364919231))).map Grid.toRows)
private def box18909_2_gram56_run0 : Option (Grid 12) := box18909_2_gram56_run0Rows.map Grid.ofRows
private theorem box18909_2_gram56_run0_eq : (box18909_2_gram52_right.bind (run row18909Orientation.signs 7 0x2176619472937193917364919231)) = box18909_2_gram56_run0 := by decide +kernel

private theorem box18909_2_gram56_run : box18909_2_gram52_right.bind (run row18909Orientation.signs 7 0x2176619472937193917364919231) = box18909_2_gram56_run0 :=
  box18909_2_gram56_run0_eq

def box18909_2_gram56 : Tree 12 := .close 7 0x2176619472937193917364919231
private theorem box18909_2_gram56_checked : box18909_2_gram56.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram52_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram56_run (by decide +kernel)

def box18909_2_gram52 : Tree 12 := .split 5 0x76914395617276915491 3 9 (-35890579922031) box18909_2_gram53 box18909_2_gram56
private theorem box18909_2_gram52_checked : box18909_2_gram52.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram51_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram52_run box18909_2_gram52_left_eq box18909_2_gram52_right_eq box18909_2_gram53_checked box18909_2_gram56_checked

private def box18909_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram51_right.bind (run row18909Orientation.signs 24 0x619464726172913276916491729192314231213032107296219643959253617276915491539172919251923121303210))).map Grid.toRows)
private def box18909_2_gram57_run0 : Option (Grid 12) := box18909_2_gram57_run0Rows.map Grid.ofRows
private theorem box18909_2_gram57_run0_eq : (box18909_2_gram51_right.bind (run row18909Orientation.signs 24 0x619464726172913276916491729192314231213032107296219643959253617276915491539172919251923121303210)) = box18909_2_gram57_run0 := by decide +kernel

private theorem box18909_2_gram57_run : box18909_2_gram51_right.bind (run row18909Orientation.signs 24 0x619464726172913276916491729192314231213032107296219643959253617276915491539172919251923121303210) = box18909_2_gram57_run0 :=
  box18909_2_gram57_run0_eq

def box18909_2_gram57 : Tree 12 := .close 24 0x619464726172913276916491729192314231213032107296219643959253617276915491539172919251923121303210
private theorem box18909_2_gram57_checked : box18909_2_gram57.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram51_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram57_run (by decide +kernel)

def box18909_2_gram51 : Tree 12 := .split 22 0x6172765321536392729192316390213061203210729621536092905192312130321061942153759174915391 5 9 (22632970936845) box18909_2_gram52 box18909_2_gram57
private theorem box18909_2_gram51_checked : box18909_2_gram51.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram50_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram51_run box18909_2_gram51_left_eq box18909_2_gram51_right_eq box18909_2_gram52_checked box18909_2_gram57_checked

private def box18909_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram50_right.bind (run row18909Orientation.signs 4 0x4391439554919031))).map Grid.toRows)
private def box18909_2_gram58_run0 : Option (Grid 12) := box18909_2_gram58_run0Rows.map Grid.ofRows
private theorem box18909_2_gram58_run0_eq : (box18909_2_gram50_right.bind (run row18909Orientation.signs 4 0x4391439554919031)) = box18909_2_gram58_run0 := by decide +kernel

private theorem box18909_2_gram58_run : box18909_2_gram50_right.bind (run row18909Orientation.signs 4 0x4391439554919031) = box18909_2_gram58_run0 :=
  box18909_2_gram58_run0_eq

private def box18909_2_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram58_run0 0 0 5 9 (22632970936845) false).map Grid.toRows)
private def box18909_2_gram58_left : Option (Grid 12) := box18909_2_gram58_leftRows.map Grid.ofRows
private theorem box18909_2_gram58_left_eq : splitChild? row18909Orientation.signs box18909_2_gram58_run0 0 0 5 9 (22632970936845) false = box18909_2_gram58_left := by decide +kernel

private def box18909_2_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram58_run0 0 0 5 9 (22632970936845) true).map Grid.toRows)
private def box18909_2_gram58_right : Option (Grid 12) := box18909_2_gram58_rightRows.map Grid.ofRows
private theorem box18909_2_gram58_right_eq : splitChild? row18909Orientation.signs box18909_2_gram58_run0 0 0 5 9 (22632970936845) true = box18909_2_gram58_right := by decide +kernel

private def box18909_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram58_left.bind (run row18909Orientation.signs 26 0x31202196619464936193635265916120321021966194659364936193635260526591659461946493639263906120609292535491))).map Grid.toRows)
private def box18909_2_gram59_run0 : Option (Grid 12) := box18909_2_gram59_run0Rows.map Grid.ofRows
private theorem box18909_2_gram59_run0_eq : (box18909_2_gram58_left.bind (run row18909Orientation.signs 26 0x31202196619464936193635265916120321021966194659364936193635260526591659461946493639263906120609292535491)) = box18909_2_gram59_run0 := by decide +kernel

private theorem box18909_2_gram59_run : box18909_2_gram58_left.bind (run row18909Orientation.signs 26 0x31202196619464936193635265916120321021966194659364936193635260526591659461946493639263906120609292535491) = box18909_2_gram59_run0 :=
  box18909_2_gram59_run0_eq

def box18909_2_gram59 : Tree 12 := .close 26 0x31202196619464936193635265916120321021966194659364936193635260526591659461946493639263906120609292535491
private theorem box18909_2_gram59_checked : box18909_2_gram59.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram58_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram59_run (by decide +kernel)

private def box18909_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram58_right.bind (run row18909Orientation.signs 3 0x609292539051))).map Grid.toRows)
private def box18909_2_gram60_run0 : Option (Grid 12) := box18909_2_gram60_run0Rows.map Grid.ofRows
private theorem box18909_2_gram60_run0_eq : (box18909_2_gram58_right.bind (run row18909Orientation.signs 3 0x609292539051)) = box18909_2_gram60_run0 := by decide +kernel

private theorem box18909_2_gram60_run : box18909_2_gram58_right.bind (run row18909Orientation.signs 3 0x609292539051) = box18909_2_gram60_run0 :=
  box18909_2_gram60_run0_eq

private def box18909_2_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram60_run0 0 0 3 9 (-35890579922031) false).map Grid.toRows)
private def box18909_2_gram60_left : Option (Grid 12) := box18909_2_gram60_leftRows.map Grid.ofRows
private theorem box18909_2_gram60_left_eq : splitChild? row18909Orientation.signs box18909_2_gram60_run0 0 0 3 9 (-35890579922031) false = box18909_2_gram60_left := by decide +kernel

private def box18909_2_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram60_run0 0 0 3 9 (-35890579922031) true).map Grid.toRows)
private def box18909_2_gram60_right : Option (Grid 12) := box18909_2_gram60_rightRows.map Grid.ofRows
private theorem box18909_2_gram60_right_eq : splitChild? row18909Orientation.signs box18909_2_gram60_run0 0 0 3 9 (-35890579922031) true = box18909_2_gram60_right := by decide +kernel

private def box18909_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram60_left.bind (run row18909Orientation.signs 25 0x2196619591656194645363526152653265916391321021966194659364936193635265916194649361939253639243916390))).map Grid.toRows)
private def box18909_2_gram61_run0 : Option (Grid 12) := box18909_2_gram61_run0Rows.map Grid.ofRows
private theorem box18909_2_gram61_run0_eq : (box18909_2_gram60_left.bind (run row18909Orientation.signs 25 0x2196619591656194645363526152653265916391321021966194659364936193635265916194649361939253639243916390)) = box18909_2_gram61_run0 := by decide +kernel

private theorem box18909_2_gram61_run : box18909_2_gram60_left.bind (run row18909Orientation.signs 25 0x2196619591656194645363526152653265916391321021966194659364936193635265916194649361939253639243916390) = box18909_2_gram61_run0 :=
  box18909_2_gram61_run0_eq

def box18909_2_gram61 : Tree 12 := .close 25 0x2196619591656194645363526152653265916391321021966194659364936193635265916194649361939253639243916390
private theorem box18909_2_gram61_checked : box18909_2_gram61.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram60_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram61_run (by decide +kernel)

private def box18909_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram60_right.bind (run row18909Orientation.signs 23 0x43212130321042962196619464936392617276917291423121303210769372936193925321536392539143916390))).map Grid.toRows)
private def box18909_2_gram62_run0 : Option (Grid 12) := box18909_2_gram62_run0Rows.map Grid.ofRows
private theorem box18909_2_gram62_run0_eq : (box18909_2_gram60_right.bind (run row18909Orientation.signs 23 0x43212130321042962196619464936392617276917291423121303210769372936193925321536392539143916390)) = box18909_2_gram62_run0 := by decide +kernel

private theorem box18909_2_gram62_run : box18909_2_gram60_right.bind (run row18909Orientation.signs 23 0x43212130321042962196619464936392617276917291423121303210769372936193925321536392539143916390) = box18909_2_gram62_run0 :=
  box18909_2_gram62_run0_eq

def box18909_2_gram62 : Tree 12 := .close 23 0x43212130321042962196619464936392617276917291423121303210769372936193925321536392539143916390
private theorem box18909_2_gram62_checked : box18909_2_gram62.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram60_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram62_run (by decide +kernel)

def box18909_2_gram60 : Tree 12 := .split 3 0x609292539051 3 9 (-35890579922031) box18909_2_gram61 box18909_2_gram62
private theorem box18909_2_gram60_checked : box18909_2_gram60.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram58_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram60_run box18909_2_gram60_left_eq box18909_2_gram60_right_eq box18909_2_gram61_checked box18909_2_gram62_checked

def box18909_2_gram58 : Tree 12 := .split 4 0x4391439554919031 5 9 (22632970936845) box18909_2_gram59 box18909_2_gram60
private theorem box18909_2_gram58_checked : box18909_2_gram58.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram50_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram58_run box18909_2_gram58_left_eq box18909_2_gram58_right_eq box18909_2_gram59_checked box18909_2_gram60_checked

def box18909_2_gram50 : Tree 12 := .split 0 0x0 1 9 (47618811500444) box18909_2_gram51 box18909_2_gram58
private theorem box18909_2_gram50_checked : box18909_2_gram50.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram32_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram50_run box18909_2_gram50_left_eq box18909_2_gram50_right_eq box18909_2_gram51_checked box18909_2_gram58_checked

def box18909_2_gram32 : Tree 12 := .split 0 0x0 3 9 (-56027629920175) box18909_2_gram33 box18909_2_gram50
private theorem box18909_2_gram32_checked : box18909_2_gram32.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram32_run box18909_2_gram32_left_eq box18909_2_gram32_right_eq box18909_2_gram33_checked box18909_2_gram50_checked

def box18909_2_gram20 : Tree 12 := .split 2 0x61949051 5 9 (-4945046327338) box18909_2_gram21 box18909_2_gram32
theorem box18909_2_gram20_checked : box18909_2_gram20.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram20_run box18909_2_gram20_left_eq box18909_2_gram20_right_eq box18909_2_gram21_checked box18909_2_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
