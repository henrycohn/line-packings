module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.Bounds

/-! # Gram checks for row 27679 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_3_gram24_run : box27679_3_gram14_right.bind (run row27679Orientation.signs 0 0x0) = box27679_3_gram14_right :=
  run_from_zero row27679Orientation.signs 0 box27679_3_gram14_right

private def box27679_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram14_right 0 0 3 4 (144416057547689) false).map Grid.toRows)
private def box27679_3_gram24_left : Option (Grid 12) := box27679_3_gram24_leftRows.map Grid.ofRows
private theorem box27679_3_gram24_left_eq : splitChild? row27679Orientation.signs box27679_3_gram14_right 0 0 3 4 (144416057547689) false = box27679_3_gram24_left := by decide +kernel

private def box27679_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram14_right 0 0 3 4 (144416057547689) true).map Grid.toRows)
private def box27679_3_gram24_right : Option (Grid 12) := box27679_3_gram24_rightRows.map Grid.ofRows
private theorem box27679_3_gram24_right_eq : splitChild? row27679Orientation.signs box27679_3_gram14_right 0 0 3 4 (144416057547689) true = box27679_3_gram24_right := by decide +kernel

private def box27679_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram24_left.bind (run row27679Orientation.signs 5 0x90438043754154314031))).map Grid.toRows)
private def box27679_3_gram25_run0 : Option (Grid 12) := box27679_3_gram25_run0Rows.map Grid.ofRows
private theorem box27679_3_gram25_run0_eq : (box27679_3_gram24_left.bind (run row27679Orientation.signs 5 0x90438043754154314031)) = box27679_3_gram25_run0 := by decide +kernel

private theorem box27679_3_gram25_run : box27679_3_gram24_left.bind (run row27679Orientation.signs 5 0x90438043754154314031) = box27679_3_gram25_run0 :=
  box27679_3_gram25_run0_eq

private def box27679_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram25_run0 0 0 1 7 (-111858096076394) false).map Grid.toRows)
private def box27679_3_gram25_left : Option (Grid 12) := box27679_3_gram25_leftRows.map Grid.ofRows
private theorem box27679_3_gram25_left_eq : splitChild? row27679Orientation.signs box27679_3_gram25_run0 0 0 1 7 (-111858096076394) false = box27679_3_gram25_left := by decide +kernel

private def box27679_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram25_run0 0 0 1 7 (-111858096076394) true).map Grid.toRows)
private def box27679_3_gram25_right : Option (Grid 12) := box27679_3_gram25_rightRows.map Grid.ofRows
private theorem box27679_3_gram25_right_eq : splitChild? row27679Orientation.signs box27679_3_gram25_run0 0 0 1 7 (-111858096076394) true = box27679_3_gram25_right := by decide +kernel

private def box27679_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram25_left.bind (run row27679Orientation.signs 20 0x5341a82121303210a38782735471a821213032109740213032102173756382713271754173417041))).map Grid.toRows)
private def box27679_3_gram26_run0 : Option (Grid 12) := box27679_3_gram26_run0Rows.map Grid.ofRows
private theorem box27679_3_gram26_run0_eq : (box27679_3_gram25_left.bind (run row27679Orientation.signs 20 0x5341a82121303210a38782735471a821213032109740213032102173756382713271754173417041)) = box27679_3_gram26_run0 := by decide +kernel

private theorem box27679_3_gram26_run : box27679_3_gram25_left.bind (run row27679Orientation.signs 20 0x5341a82121303210a38782735471a821213032109740213032102173756382713271754173417041) = box27679_3_gram26_run0 :=
  box27679_3_gram26_run0_eq

private def box27679_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram26_run0 0 0 3 4 (134274462677930) false).map Grid.toRows)
private def box27679_3_gram26_left : Option (Grid 12) := box27679_3_gram26_leftRows.map Grid.ofRows
private theorem box27679_3_gram26_left_eq : splitChild? row27679Orientation.signs box27679_3_gram26_run0 0 0 3 4 (134274462677930) false = box27679_3_gram26_left := by decide +kernel

private def box27679_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram26_run0 0 0 3 4 (134274462677930) true).map Grid.toRows)
private def box27679_3_gram26_right : Option (Grid 12) := box27679_3_gram26_rightRows.map Grid.ofRows
private theorem box27679_3_gram26_right_eq : splitChild? row27679Orientation.signs box27679_3_gram26_run0 0 0 3 4 (134274462677930) true = box27679_3_gram26_right := by decide +kernel

private def box27679_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram26_left.bind (run row27679Orientation.signs 10 0x75a3a3212130a397a387a1753271754173415431))).map Grid.toRows)
private def box27679_3_gram27_run0 : Option (Grid 12) := box27679_3_gram27_run0Rows.map Grid.ofRows
private theorem box27679_3_gram27_run0_eq : (box27679_3_gram26_left.bind (run row27679Orientation.signs 10 0x75a3a3212130a397a387a1753271754173415431)) = box27679_3_gram27_run0 := by decide +kernel

private theorem box27679_3_gram27_run : box27679_3_gram26_left.bind (run row27679Orientation.signs 10 0x75a3a3212130a397a387a1753271754173415431) = box27679_3_gram27_run0 :=
  box27679_3_gram27_run0_eq

def box27679_3_gram27 : Tree 12 := .close 10 0x75a3a3212130a397a387a1753271754173415431
private theorem box27679_3_gram27_checked : box27679_3_gram27.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram27_run (by decide +kernel)

private def box27679_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram26_right.bind (run row27679Orientation.signs 11 0x71a5a175a17475a3a4535471a397a387a47375637341))).map Grid.toRows)
private def box27679_3_gram28_run0 : Option (Grid 12) := box27679_3_gram28_run0Rows.map Grid.ofRows
private theorem box27679_3_gram28_run0_eq : (box27679_3_gram26_right.bind (run row27679Orientation.signs 11 0x71a5a175a17475a3a4535471a397a387a47375637341)) = box27679_3_gram28_run0 := by decide +kernel

private theorem box27679_3_gram28_run : box27679_3_gram26_right.bind (run row27679Orientation.signs 11 0x71a5a175a17475a3a4535471a397a387a47375637341) = box27679_3_gram28_run0 :=
  box27679_3_gram28_run0_eq

def box27679_3_gram28 : Tree 12 := .close 11 0x71a5a175a17475a3a4535471a397a387a47375637341
private theorem box27679_3_gram28_checked : box27679_3_gram28.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram28_run (by decide +kernel)

def box27679_3_gram26 : Tree 12 := .split 20 0x5341a82121303210a38782735471a821213032109740213032102173756382713271754173417041 3 4 (134274462677930) box27679_3_gram27 box27679_3_gram28
private theorem box27679_3_gram26_checked : box27679_3_gram26.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram26_run box27679_3_gram26_left_eq box27679_3_gram26_right_eq box27679_3_gram27_checked box27679_3_gram28_checked

private def box27679_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram25_right.bind (run row27679Orientation.signs 17 0xa397a3875471974021303210a8977031984097402130321021738073327173417041))).map Grid.toRows)
private def box27679_3_gram29_run0 : Option (Grid 12) := box27679_3_gram29_run0Rows.map Grid.ofRows
private theorem box27679_3_gram29_run0_eq : (box27679_3_gram25_right.bind (run row27679Orientation.signs 17 0xa397a3875471974021303210a8977031984097402130321021738073327173417041)) = box27679_3_gram29_run0 := by decide +kernel

private theorem box27679_3_gram29_run : box27679_3_gram25_right.bind (run row27679Orientation.signs 17 0xa397a3875471974021303210a8977031984097402130321021738073327173417041) = box27679_3_gram29_run0 :=
  box27679_3_gram29_run0_eq

private def box27679_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram29_run0 0 0 3 4 (134274462677930) false).map Grid.toRows)
private def box27679_3_gram29_left : Option (Grid 12) := box27679_3_gram29_leftRows.map Grid.ofRows
private theorem box27679_3_gram29_left_eq : splitChild? row27679Orientation.signs box27679_3_gram29_run0 0 0 3 4 (134274462677930) false = box27679_3_gram29_left := by decide +kernel

private def box27679_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram29_run0 0 0 3 4 (134274462677930) true).map Grid.toRows)
private def box27679_3_gram29_right : Option (Grid 12) := box27679_3_gram29_rightRows.map Grid.ofRows
private theorem box27679_3_gram29_right_eq : splitChild? row27679Orientation.signs box27679_3_gram29_run0 0 0 3 4 (134274462677930) true = box27679_3_gram29_right := by decide +kernel

private def box27679_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram29_left.bind (run row27679Orientation.signs 32 0x75a3a351754154a753a7a387a187a854a354a4538543a1325481a4718471a821213085a7a897a397a38781939873756398439143a13232717541734153415431))).map Grid.toRows)
private def box27679_3_gram30_run0 : Option (Grid 12) := box27679_3_gram30_run0Rows.map Grid.ofRows
private theorem box27679_3_gram30_run0_eq : (box27679_3_gram29_left.bind (run row27679Orientation.signs 32 0x75a3a351754154a753a7a387a187a854a354a4538543a1325481a4718471a821213085a7a897a397a38781939873756398439143a13232717541734153415431)) = box27679_3_gram30_run0 := by decide +kernel

private theorem box27679_3_gram30_run : box27679_3_gram29_left.bind (run row27679Orientation.signs 32 0x75a3a351754154a753a7a387a187a854a354a4538543a1325481a4718471a821213085a7a897a397a38781939873756398439143a13232717541734153415431) = box27679_3_gram30_run0 :=
  box27679_3_gram30_run0_eq

def box27679_3_gram30 : Tree 12 := .close 32 0x75a3a351754154a753a7a387a187a854a354a4538543a1325481a4718471a821213085a7a897a397a38781939873756398439143a13232717541734153415431
private theorem box27679_3_gram30_checked : box27679_3_gram30.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram30_run (by decide +kernel)

private def box27679_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram29_right.bind (run row27679Orientation.signs 32 0x53a7a38773a5a35475a3a4715471a8518541534175baa387a187a174a453b543b78154818471b39885a7a897a387b184819398738471a821984097402130b193a4738273817375639843914390433271734170414031))).map Grid.toRows)
private def box27679_3_gram31_run0 : Option (Grid 12) := box27679_3_gram31_run0Rows.map Grid.ofRows
private theorem box27679_3_gram31_run0_eq : (box27679_3_gram29_right.bind (run row27679Orientation.signs 32 0x53a7a38773a5a35475a3a4715471a8518541534175baa387a187a174a453b543b78154818471b39885a7a897a387b184819398738471a821984097402130b193a4738273817375639843914390433271734170414031)) = box27679_3_gram31_run0 := by decide +kernel

private def box27679_3_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram31_run0.bind (run row27679Orientation.signs 11 0x53a7a38773a5a35475a3a4715471a8518541534175ba))).map Grid.toRows)
private def box27679_3_gram31_run32 : Option (Grid 12) := box27679_3_gram31_run32Rows.map Grid.ofRows
private theorem box27679_3_gram31_run32_eq : (box27679_3_gram31_run0.bind (run row27679Orientation.signs 11 0x53a7a38773a5a35475a3a4715471a8518541534175ba)) = box27679_3_gram31_run32 := by decide +kernel

private theorem box27679_3_gram31_run : box27679_3_gram29_right.bind (run row27679Orientation.signs 43 0x53a7a38773a5a35475a3a4715471a8518541534175baa387a187a174a453b543b78154818471b39885a7a897a387b184819398738471a821984097402130b193a4738273817375639843914390433271734170414031) = box27679_3_gram31_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0x53a7a38773a5a35475a3a4715471a8518541534175baa387a187a174a453b543b78154818471b39885a7a897a387b184819398738471a821984097402130b193a4738273817375639843914390433271734170414031 box27679_3_gram31_run0_eq (box27679_3_gram31_run32_eq)

def box27679_3_gram31 : Tree 12 := .close 43 0x53a7a38773a5a35475a3a4715471a8518541534175baa387a187a174a453b543b78154818471b39885a7a897a387b184819398738471a821984097402130b193a4738273817375639843914390433271734170414031
private theorem box27679_3_gram31_checked : box27679_3_gram31.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram31_run (by decide +kernel)

def box27679_3_gram29 : Tree 12 := .split 17 0xa397a3875471974021303210a8977031984097402130321021738073327173417041 3 4 (134274462677930) box27679_3_gram30 box27679_3_gram31
private theorem box27679_3_gram29_checked : box27679_3_gram29.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram29_run box27679_3_gram29_left_eq box27679_3_gram29_right_eq box27679_3_gram30_checked box27679_3_gram31_checked

def box27679_3_gram25 : Tree 12 := .split 5 0x90438043754154314031 1 7 (-111858096076394) box27679_3_gram26 box27679_3_gram29
private theorem box27679_3_gram25_checked : box27679_3_gram25.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram25_run box27679_3_gram25_left_eq box27679_3_gram25_right_eq box27679_3_gram26_checked box27679_3_gram29_checked

private def box27679_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram24_right.bind (run row27679Orientation.signs 3 0xb38490434031))).map Grid.toRows)
private def box27679_3_gram32_run0 : Option (Grid 12) := box27679_3_gram32_run0Rows.map Grid.ofRows
private theorem box27679_3_gram32_run0_eq : (box27679_3_gram24_right.bind (run row27679Orientation.signs 3 0xb38490434031)) = box27679_3_gram32_run0 := by decide +kernel

private theorem box27679_3_gram32_run : box27679_3_gram24_right.bind (run row27679Orientation.signs 3 0xb38490434031) = box27679_3_gram32_run0 :=
  box27679_3_gram32_run0_eq

private def box27679_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram32_run0 0 0 1 7 (-111858096076394) false).map Grid.toRows)
private def box27679_3_gram32_left : Option (Grid 12) := box27679_3_gram32_leftRows.map Grid.ofRows
private theorem box27679_3_gram32_left_eq : splitChild? row27679Orientation.signs box27679_3_gram32_run0 0 0 1 7 (-111858096076394) false = box27679_3_gram32_left := by decide +kernel

private def box27679_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram32_run0 0 0 1 7 (-111858096076394) true).map Grid.toRows)
private def box27679_3_gram32_right : Option (Grid 12) := box27679_3_gram32_rightRows.map Grid.ofRows
private theorem box27679_3_gram32_right_eq : splitChild? row27679Orientation.signs box27679_3_gram32_run0 0 0 1 7 (-111858096076394) true = box27679_3_gram32_right := by decide +kernel

private def box27679_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram32_left.bind (run row27679Orientation.signs 7 0x5471753132709740827173417041))).map Grid.toRows)
private def box27679_3_gram33_run0 : Option (Grid 12) := box27679_3_gram33_run0Rows.map Grid.ofRows
private theorem box27679_3_gram33_run0_eq : (box27679_3_gram32_left.bind (run row27679Orientation.signs 7 0x5471753132709740827173417041)) = box27679_3_gram33_run0 := by decide +kernel

private theorem box27679_3_gram33_run : box27679_3_gram32_left.bind (run row27679Orientation.signs 7 0x5471753132709740827173417041) = box27679_3_gram33_run0 :=
  box27679_3_gram33_run0_eq

private def box27679_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram33_run0 0 0 3 4 (154557652417448) false).map Grid.toRows)
private def box27679_3_gram33_left : Option (Grid 12) := box27679_3_gram33_leftRows.map Grid.ofRows
private theorem box27679_3_gram33_left_eq : splitChild? row27679Orientation.signs box27679_3_gram33_run0 0 0 3 4 (154557652417448) false = box27679_3_gram33_left := by decide +kernel

private def box27679_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram33_run0 0 0 3 4 (154557652417448) true).map Grid.toRows)
private def box27679_3_gram33_right : Option (Grid 12) := box27679_3_gram33_rightRows.map Grid.ofRows
private theorem box27679_3_gram33_right_eq : splitChild? row27679Orientation.signs box27679_3_gram33_run0 0 0 3 4 (154557652417448) true = box27679_3_gram33_right := by decide +kernel

private def box27679_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram33_left.bind (run row27679Orientation.signs 32 0x917497a3a9b0a387a087a375b084a854a354b054a05475a3a453a4715471a051a3415341b49075ba85a7a387a475a175a174b05475a3a4535471a821b54075baa397a387b084b79382732173b54350435471a821b4903270974091408130213075bab084b793b08382738073b54390438043327175417341704154314031))).map Grid.toRows)
private def box27679_3_gram34_run0 : Option (Grid 12) := box27679_3_gram34_run0Rows.map Grid.ofRows
private theorem box27679_3_gram34_run0_eq : (box27679_3_gram33_left.bind (run row27679Orientation.signs 32 0x917497a3a9b0a387a087a375b084a854a354b054a05475a3a453a4715471a051a3415341b49075ba85a7a387a475a175a174b05475a3a4535471a821b54075baa397a387b084b79382732173b54350435471a821b4903270974091408130213075bab084b793b08382738073b54390438043327175417341704154314031)) = box27679_3_gram34_run0 := by decide +kernel

private def box27679_3_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram34_run0.bind (run row27679Orientation.signs 31 0x917497a3a9b0a387a087a375b084a854a354b054a05475a3a453a4715471a051a3415341b49075ba85a7a387a475a175a174b05475a3a4535471a821b540))).map Grid.toRows)
private def box27679_3_gram34_run32 : Option (Grid 12) := box27679_3_gram34_run32Rows.map Grid.ofRows
private theorem box27679_3_gram34_run32_eq : (box27679_3_gram34_run0.bind (run row27679Orientation.signs 31 0x917497a3a9b0a387a087a375b084a854a354b054a05475a3a453a4715471a051a3415341b49075ba85a7a387a475a175a174b05475a3a4535471a821b540)) = box27679_3_gram34_run32 := by decide +kernel

private theorem box27679_3_gram34_run : box27679_3_gram33_left.bind (run row27679Orientation.signs 63 0x917497a3a9b0a387a087a375b084a854a354b054a05475a3a453a4715471a051a3415341b49075ba85a7a387a475a175a174b05475a3a4535471a821b54075baa397a387b084b79382732173b54350435471a821b4903270974091408130213075bab084b793b08382738073b54390438043327175417341704154314031) = box27679_3_gram34_run32 :=
  run_from_eq row27679Orientation.signs 32 31 0x917497a3a9b0a387a087a375b084a854a354b054a05475a3a453a4715471a051a3415341b49075ba85a7a387a475a175a174b05475a3a4535471a821b54075baa397a387b084b79382732173b54350435471a821b4903270974091408130213075bab084b793b08382738073b54390438043327175417341704154314031 box27679_3_gram34_run0_eq (box27679_3_gram34_run32_eq)

def box27679_3_gram34 : Tree 12 := .close 63 0x917497a3a9b0a387a087a375b084a854a354b054a05475a3a453a4715471a051a3415341b49075ba85a7a387a475a175a174b05475a3a4535471a821b54075baa397a387b084b79382732173b54350435471a821b4903270974091408130213075bab084b793b08382738073b54390438043327175417341704154314031
private theorem box27679_3_gram34_checked : box27679_3_gram34.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram34_run (by decide +kernel)

private def box27679_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram33_right.bind (run row27679Orientation.signs 32 0xb0a9b097b7a5a965a0656094b584b08475a3b793a673a07380737563a6536453607270627632b09154715371a9b0b490a94075baa4b8b5a785a7b3a7b1a76397a3873276b7a5a375a1756094b584b084a854a354b054a05475637653645360727632a47154715371b790b49075ba85a76397a175b084a854b0547563765376329571a471547153715431a821b490b54075ba85a76397a175b084b054756376537632547150416431b490b54075ba6397b0847563b543504376325471b49075baa3976397b084b793b193b54376325471b4903270974075baa097b384b084b793b083617321738073b543914390438043734170414031))).map Grid.toRows)
private def box27679_3_gram35_run0 : Option (Grid 12) := box27679_3_gram35_run0Rows.map Grid.ofRows
private theorem box27679_3_gram35_run0_eq : (box27679_3_gram33_right.bind (run row27679Orientation.signs 32 0xb0a9b097b7a5a965a0656094b584b08475a3b793a673a07380737563a6536453607270627632b09154715371a9b0b490a94075baa4b8b5a785a7b3a7b1a76397a3873276b7a5a375a1756094b584b084a854a354b054a05475637653645360727632a47154715371b790b49075ba85a76397a175b084a854b0547563765376329571a471547153715431a821b490b54075ba85a76397a175b084b054756376537632547150416431b490b54075ba6397b0847563b543504376325471b49075baa3976397b084b793b193b54376325471b4903270974075baa097b384b084b793b083617321738073b543914390438043734170414031)) = box27679_3_gram35_run0 := by decide +kernel

private def box27679_3_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram35_run0.bind (run row27679Orientation.signs 32 0xb0a9b097b7a5a965a0656094b584b08475a3b793a673a07380737563a6536453607270627632b09154715371a9b0b490a94075baa4b8b5a785a7b3a7b1a76397a3873276b7a5a375a1756094b584b084a854a354b054a05475637653645360727632a47154715371b790b49075ba85a76397a175b084a854b0547563765376329571a471547153715431a821b490b54075ba85a76397a175b084b054756376537632547150416431b490b54075ba6397b0847563b543))).map Grid.toRows)
private def box27679_3_gram35_run32 : Option (Grid 12) := box27679_3_gram35_run32Rows.map Grid.ofRows
private theorem box27679_3_gram35_run32_eq : (box27679_3_gram35_run0.bind (run row27679Orientation.signs 32 0xb0a9b097b7a5a965a0656094b584b08475a3b793a673a07380737563a6536453607270627632b09154715371a9b0b490a94075baa4b8b5a785a7b3a7b1a76397a3873276b7a5a375a1756094b584b084a854a354b054a05475637653645360727632a47154715371b790b49075ba85a76397a175b084a854b0547563765376329571a471547153715431a821b490b54075ba85a76397a175b084b054756376537632547150416431b490b54075ba6397b0847563b543)) = box27679_3_gram35_run32 := by decide +kernel

private def box27679_3_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram35_run32.bind (run row27679Orientation.signs 32 0xb0a9b097b7a5a965a0656094b584b08475a3b793a673a07380737563a6536453607270627632b09154715371a9b0b490a94075baa4b8b5a785a7b3a7b1a76397a3873276b7a5a375a1756094b584b084a854a354b054a05475637653645360727632a47154715371b790b49075ba85a76397a175b084))).map Grid.toRows)
private def box27679_3_gram35_run64 : Option (Grid 12) := box27679_3_gram35_run64Rows.map Grid.ofRows
private theorem box27679_3_gram35_run64_eq : (box27679_3_gram35_run32.bind (run row27679Orientation.signs 32 0xb0a9b097b7a5a965a0656094b584b08475a3b793a673a07380737563a6536453607270627632b09154715371a9b0b490a94075baa4b8b5a785a7b3a7b1a76397a3873276b7a5a375a1756094b584b084a854a354b054a05475637653645360727632a47154715371b790b49075ba85a76397a175b084)) = box27679_3_gram35_run64 := by decide +kernel

private def box27679_3_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram35_run64.bind (run row27679Orientation.signs 27 0xb0a9b097b7a5a965a0656094b584b08475a3b793a673a07380737563a6536453607270627632b09154715371a9b0b490a94075baa4b8))).map Grid.toRows)
private def box27679_3_gram35_run96 : Option (Grid 12) := box27679_3_gram35_run96Rows.map Grid.ofRows
private theorem box27679_3_gram35_run96_eq : (box27679_3_gram35_run64.bind (run row27679Orientation.signs 27 0xb0a9b097b7a5a965a0656094b584b08475a3b793a673a07380737563a6536453607270627632b09154715371a9b0b490a94075baa4b8)) = box27679_3_gram35_run96 := by decide +kernel

private theorem box27679_3_gram35_run : box27679_3_gram33_right.bind (run row27679Orientation.signs 123 0xb0a9b097b7a5a965a0656094b584b08475a3b793a673a07380737563a6536453607270627632b09154715371a9b0b490a94075baa4b8b5a785a7b3a7b1a76397a3873276b7a5a375a1756094b584b084a854a354b054a05475637653645360727632a47154715371b790b49075ba85a76397a175b084a854b0547563765376329571a471547153715431a821b490b54075ba85a76397a175b084b054756376537632547150416431b490b54075ba6397b0847563b543504376325471b49075baa3976397b084b793b193b54376325471b4903270974075baa097b384b084b793b083617321738073b543914390438043734170414031) = box27679_3_gram35_run96 :=
  run_from_eq row27679Orientation.signs 32 91 0xb0a9b097b7a5a965a0656094b584b08475a3b793a673a07380737563a6536453607270627632b09154715371a9b0b490a94075baa4b8b5a785a7b3a7b1a76397a3873276b7a5a375a1756094b584b084a854a354b054a05475637653645360727632a47154715371b790b49075ba85a76397a175b084a854b0547563765376329571a471547153715431a821b490b54075ba85a76397a175b084b054756376537632547150416431b490b54075ba6397b0847563b543504376325471b49075baa3976397b084b793b193b54376325471b4903270974075baa097b384b084b793b083617321738073b543914390438043734170414031 box27679_3_gram35_run0_eq (run_from_eq row27679Orientation.signs 32 59 0xb0a9b097b7a5a965a0656094b584b08475a3b793a673a07380737563a6536453607270627632b09154715371a9b0b490a94075baa4b8b5a785a7b3a7b1a76397a3873276b7a5a375a1756094b584b084a854a354b054a05475637653645360727632a47154715371b790b49075ba85a76397a175b084a854b0547563765376329571a471547153715431a821b490b54075ba85a76397a175b084b054756376537632547150416431b490b54075ba6397b0847563b543 box27679_3_gram35_run32_eq (run_from_eq row27679Orientation.signs 32 27 0xb0a9b097b7a5a965a0656094b584b08475a3b793a673a07380737563a6536453607270627632b09154715371a9b0b490a94075baa4b8b5a785a7b3a7b1a76397a3873276b7a5a375a1756094b584b084a854a354b054a05475637653645360727632a47154715371b790b49075ba85a76397a175b084 box27679_3_gram35_run64_eq (box27679_3_gram35_run96_eq)))

def box27679_3_gram35 : Tree 12 := .close 123 0xb0a9b097b7a5a965a0656094b584b08475a3b793a673a07380737563a6536453607270627632b09154715371a9b0b490a94075baa4b8b5a785a7b3a7b1a76397a3873276b7a5a375a1756094b584b084a854a354b054a05475637653645360727632a47154715371b790b49075ba85a76397a175b084a854b0547563765376329571a471547153715431a821b490b54075ba85a76397a175b084b054756376537632547150416431b490b54075ba6397b0847563b543504376325471b49075baa3976397b084b793b193b54376325471b4903270974075baa097b384b084b793b083617321738073b543914390438043734170414031
private theorem box27679_3_gram35_checked : box27679_3_gram35.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram35_run (by decide +kernel)

def box27679_3_gram33 : Tree 12 := .split 7 0x5471753132709740827173417041 3 4 (154557652417448) box27679_3_gram34 box27679_3_gram35
private theorem box27679_3_gram33_checked : box27679_3_gram33.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram32_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram33_run box27679_3_gram33_left_eq box27679_3_gram33_right_eq box27679_3_gram34_checked box27679_3_gram35_checked

private def box27679_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram32_right.bind (run row27679Orientation.signs 5 0x32707653547173417041))).map Grid.toRows)
private def box27679_3_gram36_run0 : Option (Grid 12) := box27679_3_gram36_run0Rows.map Grid.ofRows
private theorem box27679_3_gram36_run0_eq : (box27679_3_gram32_right.bind (run row27679Orientation.signs 5 0x32707653547173417041)) = box27679_3_gram36_run0 := by decide +kernel

private theorem box27679_3_gram36_run : box27679_3_gram32_right.bind (run row27679Orientation.signs 5 0x32707653547173417041) = box27679_3_gram36_run0 :=
  box27679_3_gram36_run0_eq

private def box27679_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram36_run0 0 0 3 4 (154557652417448) false).map Grid.toRows)
private def box27679_3_gram36_left : Option (Grid 12) := box27679_3_gram36_leftRows.map Grid.ofRows
private theorem box27679_3_gram36_left_eq : splitChild? row27679Orientation.signs box27679_3_gram36_run0 0 0 3 4 (154557652417448) false = box27679_3_gram36_left := by decide +kernel

private def box27679_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram36_run0 0 0 3 4 (154557652417448) true).map Grid.toRows)
private def box27679_3_gram36_right : Option (Grid 12) := box27679_3_gram36_rightRows.map Grid.ofRows
private theorem box27679_3_gram36_right_eq : splitChild? row27679Orientation.signs box27679_3_gram36_run0 0 0 3 4 (154557652417448) true = box27679_3_gram36_right := by decide +kernel

private def box27679_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram36_left.bind (run row27679Orientation.signs 32 0xb1a2a1525271b261a251b6217521b190a197a287b2965296b1a521a5a17561759265b084a174b05476a375a352a3a87195715471a9b0a4b0b490a840b540a387a087a175b084a854a354b05475a3a6537532a4715471a05153415041b490854085a7a387a1875296a695b084a174b05475a35273a453b543957184715471a821a387217475a38193a9739873a821b490b2904270984075baa3974297a387b084b79382732173b54376328471a8219270327097409140b08382738173617321738073914390438043754173417041504154314031))).map Grid.toRows)
private def box27679_3_gram37_run0 : Option (Grid 12) := box27679_3_gram37_run0Rows.map Grid.ofRows
private theorem box27679_3_gram37_run0_eq : (box27679_3_gram36_left.bind (run row27679Orientation.signs 32 0xb1a2a1525271b261a251b6217521b190a197a287b2965296b1a521a5a17561759265b084a174b05476a375a352a3a87195715471a9b0a4b0b490a840b540a387a087a175b084a854a354b05475a3a6537532a4715471a05153415041b490854085a7a387a1875296a695b084a174b05475a35273a453b543957184715471a821a387217475a38193a9739873a821b490b2904270984075baa3974297a387b084b79382732173b54376328471a8219270327097409140b08382738173617321738073914390438043754173417041504154314031)) = box27679_3_gram37_run0 := by decide +kernel

private def box27679_3_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram37_run0.bind (run row27679Orientation.signs 32 0xb1a2a1525271b261a251b6217521b190a197a287b2965296b1a521a5a17561759265b084a174b05476a375a352a3a87195715471a9b0a4b0b490a840b540a387a087a175b084a854a354b05475a3a6537532a4715471a05153415041b490854085a7a387a1875296a695b084a174b05475a35273a453b543957184715471a821a387217475a38193a9739873a821b490b2904270))).map Grid.toRows)
private def box27679_3_gram37_run32 : Option (Grid 12) := box27679_3_gram37_run32Rows.map Grid.ofRows
private theorem box27679_3_gram37_run32_eq : (box27679_3_gram37_run0.bind (run row27679Orientation.signs 32 0xb1a2a1525271b261a251b6217521b190a197a287b2965296b1a521a5a17561759265b084a174b05476a375a352a3a87195715471a9b0a4b0b490a840b540a387a087a175b084a854a354b05475a3a6537532a4715471a05153415041b490854085a7a387a1875296a695b084a174b05475a35273a453b543957184715471a821a387217475a38193a9739873a821b490b2904270)) = box27679_3_gram37_run32 := by decide +kernel

private def box27679_3_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram37_run32.bind (run row27679Orientation.signs 32 0xb1a2a1525271b261a251b6217521b190a197a287b2965296b1a521a5a17561759265b084a174b05476a375a352a3a87195715471a9b0a4b0b490a840b540a387a087a175b084a854a354b05475a3a6537532a471))).map Grid.toRows)
private def box27679_3_gram37_run64 : Option (Grid 12) := box27679_3_gram37_run64Rows.map Grid.ofRows
private theorem box27679_3_gram37_run64_eq : (box27679_3_gram37_run32.bind (run row27679Orientation.signs 32 0xb1a2a1525271b261a251b6217521b190a197a287b2965296b1a521a5a17561759265b084a174b05476a375a352a3a87195715471a9b0a4b0b490a840b540a387a087a175b084a854a354b05475a3a6537532a471)) = box27679_3_gram37_run64 := by decide +kernel

private def box27679_3_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram37_run64.bind (run row27679Orientation.signs 10 0xb1a2a1525271b261a251b6217521b190a197a287))).map Grid.toRows)
private def box27679_3_gram37_run96 : Option (Grid 12) := box27679_3_gram37_run96Rows.map Grid.ofRows
private theorem box27679_3_gram37_run96_eq : (box27679_3_gram37_run64.bind (run row27679Orientation.signs 10 0xb1a2a1525271b261a251b6217521b190a197a287)) = box27679_3_gram37_run96 := by decide +kernel

private theorem box27679_3_gram37_run : box27679_3_gram36_left.bind (run row27679Orientation.signs 106 0xb1a2a1525271b261a251b6217521b190a197a287b2965296b1a521a5a17561759265b084a174b05476a375a352a3a87195715471a9b0a4b0b490a840b540a387a087a175b084a854a354b05475a3a6537532a4715471a05153415041b490854085a7a387a1875296a695b084a174b05475a35273a453b543957184715471a821a387217475a38193a9739873a821b490b2904270984075baa3974297a387b084b79382732173b54376328471a8219270327097409140b08382738173617321738073914390438043754173417041504154314031) = box27679_3_gram37_run96 :=
  run_from_eq row27679Orientation.signs 32 74 0xb1a2a1525271b261a251b6217521b190a197a287b2965296b1a521a5a17561759265b084a174b05476a375a352a3a87195715471a9b0a4b0b490a840b540a387a087a175b084a854a354b05475a3a6537532a4715471a05153415041b490854085a7a387a1875296a695b084a174b05475a35273a453b543957184715471a821a387217475a38193a9739873a821b490b2904270984075baa3974297a387b084b79382732173b54376328471a8219270327097409140b08382738173617321738073914390438043754173417041504154314031 box27679_3_gram37_run0_eq (run_from_eq row27679Orientation.signs 32 42 0xb1a2a1525271b261a251b6217521b190a197a287b2965296b1a521a5a17561759265b084a174b05476a375a352a3a87195715471a9b0a4b0b490a840b540a387a087a175b084a854a354b05475a3a6537532a4715471a05153415041b490854085a7a387a1875296a695b084a174b05475a35273a453b543957184715471a821a387217475a38193a9739873a821b490b2904270 box27679_3_gram37_run32_eq (run_from_eq row27679Orientation.signs 32 10 0xb1a2a1525271b261a251b6217521b190a197a287b2965296b1a521a5a17561759265b084a174b05476a375a352a3a87195715471a9b0a4b0b490a840b540a387a087a175b084a854a354b05475a3a6537532a471 box27679_3_gram37_run64_eq (box27679_3_gram37_run96_eq)))

def box27679_3_gram37 : Tree 12 := .close 106 0xb1a2a1525271b261a251b6217521b190a197a287b2965296b1a521a5a17561759265b084a174b05476a375a352a3a87195715471a9b0a4b0b490a840b540a387a087a175b084a854a354b05475a3a6537532a4715471a05153415041b490854085a7a387a1875296a695b084a174b05475a35273a453b543957184715471a821a387217475a38193a9739873a821b490b2904270984075baa3974297a387b084b79382732173b54376328471a8219270327097409140b08382738173617321738073914390438043754173417041504154314031
private theorem box27679_3_gram37_checked : box27679_3_gram37.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram37_run (by decide +kernel)

private def box27679_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram36_right.bind (run row27679Orientation.signs 32 0x61b9b6a9b1a7b697b796b7a5b6a576a5a6756175a9659765b58476a375a3a973a673a653a352a1527532957185715471b49085a753a7a3875296a375a175a365b084a85475a3a673753295718571a4715471a321b49085a75296a175b08475a3a47352737532a1329571a387529675a352739571a821b490a38775a3a132a821a3872174a821427075baa3974297827321737563b5437632b7909270327097409140b384b084b193b08361738073914390438043734170414031))).map Grid.toRows)
private def box27679_3_gram38_run0 : Option (Grid 12) := box27679_3_gram38_run0Rows.map Grid.ofRows
private theorem box27679_3_gram38_run0_eq : (box27679_3_gram36_right.bind (run row27679Orientation.signs 32 0x61b9b6a9b1a7b697b796b7a5b6a576a5a6756175a9659765b58476a375a3a973a673a653a352a1527532957185715471b49085a753a7a3875296a375a175a365b084a85475a3a673753295718571a4715471a321b49085a75296a175b08475a3a47352737532a1329571a387529675a352739571a821b490a38775a3a132a821a3872174a821427075baa3974297827321737563b5437632b7909270327097409140b384b084b193b08361738073914390438043734170414031)) = box27679_3_gram38_run0 := by decide +kernel

private def box27679_3_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram38_run0.bind (run row27679Orientation.signs 32 0x61b9b6a9b1a7b697b796b7a5b6a576a5a6756175a9659765b58476a375a3a973a673a653a352a1527532957185715471b49085a753a7a3875296a375a175a365b084a85475a3a673753295718571a4715471a321b49085a75296a175b08475a3a47352737532a1329571a387529675a352739571a821b490a387))).map Grid.toRows)
private def box27679_3_gram38_run32 : Option (Grid 12) := box27679_3_gram38_run32Rows.map Grid.ofRows
private theorem box27679_3_gram38_run32_eq : (box27679_3_gram38_run0.bind (run row27679Orientation.signs 32 0x61b9b6a9b1a7b697b796b7a5b6a576a5a6756175a9659765b58476a375a3a973a673a653a352a1527532957185715471b49085a753a7a3875296a375a175a365b084a85475a3a673753295718571a4715471a321b49085a75296a175b08475a3a47352737532a1329571a387529675a352739571a821b490a387)) = box27679_3_gram38_run32 := by decide +kernel

private def box27679_3_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram38_run32.bind (run row27679Orientation.signs 29 0x61b9b6a9b1a7b697b796b7a5b6a576a5a6756175a9659765b58476a375a3a973a673a653a352a1527532957185715471b49085a753a7a3875296))).map Grid.toRows)
private def box27679_3_gram38_run64 : Option (Grid 12) := box27679_3_gram38_run64Rows.map Grid.ofRows
private theorem box27679_3_gram38_run64_eq : (box27679_3_gram38_run32.bind (run row27679Orientation.signs 29 0x61b9b6a9b1a7b697b796b7a5b6a576a5a6756175a9659765b58476a375a3a973a673a653a352a1527532957185715471b49085a753a7a3875296)) = box27679_3_gram38_run64 := by decide +kernel

private theorem box27679_3_gram38_run : box27679_3_gram36_right.bind (run row27679Orientation.signs 93 0x61b9b6a9b1a7b697b796b7a5b6a576a5a6756175a9659765b58476a375a3a973a673a653a352a1527532957185715471b49085a753a7a3875296a375a175a365b084a85475a3a673753295718571a4715471a321b49085a75296a175b08475a3a47352737532a1329571a387529675a352739571a821b490a38775a3a132a821a3872174a821427075baa3974297827321737563b5437632b7909270327097409140b384b084b193b08361738073914390438043734170414031) = box27679_3_gram38_run64 :=
  run_from_eq row27679Orientation.signs 32 61 0x61b9b6a9b1a7b697b796b7a5b6a576a5a6756175a9659765b58476a375a3a973a673a653a352a1527532957185715471b49085a753a7a3875296a375a175a365b084a85475a3a673753295718571a4715471a321b49085a75296a175b08475a3a47352737532a1329571a387529675a352739571a821b490a38775a3a132a821a3872174a821427075baa3974297827321737563b5437632b7909270327097409140b384b084b193b08361738073914390438043734170414031 box27679_3_gram38_run0_eq (run_from_eq row27679Orientation.signs 32 29 0x61b9b6a9b1a7b697b796b7a5b6a576a5a6756175a9659765b58476a375a3a973a673a653a352a1527532957185715471b49085a753a7a3875296a375a175a365b084a85475a3a673753295718571a4715471a321b49085a75296a175b08475a3a47352737532a1329571a387529675a352739571a821b490a387 box27679_3_gram38_run32_eq (box27679_3_gram38_run64_eq))

def box27679_3_gram38 : Tree 12 := .close 93 0x61b9b6a9b1a7b697b796b7a5b6a576a5a6756175a9659765b58476a375a3a973a673a653a352a1527532957185715471b49085a753a7a3875296a375a175a365b084a85475a3a673753295718571a4715471a321b49085a75296a175b08475a3a47352737532a1329571a387529675a352739571a821b490a38775a3a132a821a3872174a821427075baa3974297827321737563b5437632b7909270327097409140b384b084b193b08361738073914390438043734170414031
private theorem box27679_3_gram38_checked : box27679_3_gram38.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram38_run (by decide +kernel)

def box27679_3_gram36 : Tree 12 := .split 5 0x32707653547173417041 3 4 (154557652417448) box27679_3_gram37 box27679_3_gram38
private theorem box27679_3_gram36_checked : box27679_3_gram36.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram32_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram36_run box27679_3_gram36_left_eq box27679_3_gram36_right_eq box27679_3_gram37_checked box27679_3_gram38_checked

def box27679_3_gram32 : Tree 12 := .split 3 0xb38490434031 1 7 (-111858096076394) box27679_3_gram33 box27679_3_gram36
private theorem box27679_3_gram32_checked : box27679_3_gram32.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram32_run box27679_3_gram32_left_eq box27679_3_gram32_right_eq box27679_3_gram33_checked box27679_3_gram36_checked

def box27679_3_gram24 : Tree 12 := .split 0 0x0 3 4 (144416057547689) box27679_3_gram25 box27679_3_gram32
theorem box27679_3_gram24_checked : box27679_3_gram24.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram24_run box27679_3_gram24_left_eq box27679_3_gram24_right_eq box27679_3_gram25_checked box27679_3_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
