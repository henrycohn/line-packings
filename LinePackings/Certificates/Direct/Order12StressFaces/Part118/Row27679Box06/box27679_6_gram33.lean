module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.Bounds

/-! # Gram checks for row 27679 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram32_left.bind (run row27679Orientation.signs 3 0x754154314031))).map Grid.toRows)
private def box27679_6_gram33_run0 : Option (Grid 12) := box27679_6_gram33_run0Rows.map Grid.ofRows
private theorem box27679_6_gram33_run0_eq : (box27679_6_gram32_left.bind (run row27679Orientation.signs 3 0x754154314031)) = box27679_6_gram33_run0 := by decide +kernel

private theorem box27679_6_gram33_run : box27679_6_gram32_left.bind (run row27679Orientation.signs 3 0x754154314031) = box27679_6_gram33_run0 :=
  box27679_6_gram33_run0_eq

private def box27679_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram33_run0 0 0 1 7 (-120399103452258) false).map Grid.toRows)
private def box27679_6_gram33_left : Option (Grid 12) := box27679_6_gram33_leftRows.map Grid.ofRows
private theorem box27679_6_gram33_left_eq : splitChild? row27679Orientation.signs box27679_6_gram33_run0 0 0 1 7 (-120399103452258) false = box27679_6_gram33_left := by decide +kernel

private def box27679_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram33_run0 0 0 1 7 (-120399103452258) true).map Grid.toRows)
private def box27679_6_gram33_right : Option (Grid 12) := box27679_6_gram33_rightRows.map Grid.ofRows
private theorem box27679_6_gram33_right_eq : splitChild? row27679Orientation.signs box27679_6_gram33_run0 0 0 1 7 (-120399103452258) true = box27679_6_gram33_right := by decide +kernel

private def box27679_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram33_left.bind (run row27679Orientation.signs 11 0xa172a821213032109740213082713271754173417041))).map Grid.toRows)
private def box27679_6_gram34_run0 : Option (Grid 12) := box27679_6_gram34_run0Rows.map Grid.ofRows
private theorem box27679_6_gram34_run0_eq : (box27679_6_gram33_left.bind (run row27679Orientation.signs 11 0xa172a821213032109740213082713271754173417041)) = box27679_6_gram34_run0 := by decide +kernel

private theorem box27679_6_gram34_run : box27679_6_gram33_left.bind (run row27679Orientation.signs 11 0xa172a821213032109740213082713271754173417041) = box27679_6_gram34_run0 :=
  box27679_6_gram34_run0_eq

private def box27679_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram34_run0 0 0 3 4 (135885400923996) false).map Grid.toRows)
private def box27679_6_gram34_left : Option (Grid 12) := box27679_6_gram34_leftRows.map Grid.ofRows
private theorem box27679_6_gram34_left_eq : splitChild? row27679Orientation.signs box27679_6_gram34_run0 0 0 3 4 (135885400923996) false = box27679_6_gram34_left := by decide +kernel

private def box27679_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram34_run0 0 0 3 4 (135885400923996) true).map Grid.toRows)
private def box27679_6_gram34_right : Option (Grid 12) := box27679_6_gram34_rightRows.map Grid.ofRows
private theorem box27679_6_gram34_right_eq : splitChild? row27679Orientation.signs box27679_6_gram34_run0 0 0 3 4 (135885400923996) true = box27679_6_gram34_right := by decide +kernel

private def box27679_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram34_left.bind (run row27679Orientation.signs 14 0xa38773a5a37575a3a821a3212130a397a387a1753271754173415431))).map Grid.toRows)
private def box27679_6_gram35_run0 : Option (Grid 12) := box27679_6_gram35_run0Rows.map Grid.ofRows
private theorem box27679_6_gram35_run0_eq : (box27679_6_gram34_left.bind (run row27679Orientation.signs 14 0xa38773a5a37575a3a821a3212130a397a387a1753271754173415431)) = box27679_6_gram35_run0 := by decide +kernel

private theorem box27679_6_gram35_run : box27679_6_gram34_left.bind (run row27679Orientation.signs 14 0xa38773a5a37575a3a821a3212130a397a387a1753271754173415431) = box27679_6_gram35_run0 :=
  box27679_6_gram35_run0_eq

def box27679_6_gram35 : Tree 12 := .close 14 0xa38773a5a37575a3a821a3212130a397a387a1753271754173415431
private theorem box27679_6_gram35_checked : box27679_6_gram35.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram35_run (by decide +kernel)

private def box27679_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram34_right.bind (run row27679Orientation.signs 32 0xa38773a5a375735475a3547153a7a387a375a85475a3a453a47154715341a321321075ba85a7a387a175b5435471a8212130321075baa397b793b54354719740b38490433271734170414031))).map Grid.toRows)
private def box27679_6_gram36_run0 : Option (Grid 12) := box27679_6_gram36_run0Rows.map Grid.ofRows
private theorem box27679_6_gram36_run0_eq : (box27679_6_gram34_right.bind (run row27679Orientation.signs 32 0xa38773a5a375735475a3547153a7a387a375a85475a3a453a47154715341a321321075ba85a7a387a175b5435471a8212130321075baa397b793b54354719740b38490433271734170414031)) = box27679_6_gram36_run0 := by decide +kernel

private def box27679_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram36_run0.bind (run row27679Orientation.signs 6 0xa38773a5a375735475a35471))).map Grid.toRows)
private def box27679_6_gram36_run32 : Option (Grid 12) := box27679_6_gram36_run32Rows.map Grid.ofRows
private theorem box27679_6_gram36_run32_eq : (box27679_6_gram36_run0.bind (run row27679Orientation.signs 6 0xa38773a5a375735475a35471)) = box27679_6_gram36_run32 := by decide +kernel

private theorem box27679_6_gram36_run : box27679_6_gram34_right.bind (run row27679Orientation.signs 38 0xa38773a5a375735475a3547153a7a387a375a85475a3a453a47154715341a321321075ba85a7a387a175b5435471a8212130321075baa397b793b54354719740b38490433271734170414031) = box27679_6_gram36_run32 :=
  run_from_eq row27679Orientation.signs 32 6 0xa38773a5a375735475a3547153a7a387a375a85475a3a453a47154715341a321321075ba85a7a387a175b5435471a8212130321075baa397b793b54354719740b38490433271734170414031 box27679_6_gram36_run0_eq (box27679_6_gram36_run32_eq)

def box27679_6_gram36 : Tree 12 := .close 38 0xa38773a5a375735475a3547153a7a387a375a85475a3a453a47154715341a321321075ba85a7a387a175b5435471a8212130321075baa397b793b54354719740b38490433271734170414031
private theorem box27679_6_gram36_checked : box27679_6_gram36.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram36_run (by decide +kernel)

def box27679_6_gram34 : Tree 12 := .split 11 0xa172a821213032109740213082713271754173417041 3 4 (135885400923996) box27679_6_gram35 box27679_6_gram36
private theorem box27679_6_gram34_checked : box27679_6_gram34.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram34_run box27679_6_gram34_left_eq box27679_6_gram34_right_eq box27679_6_gram35_checked box27679_6_gram36_checked

private theorem box27679_6_gram37_run : box27679_6_gram33_right.bind (run row27679Orientation.signs 0 0x0) = box27679_6_gram33_right :=
  run_from_zero row27679Orientation.signs 0 box27679_6_gram33_right

private def box27679_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram33_right 0 0 3 4 (135885400923996) false).map Grid.toRows)
private def box27679_6_gram37_left : Option (Grid 12) := box27679_6_gram37_leftRows.map Grid.ofRows
private theorem box27679_6_gram37_left_eq : splitChild? row27679Orientation.signs box27679_6_gram33_right 0 0 3 4 (135885400923996) false = box27679_6_gram37_left := by decide +kernel

private def box27679_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram33_right 0 0 3 4 (135885400923996) true).map Grid.toRows)
private def box27679_6_gram37_right : Option (Grid 12) := box27679_6_gram37_rightRows.map Grid.ofRows
private theorem box27679_6_gram37_right_eq : splitChild? row27679Orientation.signs box27679_6_gram33_right 0 0 3 4 (135885400923996) true = box27679_6_gram37_right := by decide +kernel

private def box27679_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram37_left.bind (run row27679Orientation.signs 24 0x3210a8975341974021303210819370915471984097402130b19380737563914390438043327175417341704154314031))).map Grid.toRows)
private def box27679_6_gram38_run0 : Option (Grid 12) := box27679_6_gram38_run0Rows.map Grid.ofRows
private theorem box27679_6_gram38_run0_eq : (box27679_6_gram37_left.bind (run row27679Orientation.signs 24 0x3210a8975341974021303210819370915471984097402130b19380737563914390438043327175417341704154314031)) = box27679_6_gram38_run0 := by decide +kernel

private theorem box27679_6_gram38_run : box27679_6_gram37_left.bind (run row27679Orientation.signs 24 0x3210a8975341974021303210819370915471984097402130b19380737563914390438043327175417341704154314031) = box27679_6_gram38_run0 :=
  box27679_6_gram38_run0_eq

private def box27679_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram38_run0 0 0 1 7 (-110365603915630) false).map Grid.toRows)
private def box27679_6_gram38_left : Option (Grid 12) := box27679_6_gram38_leftRows.map Grid.ofRows
private theorem box27679_6_gram38_left_eq : splitChild? row27679Orientation.signs box27679_6_gram38_run0 0 0 1 7 (-110365603915630) false = box27679_6_gram38_left := by decide +kernel

private def box27679_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram38_run0 0 0 1 7 (-110365603915630) true).map Grid.toRows)
private def box27679_6_gram38_right : Option (Grid 12) := box27679_6_gram38_rightRows.map Grid.ofRows
private theorem box27679_6_gram38_right_eq : splitChild? row27679Orientation.signs box27679_6_gram38_run0 0 0 1 7 (-110365603915630) true = box27679_6_gram38_right := by decide +kernel

private def box27679_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram38_left.bind (run row27679Orientation.signs 17 0x71a5a174a4535471a3212130321053a7a397a387a175217375633271974175417341))).map Grid.toRows)
private def box27679_6_gram39_run0 : Option (Grid 12) := box27679_6_gram39_run0Rows.map Grid.ofRows
private theorem box27679_6_gram39_run0_eq : (box27679_6_gram38_left.bind (run row27679Orientation.signs 17 0x71a5a174a4535471a3212130321053a7a397a387a175217375633271974175417341)) = box27679_6_gram39_run0 := by decide +kernel

private theorem box27679_6_gram39_run : box27679_6_gram38_left.bind (run row27679Orientation.signs 17 0x71a5a174a4535471a3212130321053a7a397a387a175217375633271974175417341) = box27679_6_gram39_run0 :=
  box27679_6_gram39_run0_eq

def box27679_6_gram39 : Tree 12 := .close 17 0x71a5a174a4535471a3212130321053a7a397a387a175217375633271974175417341
private theorem box27679_6_gram39_checked : box27679_6_gram39.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram39_run (by decide +kernel)

private def box27679_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram38_right.bind (run row27679Orientation.signs 32 0xa175a17475a3a453a4715471534175baa387b584a174a854a4538543b78154818471a490851085a7a897a397a097a387a087b18481939873807375639843504370918471974173417041))).map Grid.toRows)
private def box27679_6_gram40_run0 : Option (Grid 12) := box27679_6_gram40_run0Rows.map Grid.ofRows
private theorem box27679_6_gram40_run0_eq : (box27679_6_gram38_right.bind (run row27679Orientation.signs 32 0xa175a17475a3a453a4715471534175baa387b584a174a854a4538543b78154818471a490851085a7a897a397a097a387a087b18481939873807375639843504370918471974173417041)) = box27679_6_gram40_run0 := by decide +kernel

private def box27679_6_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram40_run0.bind (run row27679Orientation.signs 5 0xa175a17475a3a453a471))).map Grid.toRows)
private def box27679_6_gram40_run32 : Option (Grid 12) := box27679_6_gram40_run32Rows.map Grid.ofRows
private theorem box27679_6_gram40_run32_eq : (box27679_6_gram40_run0.bind (run row27679Orientation.signs 5 0xa175a17475a3a453a471)) = box27679_6_gram40_run32 := by decide +kernel

private theorem box27679_6_gram40_run : box27679_6_gram38_right.bind (run row27679Orientation.signs 37 0xa175a17475a3a453a4715471534175baa387b584a174a854a4538543b78154818471a490851085a7a897a397a097a387a087b18481939873807375639843504370918471974173417041) = box27679_6_gram40_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0xa175a17475a3a453a4715471534175baa387b584a174a854a4538543b78154818471a490851085a7a897a397a097a387a087b18481939873807375639843504370918471974173417041 box27679_6_gram40_run0_eq (box27679_6_gram40_run32_eq)

def box27679_6_gram40 : Tree 12 := .close 37 0xa175a17475a3a453a4715471534175baa387b584a174a854a4538543b78154818471a490851085a7a897a397a097a387a087b18481939873807375639843504370918471974173417041
private theorem box27679_6_gram40_checked : box27679_6_gram40.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram40_run (by decide +kernel)

def box27679_6_gram38 : Tree 12 := .split 24 0x3210a8975341974021303210819370915471984097402130b19380737563914390438043327175417341704154314031 1 7 (-110365603915630) box27679_6_gram39 box27679_6_gram40
private theorem box27679_6_gram38_checked : box27679_6_gram38.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram38_run box27679_6_gram38_left_eq box27679_6_gram38_right_eq box27679_6_gram39_checked box27679_6_gram40_checked

private def box27679_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram37_right.bind (run row27679Orientation.signs 9 0x70919740b384984391439043804370414031))).map Grid.toRows)
private def box27679_6_gram41_run0 : Option (Grid 12) := box27679_6_gram41_run0Rows.map Grid.ofRows
private theorem box27679_6_gram41_run0_eq : (box27679_6_gram37_right.bind (run row27679Orientation.signs 9 0x70919740b384984391439043804370414031)) = box27679_6_gram41_run0 := by decide +kernel

private theorem box27679_6_gram41_run : box27679_6_gram37_right.bind (run row27679Orientation.signs 9 0x70919740b384984391439043804370414031) = box27679_6_gram41_run0 :=
  box27679_6_gram41_run0_eq

private def box27679_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram41_run0 0 0 1 7 (-110365603915630) false).map Grid.toRows)
private def box27679_6_gram41_left : Option (Grid 12) := box27679_6_gram41_leftRows.map Grid.ofRows
private theorem box27679_6_gram41_left_eq : splitChild? row27679Orientation.signs box27679_6_gram41_run0 0 0 1 7 (-110365603915630) false = box27679_6_gram41_left := by decide +kernel

private def box27679_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram41_run0 0 0 1 7 (-110365603915630) true).map Grid.toRows)
private def box27679_6_gram41_right : Option (Grid 12) := box27679_6_gram41_rightRows.map Grid.ofRows
private theorem box27679_6_gram41_right_eq : splitChild? row27679Orientation.signs box27679_6_gram41_run0 0 0 1 7 (-110365603915630) true = box27679_6_gram41_right := by decide +kernel

private def box27679_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram41_left.bind (run row27679Orientation.signs 30 0x53a7a38773a5a854a354a4715471a387a17575a375ba85a7a897a397a387b793b5435471a82198409740213032102173807382713271754173417041))).map Grid.toRows)
private def box27679_6_gram42_run0 : Option (Grid 12) := box27679_6_gram42_run0Rows.map Grid.ofRows
private theorem box27679_6_gram42_run0_eq : (box27679_6_gram41_left.bind (run row27679Orientation.signs 30 0x53a7a38773a5a854a354a4715471a387a17575a375ba85a7a897a397a387b793b5435471a82198409740213032102173807382713271754173417041)) = box27679_6_gram42_run0 := by decide +kernel

private theorem box27679_6_gram42_run : box27679_6_gram41_left.bind (run row27679Orientation.signs 30 0x53a7a38773a5a854a354a4715471a387a17575a375ba85a7a897a397a387b793b5435471a82198409740213032102173807382713271754173417041) = box27679_6_gram42_run0 :=
  box27679_6_gram42_run0_eq

def box27679_6_gram42 : Tree 12 := .close 30 0x53a7a38773a5a854a354a4715471a387a17575a375ba85a7a897a397a387b793b5435471a82198409740213032102173807382713271754173417041
private theorem box27679_6_gram42_checked : box27679_6_gram42.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram42_run (by decide +kernel)

private def box27679_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram41_right.bind (run row27679Orientation.signs 32 0xa781a8b9a9b8a187a17575a3a971a871a851a34185a7a187a175a17475a3a453a387a897819398739840a47384715471a3878173a897a397819398409740807373417041))).map Grid.toRows)
private def box27679_6_gram43_run0 : Option (Grid 12) := box27679_6_gram43_run0Rows.map Grid.ofRows
private theorem box27679_6_gram43_run0_eq : (box27679_6_gram41_right.bind (run row27679Orientation.signs 32 0xa781a8b9a9b8a187a17575a3a971a871a851a34185a7a187a175a17475a3a453a387a897819398739840a47384715471a3878173a897a397819398409740807373417041)) = box27679_6_gram43_run0 := by decide +kernel

private def box27679_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram43_run0.bind (run row27679Orientation.signs 2 0xa781a8b9))).map Grid.toRows)
private def box27679_6_gram43_run32 : Option (Grid 12) := box27679_6_gram43_run32Rows.map Grid.ofRows
private theorem box27679_6_gram43_run32_eq : (box27679_6_gram43_run0.bind (run row27679Orientation.signs 2 0xa781a8b9)) = box27679_6_gram43_run32 := by decide +kernel

private theorem box27679_6_gram43_run : box27679_6_gram41_right.bind (run row27679Orientation.signs 34 0xa781a8b9a9b8a187a17575a3a971a871a851a34185a7a187a175a17475a3a453a387a897819398739840a47384715471a3878173a897a397819398409740807373417041) = box27679_6_gram43_run32 :=
  run_from_eq row27679Orientation.signs 32 2 0xa781a8b9a9b8a187a17575a3a971a871a851a34185a7a187a175a17475a3a453a387a897819398739840a47384715471a3878173a897a397819398409740807373417041 box27679_6_gram43_run0_eq (box27679_6_gram43_run32_eq)

def box27679_6_gram43 : Tree 12 := .close 34 0xa781a8b9a9b8a187a17575a3a971a871a851a34185a7a187a175a17475a3a453a387a897819398739840a47384715471a3878173a897a397819398409740807373417041
private theorem box27679_6_gram43_checked : box27679_6_gram43.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram43_run (by decide +kernel)

def box27679_6_gram41 : Tree 12 := .split 9 0x70919740b384984391439043804370414031 1 7 (-110365603915630) box27679_6_gram42 box27679_6_gram43
private theorem box27679_6_gram41_checked : box27679_6_gram41.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram37_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram41_run box27679_6_gram41_left_eq box27679_6_gram41_right_eq box27679_6_gram42_checked box27679_6_gram43_checked

def box27679_6_gram37 : Tree 12 := .split 0 0x0 3 4 (135885400923996) box27679_6_gram38 box27679_6_gram41
private theorem box27679_6_gram37_checked : box27679_6_gram37.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram33_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram37_run box27679_6_gram37_left_eq box27679_6_gram37_right_eq box27679_6_gram38_checked box27679_6_gram41_checked

def box27679_6_gram33 : Tree 12 := .split 3 0x754154314031 1 7 (-120399103452258) box27679_6_gram34 box27679_6_gram37
theorem box27679_6_gram33_checked : box27679_6_gram33.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram33_run box27679_6_gram33_left_eq box27679_6_gram33_right_eq box27679_6_gram34_checked box27679_6_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
