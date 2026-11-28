module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box09.Bounds

/-! # Gram checks for row 8145 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_9_gram22_run : box8145_9_gram0_right.bind (run row8145Orientation.signs 0 0x0) = box8145_9_gram0_right :=
  run_from_zero row8145Orientation.signs 0 box8145_9_gram0_right

private def box8145_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram0_right 0 0 4 5 (115399824534877) false).map Grid.toRows)
private def box8145_9_gram22_left : Option (Grid 12) := box8145_9_gram22_leftRows.map Grid.ofRows
private theorem box8145_9_gram22_left_eq : splitChild? row8145Orientation.signs box8145_9_gram0_right 0 0 4 5 (115399824534877) false = box8145_9_gram22_left := by decide +kernel

private def box8145_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram0_right 0 0 4 5 (115399824534877) true).map Grid.toRows)
private def box8145_9_gram22_right : Option (Grid 12) := box8145_9_gram22_rightRows.map Grid.ofRows
private theorem box8145_9_gram22_right_eq : splitChild? row8145Orientation.signs box8145_9_gram0_right 0 0 4 5 (115399824534877) true = box8145_9_gram22_right := by decide +kernel

private theorem box8145_9_gram23_run : box8145_9_gram22_left.bind (run row8145Orientation.signs 0 0x0) = box8145_9_gram22_left :=
  run_from_zero row8145Orientation.signs 0 box8145_9_gram22_left

private def box8145_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram22_left 0 0 5 6 (109761809411350) false).map Grid.toRows)
private def box8145_9_gram23_left : Option (Grid 12) := box8145_9_gram23_leftRows.map Grid.ofRows
private theorem box8145_9_gram23_left_eq : splitChild? row8145Orientation.signs box8145_9_gram22_left 0 0 5 6 (109761809411350) false = box8145_9_gram23_left := by decide +kernel

private def box8145_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram22_left 0 0 5 6 (109761809411350) true).map Grid.toRows)
private def box8145_9_gram23_right : Option (Grid 12) := box8145_9_gram23_rightRows.map Grid.ofRows
private theorem box8145_9_gram23_right_eq : splitChild? row8145Orientation.signs box8145_9_gram22_left 0 0 5 6 (109761809411350) true = box8145_9_gram23_right := by decide +kernel

private theorem box8145_9_gram24_run : box8145_9_gram23_left.bind (run row8145Orientation.signs 0 0x0) = box8145_9_gram23_left :=
  run_from_zero row8145Orientation.signs 0 box8145_9_gram23_left

private def box8145_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram23_left 0 0 1 5 (135268864366168) false).map Grid.toRows)
private def box8145_9_gram24_left : Option (Grid 12) := box8145_9_gram24_leftRows.map Grid.ofRows
private theorem box8145_9_gram24_left_eq : splitChild? row8145Orientation.signs box8145_9_gram23_left 0 0 1 5 (135268864366168) false = box8145_9_gram24_left := by decide +kernel

private def box8145_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram23_left 0 0 1 5 (135268864366168) true).map Grid.toRows)
private def box8145_9_gram24_right : Option (Grid 12) := box8145_9_gram24_rightRows.map Grid.ofRows
private theorem box8145_9_gram24_right_eq : splitChild? row8145Orientation.signs box8145_9_gram23_left 0 0 1 5 (135268864366168) true = box8145_9_gram24_right := by decide +kernel

private theorem box8145_9_gram25_run : box8145_9_gram24_left.bind (run row8145Orientation.signs 0 0x0) = box8145_9_gram24_left :=
  run_from_zero row8145Orientation.signs 0 box8145_9_gram24_left

private def box8145_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram24_left 0 0 4 5 (69358615698395) false).map Grid.toRows)
private def box8145_9_gram25_left : Option (Grid 12) := box8145_9_gram25_leftRows.map Grid.ofRows
private theorem box8145_9_gram25_left_eq : splitChild? row8145Orientation.signs box8145_9_gram24_left 0 0 4 5 (69358615698395) false = box8145_9_gram25_left := by decide +kernel

private def box8145_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram24_left 0 0 4 5 (69358615698395) true).map Grid.toRows)
private def box8145_9_gram25_right : Option (Grid 12) := box8145_9_gram25_rightRows.map Grid.ofRows
private theorem box8145_9_gram25_right_eq : splitChild? row8145Orientation.signs box8145_9_gram24_left 0 0 4 5 (69358615698395) true = box8145_9_gram25_right := by decide +kernel

private theorem box8145_9_gram26_run : box8145_9_gram25_left.bind (run row8145Orientation.signs 0 0x0) = box8145_9_gram25_left :=
  run_from_zero row8145Orientation.signs 0 box8145_9_gram25_left

private def box8145_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram25_left 0 0 5 6 (66539608136632) false).map Grid.toRows)
private def box8145_9_gram26_left : Option (Grid 12) := box8145_9_gram26_leftRows.map Grid.ofRows
private theorem box8145_9_gram26_left_eq : splitChild? row8145Orientation.signs box8145_9_gram25_left 0 0 5 6 (66539608136632) false = box8145_9_gram26_left := by decide +kernel

private def box8145_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram25_left 0 0 5 6 (66539608136632) true).map Grid.toRows)
private def box8145_9_gram26_right : Option (Grid 12) := box8145_9_gram26_rightRows.map Grid.ofRows
private theorem box8145_9_gram26_right_eq : splitChild? row8145Orientation.signs box8145_9_gram25_left 0 0 5 6 (66539608136632) true = box8145_9_gram26_right := by decide +kernel

private def box8145_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram26_left.bind (run row8145Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box8145_9_gram27_run0 : Option (Grid 12) := box8145_9_gram27_run0Rows.map Grid.ofRows
private theorem box8145_9_gram27_run0_eq : (box8145_9_gram26_left.bind (run row8145Orientation.signs 2 0xa652a265)) = box8145_9_gram27_run0 := by decide +kernel

private theorem box8145_9_gram27_run : box8145_9_gram26_left.bind (run row8145Orientation.signs 2 0xa652a265) = box8145_9_gram27_run0 :=
  box8145_9_gram27_run0_eq

def box8145_9_gram27 : Tree 12 := .close 2 0xa652a265
private theorem box8145_9_gram27_checked : box8145_9_gram27.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box8145_9_gram27_run (by decide +kernel)

private def box8145_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram26_right.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_9_gram28_run0 : Option (Grid 12) := box8145_9_gram28_run0Rows.map Grid.ofRows
private theorem box8145_9_gram28_run0_eq : (box8145_9_gram26_right.bind (run row8145Orientation.signs 1 0xa265)) = box8145_9_gram28_run0 := by decide +kernel

private theorem box8145_9_gram28_run : box8145_9_gram26_right.bind (run row8145Orientation.signs 1 0xa265) = box8145_9_gram28_run0 :=
  box8145_9_gram28_run0_eq

private def box8145_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram28_run0 0 0 1 5 (99162175445331) false).map Grid.toRows)
private def box8145_9_gram28_left : Option (Grid 12) := box8145_9_gram28_leftRows.map Grid.ofRows
private theorem box8145_9_gram28_left_eq : splitChild? row8145Orientation.signs box8145_9_gram28_run0 0 0 1 5 (99162175445331) false = box8145_9_gram28_left := by decide +kernel

private def box8145_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram28_run0 0 0 1 5 (99162175445331) true).map Grid.toRows)
private def box8145_9_gram28_right : Option (Grid 12) := box8145_9_gram28_rightRows.map Grid.ofRows
private theorem box8145_9_gram28_right_eq : splitChild? row8145Orientation.signs box8145_9_gram28_run0 0 0 1 5 (99162175445331) true = box8145_9_gram28_right := by decide +kernel

private def box8145_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram28_left.bind (run row8145Orientation.signs 15 0x504240512130321050424051504240515042405150424051216550424051))).map Grid.toRows)
private def box8145_9_gram29_run0 : Option (Grid 12) := box8145_9_gram29_run0Rows.map Grid.ofRows
private theorem box8145_9_gram29_run0_eq : (box8145_9_gram28_left.bind (run row8145Orientation.signs 15 0x504240512130321050424051504240515042405150424051216550424051)) = box8145_9_gram29_run0 := by decide +kernel

private theorem box8145_9_gram29_run : box8145_9_gram28_left.bind (run row8145Orientation.signs 15 0x504240512130321050424051504240515042405150424051216550424051) = box8145_9_gram29_run0 :=
  box8145_9_gram29_run0_eq

private def box8145_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram29_run0 0 0 4 5 (46338011280154) false).map Grid.toRows)
private def box8145_9_gram29_left : Option (Grid 12) := box8145_9_gram29_leftRows.map Grid.ofRows
private theorem box8145_9_gram29_left_eq : splitChild? row8145Orientation.signs box8145_9_gram29_run0 0 0 4 5 (46338011280154) false = box8145_9_gram29_left := by decide +kernel

private def box8145_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram29_run0 0 0 4 5 (46338011280154) true).map Grid.toRows)
private def box8145_9_gram29_right : Option (Grid 12) := box8145_9_gram29_rightRows.map Grid.ofRows
private theorem box8145_9_gram29_right_eq : splitChild? row8145Orientation.signs box8145_9_gram29_run0 0 0 4 5 (46338011280154) true = box8145_9_gram29_right := by decide +kernel

private def box8145_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram29_left.bind (run row8145Orientation.signs 28 0x40515341213043103210213063203210a38782a66052834250424351405182415041213053104310321086b982a6869496542154a4525042))).map Grid.toRows)
private def box8145_9_gram30_run0 : Option (Grid 12) := box8145_9_gram30_run0Rows.map Grid.ofRows
private theorem box8145_9_gram30_run0_eq : (box8145_9_gram29_left.bind (run row8145Orientation.signs 28 0x40515341213043103210213063203210a38782a66052834250424351405182415041213053104310321086b982a6869496542154a4525042)) = box8145_9_gram30_run0 := by decide +kernel

private theorem box8145_9_gram30_run : box8145_9_gram29_left.bind (run row8145Orientation.signs 28 0x40515341213043103210213063203210a38782a66052834250424351405182415041213053104310321086b982a6869496542154a4525042) = box8145_9_gram30_run0 :=
  box8145_9_gram30_run0_eq

private def box8145_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram30_run0 0 0 5 6 (88150708773991) false).map Grid.toRows)
private def box8145_9_gram30_left : Option (Grid 12) := box8145_9_gram30_leftRows.map Grid.ofRows
private theorem box8145_9_gram30_left_eq : splitChild? row8145Orientation.signs box8145_9_gram30_run0 0 0 5 6 (88150708773991) false = box8145_9_gram30_left := by decide +kernel

private def box8145_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram30_run0 0 0 5 6 (88150708773991) true).map Grid.toRows)
private def box8145_9_gram30_right : Option (Grid 12) := box8145_9_gram30_rightRows.map Grid.ofRows
private theorem box8145_9_gram30_right_eq : splitChild? row8145Orientation.signs box8145_9_gram30_run0 0 0 5 6 (88150708773991) true = box8145_9_gram30_right := by decide +kernel

private def box8145_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram30_left.bind (run row8145Orientation.signs 24 0x7431743043a870a471a3a362a0626352a15283425342425163212130321074a842a6a465a265a1652165635461546054))).map Grid.toRows)
private def box8145_9_gram31_run0 : Option (Grid 12) := box8145_9_gram31_run0Rows.map Grid.ofRows
private theorem box8145_9_gram31_run0_eq : (box8145_9_gram30_left.bind (run row8145Orientation.signs 24 0x7431743043a870a471a3a362a0626352a15283425342425163212130321074a842a6a465a265a1652165635461546054)) = box8145_9_gram31_run0 := by decide +kernel

private theorem box8145_9_gram31_run : box8145_9_gram30_left.bind (run row8145Orientation.signs 24 0x7431743043a870a471a3a362a0626352a15283425342425163212130321074a842a6a465a265a1652165635461546054) = box8145_9_gram31_run0 :=
  box8145_9_gram31_run0_eq

def box8145_9_gram31 : Tree 12 := .close 24 0x7431743043a870a471a3a362a0626352a15283425342425163212130321074a842a6a465a265a1652165635461546054
private theorem box8145_9_gram31_checked : box8145_9_gram31.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box8145_9_gram31_run (by decide +kernel)

private def box8145_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram30_right.bind (run row8145Orientation.signs 9 0x654165212130321021655164615451626152))).map Grid.toRows)
private def box8145_9_gram32_run0 : Option (Grid 12) := box8145_9_gram32_run0Rows.map Grid.ofRows
private theorem box8145_9_gram32_run0_eq : (box8145_9_gram30_right.bind (run row8145Orientation.signs 9 0x654165212130321021655164615451626152)) = box8145_9_gram32_run0 := by decide +kernel

private theorem box8145_9_gram32_run : box8145_9_gram30_right.bind (run row8145Orientation.signs 9 0x654165212130321021655164615451626152) = box8145_9_gram32_run0 :=
  box8145_9_gram32_run0_eq

def box8145_9_gram32 : Tree 12 := .close 9 0x654165212130321021655164615451626152
private theorem box8145_9_gram32_checked : box8145_9_gram32.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box8145_9_gram32_run (by decide +kernel)

def box8145_9_gram30 : Tree 12 := .split 28 0x40515341213043103210213063203210a38782a66052834250424351405182415041213053104310321086b982a6869496542154a4525042 5 6 (88150708773991) box8145_9_gram31 box8145_9_gram32
private theorem box8145_9_gram30_checked : box8145_9_gram30.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box8145_9_gram30_run box8145_9_gram30_left_eq box8145_9_gram30_right_eq box8145_9_gram31_checked box8145_9_gram32_checked

private def box8145_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram29_right.bind (run row8145Orientation.signs 32 0x742072a9a79872a597a37043a3924382754182417241703121303210938782a686a574652184865471a3a3928342854175418241932171302130321070a9938782a686a5218486548192a362a062a152a052834250429051605140518541634182417031713021304310321070a9a387a1842184635490548192a062a05283425042829190516051405121305310321082a9a4b874b882a6b4657564865492548254915421545042405193414310))).map Grid.toRows)
private def box8145_9_gram33_run0 : Option (Grid 12) := box8145_9_gram33_run0Rows.map Grid.ofRows
private theorem box8145_9_gram33_run0_eq : (box8145_9_gram29_right.bind (run row8145Orientation.signs 32 0x742072a9a79872a597a37043a3924382754182417241703121303210938782a686a574652184865471a3a3928342854175418241932171302130321070a9938782a686a5218486548192a362a062a152a052834250429051605140518541634182417031713021304310321070a9a387a1842184635490548192a062a05283425042829190516051405121305310321082a9a4b874b882a6b4657564865492548254915421545042405193414310)) = box8145_9_gram33_run0 := by decide +kernel

private def box8145_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram33_run0.bind (run row8145Orientation.signs 32 0x742072a9a79872a597a37043a3924382754182417241703121303210938782a686a574652184865471a3a3928342854175418241932171302130321070a9938782a686a5218486548192a362a062a152a052834250429051605140518541634182417031713021304310321070a9))).map Grid.toRows)
private def box8145_9_gram33_run32 : Option (Grid 12) := box8145_9_gram33_run32Rows.map Grid.ofRows
private theorem box8145_9_gram33_run32_eq : (box8145_9_gram33_run0.bind (run row8145Orientation.signs 32 0x742072a9a79872a597a37043a3924382754182417241703121303210938782a686a574652184865471a3a3928342854175418241932171302130321070a9938782a686a5218486548192a362a062a152a052834250429051605140518541634182417031713021304310321070a9)) = box8145_9_gram33_run32 := by decide +kernel

private def box8145_9_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram33_run32.bind (run row8145Orientation.signs 23 0x742072a9a79872a597a37043a3924382754182417241703121303210938782a686a574652184865471a3a3928342))).map Grid.toRows)
private def box8145_9_gram33_run64 : Option (Grid 12) := box8145_9_gram33_run64Rows.map Grid.ofRows
private theorem box8145_9_gram33_run64_eq : (box8145_9_gram33_run32.bind (run row8145Orientation.signs 23 0x742072a9a79872a597a37043a3924382754182417241703121303210938782a686a574652184865471a3a3928342)) = box8145_9_gram33_run64 := by decide +kernel

private theorem box8145_9_gram33_run : box8145_9_gram29_right.bind (run row8145Orientation.signs 87 0x742072a9a79872a597a37043a3924382754182417241703121303210938782a686a574652184865471a3a3928342854175418241932171302130321070a9938782a686a5218486548192a362a062a152a052834250429051605140518541634182417031713021304310321070a9a387a1842184635490548192a062a05283425042829190516051405121305310321082a9a4b874b882a6b4657564865492548254915421545042405193414310) = box8145_9_gram33_run64 :=
  run_from_eq row8145Orientation.signs 32 55 0x742072a9a79872a597a37043a3924382754182417241703121303210938782a686a574652184865471a3a3928342854175418241932171302130321070a9938782a686a5218486548192a362a062a152a052834250429051605140518541634182417031713021304310321070a9a387a1842184635490548192a062a05283425042829190516051405121305310321082a9a4b874b882a6b4657564865492548254915421545042405193414310 box8145_9_gram33_run0_eq (run_from_eq row8145Orientation.signs 32 23 0x742072a9a79872a597a37043a3924382754182417241703121303210938782a686a574652184865471a3a3928342854175418241932171302130321070a9938782a686a5218486548192a362a062a152a052834250429051605140518541634182417031713021304310321070a9 box8145_9_gram33_run32_eq (box8145_9_gram33_run64_eq))

def box8145_9_gram33 : Tree 12 := .close 87 0x742072a9a79872a597a37043a3924382754182417241703121303210938782a686a574652184865471a3a3928342854175418241932171302130321070a9938782a686a5218486548192a362a062a152a052834250429051605140518541634182417031713021304310321070a9a387a1842184635490548192a062a05283425042829190516051405121305310321082a9a4b874b882a6b4657564865492548254915421545042405193414310
private theorem box8145_9_gram33_checked : box8145_9_gram33.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box8145_9_gram33_run (by decide +kernel)

def box8145_9_gram29 : Tree 12 := .split 15 0x504240512130321050424051504240515042405150424051216550424051 4 5 (46338011280154) box8145_9_gram30 box8145_9_gram33
private theorem box8145_9_gram29_checked : box8145_9_gram29.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box8145_9_gram29_run box8145_9_gram29_left_eq box8145_9_gram29_right_eq box8145_9_gram30_checked box8145_9_gram33_checked

private def box8145_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram28_right.bind (run row8145Orientation.signs 5 0x50424051504240515041))).map Grid.toRows)
private def box8145_9_gram34_run0 : Option (Grid 12) := box8145_9_gram34_run0Rows.map Grid.ofRows
private theorem box8145_9_gram34_run0_eq : (box8145_9_gram28_right.bind (run row8145Orientation.signs 5 0x50424051504240515041)) = box8145_9_gram34_run0 := by decide +kernel

private theorem box8145_9_gram34_run : box8145_9_gram28_right.bind (run row8145Orientation.signs 5 0x50424051504240515041) = box8145_9_gram34_run0 :=
  box8145_9_gram34_run0_eq

private def box8145_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram34_run0 0 0 4 5 (46338011280154) false).map Grid.toRows)
private def box8145_9_gram34_left : Option (Grid 12) := box8145_9_gram34_leftRows.map Grid.ofRows
private theorem box8145_9_gram34_left_eq : splitChild? row8145Orientation.signs box8145_9_gram34_run0 0 0 4 5 (46338011280154) false = box8145_9_gram34_left := by decide +kernel

private def box8145_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram34_run0 0 0 4 5 (46338011280154) true).map Grid.toRows)
private def box8145_9_gram34_right : Option (Grid 12) := box8145_9_gram34_rightRows.map Grid.ofRows
private theorem box8145_9_gram34_right_eq : splitChild? row8145Orientation.signs box8145_9_gram34_run0 0 0 4 5 (46338011280154) true = box8145_9_gram34_right := by decide +kernel

private def box8145_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram34_left.bind (run row8145Orientation.signs 3 0x541040525041))).map Grid.toRows)
private def box8145_9_gram35_run0 : Option (Grid 12) := box8145_9_gram35_run0Rows.map Grid.ofRows
private theorem box8145_9_gram35_run0_eq : (box8145_9_gram34_left.bind (run row8145Orientation.signs 3 0x541040525041)) = box8145_9_gram35_run0 := by decide +kernel

private theorem box8145_9_gram35_run : box8145_9_gram34_left.bind (run row8145Orientation.signs 3 0x541040525041) = box8145_9_gram35_run0 :=
  box8145_9_gram35_run0_eq

def box8145_9_gram35 : Tree 12 := .close 3 0x541040525041
private theorem box8145_9_gram35_checked : box8145_9_gram35.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box8145_9_gram35_run (by decide +kernel)

private def box8145_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram34_right.bind (run row8145Orientation.signs 14 0x704174307130431070a99054a0525042905140515041915450424051))).map Grid.toRows)
private def box8145_9_gram36_run0 : Option (Grid 12) := box8145_9_gram36_run0Rows.map Grid.ofRows
private theorem box8145_9_gram36_run0_eq : (box8145_9_gram34_right.bind (run row8145Orientation.signs 14 0x704174307130431070a99054a0525042905140515041915450424051)) = box8145_9_gram36_run0 := by decide +kernel

private theorem box8145_9_gram36_run : box8145_9_gram34_right.bind (run row8145Orientation.signs 14 0x704174307130431070a99054a0525042905140515041915450424051) = box8145_9_gram36_run0 :=
  box8145_9_gram36_run0_eq

def box8145_9_gram36 : Tree 12 := .close 14 0x704174307130431070a99054a0525042905140515041915450424051
private theorem box8145_9_gram36_checked : box8145_9_gram36.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box8145_9_gram36_run (by decide +kernel)

def box8145_9_gram34 : Tree 12 := .split 5 0x50424051504240515041 4 5 (46338011280154) box8145_9_gram35 box8145_9_gram36
private theorem box8145_9_gram34_checked : box8145_9_gram34.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box8145_9_gram34_run box8145_9_gram34_left_eq box8145_9_gram34_right_eq box8145_9_gram35_checked box8145_9_gram36_checked

def box8145_9_gram28 : Tree 12 := .split 1 0xa265 1 5 (99162175445331) box8145_9_gram29 box8145_9_gram34
private theorem box8145_9_gram28_checked : box8145_9_gram28.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box8145_9_gram28_run box8145_9_gram28_left_eq box8145_9_gram28_right_eq box8145_9_gram29_checked box8145_9_gram34_checked

def box8145_9_gram26 : Tree 12 := .split 0 0x0 5 6 (66539608136632) box8145_9_gram27 box8145_9_gram28
private theorem box8145_9_gram26_checked : box8145_9_gram26.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box8145_9_gram26_run box8145_9_gram26_left_eq box8145_9_gram26_right_eq box8145_9_gram27_checked box8145_9_gram28_checked

private def box8145_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram25_right.bind (run row8145Orientation.signs 3 0x9254a4525042))).map Grid.toRows)
private def box8145_9_gram37_run0 : Option (Grid 12) := box8145_9_gram37_run0Rows.map Grid.ofRows
private theorem box8145_9_gram37_run0_eq : (box8145_9_gram25_right.bind (run row8145Orientation.signs 3 0x9254a4525042)) = box8145_9_gram37_run0 := by decide +kernel

private theorem box8145_9_gram37_run : box8145_9_gram25_right.bind (run row8145Orientation.signs 3 0x9254a4525042) = box8145_9_gram37_run0 :=
  box8145_9_gram37_run0_eq

private def box8145_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram37_run0 0 0 5 6 (66539608136632) false).map Grid.toRows)
private def box8145_9_gram37_left : Option (Grid 12) := box8145_9_gram37_leftRows.map Grid.ofRows
private theorem box8145_9_gram37_left_eq : splitChild? row8145Orientation.signs box8145_9_gram37_run0 0 0 5 6 (66539608136632) false = box8145_9_gram37_left := by decide +kernel

private def box8145_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram37_run0 0 0 5 6 (66539608136632) true).map Grid.toRows)
private def box8145_9_gram37_right : Option (Grid 12) := box8145_9_gram37_rightRows.map Grid.ofRows
private theorem box8145_9_gram37_right_eq : splitChild? row8145Orientation.signs box8145_9_gram37_run0 0 0 5 6 (66539608136632) true = box8145_9_gram37_right := by decide +kernel

private def box8145_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram37_left.bind (run row8145Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box8145_9_gram38_run0 : Option (Grid 12) := box8145_9_gram38_run0Rows.map Grid.ofRows
private theorem box8145_9_gram38_run0_eq : (box8145_9_gram37_left.bind (run row8145Orientation.signs 2 0xa652a265)) = box8145_9_gram38_run0 := by decide +kernel

private theorem box8145_9_gram38_run : box8145_9_gram37_left.bind (run row8145Orientation.signs 2 0xa652a265) = box8145_9_gram38_run0 :=
  box8145_9_gram38_run0_eq

def box8145_9_gram38 : Tree 12 := .close 2 0xa652a265
private theorem box8145_9_gram38_checked : box8145_9_gram38.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box8145_9_gram38_run (by decide +kernel)

private def box8145_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram37_right.bind (run row8145Orientation.signs 9 0x82a686b9a4b874b8b465a265756496548654))).map Grid.toRows)
private def box8145_9_gram39_run0 : Option (Grid 12) := box8145_9_gram39_run0Rows.map Grid.ofRows
private theorem box8145_9_gram39_run0_eq : (box8145_9_gram37_right.bind (run row8145Orientation.signs 9 0x82a686b9a4b874b8b465a265756496548654)) = box8145_9_gram39_run0 := by decide +kernel

private theorem box8145_9_gram39_run : box8145_9_gram37_right.bind (run row8145Orientation.signs 9 0x82a686b9a4b874b8b465a265756496548654) = box8145_9_gram39_run0 :=
  box8145_9_gram39_run0_eq

private def box8145_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram39_run0 0 0 1 5 (99162175445331) false).map Grid.toRows)
private def box8145_9_gram39_left : Option (Grid 12) := box8145_9_gram39_leftRows.map Grid.ofRows
private theorem box8145_9_gram39_left_eq : splitChild? row8145Orientation.signs box8145_9_gram39_run0 0 0 1 5 (99162175445331) false = box8145_9_gram39_left := by decide +kernel

private def box8145_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram39_run0 0 0 1 5 (99162175445331) true).map Grid.toRows)
private def box8145_9_gram39_right : Option (Grid 12) := box8145_9_gram39_rightRows.map Grid.ofRows
private theorem box8145_9_gram39_right_eq : splitChild? row8145Orientation.signs box8145_9_gram39_run0 0 0 1 5 (99162175445331) true = box8145_9_gram39_right := by decide +kernel

private def box8145_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram39_left.bind (run row8145Orientation.signs 32 0x72a972a57465754171a3a392a152925171302130321070a993872184a0528342914290518241a031432150212130321082a92184a392a1529142a032925182412130321082a993872184834291429251824143212130321082a921849142a3519251824153212130321082a92184a1529142925182412130321082a9218491429251824170312130321071a9a387a18421848342914293418241432121304310321081a6a184218440212130321081a6a184218481929142829121303210a16521659154a1525310))).map Grid.toRows)
private def box8145_9_gram40_run0 : Option (Grid 12) := box8145_9_gram40_run0Rows.map Grid.ofRows
private theorem box8145_9_gram40_run0_eq : (box8145_9_gram39_left.bind (run row8145Orientation.signs 32 0x72a972a57465754171a3a392a152925171302130321070a993872184a0528342914290518241a031432150212130321082a92184a392a1529142a032925182412130321082a993872184834291429251824143212130321082a921849142a3519251824153212130321082a92184a1529142925182412130321082a9218491429251824170312130321071a9a387a18421848342914293418241432121304310321081a6a184218440212130321081a6a184218481929142829121303210a16521659154a1525310)) = box8145_9_gram40_run0 := by decide +kernel

private def box8145_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram40_run0.bind (run row8145Orientation.signs 32 0x72a972a57465754171a3a392a152925171302130321070a993872184a0528342914290518241a031432150212130321082a92184a392a1529142a032925182412130321082a993872184834291429251824143212130321082a921849142a3519251824153212130321082a92184a1529142925182412130321082a9218491429251824170312130))).map Grid.toRows)
private def box8145_9_gram40_run32 : Option (Grid 12) := box8145_9_gram40_run32Rows.map Grid.ofRows
private theorem box8145_9_gram40_run32_eq : (box8145_9_gram40_run0.bind (run row8145Orientation.signs 32 0x72a972a57465754171a3a392a152925171302130321070a993872184a0528342914290518241a031432150212130321082a92184a392a1529142a032925182412130321082a993872184834291429251824143212130321082a921849142a3519251824153212130321082a92184a1529142925182412130321082a9218491429251824170312130)) = box8145_9_gram40_run32 := by decide +kernel

private def box8145_9_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram40_run32.bind (run row8145Orientation.signs 32 0x72a972a57465754171a3a392a152925171302130321070a993872184a0528342914290518241a031432150212130321082a92184a392a1529142a032925182412130321082a99387))).map Grid.toRows)
private def box8145_9_gram40_run64 : Option (Grid 12) := box8145_9_gram40_run64Rows.map Grid.ofRows
private theorem box8145_9_gram40_run64_eq : (box8145_9_gram40_run32.bind (run row8145Orientation.signs 32 0x72a972a57465754171a3a392a152925171302130321070a993872184a0528342914290518241a031432150212130321082a92184a392a1529142a032925182412130321082a99387)) = box8145_9_gram40_run64 := by decide +kernel

private def box8145_9_gram40_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram40_run64.bind (run row8145Orientation.signs 4 0x72a972a574657541))).map Grid.toRows)
private def box8145_9_gram40_run96 : Option (Grid 12) := box8145_9_gram40_run96Rows.map Grid.ofRows
private theorem box8145_9_gram40_run96_eq : (box8145_9_gram40_run64.bind (run row8145Orientation.signs 4 0x72a972a574657541)) = box8145_9_gram40_run96 := by decide +kernel

private theorem box8145_9_gram40_run : box8145_9_gram39_left.bind (run row8145Orientation.signs 100 0x72a972a57465754171a3a392a152925171302130321070a993872184a0528342914290518241a031432150212130321082a92184a392a1529142a032925182412130321082a993872184834291429251824143212130321082a921849142a3519251824153212130321082a92184a1529142925182412130321082a9218491429251824170312130321071a9a387a18421848342914293418241432121304310321081a6a184218440212130321081a6a184218481929142829121303210a16521659154a1525310) = box8145_9_gram40_run96 :=
  run_from_eq row8145Orientation.signs 32 68 0x72a972a57465754171a3a392a152925171302130321070a993872184a0528342914290518241a031432150212130321082a92184a392a1529142a032925182412130321082a993872184834291429251824143212130321082a921849142a3519251824153212130321082a92184a1529142925182412130321082a9218491429251824170312130321071a9a387a18421848342914293418241432121304310321081a6a184218440212130321081a6a184218481929142829121303210a16521659154a1525310 box8145_9_gram40_run0_eq (run_from_eq row8145Orientation.signs 32 36 0x72a972a57465754171a3a392a152925171302130321070a993872184a0528342914290518241a031432150212130321082a92184a392a1529142a032925182412130321082a993872184834291429251824143212130321082a921849142a3519251824153212130321082a92184a1529142925182412130321082a9218491429251824170312130 box8145_9_gram40_run32_eq (run_from_eq row8145Orientation.signs 32 4 0x72a972a57465754171a3a392a152925171302130321070a993872184a0528342914290518241a031432150212130321082a92184a392a1529142a032925182412130321082a99387 box8145_9_gram40_run64_eq (box8145_9_gram40_run96_eq)))

private def box8145_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram40_run96 0 0 4 5 (92379220116636) false).map Grid.toRows)
private def box8145_9_gram40_left : Option (Grid 12) := box8145_9_gram40_leftRows.map Grid.ofRows
private theorem box8145_9_gram40_left_eq : splitChild? row8145Orientation.signs box8145_9_gram40_run96 0 0 4 5 (92379220116636) false = box8145_9_gram40_left := by decide +kernel

private def box8145_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram40_run96 0 0 4 5 (92379220116636) true).map Grid.toRows)
private def box8145_9_gram40_right : Option (Grid 12) := box8145_9_gram40_rightRows.map Grid.ofRows
private theorem box8145_9_gram40_right_eq : splitChild? row8145Orientation.signs box8145_9_gram40_run96 0 0 4 5 (92379220116636) true = box8145_9_gram40_right := by decide +kernel

private def box8145_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram40_left.bind (run row8145Orientation.signs 2 0x74327241))).map Grid.toRows)
private def box8145_9_gram41_run0 : Option (Grid 12) := box8145_9_gram41_run0Rows.map Grid.ofRows
private theorem box8145_9_gram41_run0_eq : (box8145_9_gram40_left.bind (run row8145Orientation.signs 2 0x74327241)) = box8145_9_gram41_run0 := by decide +kernel

private theorem box8145_9_gram41_run : box8145_9_gram40_left.bind (run row8145Orientation.signs 2 0x74327241) = box8145_9_gram41_run0 :=
  box8145_9_gram41_run0_eq

def box8145_9_gram41 : Tree 12 := .close 2 0x74327241
private theorem box8145_9_gram41_checked : box8145_9_gram41.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box8145_9_gram41_run (by decide +kernel)

private def box8145_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram40_right.bind (run row8145Orientation.signs 2 0x74327241))).map Grid.toRows)
private def box8145_9_gram42_run0 : Option (Grid 12) := box8145_9_gram42_run0Rows.map Grid.ofRows
private theorem box8145_9_gram42_run0_eq : (box8145_9_gram40_right.bind (run row8145Orientation.signs 2 0x74327241)) = box8145_9_gram42_run0 := by decide +kernel

private theorem box8145_9_gram42_run : box8145_9_gram40_right.bind (run row8145Orientation.signs 2 0x74327241) = box8145_9_gram42_run0 :=
  box8145_9_gram42_run0_eq

def box8145_9_gram42 : Tree 12 := .close 2 0x74327241
private theorem box8145_9_gram42_checked : box8145_9_gram42.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box8145_9_gram42_run (by decide +kernel)

def box8145_9_gram40 : Tree 12 := .split 100 0x72a972a57465754171a3a392a152925171302130321070a993872184a0528342914290518241a031432150212130321082a92184a392a1529142a032925182412130321082a993872184834291429251824143212130321082a921849142a3519251824153212130321082a92184a1529142925182412130321082a9218491429251824170312130321071a9a387a18421848342914293418241432121304310321081a6a184218440212130321081a6a184218481929142829121303210a16521659154a1525310 4 5 (92379220116636) box8145_9_gram41 box8145_9_gram42
private theorem box8145_9_gram40_checked : box8145_9_gram40.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram39_left = true :=
  Tree.checkToFrom_split_eq box8145_9_gram40_run box8145_9_gram40_left_eq box8145_9_gram40_right_eq box8145_9_gram41_checked box8145_9_gram42_checked

private def box8145_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram39_right.bind (run row8145Orientation.signs 13 0x21303210216521a6a165a184a1928192214043109154a1524051))).map Grid.toRows)
private def box8145_9_gram43_run0 : Option (Grid 12) := box8145_9_gram43_run0Rows.map Grid.ofRows
private theorem box8145_9_gram43_run0_eq : (box8145_9_gram39_right.bind (run row8145Orientation.signs 13 0x21303210216521a6a165a184a1928192214043109154a1524051)) = box8145_9_gram43_run0 := by decide +kernel

private theorem box8145_9_gram43_run : box8145_9_gram39_right.bind (run row8145Orientation.signs 13 0x21303210216521a6a165a184a1928192214043109154a1524051) = box8145_9_gram43_run0 :=
  box8145_9_gram43_run0_eq

private def box8145_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram43_run0 0 0 4 5 (92379220116636) false).map Grid.toRows)
private def box8145_9_gram43_left : Option (Grid 12) := box8145_9_gram43_leftRows.map Grid.ofRows
private theorem box8145_9_gram43_left_eq : splitChild? row8145Orientation.signs box8145_9_gram43_run0 0 0 4 5 (92379220116636) false = box8145_9_gram43_left := by decide +kernel

private def box8145_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram43_run0 0 0 4 5 (92379220116636) true).map Grid.toRows)
private def box8145_9_gram43_right : Option (Grid 12) := box8145_9_gram43_rightRows.map Grid.ofRows
private theorem box8145_9_gram43_right_eq : splitChild? row8145Orientation.signs box8145_9_gram43_run0 0 0 4 5 (92379220116636) true = box8145_9_gram43_right := by decide +kernel

private def box8145_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram43_left.bind (run row8145Orientation.signs 32 0x4073704343828241703171302130321070a921849054a0528342504290514051824143212130321082a62184819250428291405186b982a9965486549254915450424051504121303210))).map Grid.toRows)
private def box8145_9_gram44_run0 : Option (Grid 12) := box8145_9_gram44_run0Rows.map Grid.ofRows
private theorem box8145_9_gram44_run0_eq : (box8145_9_gram43_left.bind (run row8145Orientation.signs 32 0x4073704343828241703171302130321070a921849054a0528342504290514051824143212130321082a62184819250428291405186b982a9965486549254915450424051504121303210)) = box8145_9_gram44_run0 := by decide +kernel

private def box8145_9_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram44_run0.bind (run row8145Orientation.signs 5 0x40737043438282417031))).map Grid.toRows)
private def box8145_9_gram44_run32 : Option (Grid 12) := box8145_9_gram44_run32Rows.map Grid.ofRows
private theorem box8145_9_gram44_run32_eq : (box8145_9_gram44_run0.bind (run row8145Orientation.signs 5 0x40737043438282417031)) = box8145_9_gram44_run32 := by decide +kernel

private theorem box8145_9_gram44_run : box8145_9_gram43_left.bind (run row8145Orientation.signs 37 0x4073704343828241703171302130321070a921849054a0528342504290514051824143212130321082a62184819250428291405186b982a9965486549254915450424051504121303210) = box8145_9_gram44_run32 :=
  run_from_eq row8145Orientation.signs 32 5 0x4073704343828241703171302130321070a921849054a0528342504290514051824143212130321082a62184819250428291405186b982a9965486549254915450424051504121303210 box8145_9_gram44_run0_eq (box8145_9_gram44_run32_eq)

def box8145_9_gram44 : Tree 12 := .close 37 0x4073704343828241703171302130321070a921849054a0528342504290514051824143212130321082a62184819250428291405186b982a9965486549254915450424051504121303210
private theorem box8145_9_gram44_checked : box8145_9_gram44.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram43_left = true :=
  Tree.checkToFrom_close_eq box8145_9_gram44_run (by decide +kernel)

private def box8145_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram43_right.bind (run row8145Orientation.signs 27 0x20737243704343828342829143212130321072a9a9b897b874b882a621a672a5b465a184b86475648654925491548192a45261528241))).map Grid.toRows)
private def box8145_9_gram45_run0 : Option (Grid 12) := box8145_9_gram45_run0Rows.map Grid.ofRows
private theorem box8145_9_gram45_run0_eq : (box8145_9_gram43_right.bind (run row8145Orientation.signs 27 0x20737243704343828342829143212130321072a9a9b897b874b882a621a672a5b465a184b86475648654925491548192a45261528241)) = box8145_9_gram45_run0 := by decide +kernel

private theorem box8145_9_gram45_run : box8145_9_gram43_right.bind (run row8145Orientation.signs 27 0x20737243704343828342829143212130321072a9a9b897b874b882a621a672a5b465a184b86475648654925491548192a45261528241) = box8145_9_gram45_run0 :=
  box8145_9_gram45_run0_eq

def box8145_9_gram45 : Tree 12 := .close 27 0x20737243704343828342829143212130321072a9a9b897b874b882a621a672a5b465a184b86475648654925491548192a45261528241
private theorem box8145_9_gram45_checked : box8145_9_gram45.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box8145_9_gram45_run (by decide +kernel)

def box8145_9_gram43 : Tree 12 := .split 13 0x21303210216521a6a165a184a1928192214043109154a1524051 4 5 (92379220116636) box8145_9_gram44 box8145_9_gram45
private theorem box8145_9_gram43_checked : box8145_9_gram43.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram39_right = true :=
  Tree.checkToFrom_split_eq box8145_9_gram43_run box8145_9_gram43_left_eq box8145_9_gram43_right_eq box8145_9_gram44_checked box8145_9_gram45_checked

def box8145_9_gram39 : Tree 12 := .split 9 0x82a686b9a4b874b8b465a265756496548654 1 5 (99162175445331) box8145_9_gram40 box8145_9_gram43
private theorem box8145_9_gram39_checked : box8145_9_gram39.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram37_right = true :=
  Tree.checkToFrom_split_eq box8145_9_gram39_run box8145_9_gram39_left_eq box8145_9_gram39_right_eq box8145_9_gram40_checked box8145_9_gram43_checked

def box8145_9_gram37 : Tree 12 := .split 3 0x9254a4525042 5 6 (66539608136632) box8145_9_gram38 box8145_9_gram39
private theorem box8145_9_gram37_checked : box8145_9_gram37.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box8145_9_gram37_run box8145_9_gram37_left_eq box8145_9_gram37_right_eq box8145_9_gram38_checked box8145_9_gram39_checked

def box8145_9_gram25 : Tree 12 := .split 0 0x0 4 5 (69358615698395) box8145_9_gram26 box8145_9_gram37
private theorem box8145_9_gram25_checked : box8145_9_gram25.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box8145_9_gram25_run box8145_9_gram25_left_eq box8145_9_gram25_right_eq box8145_9_gram26_checked box8145_9_gram37_checked

private def box8145_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram24_right.bind (run row8145Orientation.signs 1 0x5041))).map Grid.toRows)
private def box8145_9_gram46_run0 : Option (Grid 12) := box8145_9_gram46_run0Rows.map Grid.ofRows
private theorem box8145_9_gram46_run0_eq : (box8145_9_gram24_right.bind (run row8145Orientation.signs 1 0x5041)) = box8145_9_gram46_run0 := by decide +kernel

private theorem box8145_9_gram46_run : box8145_9_gram24_right.bind (run row8145Orientation.signs 1 0x5041) = box8145_9_gram46_run0 :=
  box8145_9_gram46_run0_eq

private def box8145_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram46_run0 0 0 4 5 (69358615698395) false).map Grid.toRows)
private def box8145_9_gram46_left : Option (Grid 12) := box8145_9_gram46_leftRows.map Grid.ofRows
private theorem box8145_9_gram46_left_eq : splitChild? row8145Orientation.signs box8145_9_gram46_run0 0 0 4 5 (69358615698395) false = box8145_9_gram46_left := by decide +kernel

private def box8145_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram46_run0 0 0 4 5 (69358615698395) true).map Grid.toRows)
private def box8145_9_gram46_right : Option (Grid 12) := box8145_9_gram46_rightRows.map Grid.ofRows
private theorem box8145_9_gram46_right_eq : splitChild? row8145Orientation.signs box8145_9_gram46_run0 0 0 4 5 (69358615698395) true = box8145_9_gram46_right := by decide +kernel

private def box8145_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram46_left.bind (run row8145Orientation.signs 3 0x405250414021))).map Grid.toRows)
private def box8145_9_gram47_run0 : Option (Grid 12) := box8145_9_gram47_run0Rows.map Grid.ofRows
private theorem box8145_9_gram47_run0_eq : (box8145_9_gram46_left.bind (run row8145Orientation.signs 3 0x405250414021)) = box8145_9_gram47_run0 := by decide +kernel

private theorem box8145_9_gram47_run : box8145_9_gram46_left.bind (run row8145Orientation.signs 3 0x405250414021) = box8145_9_gram47_run0 :=
  box8145_9_gram47_run0_eq

private def box8145_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram47_run0 0 0 5 6 (66539608136632) false).map Grid.toRows)
private def box8145_9_gram47_left : Option (Grid 12) := box8145_9_gram47_leftRows.map Grid.ofRows
private theorem box8145_9_gram47_left_eq : splitChild? row8145Orientation.signs box8145_9_gram47_run0 0 0 5 6 (66539608136632) false = box8145_9_gram47_left := by decide +kernel

private def box8145_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram47_run0 0 0 5 6 (66539608136632) true).map Grid.toRows)
private def box8145_9_gram47_right : Option (Grid 12) := box8145_9_gram47_rightRows.map Grid.ofRows
private theorem box8145_9_gram47_right_eq : splitChild? row8145Orientation.signs box8145_9_gram47_run0 0 0 5 6 (66539608136632) true = box8145_9_gram47_right := by decide +kernel

private def box8145_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram47_left.bind (run row8145Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box8145_9_gram48_run0 : Option (Grid 12) := box8145_9_gram48_run0Rows.map Grid.ofRows
private theorem box8145_9_gram48_run0_eq : (box8145_9_gram47_left.bind (run row8145Orientation.signs 2 0xa652a265)) = box8145_9_gram48_run0 := by decide +kernel

private theorem box8145_9_gram48_run : box8145_9_gram47_left.bind (run row8145Orientation.signs 2 0xa652a265) = box8145_9_gram48_run0 :=
  box8145_9_gram48_run0_eq

def box8145_9_gram48 : Tree 12 := .close 2 0xa652a265
private theorem box8145_9_gram48_checked : box8145_9_gram48.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box8145_9_gram48_run (by decide +kernel)

private theorem box8145_9_gram49_run : box8145_9_gram47_right.bind (run row8145Orientation.signs 0 0x0) = box8145_9_gram47_right :=
  run_from_zero row8145Orientation.signs 0 box8145_9_gram47_right

private def box8145_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram47_right 0 0 1 5 (171375553287004) false).map Grid.toRows)
private def box8145_9_gram49_left : Option (Grid 12) := box8145_9_gram49_leftRows.map Grid.ofRows
private theorem box8145_9_gram49_left_eq : splitChild? row8145Orientation.signs box8145_9_gram47_right 0 0 1 5 (171375553287004) false = box8145_9_gram49_left := by decide +kernel

private def box8145_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram47_right 0 0 1 5 (171375553287004) true).map Grid.toRows)
private def box8145_9_gram49_right : Option (Grid 12) := box8145_9_gram49_rightRows.map Grid.ofRows
private theorem box8145_9_gram49_right_eq : splitChild? row8145Orientation.signs box8145_9_gram47_right 0 0 1 5 (171375553287004) true = box8145_9_gram49_right := by decide +kernel

private def box8145_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram49_left.bind (run row8145Orientation.signs 5 0x54104052504240515041))).map Grid.toRows)
private def box8145_9_gram50_run0 : Option (Grid 12) := box8145_9_gram50_run0Rows.map Grid.ofRows
private theorem box8145_9_gram50_run0_eq : (box8145_9_gram49_left.bind (run row8145Orientation.signs 5 0x54104052504240515041)) = box8145_9_gram50_run0 := by decide +kernel

private theorem box8145_9_gram50_run : box8145_9_gram49_left.bind (run row8145Orientation.signs 5 0x54104052504240515041) = box8145_9_gram50_run0 :=
  box8145_9_gram50_run0_eq

def box8145_9_gram50 : Tree 12 := .close 5 0x54104052504240515041
private theorem box8145_9_gram50_checked : box8145_9_gram50.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram49_left = true :=
  Tree.checkToFrom_close_eq box8145_9_gram50_run (by decide +kernel)

private def box8145_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram49_right.bind (run row8145Orientation.signs 5 0x42102154405250415410))).map Grid.toRows)
private def box8145_9_gram51_run0 : Option (Grid 12) := box8145_9_gram51_run0Rows.map Grid.ofRows
private theorem box8145_9_gram51_run0_eq : (box8145_9_gram49_right.bind (run row8145Orientation.signs 5 0x42102154405250415410)) = box8145_9_gram51_run0 := by decide +kernel

private theorem box8145_9_gram51_run : box8145_9_gram49_right.bind (run row8145Orientation.signs 5 0x42102154405250415410) = box8145_9_gram51_run0 :=
  box8145_9_gram51_run0_eq

def box8145_9_gram51 : Tree 12 := .close 5 0x42102154405250415410
private theorem box8145_9_gram51_checked : box8145_9_gram51.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box8145_9_gram51_run (by decide +kernel)

def box8145_9_gram49 : Tree 12 := .split 0 0x0 1 5 (171375553287004) box8145_9_gram50 box8145_9_gram51
private theorem box8145_9_gram49_checked : box8145_9_gram49.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram47_right = true :=
  Tree.checkToFrom_split_eq box8145_9_gram49_run box8145_9_gram49_left_eq box8145_9_gram49_right_eq box8145_9_gram50_checked box8145_9_gram51_checked

def box8145_9_gram47 : Tree 12 := .split 3 0x405250414021 5 6 (66539608136632) box8145_9_gram48 box8145_9_gram49
private theorem box8145_9_gram47_checked : box8145_9_gram47.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box8145_9_gram47_run box8145_9_gram47_left_eq box8145_9_gram47_right_eq box8145_9_gram48_checked box8145_9_gram49_checked

private def box8145_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram46_right.bind (run row8145Orientation.signs 1 0x8254))).map Grid.toRows)
private def box8145_9_gram52_run0 : Option (Grid 12) := box8145_9_gram52_run0Rows.map Grid.ofRows
private theorem box8145_9_gram52_run0_eq : (box8145_9_gram46_right.bind (run row8145Orientation.signs 1 0x8254)) = box8145_9_gram52_run0 := by decide +kernel

private theorem box8145_9_gram52_run : box8145_9_gram46_right.bind (run row8145Orientation.signs 1 0x8254) = box8145_9_gram52_run0 :=
  box8145_9_gram52_run0_eq

private def box8145_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram52_run0 0 0 5 6 (66539608136632) false).map Grid.toRows)
private def box8145_9_gram52_left : Option (Grid 12) := box8145_9_gram52_leftRows.map Grid.ofRows
private theorem box8145_9_gram52_left_eq : splitChild? row8145Orientation.signs box8145_9_gram52_run0 0 0 5 6 (66539608136632) false = box8145_9_gram52_left := by decide +kernel

private def box8145_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram52_run0 0 0 5 6 (66539608136632) true).map Grid.toRows)
private def box8145_9_gram52_right : Option (Grid 12) := box8145_9_gram52_rightRows.map Grid.ofRows
private theorem box8145_9_gram52_right_eq : splitChild? row8145Orientation.signs box8145_9_gram52_run0 0 0 5 6 (66539608136632) true = box8145_9_gram52_right := by decide +kernel

private def box8145_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram52_left.bind (run row8145Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box8145_9_gram53_run0 : Option (Grid 12) := box8145_9_gram53_run0Rows.map Grid.ofRows
private theorem box8145_9_gram53_run0_eq : (box8145_9_gram52_left.bind (run row8145Orientation.signs 2 0xa652a265)) = box8145_9_gram53_run0 := by decide +kernel

private theorem box8145_9_gram53_run : box8145_9_gram52_left.bind (run row8145Orientation.signs 2 0xa652a265) = box8145_9_gram53_run0 :=
  box8145_9_gram53_run0_eq

def box8145_9_gram53 : Tree 12 := .close 2 0xa652a265
private theorem box8145_9_gram53_checked : box8145_9_gram53.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box8145_9_gram53_run (by decide +kernel)

private def box8145_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram52_right.bind (run row8145Orientation.signs 6 0xa05274b882a6b465a2658654))).map Grid.toRows)
private def box8145_9_gram54_run0 : Option (Grid 12) := box8145_9_gram54_run0Rows.map Grid.ofRows
private theorem box8145_9_gram54_run0_eq : (box8145_9_gram52_right.bind (run row8145Orientation.signs 6 0xa05274b882a6b465a2658654)) = box8145_9_gram54_run0 := by decide +kernel

private theorem box8145_9_gram54_run : box8145_9_gram52_right.bind (run row8145Orientation.signs 6 0xa05274b882a6b465a2658654) = box8145_9_gram54_run0 :=
  box8145_9_gram54_run0_eq

private def box8145_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram54_run0 0 0 1 5 (171375553287004) false).map Grid.toRows)
private def box8145_9_gram54_left : Option (Grid 12) := box8145_9_gram54_leftRows.map Grid.ofRows
private theorem box8145_9_gram54_left_eq : splitChild? row8145Orientation.signs box8145_9_gram54_run0 0 0 1 5 (171375553287004) false = box8145_9_gram54_left := by decide +kernel

private def box8145_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram54_run0 0 0 1 5 (171375553287004) true).map Grid.toRows)
private def box8145_9_gram54_right : Option (Grid 12) := box8145_9_gram54_rightRows.map Grid.ofRows
private theorem box8145_9_gram54_right_eq : splitChild? row8145Orientation.signs box8145_9_gram54_run0 0 0 1 5 (171375553287004) true = box8145_9_gram54_right := by decide +kernel

private theorem box8145_9_gram55_run : box8145_9_gram54_left.bind (run row8145Orientation.signs 0 0x0) = box8145_9_gram54_left :=
  run_from_zero row8145Orientation.signs 0 box8145_9_gram54_left

private def box8145_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram54_left 0 0 4 5 (92379220116636) false).map Grid.toRows)
private def box8145_9_gram55_left : Option (Grid 12) := box8145_9_gram55_leftRows.map Grid.ofRows
private theorem box8145_9_gram55_left_eq : splitChild? row8145Orientation.signs box8145_9_gram54_left 0 0 4 5 (92379220116636) false = box8145_9_gram55_left := by decide +kernel

private def box8145_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram54_left 0 0 4 5 (92379220116636) true).map Grid.toRows)
private def box8145_9_gram55_right : Option (Grid 12) := box8145_9_gram55_rightRows.map Grid.ofRows
private theorem box8145_9_gram55_right_eq : splitChild? row8145Orientation.signs box8145_9_gram54_left 0 0 4 5 (92379220116636) true = box8145_9_gram55_right := by decide +kernel

private def box8145_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram55_left.bind (run row8145Orientation.signs 32 0x7043748243824372834243618241724172307130213063104310321070a99054819263526152a052504290514051213063205310321082a992549154215490526052504240515041))).map Grid.toRows)
private def box8145_9_gram56_run0 : Option (Grid 12) := box8145_9_gram56_run0Rows.map Grid.ofRows
private theorem box8145_9_gram56_run0_eq : (box8145_9_gram55_left.bind (run row8145Orientation.signs 32 0x7043748243824372834243618241724172307130213063104310321070a99054819263526152a052504290514051213063205310321082a992549154215490526052504240515041)) = box8145_9_gram56_run0 := by decide +kernel

private def box8145_9_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram56_run0.bind (run row8145Orientation.signs 4 0x7043748243824372))).map Grid.toRows)
private def box8145_9_gram56_run32 : Option (Grid 12) := box8145_9_gram56_run32Rows.map Grid.ofRows
private theorem box8145_9_gram56_run32_eq : (box8145_9_gram56_run0.bind (run row8145Orientation.signs 4 0x7043748243824372)) = box8145_9_gram56_run32 := by decide +kernel

private theorem box8145_9_gram56_run : box8145_9_gram55_left.bind (run row8145Orientation.signs 36 0x7043748243824372834243618241724172307130213063104310321070a99054819263526152a052504290514051213063205310321082a992549154215490526052504240515041) = box8145_9_gram56_run32 :=
  run_from_eq row8145Orientation.signs 32 4 0x7043748243824372834243618241724172307130213063104310321070a99054819263526152a052504290514051213063205310321082a992549154215490526052504240515041 box8145_9_gram56_run0_eq (box8145_9_gram56_run32_eq)

def box8145_9_gram56 : Tree 12 := .close 36 0x7043748243824372834243618241724172307130213063104310321070a99054819263526152a052504290514051213063205310321082a992549154215490526052504240515041
private theorem box8145_9_gram56_checked : box8145_9_gram56.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram55_left = true :=
  Tree.checkToFrom_close_eq box8145_9_gram56_run (by decide +kernel)

private def box8145_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram55_right.bind (run row8145Orientation.signs 32 0x74327241432171302130321072a997b874b842a621a670a4a1846184b864a1928192a1522130321086b9a4b874b872a52195b465b86475649654865492549154a4524051))).map Grid.toRows)
private def box8145_9_gram57_run0 : Option (Grid 12) := box8145_9_gram57_run0Rows.map Grid.ofRows
private theorem box8145_9_gram57_run0_eq : (box8145_9_gram55_right.bind (run row8145Orientation.signs 32 0x74327241432171302130321072a997b874b842a621a670a4a1846184b864a1928192a1522130321086b9a4b874b872a52195b465b86475649654865492549154a4524051)) = box8145_9_gram57_run0 := by decide +kernel

private def box8145_9_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram57_run0.bind (run row8145Orientation.signs 2 0x74327241))).map Grid.toRows)
private def box8145_9_gram57_run32 : Option (Grid 12) := box8145_9_gram57_run32Rows.map Grid.ofRows
private theorem box8145_9_gram57_run32_eq : (box8145_9_gram57_run0.bind (run row8145Orientation.signs 2 0x74327241)) = box8145_9_gram57_run32 := by decide +kernel

private theorem box8145_9_gram57_run : box8145_9_gram55_right.bind (run row8145Orientation.signs 34 0x74327241432171302130321072a997b874b842a621a670a4a1846184b864a1928192a1522130321086b9a4b874b872a52195b465b86475649654865492549154a4524051) = box8145_9_gram57_run32 :=
  run_from_eq row8145Orientation.signs 32 2 0x74327241432171302130321072a997b874b842a621a670a4a1846184b864a1928192a1522130321086b9a4b874b872a52195b465b86475649654865492549154a4524051 box8145_9_gram57_run0_eq (box8145_9_gram57_run32_eq)

def box8145_9_gram57 : Tree 12 := .close 34 0x74327241432171302130321072a997b874b842a621a670a4a1846184b864a1928192a1522130321086b9a4b874b872a52195b465b86475649654865492549154a4524051
private theorem box8145_9_gram57_checked : box8145_9_gram57.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram55_right = true :=
  Tree.checkToFrom_close_eq box8145_9_gram57_run (by decide +kernel)

def box8145_9_gram55 : Tree 12 := .split 0 0x0 4 5 (92379220116636) box8145_9_gram56 box8145_9_gram57
private theorem box8145_9_gram55_checked : box8145_9_gram55.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram54_left = true :=
  Tree.checkToFrom_split_eq box8145_9_gram55_run box8145_9_gram55_left_eq box8145_9_gram55_right_eq box8145_9_gram56_checked box8145_9_gram57_checked

private def box8145_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram54_right.bind (run row8145Orientation.signs 18 0x613063848342436163108376635263205310431032106052504121303210219540515041))).map Grid.toRows)
private def box8145_9_gram58_run0 : Option (Grid 12) := box8145_9_gram58_run0Rows.map Grid.ofRows
private theorem box8145_9_gram58_run0_eq : (box8145_9_gram54_right.bind (run row8145Orientation.signs 18 0x613063848342436163108376635263205310431032106052504121303210219540515041)) = box8145_9_gram58_run0 := by decide +kernel

private theorem box8145_9_gram58_run : box8145_9_gram54_right.bind (run row8145Orientation.signs 18 0x613063848342436163108376635263205310431032106052504121303210219540515041) = box8145_9_gram58_run0 :=
  box8145_9_gram58_run0_eq

def box8145_9_gram58 : Tree 12 := .close 18 0x613063848342436163108376635263205310431032106052504121303210219540515041
private theorem box8145_9_gram58_checked : box8145_9_gram58.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box8145_9_gram58_run (by decide +kernel)

def box8145_9_gram54 : Tree 12 := .split 6 0xa05274b882a6b465a2658654 1 5 (171375553287004) box8145_9_gram55 box8145_9_gram58
private theorem box8145_9_gram54_checked : box8145_9_gram54.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram52_right = true :=
  Tree.checkToFrom_split_eq box8145_9_gram54_run box8145_9_gram54_left_eq box8145_9_gram54_right_eq box8145_9_gram55_checked box8145_9_gram58_checked

def box8145_9_gram52 : Tree 12 := .split 1 0x8254 5 6 (66539608136632) box8145_9_gram53 box8145_9_gram54
private theorem box8145_9_gram52_checked : box8145_9_gram52.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram46_right = true :=
  Tree.checkToFrom_split_eq box8145_9_gram52_run box8145_9_gram52_left_eq box8145_9_gram52_right_eq box8145_9_gram53_checked box8145_9_gram54_checked

def box8145_9_gram46 : Tree 12 := .split 1 0x5041 4 5 (69358615698395) box8145_9_gram47 box8145_9_gram52
private theorem box8145_9_gram46_checked : box8145_9_gram46.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box8145_9_gram46_run box8145_9_gram46_left_eq box8145_9_gram46_right_eq box8145_9_gram47_checked box8145_9_gram52_checked

def box8145_9_gram24 : Tree 12 := .split 0 0x0 1 5 (135268864366168) box8145_9_gram25 box8145_9_gram46
private theorem box8145_9_gram24_checked : box8145_9_gram24.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box8145_9_gram24_run box8145_9_gram24_left_eq box8145_9_gram24_right_eq box8145_9_gram25_checked box8145_9_gram46_checked

private def box8145_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram23_right.bind (run row8145Orientation.signs 1 0x5062))).map Grid.toRows)
private def box8145_9_gram59_run0 : Option (Grid 12) := box8145_9_gram59_run0Rows.map Grid.ofRows
private theorem box8145_9_gram59_run0_eq : (box8145_9_gram23_right.bind (run row8145Orientation.signs 1 0x5062)) = box8145_9_gram59_run0 := by decide +kernel

private theorem box8145_9_gram59_run : box8145_9_gram23_right.bind (run row8145Orientation.signs 1 0x5062) = box8145_9_gram59_run0 :=
  box8145_9_gram59_run0_eq

private def box8145_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram59_run0 0 0 1 5 (135268864366168) false).map Grid.toRows)
private def box8145_9_gram59_left : Option (Grid 12) := box8145_9_gram59_leftRows.map Grid.ofRows
private theorem box8145_9_gram59_left_eq : splitChild? row8145Orientation.signs box8145_9_gram59_run0 0 0 1 5 (135268864366168) false = box8145_9_gram59_left := by decide +kernel

private def box8145_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram59_run0 0 0 1 5 (135268864366168) true).map Grid.toRows)
private def box8145_9_gram59_right : Option (Grid 12) := box8145_9_gram59_rightRows.map Grid.ofRows
private theorem box8145_9_gram59_right_eq : splitChild? row8145Orientation.signs box8145_9_gram59_run0 0 0 1 5 (135268864366168) true = box8145_9_gram59_right := by decide +kernel

private theorem box8145_9_gram60_run : box8145_9_gram59_left.bind (run row8145Orientation.signs 0 0x0) = box8145_9_gram59_left :=
  run_from_zero row8145Orientation.signs 0 box8145_9_gram59_left

private def box8145_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram59_left 0 0 4 5 (68968463026430) false).map Grid.toRows)
private def box8145_9_gram60_left : Option (Grid 12) := box8145_9_gram60_leftRows.map Grid.ofRows
private theorem box8145_9_gram60_left_eq : splitChild? row8145Orientation.signs box8145_9_gram59_left 0 0 4 5 (68968463026430) false = box8145_9_gram60_left := by decide +kernel

private def box8145_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram59_left 0 0 4 5 (68968463026430) true).map Grid.toRows)
private def box8145_9_gram60_right : Option (Grid 12) := box8145_9_gram60_rightRows.map Grid.ofRows
private theorem box8145_9_gram60_right_eq : splitChild? row8145Orientation.signs box8145_9_gram59_left 0 0 4 5 (68968463026430) true = box8145_9_gram60_right := by decide +kernel

private def box8145_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram60_left.bind (run row8145Orientation.signs 4 0x86b996b896548654))).map Grid.toRows)
private def box8145_9_gram61_run0 : Option (Grid 12) := box8145_9_gram61_run0Rows.map Grid.ofRows
private theorem box8145_9_gram61_run0_eq : (box8145_9_gram60_left.bind (run row8145Orientation.signs 4 0x86b996b896548654)) = box8145_9_gram61_run0 := by decide +kernel

private theorem box8145_9_gram61_run : box8145_9_gram60_left.bind (run row8145Orientation.signs 4 0x86b996b896548654) = box8145_9_gram61_run0 :=
  box8145_9_gram61_run0_eq

private def box8145_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram61_run0 0 0 5 6 (152984010686068) false).map Grid.toRows)
private def box8145_9_gram61_left : Option (Grid 12) := box8145_9_gram61_leftRows.map Grid.ofRows
private theorem box8145_9_gram61_left_eq : splitChild? row8145Orientation.signs box8145_9_gram61_run0 0 0 5 6 (152984010686068) false = box8145_9_gram61_left := by decide +kernel

private def box8145_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram61_run0 0 0 5 6 (152984010686068) true).map Grid.toRows)
private def box8145_9_gram61_right : Option (Grid 12) := box8145_9_gram61_rightRows.map Grid.ofRows
private theorem box8145_9_gram61_right_eq : splitChild? row8145Orientation.signs box8145_9_gram61_run0 0 0 5 6 (152984010686068) true = box8145_9_gram61_right := by decide +kernel

private def box8145_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram61_left.bind (run row8145Orientation.signs 2 0x82a6a265))).map Grid.toRows)
private def box8145_9_gram62_run0 : Option (Grid 12) := box8145_9_gram62_run0Rows.map Grid.ofRows
private theorem box8145_9_gram62_run0_eq : (box8145_9_gram61_left.bind (run row8145Orientation.signs 2 0x82a6a265)) = box8145_9_gram62_run0 := by decide +kernel

private theorem box8145_9_gram62_run : box8145_9_gram61_left.bind (run row8145Orientation.signs 2 0x82a6a265) = box8145_9_gram62_run0 :=
  box8145_9_gram62_run0_eq

private def box8145_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram62_run0 0 0 1 5 (99162175445331) false).map Grid.toRows)
private def box8145_9_gram62_left : Option (Grid 12) := box8145_9_gram62_leftRows.map Grid.ofRows
private theorem box8145_9_gram62_left_eq : splitChild? row8145Orientation.signs box8145_9_gram62_run0 0 0 1 5 (99162175445331) false = box8145_9_gram62_left := by decide +kernel

private def box8145_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram62_run0 0 0 1 5 (99162175445331) true).map Grid.toRows)
private def box8145_9_gram62_right : Option (Grid 12) := box8145_9_gram62_rightRows.map Grid.ofRows
private theorem box8145_9_gram62_right_eq : splitChild? row8145Orientation.signs box8145_9_gram62_run0 0 0 1 5 (99162175445331) true = box8145_9_gram62_right := by decide +kernel

private def box8145_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram62_left.bind (run row8145Orientation.signs 8 0x61522130321021655162213032102165))).map Grid.toRows)
private def box8145_9_gram63_run0 : Option (Grid 12) := box8145_9_gram63_run0Rows.map Grid.ofRows
private theorem box8145_9_gram63_run0_eq : (box8145_9_gram62_left.bind (run row8145Orientation.signs 8 0x61522130321021655162213032102165)) = box8145_9_gram63_run0 := by decide +kernel

private theorem box8145_9_gram63_run : box8145_9_gram62_left.bind (run row8145Orientation.signs 8 0x61522130321021655162213032102165) = box8145_9_gram63_run0 :=
  box8145_9_gram63_run0_eq

def box8145_9_gram63 : Tree 12 := .close 8 0x61522130321021655162213032102165
private theorem box8145_9_gram63_checked : box8145_9_gram63.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram62_left = true :=
  Tree.checkToFrom_close_eq box8145_9_gram63_run (by decide +kernel)

private def box8145_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram62_right.bind (run row8145Orientation.signs 20 0x43828342436182412130631043103210819691646152605250412130632032102154605240515041))).map Grid.toRows)
private def box8145_9_gram64_run0 : Option (Grid 12) := box8145_9_gram64_run0Rows.map Grid.ofRows
private theorem box8145_9_gram64_run0_eq : (box8145_9_gram62_right.bind (run row8145Orientation.signs 20 0x43828342436182412130631043103210819691646152605250412130632032102154605240515041)) = box8145_9_gram64_run0 := by decide +kernel

private theorem box8145_9_gram64_run : box8145_9_gram62_right.bind (run row8145Orientation.signs 20 0x43828342436182412130631043103210819691646152605250412130632032102154605240515041) = box8145_9_gram64_run0 :=
  box8145_9_gram64_run0_eq

def box8145_9_gram64 : Tree 12 := .close 20 0x43828342436182412130631043103210819691646152605250412130632032102154605240515041
private theorem box8145_9_gram64_checked : box8145_9_gram64.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram62_right = true :=
  Tree.checkToFrom_close_eq box8145_9_gram64_run (by decide +kernel)

def box8145_9_gram62 : Tree 12 := .split 2 0x82a6a265 1 5 (99162175445331) box8145_9_gram63 box8145_9_gram64
private theorem box8145_9_gram62_checked : box8145_9_gram62.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram61_left = true :=
  Tree.checkToFrom_split_eq box8145_9_gram62_run box8145_9_gram62_left_eq box8145_9_gram62_right_eq box8145_9_gram63_checked box8145_9_gram64_checked

private def box8145_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram61_right.bind (run row8145Orientation.signs 1 0x9065))).map Grid.toRows)
private def box8145_9_gram65_run0 : Option (Grid 12) := box8145_9_gram65_run0Rows.map Grid.ofRows
private theorem box8145_9_gram65_run0_eq : (box8145_9_gram61_right.bind (run row8145Orientation.signs 1 0x9065)) = box8145_9_gram65_run0 := by decide +kernel

private theorem box8145_9_gram65_run : box8145_9_gram61_right.bind (run row8145Orientation.signs 1 0x9065) = box8145_9_gram65_run0 :=
  box8145_9_gram65_run0_eq

def box8145_9_gram65 : Tree 12 := .close 1 0x9065
private theorem box8145_9_gram65_checked : box8145_9_gram65.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram61_right = true :=
  Tree.checkToFrom_close_eq box8145_9_gram65_run (by decide +kernel)

def box8145_9_gram61 : Tree 12 := .split 4 0x86b996b896548654 5 6 (152984010686068) box8145_9_gram62 box8145_9_gram65
private theorem box8145_9_gram61_checked : box8145_9_gram61.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram60_left = true :=
  Tree.checkToFrom_split_eq box8145_9_gram61_run box8145_9_gram61_left_eq box8145_9_gram61_right_eq box8145_9_gram62_checked box8145_9_gram65_checked

private def box8145_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram60_right.bind (run row8145Orientation.signs 2 0x40b7b465))).map Grid.toRows)
private def box8145_9_gram66_run0 : Option (Grid 12) := box8145_9_gram66_run0Rows.map Grid.ofRows
private theorem box8145_9_gram66_run0_eq : (box8145_9_gram60_right.bind (run row8145Orientation.signs 2 0x40b7b465)) = box8145_9_gram66_run0 := by decide +kernel

private theorem box8145_9_gram66_run : box8145_9_gram60_right.bind (run row8145Orientation.signs 2 0x40b7b465) = box8145_9_gram66_run0 :=
  box8145_9_gram66_run0_eq

def box8145_9_gram66 : Tree 12 := .close 2 0x40b7b465
private theorem box8145_9_gram66_checked : box8145_9_gram66.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram60_right = true :=
  Tree.checkToFrom_close_eq box8145_9_gram66_run (by decide +kernel)

def box8145_9_gram60 : Tree 12 := .split 0 0x0 4 5 (68968463026430) box8145_9_gram61 box8145_9_gram66
private theorem box8145_9_gram60_checked : box8145_9_gram60.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram59_left = true :=
  Tree.checkToFrom_split_eq box8145_9_gram60_run box8145_9_gram60_left_eq box8145_9_gram60_right_eq box8145_9_gram61_checked box8145_9_gram66_checked

private theorem box8145_9_gram67_run : box8145_9_gram59_right.bind (run row8145Orientation.signs 0 0x0) = box8145_9_gram59_right :=
  run_from_zero row8145Orientation.signs 0 box8145_9_gram59_right

private def box8145_9_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram59_right 0 0 4 5 (68968463026430) false).map Grid.toRows)
private def box8145_9_gram67_left : Option (Grid 12) := box8145_9_gram67_leftRows.map Grid.ofRows
private theorem box8145_9_gram67_left_eq : splitChild? row8145Orientation.signs box8145_9_gram59_right 0 0 4 5 (68968463026430) false = box8145_9_gram67_left := by decide +kernel

private def box8145_9_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram59_right 0 0 4 5 (68968463026430) true).map Grid.toRows)
private def box8145_9_gram67_right : Option (Grid 12) := box8145_9_gram67_rightRows.map Grid.ofRows
private theorem box8145_9_gram67_right_eq : splitChild? row8145Orientation.signs box8145_9_gram59_right 0 0 4 5 (68968463026430) true = box8145_9_gram67_right := by decide +kernel

private def box8145_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram67_left.bind (run row8145Orientation.signs 5 0x4052504196b886549154))).map Grid.toRows)
private def box8145_9_gram68_run0 : Option (Grid 12) := box8145_9_gram68_run0Rows.map Grid.ofRows
private theorem box8145_9_gram68_run0_eq : (box8145_9_gram67_left.bind (run row8145Orientation.signs 5 0x4052504196b886549154)) = box8145_9_gram68_run0 := by decide +kernel

private theorem box8145_9_gram68_run : box8145_9_gram67_left.bind (run row8145Orientation.signs 5 0x4052504196b886549154) = box8145_9_gram68_run0 :=
  box8145_9_gram68_run0_eq

private def box8145_9_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram68_run0 0 0 5 6 (152984010686068) false).map Grid.toRows)
private def box8145_9_gram68_left : Option (Grid 12) := box8145_9_gram68_leftRows.map Grid.ofRows
private theorem box8145_9_gram68_left_eq : splitChild? row8145Orientation.signs box8145_9_gram68_run0 0 0 5 6 (152984010686068) false = box8145_9_gram68_left := by decide +kernel

private def box8145_9_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram68_run0 0 0 5 6 (152984010686068) true).map Grid.toRows)
private def box8145_9_gram68_right : Option (Grid 12) := box8145_9_gram68_rightRows.map Grid.ofRows
private theorem box8145_9_gram68_right_eq : splitChild? row8145Orientation.signs box8145_9_gram68_run0 0 0 5 6 (152984010686068) true = box8145_9_gram68_right := by decide +kernel

private theorem box8145_9_gram69_run : box8145_9_gram68_left.bind (run row8145Orientation.signs 0 0x0) = box8145_9_gram68_left :=
  run_from_zero row8145Orientation.signs 0 box8145_9_gram68_left

private def box8145_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram68_left 0 0 1 5 (171375553287004) false).map Grid.toRows)
private def box8145_9_gram69_left : Option (Grid 12) := box8145_9_gram69_leftRows.map Grid.ofRows
private theorem box8145_9_gram69_left_eq : splitChild? row8145Orientation.signs box8145_9_gram68_left 0 0 1 5 (171375553287004) false = box8145_9_gram69_left := by decide +kernel

private def box8145_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram68_left 0 0 1 5 (171375553287004) true).map Grid.toRows)
private def box8145_9_gram69_right : Option (Grid 12) := box8145_9_gram69_rightRows.map Grid.ofRows
private theorem box8145_9_gram69_right_eq : splitChild? row8145Orientation.signs box8145_9_gram68_left 0 0 1 5 (171375553287004) true = box8145_9_gram69_right := by decide +kernel

private def box8145_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram69_left.bind (run row8145Orientation.signs 4 0x4210215440525041))).map Grid.toRows)
private def box8145_9_gram70_run0 : Option (Grid 12) := box8145_9_gram70_run0Rows.map Grid.ofRows
private theorem box8145_9_gram70_run0_eq : (box8145_9_gram69_left.bind (run row8145Orientation.signs 4 0x4210215440525041)) = box8145_9_gram70_run0 := by decide +kernel

private theorem box8145_9_gram70_run : box8145_9_gram69_left.bind (run row8145Orientation.signs 4 0x4210215440525041) = box8145_9_gram70_run0 :=
  box8145_9_gram70_run0_eq

def box8145_9_gram70 : Tree 12 := .close 4 0x4210215440525041
private theorem box8145_9_gram70_checked : box8145_9_gram70.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram69_left = true :=
  Tree.checkToFrom_close_eq box8145_9_gram70_run (by decide +kernel)

private def box8145_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram69_right.bind (run row8145Orientation.signs 10 0x1094906490546052405250429051405150415410))).map Grid.toRows)
private def box8145_9_gram71_run0 : Option (Grid 12) := box8145_9_gram71_run0Rows.map Grid.ofRows
private theorem box8145_9_gram71_run0_eq : (box8145_9_gram69_right.bind (run row8145Orientation.signs 10 0x1094906490546052405250429051405150415410)) = box8145_9_gram71_run0 := by decide +kernel

private theorem box8145_9_gram71_run : box8145_9_gram69_right.bind (run row8145Orientation.signs 10 0x1094906490546052405250429051405150415410) = box8145_9_gram71_run0 :=
  box8145_9_gram71_run0_eq

def box8145_9_gram71 : Tree 12 := .close 10 0x1094906490546052405250429051405150415410
private theorem box8145_9_gram71_checked : box8145_9_gram71.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram69_right = true :=
  Tree.checkToFrom_close_eq box8145_9_gram71_run (by decide +kernel)

def box8145_9_gram69 : Tree 12 := .split 0 0x0 1 5 (171375553287004) box8145_9_gram70 box8145_9_gram71
private theorem box8145_9_gram69_checked : box8145_9_gram69.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram68_left = true :=
  Tree.checkToFrom_split_eq box8145_9_gram69_run box8145_9_gram69_left_eq box8145_9_gram69_right_eq box8145_9_gram70_checked box8145_9_gram71_checked

private def box8145_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram68_right.bind (run row8145Orientation.signs 1 0x9065))).map Grid.toRows)
private def box8145_9_gram72_run0 : Option (Grid 12) := box8145_9_gram72_run0Rows.map Grid.ofRows
private theorem box8145_9_gram72_run0_eq : (box8145_9_gram68_right.bind (run row8145Orientation.signs 1 0x9065)) = box8145_9_gram72_run0 := by decide +kernel

private theorem box8145_9_gram72_run : box8145_9_gram68_right.bind (run row8145Orientation.signs 1 0x9065) = box8145_9_gram72_run0 :=
  box8145_9_gram72_run0_eq

def box8145_9_gram72 : Tree 12 := .close 1 0x9065
private theorem box8145_9_gram72_checked : box8145_9_gram72.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram68_right = true :=
  Tree.checkToFrom_close_eq box8145_9_gram72_run (by decide +kernel)

def box8145_9_gram68 : Tree 12 := .split 5 0x4052504196b886549154 5 6 (152984010686068) box8145_9_gram69 box8145_9_gram72
private theorem box8145_9_gram68_checked : box8145_9_gram68.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram67_left = true :=
  Tree.checkToFrom_split_eq box8145_9_gram68_run box8145_9_gram68_left_eq box8145_9_gram68_right_eq box8145_9_gram69_checked box8145_9_gram72_checked

private def box8145_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram67_right.bind (run row8145Orientation.signs 2 0x40b7b465))).map Grid.toRows)
private def box8145_9_gram73_run0 : Option (Grid 12) := box8145_9_gram73_run0Rows.map Grid.ofRows
private theorem box8145_9_gram73_run0_eq : (box8145_9_gram67_right.bind (run row8145Orientation.signs 2 0x40b7b465)) = box8145_9_gram73_run0 := by decide +kernel

private theorem box8145_9_gram73_run : box8145_9_gram67_right.bind (run row8145Orientation.signs 2 0x40b7b465) = box8145_9_gram73_run0 :=
  box8145_9_gram73_run0_eq

def box8145_9_gram73 : Tree 12 := .close 2 0x40b7b465
private theorem box8145_9_gram73_checked : box8145_9_gram73.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram67_right = true :=
  Tree.checkToFrom_close_eq box8145_9_gram73_run (by decide +kernel)

def box8145_9_gram67 : Tree 12 := .split 0 0x0 4 5 (68968463026430) box8145_9_gram68 box8145_9_gram73
private theorem box8145_9_gram67_checked : box8145_9_gram67.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram59_right = true :=
  Tree.checkToFrom_split_eq box8145_9_gram67_run box8145_9_gram67_left_eq box8145_9_gram67_right_eq box8145_9_gram68_checked box8145_9_gram73_checked

def box8145_9_gram59 : Tree 12 := .split 1 0x5062 1 5 (135268864366168) box8145_9_gram60 box8145_9_gram67
private theorem box8145_9_gram59_checked : box8145_9_gram59.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box8145_9_gram59_run box8145_9_gram59_left_eq box8145_9_gram59_right_eq box8145_9_gram60_checked box8145_9_gram67_checked

def box8145_9_gram23 : Tree 12 := .split 0 0x0 5 6 (109761809411350) box8145_9_gram24 box8145_9_gram59
private theorem box8145_9_gram23_checked : box8145_9_gram23.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box8145_9_gram23_run box8145_9_gram23_left_eq box8145_9_gram23_right_eq box8145_9_gram24_checked box8145_9_gram59_checked

private def box8145_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram22_right.bind (run row8145Orientation.signs 32 0x724171302130321074a872a470a421848192a04240212130321074a682a5928572642164a254925491545482a452a05285425042a4b882a64295b4658654a2548254))).map Grid.toRows)
private def box8145_9_gram74_run0 : Option (Grid 12) := box8145_9_gram74_run0Rows.map Grid.ofRows
private theorem box8145_9_gram74_run0_eq : (box8145_9_gram22_right.bind (run row8145Orientation.signs 32 0x724171302130321074a872a470a421848192a04240212130321074a682a5928572642164a254925491545482a452a05285425042a4b882a64295b4658654a2548254)) = box8145_9_gram74_run0 := by decide +kernel

private def box8145_9_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram74_run0.bind (run row8145Orientation.signs 1 0x7241))).map Grid.toRows)
private def box8145_9_gram74_run32 : Option (Grid 12) := box8145_9_gram74_run32Rows.map Grid.ofRows
private theorem box8145_9_gram74_run32_eq : (box8145_9_gram74_run0.bind (run row8145Orientation.signs 1 0x7241)) = box8145_9_gram74_run32 := by decide +kernel

private theorem box8145_9_gram74_run : box8145_9_gram22_right.bind (run row8145Orientation.signs 33 0x724171302130321074a872a470a421848192a04240212130321074a682a5928572642164a254925491545482a452a05285425042a4b882a64295b4658654a2548254) = box8145_9_gram74_run32 :=
  run_from_eq row8145Orientation.signs 32 1 0x724171302130321074a872a470a421848192a04240212130321074a682a5928572642164a254925491545482a452a05285425042a4b882a64295b4658654a2548254 box8145_9_gram74_run0_eq (box8145_9_gram74_run32_eq)

def box8145_9_gram74 : Tree 12 := .close 33 0x724171302130321074a872a470a421848192a04240212130321074a682a5928572642164a254925491545482a452a05285425042a4b882a64295b4658654a2548254
private theorem box8145_9_gram74_checked : box8145_9_gram74.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box8145_9_gram74_run (by decide +kernel)

def box8145_9_gram22 : Tree 12 := .split 0 0x0 4 5 (115399824534877) box8145_9_gram23 box8145_9_gram74
theorem box8145_9_gram22_checked : box8145_9_gram22.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box8145_9_gram22_run box8145_9_gram22_left_eq box8145_9_gram22_right_eq box8145_9_gram23_checked box8145_9_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
