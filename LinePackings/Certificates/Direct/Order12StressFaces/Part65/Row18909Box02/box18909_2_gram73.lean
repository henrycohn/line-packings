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
private def box18909_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram72_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_2_gram73_run0 : Option (Grid 12) := box18909_2_gram73_run0Rows.map Grid.ofRows
private theorem box18909_2_gram73_run0_eq : (box18909_2_gram72_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_2_gram73_run0 := by decide +kernel

private theorem box18909_2_gram73_run : box18909_2_gram72_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_2_gram73_run0 :=
  box18909_2_gram73_run0_eq

private def box18909_2_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram73_run0 0 0 5 9 (124959671423653) false).map Grid.toRows)
private def box18909_2_gram73_left : Option (Grid 12) := box18909_2_gram73_leftRows.map Grid.ofRows
private theorem box18909_2_gram73_left_eq : splitChild? row18909Orientation.signs box18909_2_gram73_run0 0 0 5 9 (124959671423653) false = box18909_2_gram73_left := by decide +kernel

private def box18909_2_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram73_run0 0 0 5 9 (124959671423653) true).map Grid.toRows)
private def box18909_2_gram73_right : Option (Grid 12) := box18909_2_gram73_rightRows.map Grid.ofRows
private theorem box18909_2_gram73_right_eq : splitChild? row18909Orientation.signs box18909_2_gram73_run0 0 0 5 9 (124959671423653) true = box18909_2_gram73_right := by decide +kernel

private theorem box18909_2_gram74_run : box18909_2_gram73_left.bind (run row18909Orientation.signs 0 0x0) = box18909_2_gram73_left :=
  run_from_zero row18909Orientation.signs 0 box18909_2_gram73_left

private def box18909_2_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram73_left 0 0 1 9 (77954392456724) false).map Grid.toRows)
private def box18909_2_gram74_left : Option (Grid 12) := box18909_2_gram74_leftRows.map Grid.ofRows
private theorem box18909_2_gram74_left_eq : splitChild? row18909Orientation.signs box18909_2_gram73_left 0 0 1 9 (77954392456724) false = box18909_2_gram74_left := by decide +kernel

private def box18909_2_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram73_left 0 0 1 9 (77954392456724) true).map Grid.toRows)
private def box18909_2_gram74_right : Option (Grid 12) := box18909_2_gram74_rightRows.map Grid.ofRows
private theorem box18909_2_gram74_right_eq : splitChild? row18909Orientation.signs box18909_2_gram73_left 0 0 1 9 (77954392456724) true = box18909_2_gram74_right := by decide +kernel

private theorem box18909_2_gram75_run : box18909_2_gram74_left.bind (run row18909Orientation.signs 0 0x0) = box18909_2_gram74_left :=
  run_from_zero row18909Orientation.signs 0 box18909_2_gram74_left

private def box18909_2_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram74_left 0 0 3 9 (-157610525625456) false).map Grid.toRows)
private def box18909_2_gram75_left : Option (Grid 12) := box18909_2_gram75_leftRows.map Grid.ofRows
private theorem box18909_2_gram75_left_eq : splitChild? row18909Orientation.signs box18909_2_gram74_left 0 0 3 9 (-157610525625456) false = box18909_2_gram75_left := by decide +kernel

private def box18909_2_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram74_left 0 0 3 9 (-157610525625456) true).map Grid.toRows)
private def box18909_2_gram75_right : Option (Grid 12) := box18909_2_gram75_rightRows.map Grid.ofRows
private theorem box18909_2_gram75_right_eq : splitChild? row18909Orientation.signs box18909_2_gram74_left 0 0 3 9 (-157610525625456) true = box18909_2_gram75_right := by decide +kernel

private def box18909_2_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram75_left.bind (run row18909Orientation.signs 4 0x9043438080318193))).map Grid.toRows)
private def box18909_2_gram76_run0 : Option (Grid 12) := box18909_2_gram76_run0Rows.map Grid.ofRows
private theorem box18909_2_gram76_run0_eq : (box18909_2_gram75_left.bind (run row18909Orientation.signs 4 0x9043438080318193)) = box18909_2_gram76_run0 := by decide +kernel

private theorem box18909_2_gram76_run : box18909_2_gram75_left.bind (run row18909Orientation.signs 4 0x9043438080318193) = box18909_2_gram76_run0 :=
  box18909_2_gram76_run0_eq

def box18909_2_gram76 : Tree 12 := .close 4 0x9043438080318193
private theorem box18909_2_gram76_checked : box18909_2_gram76.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram75_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram76_run (by decide +kernel)

private theorem box18909_2_gram77_run : box18909_2_gram75_right.bind (run row18909Orientation.signs 0 0x0) = box18909_2_gram75_right :=
  run_from_zero row18909Orientation.signs 0 box18909_2_gram75_right

private def box18909_2_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram75_right 0 0 5 9 (87585329812340) false).map Grid.toRows)
private def box18909_2_gram77_left : Option (Grid 12) := box18909_2_gram77_leftRows.map Grid.ofRows
private theorem box18909_2_gram77_left_eq : splitChild? row18909Orientation.signs box18909_2_gram75_right 0 0 5 9 (87585329812340) false = box18909_2_gram77_left := by decide +kernel

private def box18909_2_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram75_right 0 0 5 9 (87585329812340) true).map Grid.toRows)
private def box18909_2_gram77_right : Option (Grid 12) := box18909_2_gram77_rightRows.map Grid.ofRows
private theorem box18909_2_gram77_right_eq : splitChild? row18909Orientation.signs box18909_2_gram75_right 0 0 5 9 (87585329812340) true = box18909_2_gram77_right := by decide +kernel

private def box18909_2_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram77_left.bind (run row18909Orientation.signs 25 0x539792537253215375a1a1956052a9715031539772a5a195759375a1a971a195a971a251a195a971a195a971a195a971a195))).map Grid.toRows)
private def box18909_2_gram78_run0 : Option (Grid 12) := box18909_2_gram78_run0Rows.map Grid.ofRows
private theorem box18909_2_gram78_run0_eq : (box18909_2_gram77_left.bind (run row18909Orientation.signs 25 0x539792537253215375a1a1956052a9715031539772a5a195759375a1a971a195a971a251a195a971a195a971a195a971a195)) = box18909_2_gram78_run0 := by decide +kernel

private theorem box18909_2_gram78_run : box18909_2_gram77_left.bind (run row18909Orientation.signs 25 0x539792537253215375a1a1956052a9715031539772a5a195759375a1a971a195a971a251a195a971a195a971a195a971a195) = box18909_2_gram78_run0 :=
  box18909_2_gram78_run0_eq

private def box18909_2_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram78_run0 0 0 1 9 (46853961190305) false).map Grid.toRows)
private def box18909_2_gram78_left : Option (Grid 12) := box18909_2_gram78_leftRows.map Grid.ofRows
private theorem box18909_2_gram78_left_eq : splitChild? row18909Orientation.signs box18909_2_gram78_run0 0 0 1 9 (46853961190305) false = box18909_2_gram78_left := by decide +kernel

private def box18909_2_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram78_run0 0 0 1 9 (46853961190305) true).map Grid.toRows)
private def box18909_2_gram78_right : Option (Grid 12) := box18909_2_gram78_rightRows.map Grid.ofRows
private theorem box18909_2_gram78_right_eq : splitChild? row18909Orientation.signs box18909_2_gram78_run0 0 0 1 9 (46853961190305) true = box18909_2_gram78_right := by decide +kernel

private def box18909_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram78_left.bind (run row18909Orientation.signs 32 0x8560852086ba85a9a6b8a8b682b6b2658653637260526532a891a691769160518541543150314380321086baa8b6549672a56195756398538653645321538543814363726532a891a69176914351405185415431213032105397549672a5756398536453215363726172653275a172a17691a971854154314380213032105397a1957263215381436372617275a172a17691a291a971a95140515431213032105397a195729321536152653275a16591a971a95192516390213061203210a1956194215360526591549143917291a97190515031213061203210))).map Grid.toRows)
private def box18909_2_gram79_run0 : Option (Grid 12) := box18909_2_gram79_run0Rows.map Grid.ofRows
private theorem box18909_2_gram79_run0_eq : (box18909_2_gram78_left.bind (run row18909Orientation.signs 32 0x8560852086ba85a9a6b8a8b682b6b2658653637260526532a891a691769160518541543150314380321086baa8b6549672a56195756398538653645321538543814363726532a891a69176914351405185415431213032105397549672a5756398536453215363726172653275a172a17691a971854154314380213032105397a1957263215381436372617275a172a17691a291a971a95140515431213032105397a195729321536152653275a16591a971a95192516390213061203210a1956194215360526591549143917291a97190515031213061203210)) = box18909_2_gram79_run0 := by decide +kernel

private def box18909_2_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram79_run0.bind (run row18909Orientation.signs 32 0x8560852086ba85a9a6b8a8b682b6b2658653637260526532a891a691769160518541543150314380321086baa8b6549672a56195756398538653645321538543814363726532a891a69176914351405185415431213032105397549672a5756398536453215363726172653275a172a17691a971854154314380213032105397a1957263215381436372617275a172a17691a291a971a9514051))).map Grid.toRows)
private def box18909_2_gram79_run32 : Option (Grid 12) := box18909_2_gram79_run32Rows.map Grid.ofRows
private theorem box18909_2_gram79_run32_eq : (box18909_2_gram79_run0.bind (run row18909Orientation.signs 32 0x8560852086ba85a9a6b8a8b682b6b2658653637260526532a891a691769160518541543150314380321086baa8b6549672a56195756398538653645321538543814363726532a891a69176914351405185415431213032105397549672a5756398536453215363726172653275a172a17691a971854154314380213032105397a1957263215381436372617275a172a17691a291a971a9514051)) = box18909_2_gram79_run32 := by decide +kernel

private def box18909_2_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram79_run32.bind (run row18909Orientation.signs 32 0x8560852086ba85a9a6b8a8b682b6b2658653637260526532a891a691769160518541543150314380321086baa8b6549672a56195756398538653645321538543814363726532a891a69176914351405185415431213032105397))).map Grid.toRows)
private def box18909_2_gram79_run64 : Option (Grid 12) := box18909_2_gram79_run64Rows.map Grid.ofRows
private theorem box18909_2_gram79_run64_eq : (box18909_2_gram79_run32.bind (run row18909Orientation.signs 32 0x8560852086ba85a9a6b8a8b682b6b2658653637260526532a891a691769160518541543150314380321086baa8b6549672a56195756398538653645321538543814363726532a891a69176914351405185415431213032105397)) = box18909_2_gram79_run64 := by decide +kernel

private def box18909_2_gram79_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram79_run64.bind (run row18909Orientation.signs 13 0x8560852086ba85a9a6b8a8b682b6b2658653637260526532a891))).map Grid.toRows)
private def box18909_2_gram79_run96 : Option (Grid 12) := box18909_2_gram79_run96Rows.map Grid.ofRows
private theorem box18909_2_gram79_run96_eq : (box18909_2_gram79_run64.bind (run row18909Orientation.signs 13 0x8560852086ba85a9a6b8a8b682b6b2658653637260526532a891)) = box18909_2_gram79_run96 := by decide +kernel

private theorem box18909_2_gram79_run : box18909_2_gram78_left.bind (run row18909Orientation.signs 109 0x8560852086ba85a9a6b8a8b682b6b2658653637260526532a891a691769160518541543150314380321086baa8b6549672a56195756398538653645321538543814363726532a891a69176914351405185415431213032105397549672a5756398536453215363726172653275a172a17691a971854154314380213032105397a1957263215381436372617275a172a17691a291a971a95140515431213032105397a195729321536152653275a16591a971a95192516390213061203210a1956194215360526591549143917291a97190515031213061203210) = box18909_2_gram79_run96 :=
  run_from_eq row18909Orientation.signs 32 77 0x8560852086ba85a9a6b8a8b682b6b2658653637260526532a891a691769160518541543150314380321086baa8b6549672a56195756398538653645321538543814363726532a891a69176914351405185415431213032105397549672a5756398536453215363726172653275a172a17691a971854154314380213032105397a1957263215381436372617275a172a17691a291a971a95140515431213032105397a195729321536152653275a16591a971a95192516390213061203210a1956194215360526591549143917291a97190515031213061203210 box18909_2_gram79_run0_eq (run_from_eq row18909Orientation.signs 32 45 0x8560852086ba85a9a6b8a8b682b6b2658653637260526532a891a691769160518541543150314380321086baa8b6549672a56195756398538653645321538543814363726532a891a69176914351405185415431213032105397549672a5756398536453215363726172653275a172a17691a971854154314380213032105397a1957263215381436372617275a172a17691a291a971a9514051 box18909_2_gram79_run32_eq (run_from_eq row18909Orientation.signs 32 13 0x8560852086ba85a9a6b8a8b682b6b2658653637260526532a891a691769160518541543150314380321086baa8b6549672a56195756398538653645321538543814363726532a891a69176914351405185415431213032105397 box18909_2_gram79_run64_eq (box18909_2_gram79_run96_eq)))

def box18909_2_gram79 : Tree 12 := .close 109 0x8560852086ba85a9a6b8a8b682b6b2658653637260526532a891a691769160518541543150314380321086baa8b6549672a56195756398538653645321538543814363726532a891a69176914351405185415431213032105397549672a5756398536453215363726172653275a172a17691a971854154314380213032105397a1957263215381436372617275a172a17691a291a971a95140515431213032105397a195729321536152653275a16591a971a95192516390213061203210a1956194215360526591549143917291a97190515031213061203210
private theorem box18909_2_gram79_checked : box18909_2_gram79.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram78_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram79_run (by decide +kernel)

private def box18909_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram78_right.bind (run row18909Orientation.signs 16 0x6052659160515031619561946453615265326390605265326390549143919051))).map Grid.toRows)
private def box18909_2_gram80_run0 : Option (Grid 12) := box18909_2_gram80_run0Rows.map Grid.ofRows
private theorem box18909_2_gram80_run0_eq : (box18909_2_gram78_right.bind (run row18909Orientation.signs 16 0x6052659160515031619561946453615265326390605265326390549143919051)) = box18909_2_gram80_run0 := by decide +kernel

private theorem box18909_2_gram80_run : box18909_2_gram78_right.bind (run row18909Orientation.signs 16 0x6052659160515031619561946453615265326390605265326390549143919051) = box18909_2_gram80_run0 :=
  box18909_2_gram80_run0_eq

def box18909_2_gram80 : Tree 12 := .close 16 0x6052659160515031619561946453615265326390605265326390549143919051
private theorem box18909_2_gram80_checked : box18909_2_gram80.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram78_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram80_run (by decide +kernel)

def box18909_2_gram78 : Tree 12 := .split 25 0x539792537253215375a1a1956052a9715031539772a5a195759375a1a971a195a971a251a195a971a195a971a195a971a195 1 9 (46853961190305) box18909_2_gram79 box18909_2_gram80
private theorem box18909_2_gram78_checked : box18909_2_gram78.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram77_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram78_run box18909_2_gram78_left_eq box18909_2_gram78_right_eq box18909_2_gram79_checked box18909_2_gram80_checked

private def box18909_2_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram77_right.bind (run row18909Orientation.signs 32 0x312032a5a2717293729192739253725372a121303210a397539772a5a1957593215375a1a291a97132105397a1959253215375a1a971a9515397a195759375a1a971a951a195a971a195a971a951a195))).map Grid.toRows)
private def box18909_2_gram81_run0 : Option (Grid 12) := box18909_2_gram81_run0Rows.map Grid.ofRows
private theorem box18909_2_gram81_run0_eq : (box18909_2_gram77_right.bind (run row18909Orientation.signs 32 0x312032a5a2717293729192739253725372a121303210a397539772a5a1957593215375a1a291a97132105397a1959253215375a1a971a9515397a195759375a1a971a951a195a971a195a971a951a195)) = box18909_2_gram81_run0 := by decide +kernel

private def box18909_2_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram81_run0.bind (run row18909Orientation.signs 8 0x312032a5a27172937291927392537253))).map Grid.toRows)
private def box18909_2_gram81_run32 : Option (Grid 12) := box18909_2_gram81_run32Rows.map Grid.ofRows
private theorem box18909_2_gram81_run32_eq : (box18909_2_gram81_run0.bind (run row18909Orientation.signs 8 0x312032a5a27172937291927392537253)) = box18909_2_gram81_run32 := by decide +kernel

private theorem box18909_2_gram81_run : box18909_2_gram77_right.bind (run row18909Orientation.signs 40 0x312032a5a2717293729192739253725372a121303210a397539772a5a1957593215375a1a291a97132105397a1959253215375a1a971a9515397a195759375a1a971a951a195a971a195a971a951a195) = box18909_2_gram81_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x312032a5a2717293729192739253725372a121303210a397539772a5a1957593215375a1a291a97132105397a1959253215375a1a971a9515397a195759375a1a971a951a195a971a195a971a951a195 box18909_2_gram81_run0_eq (box18909_2_gram81_run32_eq)

def box18909_2_gram81 : Tree 12 := .close 40 0x312032a5a2717293729192739253725372a121303210a397539772a5a1957593215375a1a291a97132105397a1959253215375a1a971a9515397a195759375a1a971a951a195a971a195a971a951a195
private theorem box18909_2_gram81_checked : box18909_2_gram81.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram77_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram81_run (by decide +kernel)

def box18909_2_gram77 : Tree 12 := .split 0 0x0 5 9 (87585329812340) box18909_2_gram78 box18909_2_gram81
private theorem box18909_2_gram77_checked : box18909_2_gram77.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram75_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram77_run box18909_2_gram77_left_eq box18909_2_gram77_right_eq box18909_2_gram78_checked box18909_2_gram81_checked

def box18909_2_gram75 : Tree 12 := .split 0 0x0 3 9 (-157610525625456) box18909_2_gram76 box18909_2_gram77
private theorem box18909_2_gram75_checked : box18909_2_gram75.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram74_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram75_run box18909_2_gram75_left_eq box18909_2_gram75_right_eq box18909_2_gram76_checked box18909_2_gram77_checked

private def box18909_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram74_right.bind (run row18909Orientation.signs 6 0xa397a1959153a97193519531))).map Grid.toRows)
private def box18909_2_gram82_run0 : Option (Grid 12) := box18909_2_gram82_run0Rows.map Grid.ofRows
private theorem box18909_2_gram82_run0_eq : (box18909_2_gram74_right.bind (run row18909Orientation.signs 6 0xa397a1959153a97193519531)) = box18909_2_gram82_run0 := by decide +kernel

private theorem box18909_2_gram82_run : box18909_2_gram74_right.bind (run row18909Orientation.signs 6 0xa397a1959153a97193519531) = box18909_2_gram82_run0 :=
  box18909_2_gram82_run0_eq

private def box18909_2_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram82_run0 0 0 1 9 (103990340208587) false).map Grid.toRows)
private def box18909_2_gram82_left : Option (Grid 12) := box18909_2_gram82_leftRows.map Grid.ofRows
private theorem box18909_2_gram82_left_eq : splitChild? row18909Orientation.signs box18909_2_gram82_run0 0 0 1 9 (103990340208587) false = box18909_2_gram82_left := by decide +kernel

private def box18909_2_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram82_run0 0 0 1 9 (103990340208587) true).map Grid.toRows)
private def box18909_2_gram82_right : Option (Grid 12) := box18909_2_gram82_rightRows.map Grid.ofRows
private theorem box18909_2_gram82_right_eq : splitChild? row18909Orientation.signs box18909_2_gram82_run0 0 0 1 9 (103990340208587) true = box18909_2_gram82_right := by decide +kernel

private def box18909_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram82_left.bind (run row18909Orientation.signs 14 0x312032a5a293a9539253a352a97193515341a231a19554914391a971))).map Grid.toRows)
private def box18909_2_gram83_run0 : Option (Grid 12) := box18909_2_gram83_run0Rows.map Grid.ofRows
private theorem box18909_2_gram83_run0_eq : (box18909_2_gram82_left.bind (run row18909Orientation.signs 14 0x312032a5a293a9539253a352a97193515341a231a19554914391a971)) = box18909_2_gram83_run0 := by decide +kernel

private theorem box18909_2_gram83_run : box18909_2_gram82_left.bind (run row18909Orientation.signs 14 0x312032a5a293a9539253a352a97193515341a231a19554914391a971) = box18909_2_gram83_run0 :=
  box18909_2_gram83_run0_eq

def box18909_2_gram83 : Tree 12 := .close 14 0x312032a5a293a9539253a352a97193515341a231a19554914391a971
private theorem box18909_2_gram83_checked : box18909_2_gram83.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram82_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram83_run (by decide +kernel)

private def box18909_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram82_right.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_2_gram84_run0 : Option (Grid 12) := box18909_2_gram84_run0Rows.map Grid.ofRows
private theorem box18909_2_gram84_run0_eq : (box18909_2_gram82_right.bind (run row18909Orientation.signs 1 0x9031)) = box18909_2_gram84_run0 := by decide +kernel

private theorem box18909_2_gram84_run : box18909_2_gram82_right.bind (run row18909Orientation.signs 1 0x9031) = box18909_2_gram84_run0 :=
  box18909_2_gram84_run0_eq

def box18909_2_gram84 : Tree 12 := .close 1 0x9031
private theorem box18909_2_gram84_checked : box18909_2_gram84.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram82_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram84_run (by decide +kernel)

def box18909_2_gram82 : Tree 12 := .split 6 0xa397a1959153a97193519531 1 9 (103990340208587) box18909_2_gram83 box18909_2_gram84
private theorem box18909_2_gram82_checked : box18909_2_gram82.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram74_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram82_run box18909_2_gram82_left_eq box18909_2_gram82_right_eq box18909_2_gram83_checked box18909_2_gram84_checked

def box18909_2_gram74 : Tree 12 := .split 0 0x0 1 9 (77954392456724) box18909_2_gram75 box18909_2_gram82
private theorem box18909_2_gram74_checked : box18909_2_gram74.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram73_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram74_run box18909_2_gram74_left_eq box18909_2_gram74_right_eq box18909_2_gram75_checked box18909_2_gram82_checked

private theorem box18909_2_gram85_run : box18909_2_gram73_right.bind (run row18909Orientation.signs 0 0x0) = box18909_2_gram73_right :=
  run_from_zero row18909Orientation.signs 0 box18909_2_gram73_right

private def box18909_2_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram73_right 0 0 1 9 (72236394064064) false).map Grid.toRows)
private def box18909_2_gram85_left : Option (Grid 12) := box18909_2_gram85_leftRows.map Grid.ofRows
private theorem box18909_2_gram85_left_eq : splitChild? row18909Orientation.signs box18909_2_gram73_right 0 0 1 9 (72236394064064) false = box18909_2_gram85_left := by decide +kernel

private def box18909_2_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram73_right 0 0 1 9 (72236394064064) true).map Grid.toRows)
private def box18909_2_gram85_right : Option (Grid 12) := box18909_2_gram85_rightRows.map Grid.ofRows
private theorem box18909_2_gram85_right_eq : splitChild? row18909Orientation.signs box18909_2_gram73_right 0 0 1 9 (72236394064064) true = box18909_2_gram85_right := by decide +kernel

private def box18909_2_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram85_left.bind (run row18909Orientation.signs 3 0xa397a9519251))).map Grid.toRows)
private def box18909_2_gram86_run0 : Option (Grid 12) := box18909_2_gram86_run0Rows.map Grid.ofRows
private theorem box18909_2_gram86_run0_eq : (box18909_2_gram85_left.bind (run row18909Orientation.signs 3 0xa397a9519251)) = box18909_2_gram86_run0 := by decide +kernel

private theorem box18909_2_gram86_run : box18909_2_gram85_left.bind (run row18909Orientation.signs 3 0xa397a9519251) = box18909_2_gram86_run0 :=
  box18909_2_gram86_run0_eq

private def box18909_2_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram86_run0 0 0 3 9 (-157610525625456) false).map Grid.toRows)
private def box18909_2_gram86_left : Option (Grid 12) := box18909_2_gram86_leftRows.map Grid.ofRows
private theorem box18909_2_gram86_left_eq : splitChild? row18909Orientation.signs box18909_2_gram86_run0 0 0 3 9 (-157610525625456) false = box18909_2_gram86_left := by decide +kernel

private def box18909_2_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram86_run0 0 0 3 9 (-157610525625456) true).map Grid.toRows)
private def box18909_2_gram86_right : Option (Grid 12) := box18909_2_gram86_rightRows.map Grid.ofRows
private theorem box18909_2_gram86_right_eq : splitChild? row18909Orientation.signs box18909_2_gram86_run0 0 0 3 9 (-157610525625456) true = box18909_2_gram86_right := by decide +kernel

private def box18909_2_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram86_left.bind (run row18909Orientation.signs 19 0x42a3a483a853a25342535362659154914391854191306120a3976395549381939083a9739031))).map Grid.toRows)
private def box18909_2_gram87_run0 : Option (Grid 12) := box18909_2_gram87_run0Rows.map Grid.ofRows
private theorem box18909_2_gram87_run0_eq : (box18909_2_gram86_left.bind (run row18909Orientation.signs 19 0x42a3a483a853a25342535362659154914391854191306120a3976395549381939083a9739031)) = box18909_2_gram87_run0 := by decide +kernel

private theorem box18909_2_gram87_run : box18909_2_gram86_left.bind (run row18909Orientation.signs 19 0x42a3a483a853a25342535362659154914391854191306120a3976395549381939083a9739031) = box18909_2_gram87_run0 :=
  box18909_2_gram87_run0_eq

def box18909_2_gram87 : Tree 12 := .close 19 0x42a3a483a853a25342535362659154914391854191306120a3976395549381939083a9739031
private theorem box18909_2_gram87_checked : box18909_2_gram87.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram86_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram87_run (by decide +kernel)

private def box18909_2_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram86_right.bind (run row18909Orientation.signs 2 0xa3979532))).map Grid.toRows)
private def box18909_2_gram88_run0 : Option (Grid 12) := box18909_2_gram88_run0Rows.map Grid.ofRows
private theorem box18909_2_gram88_run0_eq : (box18909_2_gram86_right.bind (run row18909Orientation.signs 2 0xa3979532)) = box18909_2_gram88_run0 := by decide +kernel

private theorem box18909_2_gram88_run : box18909_2_gram86_right.bind (run row18909Orientation.signs 2 0xa3979532) = box18909_2_gram88_run0 :=
  box18909_2_gram88_run0_eq

private def box18909_2_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram88_run0 0 0 5 9 (159560078794691) false).map Grid.toRows)
private def box18909_2_gram88_left : Option (Grid 12) := box18909_2_gram88_leftRows.map Grid.ofRows
private theorem box18909_2_gram88_left_eq : splitChild? row18909Orientation.signs box18909_2_gram88_run0 0 0 5 9 (159560078794691) false = box18909_2_gram88_left := by decide +kernel

private def box18909_2_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram88_run0 0 0 5 9 (159560078794691) true).map Grid.toRows)
private def box18909_2_gram88_right : Option (Grid 12) := box18909_2_gram88_rightRows.map Grid.ofRows
private theorem box18909_2_gram88_right_eq : splitChild? row18909Orientation.signs box18909_2_gram88_run0 0 0 5 9 (159560078794691) true = box18909_2_gram88_right := by decide +kernel

private def box18909_2_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram88_left.bind (run row18909Orientation.signs 7 0x32a5a293a973a352a291a971a195))).map Grid.toRows)
private def box18909_2_gram89_run0 : Option (Grid 12) := box18909_2_gram89_run0Rows.map Grid.ofRows
private theorem box18909_2_gram89_run0_eq : (box18909_2_gram88_left.bind (run row18909Orientation.signs 7 0x32a5a293a973a352a291a971a195)) = box18909_2_gram89_run0 := by decide +kernel

private theorem box18909_2_gram89_run : box18909_2_gram88_left.bind (run row18909Orientation.signs 7 0x32a5a293a973a352a291a971a195) = box18909_2_gram89_run0 :=
  box18909_2_gram89_run0_eq

def box18909_2_gram89 : Tree 12 := .close 7 0x32a5a293a973a352a291a971a195
private theorem box18909_2_gram89_checked : box18909_2_gram89.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram88_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram89_run (by decide +kernel)

private def box18909_2_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram88_right.bind (run row18909Orientation.signs 2 0x31202195))).map Grid.toRows)
private def box18909_2_gram90_run0 : Option (Grid 12) := box18909_2_gram90_run0Rows.map Grid.ofRows
private theorem box18909_2_gram90_run0_eq : (box18909_2_gram88_right.bind (run row18909Orientation.signs 2 0x31202195)) = box18909_2_gram90_run0 := by decide +kernel

private theorem box18909_2_gram90_run : box18909_2_gram88_right.bind (run row18909Orientation.signs 2 0x31202195) = box18909_2_gram90_run0 :=
  box18909_2_gram90_run0_eq

def box18909_2_gram90 : Tree 12 := .close 2 0x31202195
private theorem box18909_2_gram90_checked : box18909_2_gram90.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram88_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram90_run (by decide +kernel)

def box18909_2_gram88 : Tree 12 := .split 2 0xa3979532 5 9 (159560078794691) box18909_2_gram89 box18909_2_gram90
private theorem box18909_2_gram88_checked : box18909_2_gram88.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram86_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram88_run box18909_2_gram88_left_eq box18909_2_gram88_right_eq box18909_2_gram89_checked box18909_2_gram90_checked

def box18909_2_gram86 : Tree 12 := .split 3 0xa397a9519251 3 9 (-157610525625456) box18909_2_gram87 box18909_2_gram88
private theorem box18909_2_gram86_checked : box18909_2_gram86.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram85_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram86_run box18909_2_gram86_left_eq box18909_2_gram86_right_eq box18909_2_gram87_checked box18909_2_gram88_checked

private def box18909_2_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram85_right.bind (run row18909Orientation.signs 2 0x9132a971))).map Grid.toRows)
private def box18909_2_gram91_run0 : Option (Grid 12) := box18909_2_gram91_run0Rows.map Grid.ofRows
private theorem box18909_2_gram91_run0_eq : (box18909_2_gram85_right.bind (run row18909Orientation.signs 2 0x9132a971)) = box18909_2_gram91_run0 := by decide +kernel

private theorem box18909_2_gram91_run : box18909_2_gram85_right.bind (run row18909Orientation.signs 2 0x9132a971) = box18909_2_gram91_run0 :=
  box18909_2_gram91_run0_eq

private def box18909_2_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram91_run0 0 0 3 9 (-149511431238043) false).map Grid.toRows)
private def box18909_2_gram91_left : Option (Grid 12) := box18909_2_gram91_leftRows.map Grid.ofRows
private theorem box18909_2_gram91_left_eq : splitChild? row18909Orientation.signs box18909_2_gram91_run0 0 0 3 9 (-149511431238043) false = box18909_2_gram91_left := by decide +kernel

private def box18909_2_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram91_run0 0 0 3 9 (-149511431238043) true).map Grid.toRows)
private def box18909_2_gram91_right : Option (Grid 12) := box18909_2_gram91_rightRows.map Grid.ofRows
private theorem box18909_2_gram91_right_eq : splitChild? row18909Orientation.signs box18909_2_gram91_run0 0 0 3 9 (-149511431238043) true = box18909_2_gram91_right := by decide +kernel

private def box18909_2_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram91_left.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_2_gram92_run0 : Option (Grid 12) := box18909_2_gram92_run0Rows.map Grid.ofRows
private theorem box18909_2_gram92_run0_eq : (box18909_2_gram91_left.bind (run row18909Orientation.signs 1 0x9031)) = box18909_2_gram92_run0 := by decide +kernel

private theorem box18909_2_gram92_run : box18909_2_gram91_left.bind (run row18909Orientation.signs 1 0x9031) = box18909_2_gram92_run0 :=
  box18909_2_gram92_run0_eq

def box18909_2_gram92 : Tree 12 := .close 1 0x9031
private theorem box18909_2_gram92_checked : box18909_2_gram92.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram91_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram92_run (by decide +kernel)

private def box18909_2_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram91_right.bind (run row18909Orientation.signs 4 0x9132a19592539532))).map Grid.toRows)
private def box18909_2_gram93_run0 : Option (Grid 12) := box18909_2_gram93_run0Rows.map Grid.ofRows
private theorem box18909_2_gram93_run0_eq : (box18909_2_gram91_right.bind (run row18909Orientation.signs 4 0x9132a19592539532)) = box18909_2_gram93_run0 := by decide +kernel

private theorem box18909_2_gram93_run : box18909_2_gram91_right.bind (run row18909Orientation.signs 4 0x9132a19592539532) = box18909_2_gram93_run0 :=
  box18909_2_gram93_run0_eq

private def box18909_2_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram93_run0 0 0 5 9 (159084959006794) false).map Grid.toRows)
private def box18909_2_gram93_left : Option (Grid 12) := box18909_2_gram93_leftRows.map Grid.ofRows
private theorem box18909_2_gram93_left_eq : splitChild? row18909Orientation.signs box18909_2_gram93_run0 0 0 5 9 (159084959006794) false = box18909_2_gram93_left := by decide +kernel

private def box18909_2_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram93_run0 0 0 5 9 (159084959006794) true).map Grid.toRows)
private def box18909_2_gram93_right : Option (Grid 12) := box18909_2_gram93_rightRows.map Grid.ofRows
private theorem box18909_2_gram93_right_eq : splitChild? row18909Orientation.signs box18909_2_gram93_run0 0 0 5 9 (159084959006794) true = box18909_2_gram93_right := by decide +kernel

private def box18909_2_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram93_left.bind (run row18909Orientation.signs 1 0xa195))).map Grid.toRows)
private def box18909_2_gram94_run0 : Option (Grid 12) := box18909_2_gram94_run0Rows.map Grid.ofRows
private theorem box18909_2_gram94_run0_eq : (box18909_2_gram93_left.bind (run row18909Orientation.signs 1 0xa195)) = box18909_2_gram94_run0 := by decide +kernel

private theorem box18909_2_gram94_run : box18909_2_gram93_left.bind (run row18909Orientation.signs 1 0xa195) = box18909_2_gram94_run0 :=
  box18909_2_gram94_run0_eq

private def box18909_2_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram94_run0 0 0 1 9 (99501793676932) false).map Grid.toRows)
private def box18909_2_gram94_left : Option (Grid 12) := box18909_2_gram94_leftRows.map Grid.ofRows
private theorem box18909_2_gram94_left_eq : splitChild? row18909Orientation.signs box18909_2_gram94_run0 0 0 1 9 (99501793676932) false = box18909_2_gram94_left := by decide +kernel

private def box18909_2_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram94_run0 0 0 1 9 (99501793676932) true).map Grid.toRows)
private def box18909_2_gram94_right : Option (Grid 12) := box18909_2_gram94_rightRows.map Grid.ofRows
private theorem box18909_2_gram94_right_eq : splitChild? row18909Orientation.signs box18909_2_gram94_run0 0 0 1 9 (99501793676932) true = box18909_2_gram94_right := by decide +kernel

private def box18909_2_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram94_left.bind (run row18909Orientation.signs 4 0xa253a231a397a951))).map Grid.toRows)
private def box18909_2_gram95_run0 : Option (Grid 12) := box18909_2_gram95_run0Rows.map Grid.ofRows
private theorem box18909_2_gram95_run0_eq : (box18909_2_gram94_left.bind (run row18909Orientation.signs 4 0xa253a231a397a951)) = box18909_2_gram95_run0 := by decide +kernel

private theorem box18909_2_gram95_run : box18909_2_gram94_left.bind (run row18909Orientation.signs 4 0xa253a231a397a951) = box18909_2_gram95_run0 :=
  box18909_2_gram95_run0_eq

def box18909_2_gram95 : Tree 12 := .close 4 0xa253a231a397a951
private theorem box18909_2_gram95_checked : box18909_2_gram95.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram94_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram95_run (by decide +kernel)

private def box18909_2_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram94_right.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_2_gram96_run0 : Option (Grid 12) := box18909_2_gram96_run0Rows.map Grid.ofRows
private theorem box18909_2_gram96_run0_eq : (box18909_2_gram94_right.bind (run row18909Orientation.signs 1 0x9031)) = box18909_2_gram96_run0 := by decide +kernel

private theorem box18909_2_gram96_run : box18909_2_gram94_right.bind (run row18909Orientation.signs 1 0x9031) = box18909_2_gram96_run0 :=
  box18909_2_gram96_run0_eq

def box18909_2_gram96 : Tree 12 := .close 1 0x9031
private theorem box18909_2_gram96_checked : box18909_2_gram96.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram94_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram96_run (by decide +kernel)

def box18909_2_gram94 : Tree 12 := .split 1 0xa195 1 9 (99501793676932) box18909_2_gram95 box18909_2_gram96
private theorem box18909_2_gram94_checked : box18909_2_gram94.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram93_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram94_run box18909_2_gram94_left_eq box18909_2_gram94_right_eq box18909_2_gram95_checked box18909_2_gram96_checked

private def box18909_2_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram93_right.bind (run row18909Orientation.signs 8 0x329592a3a2535362a39763956592a951))).map Grid.toRows)
private def box18909_2_gram97_run0 : Option (Grid 12) := box18909_2_gram97_run0Rows.map Grid.ofRows
private theorem box18909_2_gram97_run0_eq : (box18909_2_gram93_right.bind (run row18909Orientation.signs 8 0x329592a3a2535362a39763956592a951)) = box18909_2_gram97_run0 := by decide +kernel

private theorem box18909_2_gram97_run : box18909_2_gram93_right.bind (run row18909Orientation.signs 8 0x329592a3a2535362a39763956592a951) = box18909_2_gram97_run0 :=
  box18909_2_gram97_run0_eq

def box18909_2_gram97 : Tree 12 := .close 8 0x329592a3a2535362a39763956592a951
private theorem box18909_2_gram97_checked : box18909_2_gram97.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram93_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram97_run (by decide +kernel)

def box18909_2_gram93 : Tree 12 := .split 4 0x9132a19592539532 5 9 (159084959006794) box18909_2_gram94 box18909_2_gram97
private theorem box18909_2_gram93_checked : box18909_2_gram93.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram91_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram93_run box18909_2_gram93_left_eq box18909_2_gram93_right_eq box18909_2_gram94_checked box18909_2_gram97_checked

def box18909_2_gram91 : Tree 12 := .split 2 0x9132a971 3 9 (-149511431238043) box18909_2_gram92 box18909_2_gram93
private theorem box18909_2_gram91_checked : box18909_2_gram91.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram85_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram91_run box18909_2_gram91_left_eq box18909_2_gram91_right_eq box18909_2_gram92_checked box18909_2_gram93_checked

def box18909_2_gram85 : Tree 12 := .split 0 0x0 1 9 (72236394064064) box18909_2_gram86 box18909_2_gram91
private theorem box18909_2_gram85_checked : box18909_2_gram85.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram73_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram85_run box18909_2_gram85_left_eq box18909_2_gram85_right_eq box18909_2_gram86_checked box18909_2_gram91_checked

def box18909_2_gram73 : Tree 12 := .split 1 0x6397 5 9 (124959671423653) box18909_2_gram74 box18909_2_gram85
theorem box18909_2_gram73_checked : box18909_2_gram73.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram72_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram73_run box18909_2_gram73_left_eq box18909_2_gram73_right_eq box18909_2_gram74_checked box18909_2_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
