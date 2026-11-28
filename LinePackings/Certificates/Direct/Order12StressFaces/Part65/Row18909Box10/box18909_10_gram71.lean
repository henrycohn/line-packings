module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.Bounds

/-! # Gram checks for row 18909 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_10_gram71_run : box18909_10_gram53_right.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram53_right :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram53_right

private def box18909_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram53_right 0 0 1 9 (54195819370557) false).map Grid.toRows)
private def box18909_10_gram71_left : Option (Grid 12) := box18909_10_gram71_leftRows.map Grid.ofRows
private theorem box18909_10_gram71_left_eq : splitChild? row18909Orientation.signs box18909_10_gram53_right 0 0 1 9 (54195819370557) false = box18909_10_gram71_left := by decide +kernel

private def box18909_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram53_right 0 0 1 9 (54195819370557) true).map Grid.toRows)
private def box18909_10_gram71_right : Option (Grid 12) := box18909_10_gram71_rightRows.map Grid.ofRows
private theorem box18909_10_gram71_right_eq : splitChild? row18909Orientation.signs box18909_10_gram53_right 0 0 1 9 (54195819370557) true = box18909_10_gram71_right := by decide +kernel

private def box18909_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram71_left.bind (run row18909Orientation.signs 3 0x425161945491))).map Grid.toRows)
private def box18909_10_gram72_run0 : Option (Grid 12) := box18909_10_gram72_run0Rows.map Grid.ofRows
private theorem box18909_10_gram72_run0_eq : (box18909_10_gram71_left.bind (run row18909Orientation.signs 3 0x425161945491)) = box18909_10_gram72_run0 := by decide +kernel

private theorem box18909_10_gram72_run : box18909_10_gram71_left.bind (run row18909Orientation.signs 3 0x425161945491) = box18909_10_gram72_run0 :=
  box18909_10_gram72_run0_eq

private def box18909_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram72_run0 0 0 3 9 (-81581350341830) false).map Grid.toRows)
private def box18909_10_gram72_left : Option (Grid 12) := box18909_10_gram72_leftRows.map Grid.ofRows
private theorem box18909_10_gram72_left_eq : splitChild? row18909Orientation.signs box18909_10_gram72_run0 0 0 3 9 (-81581350341830) false = box18909_10_gram72_left := by decide +kernel

private def box18909_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram72_run0 0 0 3 9 (-81581350341830) true).map Grid.toRows)
private def box18909_10_gram72_right : Option (Grid 12) := box18909_10_gram72_rightRows.map Grid.ofRows
private theorem box18909_10_gram72_right_eq : splitChild? row18909Orientation.signs box18909_10_gram72_run0 0 0 3 9 (-81581350341830) true = box18909_10_gram72_right := by decide +kernel

private def box18909_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram72_left.bind (run row18909Orientation.signs 6 0x63906397a175759371939031))).map Grid.toRows)
private def box18909_10_gram73_run0 : Option (Grid 12) := box18909_10_gram73_run0Rows.map Grid.ofRows
private theorem box18909_10_gram73_run0_eq : (box18909_10_gram72_left.bind (run row18909Orientation.signs 6 0x63906397a175759371939031)) = box18909_10_gram73_run0 := by decide +kernel

private theorem box18909_10_gram73_run : box18909_10_gram72_left.bind (run row18909Orientation.signs 6 0x63906397a175759371939031) = box18909_10_gram73_run0 :=
  box18909_10_gram73_run0_eq

private def box18909_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram73_run0 0 0 5 9 (47763369011857) false).map Grid.toRows)
private def box18909_10_gram73_left : Option (Grid 12) := box18909_10_gram73_leftRows.map Grid.ofRows
private theorem box18909_10_gram73_left_eq : splitChild? row18909Orientation.signs box18909_10_gram73_run0 0 0 5 9 (47763369011857) false = box18909_10_gram73_left := by decide +kernel

private def box18909_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram73_run0 0 0 5 9 (47763369011857) true).map Grid.toRows)
private def box18909_10_gram73_right : Option (Grid 12) := box18909_10_gram73_rightRows.map Grid.ofRows
private theorem box18909_10_gram73_right_eq : splitChild? row18909Orientation.signs box18909_10_gram73_run0 0 0 5 9 (47763369011857) true = box18909_10_gram73_right := by decide +kernel

private def box18909_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram73_left.bind (run row18909Orientation.signs 17 0xa195a971a195a971a195a971a19561526532a971a1956593a9716390a195a9719051))).map Grid.toRows)
private def box18909_10_gram74_run0 : Option (Grid 12) := box18909_10_gram74_run0Rows.map Grid.ofRows
private theorem box18909_10_gram74_run0_eq : (box18909_10_gram73_left.bind (run row18909Orientation.signs 17 0xa195a971a195a971a195a971a19561526532a971a1956593a9716390a195a9719051)) = box18909_10_gram74_run0 := by decide +kernel

private theorem box18909_10_gram74_run : box18909_10_gram73_left.bind (run row18909Orientation.signs 17 0xa195a971a195a971a195a971a19561526532a971a1956593a9716390a195a9719051) = box18909_10_gram74_run0 :=
  box18909_10_gram74_run0_eq

private def box18909_10_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram74_run0 0 0 1 9 (39300769117403) false).map Grid.toRows)
private def box18909_10_gram74_left : Option (Grid 12) := box18909_10_gram74_leftRows.map Grid.ofRows
private theorem box18909_10_gram74_left_eq : splitChild? row18909Orientation.signs box18909_10_gram74_run0 0 0 1 9 (39300769117403) false = box18909_10_gram74_left := by decide +kernel

private def box18909_10_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram74_run0 0 0 1 9 (39300769117403) true).map Grid.toRows)
private def box18909_10_gram74_right : Option (Grid 12) := box18909_10_gram74_rightRows.map Grid.ofRows
private theorem box18909_10_gram74_right_eq : splitChild? row18909Orientation.signs box18909_10_gram74_run0 0 0 1 9 (39300769117403) true = box18909_10_gram74_right := by decide +kernel

private def box18909_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram74_left.bind (run row18909Orientation.signs 32 0x856086ba85a9a6b8a8b6a89586959865865365326032a691a9719840321086ba85a9a8b62196a89586956395a195619585949853865392536532a691a9719051405185415031502198402130321021966395a195619561947193925381436532549153914391a9719031))).map Grid.toRows)
private def box18909_10_gram75_run0 : Option (Grid 12) := box18909_10_gram75_run0Rows.map Grid.ofRows
private theorem box18909_10_gram75_run0_eq : (box18909_10_gram74_left.bind (run row18909Orientation.signs 32 0x856086ba85a9a6b8a8b6a89586959865865365326032a691a9719840321086ba85a9a8b62196a89586956395a195619585949853865392536532a691a9719051405185415031502198402130321021966395a195619561947193925381436532549153914391a9719031)) = box18909_10_gram75_run0 := by decide +kernel

private def box18909_10_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram75_run0.bind (run row18909Orientation.signs 21 0x856086ba85a9a6b8a8b6a89586959865865365326032a691a9719840321086ba85a9a8b62196a8958695))).map Grid.toRows)
private def box18909_10_gram75_run32 : Option (Grid 12) := box18909_10_gram75_run32Rows.map Grid.ofRows
private theorem box18909_10_gram75_run32_eq : (box18909_10_gram75_run0.bind (run row18909Orientation.signs 21 0x856086ba85a9a6b8a8b6a89586959865865365326032a691a9719840321086ba85a9a8b62196a8958695)) = box18909_10_gram75_run32 := by decide +kernel

private theorem box18909_10_gram75_run : box18909_10_gram74_left.bind (run row18909Orientation.signs 53 0x856086ba85a9a6b8a8b6a89586959865865365326032a691a9719840321086ba85a9a8b62196a89586956395a195619585949853865392536532a691a9719051405185415031502198402130321021966395a195619561947193925381436532549153914391a9719031) = box18909_10_gram75_run32 :=
  run_from_eq row18909Orientation.signs 32 21 0x856086ba85a9a6b8a8b6a89586959865865365326032a691a9719840321086ba85a9a8b62196a89586956395a195619585949853865392536532a691a9719051405185415031502198402130321021966395a195619561947193925381436532549153914391a9719031 box18909_10_gram75_run0_eq (box18909_10_gram75_run32_eq)

def box18909_10_gram75 : Tree 12 := .close 53 0x856086ba85a9a6b8a8b6a89586959865865365326032a691a9719840321086ba85a9a8b62196a89586956395a195619585949853865392536532a691a9719051405185415031502198402130321021966395a195619561947193925381436532549153914391a9719031
private theorem box18909_10_gram75_checked : box18909_10_gram75.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram74_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram75_run (by decide +kernel)

private def box18909_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram74_right.bind (run row18909Orientation.signs 8 0x31202196619561946453925354914391))).map Grid.toRows)
private def box18909_10_gram76_run0 : Option (Grid 12) := box18909_10_gram76_run0Rows.map Grid.ofRows
private theorem box18909_10_gram76_run0_eq : (box18909_10_gram74_right.bind (run row18909Orientation.signs 8 0x31202196619561946453925354914391)) = box18909_10_gram76_run0 := by decide +kernel

private theorem box18909_10_gram76_run : box18909_10_gram74_right.bind (run row18909Orientation.signs 8 0x31202196619561946453925354914391) = box18909_10_gram76_run0 :=
  box18909_10_gram76_run0_eq

def box18909_10_gram76 : Tree 12 := .close 8 0x31202196619561946453925354914391
private theorem box18909_10_gram76_checked : box18909_10_gram76.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram74_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram76_run (by decide +kernel)

def box18909_10_gram74 : Tree 12 := .split 17 0xa195a971a195a971a195a971a19561526532a971a1956593a9716390a195a9719051 1 9 (39300769117403) box18909_10_gram75 box18909_10_gram76
private theorem box18909_10_gram74_checked : box18909_10_gram74.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram73_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram74_run box18909_10_gram74_left_eq box18909_10_gram74_right_eq box18909_10_gram75_checked box18909_10_gram76_checked

private def box18909_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram73_right.bind (run row18909Orientation.signs 15 0xa195a971a195a9716395a195619561526532a9716390a1956593a9719051))).map Grid.toRows)
private def box18909_10_gram77_run0 : Option (Grid 12) := box18909_10_gram77_run0Rows.map Grid.ofRows
private theorem box18909_10_gram77_run0_eq : (box18909_10_gram73_right.bind (run row18909Orientation.signs 15 0xa195a971a195a9716395a195619561526532a9716390a1956593a9719051)) = box18909_10_gram77_run0 := by decide +kernel

private theorem box18909_10_gram77_run : box18909_10_gram73_right.bind (run row18909Orientation.signs 15 0xa195a971a195a9716395a195619561526532a9716390a1956593a9719051) = box18909_10_gram77_run0 :=
  box18909_10_gram77_run0_eq

private def box18909_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram77_run0 0 0 1 9 (39300769117403) false).map Grid.toRows)
private def box18909_10_gram77_left : Option (Grid 12) := box18909_10_gram77_leftRows.map Grid.ofRows
private theorem box18909_10_gram77_left_eq : splitChild? row18909Orientation.signs box18909_10_gram77_run0 0 0 1 9 (39300769117403) false = box18909_10_gram77_left := by decide +kernel

private def box18909_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram77_run0 0 0 1 9 (39300769117403) true).map Grid.toRows)
private def box18909_10_gram77_right : Option (Grid 12) := box18909_10_gram77_rightRows.map Grid.ofRows
private theorem box18909_10_gram77_right_eq : splitChild? row18909Orientation.signs box18909_10_gram77_run0 0 0 1 9 (39300769117403) true = box18909_10_gram77_right := by decide +kernel

private def box18909_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram77_left.bind (run row18909Orientation.signs 32 0x61838143617272a17691a29143212130321086baa6b8a8b642966395865392532153854365326132a891a691a9719251432143802130321086baa8b64296a895869564956395a195619598538653925321536472653272a1a69176917491a2917291a9719251425140518541503198407230213032104296a195619471939253215381436491549153914391a97192519031))).map Grid.toRows)
private def box18909_10_gram78_run0 : Option (Grid 12) := box18909_10_gram78_run0Rows.map Grid.ofRows
private theorem box18909_10_gram78_run0_eq : (box18909_10_gram77_left.bind (run row18909Orientation.signs 32 0x61838143617272a17691a29143212130321086baa6b8a8b642966395865392532153854365326132a891a691a9719251432143802130321086baa8b64296a895869564956395a195619598538653925321536472653272a1a69176917491a2917291a9719251425140518541503198407230213032104296a195619471939253215381436491549153914391a97192519031)) = box18909_10_gram78_run0 := by decide +kernel

private def box18909_10_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram78_run0.bind (run row18909Orientation.signs 32 0x61838143617272a17691a29143212130321086baa6b8a8b642966395865392532153854365326132a891a691a9719251432143802130321086baa8b64296a895869564956395a19561959853865392532153))).map Grid.toRows)
private def box18909_10_gram78_run32 : Option (Grid 12) := box18909_10_gram78_run32Rows.map Grid.ofRows
private theorem box18909_10_gram78_run32_eq : (box18909_10_gram78_run0.bind (run row18909Orientation.signs 32 0x61838143617272a17691a29143212130321086baa6b8a8b642966395865392532153854365326132a891a691a9719251432143802130321086baa8b64296a895869564956395a19561959853865392532153)) = box18909_10_gram78_run32 := by decide +kernel

private def box18909_10_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram78_run32.bind (run row18909Orientation.signs 9 0x61838143617272a17691a291432121303210))).map Grid.toRows)
private def box18909_10_gram78_run64 : Option (Grid 12) := box18909_10_gram78_run64Rows.map Grid.ofRows
private theorem box18909_10_gram78_run64_eq : (box18909_10_gram78_run32.bind (run row18909Orientation.signs 9 0x61838143617272a17691a291432121303210)) = box18909_10_gram78_run64 := by decide +kernel

private theorem box18909_10_gram78_run : box18909_10_gram77_left.bind (run row18909Orientation.signs 73 0x61838143617272a17691a29143212130321086baa6b8a8b642966395865392532153854365326132a891a691a9719251432143802130321086baa8b64296a895869564956395a195619598538653925321536472653272a1a69176917491a2917291a9719251425140518541503198407230213032104296a195619471939253215381436491549153914391a97192519031) = box18909_10_gram78_run64 :=
  run_from_eq row18909Orientation.signs 32 41 0x61838143617272a17691a29143212130321086baa6b8a8b642966395865392532153854365326132a891a691a9719251432143802130321086baa8b64296a895869564956395a195619598538653925321536472653272a1a69176917491a2917291a9719251425140518541503198407230213032104296a195619471939253215381436491549153914391a97192519031 box18909_10_gram78_run0_eq (run_from_eq row18909Orientation.signs 32 9 0x61838143617272a17691a29143212130321086baa6b8a8b642966395865392532153854365326132a891a691a9719251432143802130321086baa8b64296a895869564956395a19561959853865392532153 box18909_10_gram78_run32_eq (box18909_10_gram78_run64_eq))

def box18909_10_gram78 : Tree 12 := .close 73 0x61838143617272a17691a29143212130321086baa6b8a8b642966395865392532153854365326132a891a691a9719251432143802130321086baa8b64296a895869564956395a195619598538653925321536472653272a1a69176917491a2917291a9719251425140518541503198407230213032104296a195619471939253215381436491549153914391a97192519031
private theorem box18909_10_gram78_checked : box18909_10_gram78.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram77_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram78_run (by decide +kernel)

private def box18909_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram77_right.bind (run row18909Orientation.signs 9 0x312021966195619464539253549153914391))).map Grid.toRows)
private def box18909_10_gram79_run0 : Option (Grid 12) := box18909_10_gram79_run0Rows.map Grid.ofRows
private theorem box18909_10_gram79_run0_eq : (box18909_10_gram77_right.bind (run row18909Orientation.signs 9 0x312021966195619464539253549153914391)) = box18909_10_gram79_run0 := by decide +kernel

private theorem box18909_10_gram79_run : box18909_10_gram77_right.bind (run row18909Orientation.signs 9 0x312021966195619464539253549153914391) = box18909_10_gram79_run0 :=
  box18909_10_gram79_run0_eq

def box18909_10_gram79 : Tree 12 := .close 9 0x312021966195619464539253549153914391
private theorem box18909_10_gram79_checked : box18909_10_gram79.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram77_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram79_run (by decide +kernel)

def box18909_10_gram77 : Tree 12 := .split 15 0xa195a971a195a9716395a195619561526532a9716390a1956593a9719051 1 9 (39300769117403) box18909_10_gram78 box18909_10_gram79
private theorem box18909_10_gram77_checked : box18909_10_gram77.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram73_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram77_run box18909_10_gram77_left_eq box18909_10_gram77_right_eq box18909_10_gram78_checked box18909_10_gram79_checked

def box18909_10_gram73 : Tree 12 := .split 6 0x63906397a175759371939031 5 9 (47763369011857) box18909_10_gram74 box18909_10_gram77
private theorem box18909_10_gram73_checked : box18909_10_gram73.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram72_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram73_run box18909_10_gram73_left_eq box18909_10_gram73_right_eq box18909_10_gram74_checked box18909_10_gram77_checked

private def box18909_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram72_right.bind (run row18909Orientation.signs 7 0x7291725190517593925353919031))).map Grid.toRows)
private def box18909_10_gram80_run0 : Option (Grid 12) := box18909_10_gram80_run0Rows.map Grid.ofRows
private theorem box18909_10_gram80_run0_eq : (box18909_10_gram72_right.bind (run row18909Orientation.signs 7 0x7291725190517593925353919031)) = box18909_10_gram80_run0 := by decide +kernel

private theorem box18909_10_gram80_run : box18909_10_gram72_right.bind (run row18909Orientation.signs 7 0x7291725190517593925353919031) = box18909_10_gram80_run0 :=
  box18909_10_gram80_run0_eq

private def box18909_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram80_run0 0 0 5 9 (47763369011857) false).map Grid.toRows)
private def box18909_10_gram80_left : Option (Grid 12) := box18909_10_gram80_leftRows.map Grid.ofRows
private theorem box18909_10_gram80_left_eq : splitChild? row18909Orientation.signs box18909_10_gram80_run0 0 0 5 9 (47763369011857) false = box18909_10_gram80_left := by decide +kernel

private def box18909_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram80_run0 0 0 5 9 (47763369011857) true).map Grid.toRows)
private def box18909_10_gram80_right : Option (Grid 12) := box18909_10_gram80_rightRows.map Grid.ofRows
private theorem box18909_10_gram80_right_eq : splitChild? row18909Orientation.signs box18909_10_gram80_run0 0 0 5 9 (47763369011857) true = box18909_10_gram80_right := by decide +kernel

private def box18909_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram80_left.bind (run row18909Orientation.signs 25 0x2196925361727691213032106195729392532153615265322130321076936593215363926390213032109253215353919051))).map Grid.toRows)
private def box18909_10_gram81_run0 : Option (Grid 12) := box18909_10_gram81_run0Rows.map Grid.ofRows
private theorem box18909_10_gram81_run0_eq : (box18909_10_gram80_left.bind (run row18909Orientation.signs 25 0x2196925361727691213032106195729392532153615265322130321076936593215363926390213032109253215353919051)) = box18909_10_gram81_run0 := by decide +kernel

private theorem box18909_10_gram81_run : box18909_10_gram80_left.bind (run row18909Orientation.signs 25 0x2196925361727691213032106195729392532153615265322130321076936593215363926390213032109253215353919051) = box18909_10_gram81_run0 :=
  box18909_10_gram81_run0_eq

private def box18909_10_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram81_run0 0 0 1 9 (39300769117403) false).map Grid.toRows)
private def box18909_10_gram81_left : Option (Grid 12) := box18909_10_gram81_leftRows.map Grid.ofRows
private theorem box18909_10_gram81_left_eq : splitChild? row18909Orientation.signs box18909_10_gram81_run0 0 0 1 9 (39300769117403) false = box18909_10_gram81_left := by decide +kernel

private def box18909_10_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram81_run0 0 0 1 9 (39300769117403) true).map Grid.toRows)
private def box18909_10_gram81_right : Option (Grid 12) := box18909_10_gram81_rightRows.map Grid.ofRows
private theorem box18909_10_gram81_right_eq : splitChild? row18909Orientation.signs box18909_10_gram81_run0 0 0 1 9 (39300769117403) true = box18909_10_gram81_right := by decide +kernel

private def box18909_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram81_left.bind (run row18909Orientation.signs 32 0x829698538653854365325432923182314321438085402130321042966495215381436472653274917291435192514251405185419231503143215021213032104296925321536491549153914391925121303210))).map Grid.toRows)
private def box18909_10_gram82_run0 : Option (Grid 12) := box18909_10_gram82_run0Rows.map Grid.ofRows
private theorem box18909_10_gram82_run0_eq : (box18909_10_gram81_left.bind (run row18909Orientation.signs 32 0x829698538653854365325432923182314321438085402130321042966495215381436472653274917291435192514251405185419231503143215021213032104296925321536491549153914391925121303210)) = box18909_10_gram82_run0 := by decide +kernel

private def box18909_10_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram82_run0.bind (run row18909Orientation.signs 10 0x8296985386538543653254329231823143214380))).map Grid.toRows)
private def box18909_10_gram82_run32 : Option (Grid 12) := box18909_10_gram82_run32Rows.map Grid.ofRows
private theorem box18909_10_gram82_run32_eq : (box18909_10_gram82_run0.bind (run row18909Orientation.signs 10 0x8296985386538543653254329231823143214380)) = box18909_10_gram82_run32 := by decide +kernel

private theorem box18909_10_gram82_run : box18909_10_gram81_left.bind (run row18909Orientation.signs 42 0x829698538653854365325432923182314321438085402130321042966495215381436472653274917291435192514251405185419231503143215021213032104296925321536491549153914391925121303210) = box18909_10_gram82_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0x829698538653854365325432923182314321438085402130321042966495215381436472653274917291435192514251405185419231503143215021213032104296925321536491549153914391925121303210 box18909_10_gram82_run0_eq (box18909_10_gram82_run32_eq)

def box18909_10_gram82 : Tree 12 := .close 42 0x829698538653854365325432923182314321438085402130321042966495215381436472653274917291435192514251405185419231503143215021213032104296925321536491549153914391925121303210
private theorem box18909_10_gram82_checked : box18909_10_gram82.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram81_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram82_run (by decide +kernel)

private def box18909_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram81_right.bind (run row18909Orientation.signs 7 0x2196619561946453549153914391))).map Grid.toRows)
private def box18909_10_gram83_run0 : Option (Grid 12) := box18909_10_gram83_run0Rows.map Grid.ofRows
private theorem box18909_10_gram83_run0_eq : (box18909_10_gram81_right.bind (run row18909Orientation.signs 7 0x2196619561946453549153914391)) = box18909_10_gram83_run0 := by decide +kernel

private theorem box18909_10_gram83_run : box18909_10_gram81_right.bind (run row18909Orientation.signs 7 0x2196619561946453549153914391) = box18909_10_gram83_run0 :=
  box18909_10_gram83_run0_eq

def box18909_10_gram83 : Tree 12 := .close 7 0x2196619561946453549153914391
private theorem box18909_10_gram83_checked : box18909_10_gram83.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram81_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram83_run (by decide +kernel)

def box18909_10_gram81 : Tree 12 := .split 25 0x2196925361727691213032106195729392532153615265322130321076936593215363926390213032109253215353919051 1 9 (39300769117403) box18909_10_gram82 box18909_10_gram83
private theorem box18909_10_gram81_checked : box18909_10_gram81.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram80_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram81_run box18909_10_gram81_left_eq box18909_10_gram81_right_eq box18909_10_gram82_checked box18909_10_gram83_checked

private def box18909_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram80_right.bind (run row18909Orientation.signs 16 0x4296649372939253215363926152653292512130321076936593215353916390))).map Grid.toRows)
private def box18909_10_gram84_run0 : Option (Grid 12) := box18909_10_gram84_run0Rows.map Grid.ofRows
private theorem box18909_10_gram84_run0_eq : (box18909_10_gram80_right.bind (run row18909Orientation.signs 16 0x4296649372939253215363926152653292512130321076936593215353916390)) = box18909_10_gram84_run0 := by decide +kernel

private theorem box18909_10_gram84_run : box18909_10_gram80_right.bind (run row18909Orientation.signs 16 0x4296649372939253215363926152653292512130321076936593215353916390) = box18909_10_gram84_run0 :=
  box18909_10_gram84_run0_eq

private def box18909_10_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram84_run0 0 0 1 9 (39300769117403) false).map Grid.toRows)
private def box18909_10_gram84_left : Option (Grid 12) := box18909_10_gram84_leftRows.map Grid.ofRows
private theorem box18909_10_gram84_left_eq : splitChild? row18909Orientation.signs box18909_10_gram84_run0 0 0 1 9 (39300769117403) false = box18909_10_gram84_left := by decide +kernel

private def box18909_10_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram84_run0 0 0 1 9 (39300769117403) true).map Grid.toRows)
private def box18909_10_gram84_right : Option (Grid 12) := box18909_10_gram84_rightRows.map Grid.ofRows
private theorem box18909_10_gram84_right_eq : splitChild? row18909Orientation.signs box18909_10_gram84_run0 0 0 1 9 (39300769117403) true = box18909_10_gram84_right := by decide +kernel

private def box18909_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram84_left.bind (run row18909Orientation.signs 25 0x6183865385438143639261929251854192315321432121303210429621936472653276917491549172913291925192314231))).map Grid.toRows)
private def box18909_10_gram85_run0 : Option (Grid 12) := box18909_10_gram85_run0Rows.map Grid.ofRows
private theorem box18909_10_gram85_run0_eq : (box18909_10_gram84_left.bind (run row18909Orientation.signs 25 0x6183865385438143639261929251854192315321432121303210429621936472653276917491549172913291925192314231)) = box18909_10_gram85_run0 := by decide +kernel

private theorem box18909_10_gram85_run : box18909_10_gram84_left.bind (run row18909Orientation.signs 25 0x6183865385438143639261929251854192315321432121303210429621936472653276917491549172913291925192314231) = box18909_10_gram85_run0 :=
  box18909_10_gram85_run0_eq

def box18909_10_gram85 : Tree 12 := .close 25 0x6183865385438143639261929251854192315321432121303210429621936472653276917491549172913291925192314231
private theorem box18909_10_gram85_checked : box18909_10_gram85.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram84_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram85_run (by decide +kernel)

private def box18909_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram84_right.bind (run row18909Orientation.signs 12 0x219661949253647261727691749153919251423121303210))).map Grid.toRows)
private def box18909_10_gram86_run0 : Option (Grid 12) := box18909_10_gram86_run0Rows.map Grid.ofRows
private theorem box18909_10_gram86_run0_eq : (box18909_10_gram84_right.bind (run row18909Orientation.signs 12 0x219661949253647261727691749153919251423121303210)) = box18909_10_gram86_run0 := by decide +kernel

private theorem box18909_10_gram86_run : box18909_10_gram84_right.bind (run row18909Orientation.signs 12 0x219661949253647261727691749153919251423121303210) = box18909_10_gram86_run0 :=
  box18909_10_gram86_run0_eq

def box18909_10_gram86 : Tree 12 := .close 12 0x219661949253647261727691749153919251423121303210
private theorem box18909_10_gram86_checked : box18909_10_gram86.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram84_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram86_run (by decide +kernel)

def box18909_10_gram84 : Tree 12 := .split 16 0x4296649372939253215363926152653292512130321076936593215353916390 1 9 (39300769117403) box18909_10_gram85 box18909_10_gram86
private theorem box18909_10_gram84_checked : box18909_10_gram84.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram80_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram84_run box18909_10_gram84_left_eq box18909_10_gram84_right_eq box18909_10_gram85_checked box18909_10_gram86_checked

def box18909_10_gram80 : Tree 12 := .split 7 0x7291725190517593925353919031 5 9 (47763369011857) box18909_10_gram81 box18909_10_gram84
private theorem box18909_10_gram80_checked : box18909_10_gram80.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram72_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram80_run box18909_10_gram80_left_eq box18909_10_gram80_right_eq box18909_10_gram81_checked box18909_10_gram84_checked

def box18909_10_gram72 : Tree 12 := .split 3 0x425161945491 3 9 (-81581350341830) box18909_10_gram73 box18909_10_gram80
private theorem box18909_10_gram72_checked : box18909_10_gram72.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram71_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram72_run box18909_10_gram72_left_eq box18909_10_gram72_right_eq box18909_10_gram73_checked box18909_10_gram80_checked

private def box18909_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram71_right.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_10_gram87_run0 : Option (Grid 12) := box18909_10_gram87_run0Rows.map Grid.ofRows
private theorem box18909_10_gram87_run0_eq : (box18909_10_gram71_right.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_10_gram87_run0 := by decide +kernel

private theorem box18909_10_gram87_run : box18909_10_gram71_right.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_10_gram87_run0 :=
  box18909_10_gram87_run0_eq

private def box18909_10_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram87_run0 0 0 3 9 (-81581350341830) false).map Grid.toRows)
private def box18909_10_gram87_left : Option (Grid 12) := box18909_10_gram87_leftRows.map Grid.ofRows
private theorem box18909_10_gram87_left_eq : splitChild? row18909Orientation.signs box18909_10_gram87_run0 0 0 3 9 (-81581350341830) false = box18909_10_gram87_left := by decide +kernel

private def box18909_10_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram87_run0 0 0 3 9 (-81581350341830) true).map Grid.toRows)
private def box18909_10_gram87_right : Option (Grid 12) := box18909_10_gram87_rightRows.map Grid.ofRows
private theorem box18909_10_gram87_right_eq : splitChild? row18909Orientation.signs box18909_10_gram87_run0 0 0 3 9 (-81581350341830) true = box18909_10_gram87_right := by decide +kernel

private def box18909_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram87_left.bind (run row18909Orientation.signs 30 0x219661959165619492636453925361526532659163912130321021966395619464539253615265326390213032106397659321535391439190316390))).map Grid.toRows)
private def box18909_10_gram88_run0 : Option (Grid 12) := box18909_10_gram88_run0Rows.map Grid.ofRows
private theorem box18909_10_gram88_run0_eq : (box18909_10_gram87_left.bind (run row18909Orientation.signs 30 0x219661959165619492636453925361526532659163912130321021966395619464539253615265326390213032106397659321535391439190316390)) = box18909_10_gram88_run0 := by decide +kernel

private theorem box18909_10_gram88_run : box18909_10_gram87_left.bind (run row18909Orientation.signs 30 0x219661959165619492636453925361526532659163912130321021966395619464539253615265326390213032106397659321535391439190316390) = box18909_10_gram88_run0 :=
  box18909_10_gram88_run0_eq

def box18909_10_gram88 : Tree 12 := .close 30 0x219661959165619492636453925361526532659163912130321021966395619464539253615265326390213032106397659321535391439190316390
private theorem box18909_10_gram88_checked : box18909_10_gram88.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram87_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram88_run (by decide +kernel)

private def box18909_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram87_right.bind (run row18909Orientation.signs 1 0x4391))).map Grid.toRows)
private def box18909_10_gram89_run0 : Option (Grid 12) := box18909_10_gram89_run0Rows.map Grid.ofRows
private theorem box18909_10_gram89_run0_eq : (box18909_10_gram87_right.bind (run row18909Orientation.signs 1 0x4391)) = box18909_10_gram89_run0 := by decide +kernel

private theorem box18909_10_gram89_run : box18909_10_gram87_right.bind (run row18909Orientation.signs 1 0x4391) = box18909_10_gram89_run0 :=
  box18909_10_gram89_run0_eq

private def box18909_10_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram89_run0 0 0 5 9 (47763369011857) false).map Grid.toRows)
private def box18909_10_gram89_left : Option (Grid 12) := box18909_10_gram89_leftRows.map Grid.ofRows
private theorem box18909_10_gram89_left_eq : splitChild? row18909Orientation.signs box18909_10_gram89_run0 0 0 5 9 (47763369011857) false = box18909_10_gram89_left := by decide +kernel

private def box18909_10_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram89_run0 0 0 5 9 (47763369011857) true).map Grid.toRows)
private def box18909_10_gram89_right : Option (Grid 12) := box18909_10_gram89_rightRows.map Grid.ofRows
private theorem box18909_10_gram89_right_eq : splitChild? row18909Orientation.signs box18909_10_gram89_run0 0 0 5 9 (47763369011857) true = box18909_10_gram89_right := by decide +kernel

private def box18909_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram89_left.bind (run row18909Orientation.signs 26 0x21966195916565946194645363926152653265916391213061946593649361939253639263903210925321536052905150315391))).map Grid.toRows)
private def box18909_10_gram90_run0 : Option (Grid 12) := box18909_10_gram90_run0Rows.map Grid.ofRows
private theorem box18909_10_gram90_run0_eq : (box18909_10_gram89_left.bind (run row18909Orientation.signs 26 0x21966195916565946194645363926152653265916391213061946593649361939253639263903210925321536052905150315391)) = box18909_10_gram90_run0 := by decide +kernel

private theorem box18909_10_gram90_run : box18909_10_gram89_left.bind (run row18909Orientation.signs 26 0x21966195916565946194645363926152653265916391213061946593649361939253639263903210925321536052905150315391) = box18909_10_gram90_run0 :=
  box18909_10_gram90_run0_eq

def box18909_10_gram90 : Tree 12 := .close 26 0x21966195916565946194645363926152653265916391213061946593649361939253639263903210925321536052905150315391
private theorem box18909_10_gram90_checked : box18909_10_gram90.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram89_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram90_run (by decide +kernel)

private def box18909_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram89_right.bind (run row18909Orientation.signs 4 0x6390609292539051))).map Grid.toRows)
private def box18909_10_gram91_run0 : Option (Grid 12) := box18909_10_gram91_run0Rows.map Grid.ofRows
private theorem box18909_10_gram91_run0_eq : (box18909_10_gram89_right.bind (run row18909Orientation.signs 4 0x6390609292539051)) = box18909_10_gram91_run0 := by decide +kernel

private theorem box18909_10_gram91_run : box18909_10_gram89_right.bind (run row18909Orientation.signs 4 0x6390609292539051) = box18909_10_gram91_run0 :=
  box18909_10_gram91_run0_eq

private def box18909_10_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram91_run0 0 0 1 9 (69090869623711) false).map Grid.toRows)
private def box18909_10_gram91_left : Option (Grid 12) := box18909_10_gram91_leftRows.map Grid.ofRows
private theorem box18909_10_gram91_left_eq : splitChild? row18909Orientation.signs box18909_10_gram91_run0 0 0 1 9 (69090869623711) false = box18909_10_gram91_left := by decide +kernel

private def box18909_10_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram91_run0 0 0 1 9 (69090869623711) true).map Grid.toRows)
private def box18909_10_gram91_right : Option (Grid 12) := box18909_10_gram91_rightRows.map Grid.ofRows
private theorem box18909_10_gram91_right_eq : splitChild? row18909Orientation.signs box18909_10_gram91_run0 0 0 1 9 (69090869623711) true = box18909_10_gram91_right := by decide +kernel

private def box18909_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram91_left.bind (run row18909Orientation.signs 21 0x219661956194645392536392615265326391639021303210619465936493925321535491539143919031))).map Grid.toRows)
private def box18909_10_gram92_run0 : Option (Grid 12) := box18909_10_gram92_run0Rows.map Grid.ofRows
private theorem box18909_10_gram92_run0_eq : (box18909_10_gram91_left.bind (run row18909Orientation.signs 21 0x219661956194645392536392615265326391639021303210619465936493925321535491539143919031)) = box18909_10_gram92_run0 := by decide +kernel

private theorem box18909_10_gram92_run : box18909_10_gram91_left.bind (run row18909Orientation.signs 21 0x219661956194645392536392615265326391639021303210619465936493925321535491539143919031) = box18909_10_gram92_run0 :=
  box18909_10_gram92_run0_eq

def box18909_10_gram92 : Tree 12 := .close 21 0x219661956194645392536392615265326391639021303210619465936493925321535491539143919031
private theorem box18909_10_gram92_checked : box18909_10_gram92.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram91_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram92_run (by decide +kernel)

private def box18909_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram91_right.bind (run row18909Orientation.signs 15 0x916561946453615265326391639032106194659364932153539143919051))).map Grid.toRows)
private def box18909_10_gram93_run0 : Option (Grid 12) := box18909_10_gram93_run0Rows.map Grid.ofRows
private theorem box18909_10_gram93_run0_eq : (box18909_10_gram91_right.bind (run row18909Orientation.signs 15 0x916561946453615265326391639032106194659364932153539143919051)) = box18909_10_gram93_run0 := by decide +kernel

private theorem box18909_10_gram93_run : box18909_10_gram91_right.bind (run row18909Orientation.signs 15 0x916561946453615265326391639032106194659364932153539143919051) = box18909_10_gram93_run0 :=
  box18909_10_gram93_run0_eq

def box18909_10_gram93 : Tree 12 := .close 15 0x916561946453615265326391639032106194659364932153539143919051
private theorem box18909_10_gram93_checked : box18909_10_gram93.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram91_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram93_run (by decide +kernel)

def box18909_10_gram91 : Tree 12 := .split 4 0x6390609292539051 1 9 (69090869623711) box18909_10_gram92 box18909_10_gram93
private theorem box18909_10_gram91_checked : box18909_10_gram91.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram89_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram91_run box18909_10_gram91_left_eq box18909_10_gram91_right_eq box18909_10_gram92_checked box18909_10_gram93_checked

def box18909_10_gram89 : Tree 12 := .split 1 0x4391 5 9 (47763369011857) box18909_10_gram90 box18909_10_gram91
private theorem box18909_10_gram89_checked : box18909_10_gram89.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram87_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram89_run box18909_10_gram89_left_eq box18909_10_gram89_right_eq box18909_10_gram90_checked box18909_10_gram91_checked

def box18909_10_gram87 : Tree 12 := .split 3 0x435154919051 3 9 (-81581350341830) box18909_10_gram88 box18909_10_gram89
private theorem box18909_10_gram87_checked : box18909_10_gram87.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram71_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram87_run box18909_10_gram87_left_eq box18909_10_gram87_right_eq box18909_10_gram88_checked box18909_10_gram89_checked

def box18909_10_gram71 : Tree 12 := .split 0 0x0 1 9 (54195819370557) box18909_10_gram72 box18909_10_gram87
theorem box18909_10_gram71_checked : box18909_10_gram71.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram71_run box18909_10_gram71_left_eq box18909_10_gram71_right_eq box18909_10_gram72_checked box18909_10_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
