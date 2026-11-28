module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

/-! # Gram checks for row 18909 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_13_gram75_run : box18909_13_gram57_right.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram57_right :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram57_right

private def box18909_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram57_right 0 0 1 9 (56644980149177) false).map Grid.toRows)
private def box18909_13_gram75_left : Option (Grid 12) := box18909_13_gram75_leftRows.map Grid.ofRows
private theorem box18909_13_gram75_left_eq : splitChild? row18909Orientation.signs box18909_13_gram57_right 0 0 1 9 (56644980149177) false = box18909_13_gram75_left := by decide +kernel

private def box18909_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram57_right 0 0 1 9 (56644980149177) true).map Grid.toRows)
private def box18909_13_gram75_right : Option (Grid 12) := box18909_13_gram75_rightRows.map Grid.ofRows
private theorem box18909_13_gram75_right_eq : splitChild? row18909Orientation.signs box18909_13_gram57_right 0 0 1 9 (56644980149177) true = box18909_13_gram75_right := by decide +kernel

private def box18909_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram75_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_13_gram76_run0 : Option (Grid 12) := box18909_13_gram76_run0Rows.map Grid.ofRows
private theorem box18909_13_gram76_run0_eq : (box18909_13_gram75_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_13_gram76_run0 := by decide +kernel

private theorem box18909_13_gram76_run : box18909_13_gram75_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_13_gram76_run0 :=
  box18909_13_gram76_run0_eq

private def box18909_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram76_run0 0 0 3 9 (-83229669951612) false).map Grid.toRows)
private def box18909_13_gram76_left : Option (Grid 12) := box18909_13_gram76_leftRows.map Grid.ofRows
private theorem box18909_13_gram76_left_eq : splitChild? row18909Orientation.signs box18909_13_gram76_run0 0 0 3 9 (-83229669951612) false = box18909_13_gram76_left := by decide +kernel

private def box18909_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram76_run0 0 0 3 9 (-83229669951612) true).map Grid.toRows)
private def box18909_13_gram76_right : Option (Grid 12) := box18909_13_gram76_rightRows.map Grid.ofRows
private theorem box18909_13_gram76_right_eq : splitChild? row18909Orientation.signs box18909_13_gram76_run0 0 0 3 9 (-83229669951612) true = box18909_13_gram76_right := by decide +kernel

private def box18909_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram76_left.bind (run row18909Orientation.signs 8 0x63956152653265936390a39763979031))).map Grid.toRows)
private def box18909_13_gram77_run0 : Option (Grid 12) := box18909_13_gram77_run0Rows.map Grid.ofRows
private theorem box18909_13_gram77_run0_eq : (box18909_13_gram76_left.bind (run row18909Orientation.signs 8 0x63956152653265936390a39763979031)) = box18909_13_gram77_run0 := by decide +kernel

private theorem box18909_13_gram77_run : box18909_13_gram76_left.bind (run row18909Orientation.signs 8 0x63956152653265936390a39763979031) = box18909_13_gram77_run0 :=
  box18909_13_gram77_run0_eq

private def box18909_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram77_run0 0 0 5 9 (52626001453871) false).map Grid.toRows)
private def box18909_13_gram77_left : Option (Grid 12) := box18909_13_gram77_leftRows.map Grid.ofRows
private theorem box18909_13_gram77_left_eq : splitChild? row18909Orientation.signs box18909_13_gram77_run0 0 0 5 9 (52626001453871) false = box18909_13_gram77_left := by decide +kernel

private def box18909_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram77_run0 0 0 5 9 (52626001453871) true).map Grid.toRows)
private def box18909_13_gram77_right : Option (Grid 12) := box18909_13_gram77_rightRows.map Grid.ofRows
private theorem box18909_13_gram77_right_eq : splitChild? row18909Orientation.signs box18909_13_gram77_run0 0 0 5 9 (52626001453871) true = box18909_13_gram77_right := by decide +kernel

private def box18909_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram77_left.bind (run row18909Orientation.signs 2 0xa1757593))).map Grid.toRows)
private def box18909_13_gram78_run0 : Option (Grid 12) := box18909_13_gram78_run0Rows.map Grid.ofRows
private theorem box18909_13_gram78_run0_eq : (box18909_13_gram77_left.bind (run row18909Orientation.signs 2 0xa1757593)) = box18909_13_gram78_run0 := by decide +kernel

private theorem box18909_13_gram78_run : box18909_13_gram77_left.bind (run row18909Orientation.signs 2 0xa1757593) = box18909_13_gram78_run0 :=
  box18909_13_gram78_run0_eq

private def box18909_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram78_run0 0 0 1 9 (42163636125752) false).map Grid.toRows)
private def box18909_13_gram78_left : Option (Grid 12) := box18909_13_gram78_leftRows.map Grid.ofRows
private theorem box18909_13_gram78_left_eq : splitChild? row18909Orientation.signs box18909_13_gram78_run0 0 0 1 9 (42163636125752) false = box18909_13_gram78_left := by decide +kernel

private def box18909_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram78_run0 0 0 1 9 (42163636125752) true).map Grid.toRows)
private def box18909_13_gram78_right : Option (Grid 12) := box18909_13_gram78_rightRows.map Grid.ofRows
private theorem box18909_13_gram78_right_eq : splitChild? row18909Orientation.signs box18909_13_gram78_run0 0 0 1 9 (42163636125752) true = box18909_13_gram78_right := by decide +kernel

private def box18909_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram78_left.bind (run row18909Orientation.signs 32 0x213032106395a1952153a97121303210a1952153a971a195a971a195a971854121303210a19521538143a97143803210a195a97140515031502121303210619471932153549153914391))).map Grid.toRows)
private def box18909_13_gram79_run0 : Option (Grid 12) := box18909_13_gram79_run0Rows.map Grid.ofRows
private theorem box18909_13_gram79_run0_eq : (box18909_13_gram78_left.bind (run row18909Orientation.signs 32 0x213032106395a1952153a97121303210a1952153a971a195a971a195a971854121303210a19521538143a97143803210a195a97140515031502121303210619471932153549153914391)) = box18909_13_gram79_run0 := by decide +kernel

private def box18909_13_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram79_run0.bind (run row18909Orientation.signs 5 0x213032106395a1952153))).map Grid.toRows)
private def box18909_13_gram79_run32 : Option (Grid 12) := box18909_13_gram79_run32Rows.map Grid.ofRows
private theorem box18909_13_gram79_run32_eq : (box18909_13_gram79_run0.bind (run row18909Orientation.signs 5 0x213032106395a1952153)) = box18909_13_gram79_run32 := by decide +kernel

private theorem box18909_13_gram79_run : box18909_13_gram78_left.bind (run row18909Orientation.signs 37 0x213032106395a1952153a97121303210a1952153a971a195a971a195a971854121303210a19521538143a97143803210a195a97140515031502121303210619471932153549153914391) = box18909_13_gram79_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x213032106395a1952153a97121303210a1952153a971a195a971a195a971854121303210a19521538143a97143803210a195a97140515031502121303210619471932153549153914391 box18909_13_gram79_run0_eq (box18909_13_gram79_run32_eq)

private def box18909_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram79_run32 0 0 3 9 (-92487566259826) false).map Grid.toRows)
private def box18909_13_gram79_left : Option (Grid 12) := box18909_13_gram79_leftRows.map Grid.ofRows
private theorem box18909_13_gram79_left_eq : splitChild? row18909Orientation.signs box18909_13_gram79_run32 0 0 3 9 (-92487566259826) false = box18909_13_gram79_left := by decide +kernel

private def box18909_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram79_run32 0 0 3 9 (-92487566259826) true).map Grid.toRows)
private def box18909_13_gram79_right : Option (Grid 12) := box18909_13_gram79_rightRows.map Grid.ofRows
private theorem box18909_13_gram79_right_eq : splitChild? row18909Orientation.signs box18909_13_gram79_run32 0 0 3 9 (-92487566259826) true = box18909_13_gram79_right := by decide +kernel

private def box18909_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram79_left.bind (run row18909Orientation.signs 32 0xa862a2518231a680a8602130321086ba81a9a6b8a8b682b68695a1959865b265a0936093215365326032a891a691a391a971a671a071905185415031984021303210a39763978695639561957193a0937093985321538143a0526532a3915391439190519031502121303210))).map Grid.toRows)
private def box18909_13_gram80_run0 : Option (Grid 12) := box18909_13_gram80_run0Rows.map Grid.ofRows
private theorem box18909_13_gram80_run0_eq : (box18909_13_gram79_left.bind (run row18909Orientation.signs 32 0xa862a2518231a680a8602130321086ba81a9a6b8a8b682b68695a1959865b265a0936093215365326032a891a691a391a971a671a071905185415031984021303210a39763978695639561957193a0937093985321538143a0526532a3915391439190519031502121303210)) = box18909_13_gram80_run0 := by decide +kernel

private def box18909_13_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram80_run0.bind (run row18909Orientation.signs 22 0xa862a2518231a680a8602130321086ba81a9a6b8a8b682b68695a1959865b265a0936093215365326032a891))).map Grid.toRows)
private def box18909_13_gram80_run32 : Option (Grid 12) := box18909_13_gram80_run32Rows.map Grid.ofRows
private theorem box18909_13_gram80_run32_eq : (box18909_13_gram80_run0.bind (run row18909Orientation.signs 22 0xa862a2518231a680a8602130321086ba81a9a6b8a8b682b68695a1959865b265a0936093215365326032a891)) = box18909_13_gram80_run32 := by decide +kernel

private theorem box18909_13_gram80_run : box18909_13_gram79_left.bind (run row18909Orientation.signs 54 0xa862a2518231a680a8602130321086ba81a9a6b8a8b682b68695a1959865b265a0936093215365326032a891a691a391a971a671a071905185415031984021303210a39763978695639561957193a0937093985321538143a0526532a3915391439190519031502121303210) = box18909_13_gram80_run32 :=
  run_from_eq row18909Orientation.signs 32 22 0xa862a2518231a680a8602130321086ba81a9a6b8a8b682b68695a1959865b265a0936093215365326032a891a691a391a971a671a071905185415031984021303210a39763978695639561957193a0937093985321538143a0526532a3915391439190519031502121303210 box18909_13_gram80_run0_eq (box18909_13_gram80_run32_eq)

def box18909_13_gram80 : Tree 12 := .close 54 0xa862a2518231a680a8602130321086ba81a9a6b8a8b682b68695a1959865b265a0936093215365326032a891a691a391a971a671a071905185415031984021303210a39763978695639561957193a0937093985321538143a0526532a3915391439190519031502121303210
private theorem box18909_13_gram80_checked : box18909_13_gram80.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram79_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram80_run (by decide +kernel)

private def box18909_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram79_right.bind (run row18909Orientation.signs 31 0x9583856398629251823186ba85a9a8b68296639598658653925321536532a891a691a971a671984021303210639561957193985321536532539190519031))).map Grid.toRows)
private def box18909_13_gram81_run0 : Option (Grid 12) := box18909_13_gram81_run0Rows.map Grid.ofRows
private theorem box18909_13_gram81_run0_eq : (box18909_13_gram79_right.bind (run row18909Orientation.signs 31 0x9583856398629251823186ba85a9a8b68296639598658653925321536532a891a691a971a671984021303210639561957193985321536532539190519031)) = box18909_13_gram81_run0 := by decide +kernel

private theorem box18909_13_gram81_run : box18909_13_gram79_right.bind (run row18909Orientation.signs 31 0x9583856398629251823186ba85a9a8b68296639598658653925321536532a891a691a971a671984021303210639561957193985321536532539190519031) = box18909_13_gram81_run0 :=
  box18909_13_gram81_run0_eq

def box18909_13_gram81 : Tree 12 := .close 31 0x9583856398629251823186ba85a9a8b68296639598658653925321536532a891a691a971a671984021303210639561957193985321536532539190519031
private theorem box18909_13_gram81_checked : box18909_13_gram81.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram79_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram81_run (by decide +kernel)

def box18909_13_gram79 : Tree 12 := .split 37 0x213032106395a1952153a97121303210a1952153a971a195a971a195a971854121303210a19521538143a97143803210a195a97140515031502121303210619471932153549153914391 3 9 (-92487566259826) box18909_13_gram80 box18909_13_gram81
private theorem box18909_13_gram79_checked : box18909_13_gram79.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram78_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram79_run box18909_13_gram79_left_eq box18909_13_gram79_right_eq box18909_13_gram80_checked box18909_13_gram81_checked

private def box18909_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram78_right.bind (run row18909Orientation.signs 10 0x3120219661956194645392536532549153914391))).map Grid.toRows)
private def box18909_13_gram82_run0 : Option (Grid 12) := box18909_13_gram82_run0Rows.map Grid.ofRows
private theorem box18909_13_gram82_run0_eq : (box18909_13_gram78_right.bind (run row18909Orientation.signs 10 0x3120219661956194645392536532549153914391)) = box18909_13_gram82_run0 := by decide +kernel

private theorem box18909_13_gram82_run : box18909_13_gram78_right.bind (run row18909Orientation.signs 10 0x3120219661956194645392536532549153914391) = box18909_13_gram82_run0 :=
  box18909_13_gram82_run0_eq

def box18909_13_gram82 : Tree 12 := .close 10 0x3120219661956194645392536532549153914391
private theorem box18909_13_gram82_checked : box18909_13_gram82.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram78_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram82_run (by decide +kernel)

def box18909_13_gram78 : Tree 12 := .split 2 0xa1757593 1 9 (42163636125752) box18909_13_gram79 box18909_13_gram82
private theorem box18909_13_gram78_checked : box18909_13_gram78.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram77_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram78_run box18909_13_gram78_left_eq box18909_13_gram78_right_eq box18909_13_gram79_checked box18909_13_gram82_checked

private theorem box18909_13_gram83_run : box18909_13_gram77_right.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram77_right :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram77_right

private def box18909_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram77_right 0 0 1 9 (42163636125752) false).map Grid.toRows)
private def box18909_13_gram83_left : Option (Grid 12) := box18909_13_gram83_leftRows.map Grid.ofRows
private theorem box18909_13_gram83_left_eq : splitChild? row18909Orientation.signs box18909_13_gram77_right 0 0 1 9 (42163636125752) false = box18909_13_gram83_left := by decide +kernel

private def box18909_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram77_right 0 0 1 9 (42163636125752) true).map Grid.toRows)
private def box18909_13_gram83_right : Option (Grid 12) := box18909_13_gram83_rightRows.map Grid.ofRows
private theorem box18909_13_gram83_right_eq : splitChild? row18909Orientation.signs box18909_13_gram77_right 0 0 1 9 (42163636125752) true = box18909_13_gram83_right := by decide +kernel

private def box18909_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram83_left.bind (run row18909Orientation.signs 32 0x86baa8b6865321536532a891a691854186baa8b6321086baa8b686baa8b66395619598538653215381436532a891a691854143212130321086baa8b6429663956195985386539253215381436532a891a691a9719251854143212130321086baa8b64296a1956195985386539253215381436532a891a691a9719251854143212130321042966395a195619598539253215381436532a9719251854143212130321042966495a1959253215381436472653272a17691a291a9714231213032104296a19564917291a9719251438021303210a19561959253215365327491a9714051503121303210a19571932153549153914391))).map Grid.toRows)
private def box18909_13_gram84_run0 : Option (Grid 12) := box18909_13_gram84_run0Rows.map Grid.ofRows
private theorem box18909_13_gram84_run0_eq : (box18909_13_gram83_left.bind (run row18909Orientation.signs 32 0x86baa8b6865321536532a891a691854186baa8b6321086baa8b686baa8b66395619598538653215381436532a891a691854143212130321086baa8b6429663956195985386539253215381436532a891a691a9719251854143212130321086baa8b64296a1956195985386539253215381436532a891a691a9719251854143212130321042966395a195619598539253215381436532a9719251854143212130321042966495a1959253215381436472653272a17691a291a9714231213032104296a19564917291a9719251438021303210a19561959253215365327491a9714051503121303210a19571932153549153914391)) = box18909_13_gram84_run0 := by decide +kernel

private def box18909_13_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram84_run0.bind (run row18909Orientation.signs 32 0x86baa8b6865321536532a891a691854186baa8b6321086baa8b686baa8b66395619598538653215381436532a891a691854143212130321086baa8b6429663956195985386539253215381436532a891a691a9719251854143212130321086baa8b64296a1956195985386539253215381436532a891a691a9719251854143212130321042966395a195619598539253215381436532a9719251854143212130321042966495a1959253215381436472653272a1))).map Grid.toRows)
private def box18909_13_gram84_run32 : Option (Grid 12) := box18909_13_gram84_run32Rows.map Grid.ofRows
private theorem box18909_13_gram84_run32_eq : (box18909_13_gram84_run0.bind (run row18909Orientation.signs 32 0x86baa8b6865321536532a891a691854186baa8b6321086baa8b686baa8b66395619598538653215381436532a891a691854143212130321086baa8b6429663956195985386539253215381436532a891a691a9719251854143212130321086baa8b64296a1956195985386539253215381436532a891a691a9719251854143212130321042966395a195619598539253215381436532a9719251854143212130321042966495a1959253215381436472653272a1)) = box18909_13_gram84_run32 := by decide +kernel

private def box18909_13_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram84_run32.bind (run row18909Orientation.signs 32 0x86baa8b6865321536532a891a691854186baa8b6321086baa8b686baa8b66395619598538653215381436532a891a691854143212130321086baa8b6429663956195985386539253215381436532a891a691a9719251854143212130321086baa8b64296a1956195985386539253215381436532))).map Grid.toRows)
private def box18909_13_gram84_run64 : Option (Grid 12) := box18909_13_gram84_run64Rows.map Grid.ofRows
private theorem box18909_13_gram84_run64_eq : (box18909_13_gram84_run32.bind (run row18909Orientation.signs 32 0x86baa8b6865321536532a891a691854186baa8b6321086baa8b686baa8b66395619598538653215381436532a891a691854143212130321086baa8b6429663956195985386539253215381436532a891a691a9719251854143212130321086baa8b64296a1956195985386539253215381436532)) = box18909_13_gram84_run64 := by decide +kernel

private def box18909_13_gram84_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram84_run64.bind (run row18909Orientation.signs 26 0x86baa8b6865321536532a891a691854186baa8b6321086baa8b686baa8b66395619598538653215381436532a891a69185414321))).map Grid.toRows)
private def box18909_13_gram84_run96 : Option (Grid 12) := box18909_13_gram84_run96Rows.map Grid.ofRows
private theorem box18909_13_gram84_run96_eq : (box18909_13_gram84_run64.bind (run row18909Orientation.signs 26 0x86baa8b6865321536532a891a691854186baa8b6321086baa8b686baa8b66395619598538653215381436532a891a69185414321)) = box18909_13_gram84_run96 := by decide +kernel

private theorem box18909_13_gram84_run : box18909_13_gram83_left.bind (run row18909Orientation.signs 122 0x86baa8b6865321536532a891a691854186baa8b6321086baa8b686baa8b66395619598538653215381436532a891a691854143212130321086baa8b6429663956195985386539253215381436532a891a691a9719251854143212130321086baa8b64296a1956195985386539253215381436532a891a691a9719251854143212130321042966395a195619598539253215381436532a9719251854143212130321042966495a1959253215381436472653272a17691a291a9714231213032104296a19564917291a9719251438021303210a19561959253215365327491a9714051503121303210a19571932153549153914391) = box18909_13_gram84_run96 :=
  run_from_eq row18909Orientation.signs 32 90 0x86baa8b6865321536532a891a691854186baa8b6321086baa8b686baa8b66395619598538653215381436532a891a691854143212130321086baa8b6429663956195985386539253215381436532a891a691a9719251854143212130321086baa8b64296a1956195985386539253215381436532a891a691a9719251854143212130321042966395a195619598539253215381436532a9719251854143212130321042966495a1959253215381436472653272a17691a291a9714231213032104296a19564917291a9719251438021303210a19561959253215365327491a9714051503121303210a19571932153549153914391 box18909_13_gram84_run0_eq (run_from_eq row18909Orientation.signs 32 58 0x86baa8b6865321536532a891a691854186baa8b6321086baa8b686baa8b66395619598538653215381436532a891a691854143212130321086baa8b6429663956195985386539253215381436532a891a691a9719251854143212130321086baa8b64296a1956195985386539253215381436532a891a691a9719251854143212130321042966395a195619598539253215381436532a9719251854143212130321042966495a1959253215381436472653272a1 box18909_13_gram84_run32_eq (run_from_eq row18909Orientation.signs 32 26 0x86baa8b6865321536532a891a691854186baa8b6321086baa8b686baa8b66395619598538653215381436532a891a691854143212130321086baa8b6429663956195985386539253215381436532a891a691a9719251854143212130321086baa8b64296a1956195985386539253215381436532 box18909_13_gram84_run64_eq (box18909_13_gram84_run96_eq)))

private def box18909_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram84_run96 0 0 3 9 (-92487566259826) false).map Grid.toRows)
private def box18909_13_gram84_left : Option (Grid 12) := box18909_13_gram84_leftRows.map Grid.ofRows
private theorem box18909_13_gram84_left_eq : splitChild? row18909Orientation.signs box18909_13_gram84_run96 0 0 3 9 (-92487566259826) false = box18909_13_gram84_left := by decide +kernel

private def box18909_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram84_run96 0 0 3 9 (-92487566259826) true).map Grid.toRows)
private def box18909_13_gram84_right : Option (Grid 12) := box18909_13_gram84_rightRows.map Grid.ofRows
private theorem box18909_13_gram84_right_eq : splitChild? row18909Orientation.signs box18909_13_gram84_run96 0 0 3 9 (-92487566259826) true = box18909_13_gram84_right := by decide +kernel

private def box18909_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram84_left.bind (run row18909Orientation.signs 16 0x65a9a6b8a8b6a895986586536532a691a97186ba85a9639771939853a8919831))).map Grid.toRows)
private def box18909_13_gram85_run0 : Option (Grid 12) := box18909_13_gram85_run0Rows.map Grid.ofRows
private theorem box18909_13_gram85_run0_eq : (box18909_13_gram84_left.bind (run row18909Orientation.signs 16 0x65a9a6b8a8b6a895986586536532a691a97186ba85a9639771939853a8919831)) = box18909_13_gram85_run0 := by decide +kernel

private theorem box18909_13_gram85_run : box18909_13_gram84_left.bind (run row18909Orientation.signs 16 0x65a9a6b8a8b6a895986586536532a691a97186ba85a9639771939853a8919831) = box18909_13_gram85_run0 :=
  box18909_13_gram85_run0_eq

def box18909_13_gram85 : Tree 12 := .close 16 0x65a9a6b8a8b6a895986586536532a691a97186ba85a9639771939853a8919831
private theorem box18909_13_gram85_checked : box18909_13_gram85.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram84_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram85_run (by decide +kernel)

private def box18909_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram84_right.bind (run row18909Orientation.signs 23 0x928398629251923182312130321086baa8b68296a895986598a32193865363926532a39153919251923121303210))).map Grid.toRows)
private def box18909_13_gram86_run0 : Option (Grid 12) := box18909_13_gram86_run0Rows.map Grid.ofRows
private theorem box18909_13_gram86_run0_eq : (box18909_13_gram84_right.bind (run row18909Orientation.signs 23 0x928398629251923182312130321086baa8b68296a895986598a32193865363926532a39153919251923121303210)) = box18909_13_gram86_run0 := by decide +kernel

private theorem box18909_13_gram86_run : box18909_13_gram84_right.bind (run row18909Orientation.signs 23 0x928398629251923182312130321086baa8b68296a895986598a32193865363926532a39153919251923121303210) = box18909_13_gram86_run0 :=
  box18909_13_gram86_run0_eq

def box18909_13_gram86 : Tree 12 := .close 23 0x928398629251923182312130321086baa8b68296a895986598a32193865363926532a39153919251923121303210
private theorem box18909_13_gram86_checked : box18909_13_gram86.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram84_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram86_run (by decide +kernel)

def box18909_13_gram84 : Tree 12 := .split 122 0x86baa8b6865321536532a891a691854186baa8b6321086baa8b686baa8b66395619598538653215381436532a891a691854143212130321086baa8b6429663956195985386539253215381436532a891a691a9719251854143212130321086baa8b64296a1956195985386539253215381436532a891a691a9719251854143212130321042966395a195619598539253215381436532a9719251854143212130321042966495a1959253215381436472653272a17691a291a9714231213032104296a19564917291a9719251438021303210a19561959253215365327491a9714051503121303210a19571932153549153914391 3 9 (-92487566259826) box18909_13_gram85 box18909_13_gram86
private theorem box18909_13_gram84_checked : box18909_13_gram84.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram83_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram84_run box18909_13_gram84_left_eq box18909_13_gram84_right_eq box18909_13_gram85_checked box18909_13_gram86_checked

private def box18909_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram83_right.bind (run row18909Orientation.signs 19 0x3120219661956194925365326432425121303210429621966195619464539253549153914391))).map Grid.toRows)
private def box18909_13_gram87_run0 : Option (Grid 12) := box18909_13_gram87_run0Rows.map Grid.ofRows
private theorem box18909_13_gram87_run0_eq : (box18909_13_gram83_right.bind (run row18909Orientation.signs 19 0x3120219661956194925365326432425121303210429621966195619464539253549153914391)) = box18909_13_gram87_run0 := by decide +kernel

private theorem box18909_13_gram87_run : box18909_13_gram83_right.bind (run row18909Orientation.signs 19 0x3120219661956194925365326432425121303210429621966195619464539253549153914391) = box18909_13_gram87_run0 :=
  box18909_13_gram87_run0_eq

def box18909_13_gram87 : Tree 12 := .close 19 0x3120219661956194925365326432425121303210429621966195619464539253549153914391
private theorem box18909_13_gram87_checked : box18909_13_gram87.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram83_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram87_run (by decide +kernel)

def box18909_13_gram83 : Tree 12 := .split 0 0x0 1 9 (42163636125752) box18909_13_gram84 box18909_13_gram87
private theorem box18909_13_gram83_checked : box18909_13_gram83.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram77_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram83_run box18909_13_gram83_left_eq box18909_13_gram83_right_eq box18909_13_gram84_checked box18909_13_gram87_checked

def box18909_13_gram77 : Tree 12 := .split 8 0x63956152653265936390a39763979031 5 9 (52626001453871) box18909_13_gram78 box18909_13_gram83
private theorem box18909_13_gram77_checked : box18909_13_gram77.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram76_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram77_run box18909_13_gram77_left_eq box18909_13_gram77_right_eq box18909_13_gram78_checked box18909_13_gram83_checked

private def box18909_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram76_right.bind (run row18909Orientation.signs 3 0x215353919031))).map Grid.toRows)
private def box18909_13_gram88_run0 : Option (Grid 12) := box18909_13_gram88_run0Rows.map Grid.ofRows
private theorem box18909_13_gram88_run0_eq : (box18909_13_gram76_right.bind (run row18909Orientation.signs 3 0x215353919031)) = box18909_13_gram88_run0 := by decide +kernel

private theorem box18909_13_gram88_run : box18909_13_gram76_right.bind (run row18909Orientation.signs 3 0x215353919031) = box18909_13_gram88_run0 :=
  box18909_13_gram88_run0_eq

private def box18909_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram88_run0 0 0 5 9 (52626001453871) false).map Grid.toRows)
private def box18909_13_gram88_left : Option (Grid 12) := box18909_13_gram88_leftRows.map Grid.ofRows
private theorem box18909_13_gram88_left_eq : splitChild? row18909Orientation.signs box18909_13_gram88_run0 0 0 5 9 (52626001453871) false = box18909_13_gram88_left := by decide +kernel

private def box18909_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram88_run0 0 0 5 9 (52626001453871) true).map Grid.toRows)
private def box18909_13_gram88_right : Option (Grid 12) := box18909_13_gram88_rightRows.map Grid.ofRows
private theorem box18909_13_gram88_right_eq : splitChild? row18909Orientation.signs box18909_13_gram88_run0 0 0 5 9 (52626001453871) true = box18909_13_gram88_right := by decide +kernel

private def box18909_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram88_left.bind (run row18909Orientation.signs 18 0x215321303210639561526532659321536392639021303210925321535391905121303210))).map Grid.toRows)
private def box18909_13_gram89_run0 : Option (Grid 12) := box18909_13_gram89_run0Rows.map Grid.ofRows
private theorem box18909_13_gram89_run0_eq : (box18909_13_gram88_left.bind (run row18909Orientation.signs 18 0x215321303210639561526532659321536392639021303210925321535391905121303210)) = box18909_13_gram89_run0 := by decide +kernel

private theorem box18909_13_gram89_run : box18909_13_gram88_left.bind (run row18909Orientation.signs 18 0x215321303210639561526532659321536392639021303210925321535391905121303210) = box18909_13_gram89_run0 :=
  box18909_13_gram89_run0_eq

private def box18909_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram89_run0 0 0 1 9 (42163636125752) false).map Grid.toRows)
private def box18909_13_gram89_left : Option (Grid 12) := box18909_13_gram89_leftRows.map Grid.ofRows
private theorem box18909_13_gram89_left_eq : splitChild? row18909Orientation.signs box18909_13_gram89_run0 0 0 1 9 (42163636125752) false = box18909_13_gram89_left := by decide +kernel

private def box18909_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram89_run0 0 0 1 9 (42163636125752) true).map Grid.toRows)
private def box18909_13_gram89_right : Option (Grid 12) := box18909_13_gram89_rightRows.map Grid.ofRows
private theorem box18909_13_gram89_right_eq : splitChild? row18909Orientation.signs box18909_13_gram89_run0 0 0 1 9 (42163636125752) true = box18909_13_gram89_right := by decide +kernel

private def box18909_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram89_left.bind (run row18909Orientation.signs 32 0x824142802130321082969853865321538532813292514251923182312130321082968653215365329231984085402130321090514051854150315021213032102153814354915391439198313210))).map Grid.toRows)
private def box18909_13_gram90_run0 : Option (Grid 12) := box18909_13_gram90_run0Rows.map Grid.ofRows
private theorem box18909_13_gram90_run0_eq : (box18909_13_gram89_left.bind (run row18909Orientation.signs 32 0x824142802130321082969853865321538532813292514251923182312130321082968653215365329231984085402130321090514051854150315021213032102153814354915391439198313210)) = box18909_13_gram90_run0 := by decide +kernel

private def box18909_13_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram90_run0.bind (run row18909Orientation.signs 7 0x8241428021303210829698538653))).map Grid.toRows)
private def box18909_13_gram90_run32 : Option (Grid 12) := box18909_13_gram90_run32Rows.map Grid.ofRows
private theorem box18909_13_gram90_run32_eq : (box18909_13_gram90_run0.bind (run row18909Orientation.signs 7 0x8241428021303210829698538653)) = box18909_13_gram90_run32 := by decide +kernel

private theorem box18909_13_gram90_run : box18909_13_gram89_left.bind (run row18909Orientation.signs 39 0x824142802130321082969853865321538532813292514251923182312130321082968653215365329231984085402130321090514051854150315021213032102153814354915391439198313210) = box18909_13_gram90_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x824142802130321082969853865321538532813292514251923182312130321082968653215365329231984085402130321090514051854150315021213032102153814354915391439198313210 box18909_13_gram90_run0_eq (box18909_13_gram90_run32_eq)

def box18909_13_gram90 : Tree 12 := .close 39 0x824142802130321082969853865321538532813292514251923182312130321082968653215365329231984085402130321090514051854150315021213032102153814354915391439198313210
private theorem box18909_13_gram90_checked : box18909_13_gram90.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram89_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram90_run (by decide +kernel)

private def box18909_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram89_right.bind (run row18909Orientation.signs 12 0x312021966195619464539253653254915391439143803210))).map Grid.toRows)
private def box18909_13_gram91_run0 : Option (Grid 12) := box18909_13_gram91_run0Rows.map Grid.ofRows
private theorem box18909_13_gram91_run0_eq : (box18909_13_gram89_right.bind (run row18909Orientation.signs 12 0x312021966195619464539253653254915391439143803210)) = box18909_13_gram91_run0 := by decide +kernel

private theorem box18909_13_gram91_run : box18909_13_gram89_right.bind (run row18909Orientation.signs 12 0x312021966195619464539253653254915391439143803210) = box18909_13_gram91_run0 :=
  box18909_13_gram91_run0_eq

def box18909_13_gram91 : Tree 12 := .close 12 0x312021966195619464539253653254915391439143803210
private theorem box18909_13_gram91_checked : box18909_13_gram91.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram89_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram91_run (by decide +kernel)

def box18909_13_gram89 : Tree 12 := .split 18 0x215321303210639561526532659321536392639021303210925321535391905121303210 1 9 (42163636125752) box18909_13_gram90 box18909_13_gram91
private theorem box18909_13_gram89_checked : box18909_13_gram89.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram88_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram89_run box18909_13_gram89_left_eq box18909_13_gram89_right_eq box18909_13_gram90_checked box18909_13_gram91_checked

private def box18909_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram88_right.bind (run row18909Orientation.signs 18 0x925361526532438021303210215363929251213032106593925321535391639021303210))).map Grid.toRows)
private def box18909_13_gram92_run0 : Option (Grid 12) := box18909_13_gram92_run0Rows.map Grid.ofRows
private theorem box18909_13_gram92_run0_eq : (box18909_13_gram88_right.bind (run row18909Orientation.signs 18 0x925361526532438021303210215363929251213032106593925321535391639021303210)) = box18909_13_gram92_run0 := by decide +kernel

private theorem box18909_13_gram92_run : box18909_13_gram88_right.bind (run row18909Orientation.signs 18 0x925361526532438021303210215363929251213032106593925321535391639021303210) = box18909_13_gram92_run0 :=
  box18909_13_gram92_run0_eq

private def box18909_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram92_run0 0 0 1 9 (42163636125752) false).map Grid.toRows)
private def box18909_13_gram92_left : Option (Grid 12) := box18909_13_gram92_leftRows.map Grid.ofRows
private theorem box18909_13_gram92_left_eq : splitChild? row18909Orientation.signs box18909_13_gram92_run0 0 0 1 9 (42163636125752) false = box18909_13_gram92_left := by decide +kernel

private def box18909_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram92_run0 0 0 1 9 (42163636125752) true).map Grid.toRows)
private def box18909_13_gram92_right : Option (Grid 12) := box18909_13_gram92_rightRows.map Grid.ofRows
private theorem box18909_13_gram92_right_eq : splitChild? row18909Orientation.signs box18909_13_gram92_run0 0 0 1 9 (42163636125752) true = box18909_13_gram92_right := by decide +kernel

private def box18909_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram92_left.bind (run row18909Orientation.signs 27 0x219661838653854381436392619263728532729132919251923143218230213032104296619564937193219363925491329192519231))).map Grid.toRows)
private def box18909_13_gram93_run0 : Option (Grid 12) := box18909_13_gram93_run0Rows.map Grid.ofRows
private theorem box18909_13_gram93_run0_eq : (box18909_13_gram92_left.bind (run row18909Orientation.signs 27 0x219661838653854381436392619263728532729132919251923143218230213032104296619564937193219363925491329192519231)) = box18909_13_gram93_run0 := by decide +kernel

private theorem box18909_13_gram93_run : box18909_13_gram92_left.bind (run row18909Orientation.signs 27 0x219661838653854381436392619263728532729132919251923143218230213032104296619564937193219363925491329192519231) = box18909_13_gram93_run0 :=
  box18909_13_gram93_run0_eq

def box18909_13_gram93 : Tree 12 := .close 27 0x219661838653854381436392619263728532729132919251923143218230213032104296619564937193219363925491329192519231
private theorem box18909_13_gram93_checked : box18909_13_gram93.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram92_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram93_run (by decide +kernel)

private def box18909_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram92_right.bind (run row18909Orientation.signs 10 0x3120219661946453639261925491539143919251))).map Grid.toRows)
private def box18909_13_gram94_run0 : Option (Grid 12) := box18909_13_gram94_run0Rows.map Grid.ofRows
private theorem box18909_13_gram94_run0_eq : (box18909_13_gram92_right.bind (run row18909Orientation.signs 10 0x3120219661946453639261925491539143919251)) = box18909_13_gram94_run0 := by decide +kernel

private theorem box18909_13_gram94_run : box18909_13_gram92_right.bind (run row18909Orientation.signs 10 0x3120219661946453639261925491539143919251) = box18909_13_gram94_run0 :=
  box18909_13_gram94_run0_eq

def box18909_13_gram94 : Tree 12 := .close 10 0x3120219661946453639261925491539143919251
private theorem box18909_13_gram94_checked : box18909_13_gram94.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram92_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram94_run (by decide +kernel)

def box18909_13_gram92 : Tree 12 := .split 18 0x925361526532438021303210215363929251213032106593925321535391639021303210 1 9 (42163636125752) box18909_13_gram93 box18909_13_gram94
private theorem box18909_13_gram92_checked : box18909_13_gram92.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram88_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram92_run box18909_13_gram92_left_eq box18909_13_gram92_right_eq box18909_13_gram93_checked box18909_13_gram94_checked

def box18909_13_gram88 : Tree 12 := .split 3 0x215353919031 5 9 (52626001453871) box18909_13_gram89 box18909_13_gram92
private theorem box18909_13_gram88_checked : box18909_13_gram88.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram76_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram88_run box18909_13_gram88_left_eq box18909_13_gram88_right_eq box18909_13_gram89_checked box18909_13_gram92_checked

def box18909_13_gram76 : Tree 12 := .split 1 0x9051 3 9 (-83229669951612) box18909_13_gram77 box18909_13_gram88
private theorem box18909_13_gram76_checked : box18909_13_gram76.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram75_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram76_run box18909_13_gram76_left_eq box18909_13_gram76_right_eq box18909_13_gram77_checked box18909_13_gram88_checked

private def box18909_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram75_right.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_13_gram95_run0 : Option (Grid 12) := box18909_13_gram95_run0Rows.map Grid.ofRows
private theorem box18909_13_gram95_run0_eq : (box18909_13_gram75_right.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_13_gram95_run0 := by decide +kernel

private theorem box18909_13_gram95_run : box18909_13_gram75_right.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_13_gram95_run0 :=
  box18909_13_gram95_run0_eq

private def box18909_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram95_run0 0 0 3 9 (-83229669951612) false).map Grid.toRows)
private def box18909_13_gram95_left : Option (Grid 12) := box18909_13_gram95_leftRows.map Grid.ofRows
private theorem box18909_13_gram95_left_eq : splitChild? row18909Orientation.signs box18909_13_gram95_run0 0 0 3 9 (-83229669951612) false = box18909_13_gram95_left := by decide +kernel

private def box18909_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram95_run0 0 0 3 9 (-83229669951612) true).map Grid.toRows)
private def box18909_13_gram95_right : Option (Grid 12) := box18909_13_gram95_rightRows.map Grid.ofRows
private theorem box18909_13_gram95_right_eq : splitChild? row18909Orientation.signs box18909_13_gram95_run0 0 0 3 9 (-83229669951612) true = box18909_13_gram95_right := by decide +kernel

private def box18909_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram95_left.bind (run row18909Orientation.signs 23 0x65326591632121303210219663956195619464539253615265326391639561946453653263976593539143916390))).map Grid.toRows)
private def box18909_13_gram96_run0 : Option (Grid 12) := box18909_13_gram96_run0Rows.map Grid.ofRows
private theorem box18909_13_gram96_run0_eq : (box18909_13_gram95_left.bind (run row18909Orientation.signs 23 0x65326591632121303210219663956195619464539253615265326391639561946453653263976593539143916390)) = box18909_13_gram96_run0 := by decide +kernel

private theorem box18909_13_gram96_run : box18909_13_gram95_left.bind (run row18909Orientation.signs 23 0x65326591632121303210219663956195619464539253615265326391639561946453653263976593539143916390) = box18909_13_gram96_run0 :=
  box18909_13_gram96_run0_eq

def box18909_13_gram96 : Tree 12 := .close 23 0x65326591632121303210219663956195619464539253615265326391639561946453653263976593539143916390
private theorem box18909_13_gram96_checked : box18909_13_gram96.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram95_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram96_run (by decide +kernel)

private def box18909_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram95_right.bind (run row18909Orientation.signs 9 0x213032102153502121303210215353914391))).map Grid.toRows)
private def box18909_13_gram97_run0 : Option (Grid 12) := box18909_13_gram97_run0Rows.map Grid.ofRows
private theorem box18909_13_gram97_run0_eq : (box18909_13_gram95_right.bind (run row18909Orientation.signs 9 0x213032102153502121303210215353914391)) = box18909_13_gram97_run0 := by decide +kernel

private theorem box18909_13_gram97_run : box18909_13_gram95_right.bind (run row18909Orientation.signs 9 0x213032102153502121303210215353914391) = box18909_13_gram97_run0 :=
  box18909_13_gram97_run0_eq

private def box18909_13_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram97_run0 0 0 5 9 (52626001453871) false).map Grid.toRows)
private def box18909_13_gram97_left : Option (Grid 12) := box18909_13_gram97_leftRows.map Grid.ofRows
private theorem box18909_13_gram97_left_eq : splitChild? row18909Orientation.signs box18909_13_gram97_run0 0 0 5 9 (52626001453871) false = box18909_13_gram97_left := by decide +kernel

private def box18909_13_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram97_run0 0 0 5 9 (52626001453871) true).map Grid.toRows)
private def box18909_13_gram97_right : Option (Grid 12) := box18909_13_gram97_rightRows.map Grid.ofRows
private theorem box18909_13_gram97_right_eq : splitChild? row18909Orientation.signs box18909_13_gram97_run0 0 0 5 9 (52626001453871) true = box18909_13_gram97_right := by decide +kernel

private def box18909_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram97_left.bind (run row18909Orientation.signs 23 0x31202196619561946453925361526532639132106194659364932153639263909253609232109253215354915391))).map Grid.toRows)
private def box18909_13_gram98_run0 : Option (Grid 12) := box18909_13_gram98_run0Rows.map Grid.ofRows
private theorem box18909_13_gram98_run0_eq : (box18909_13_gram97_left.bind (run row18909Orientation.signs 23 0x31202196619561946453925361526532639132106194659364932153639263909253609232109253215354915391)) = box18909_13_gram98_run0 := by decide +kernel

private theorem box18909_13_gram98_run : box18909_13_gram97_left.bind (run row18909Orientation.signs 23 0x31202196619561946453925361526532639132106194659364932153639263909253609232109253215354915391) = box18909_13_gram98_run0 :=
  box18909_13_gram98_run0_eq

def box18909_13_gram98 : Tree 12 := .close 23 0x31202196619561946453925361526532639132106194659364932153639263909253609232109253215354915391
private theorem box18909_13_gram98_checked : box18909_13_gram98.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram97_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram98_run (by decide +kernel)

private def box18909_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram97_right.bind (run row18909Orientation.signs 8 0x63906052502121303210925321539051))).map Grid.toRows)
private def box18909_13_gram99_run0 : Option (Grid 12) := box18909_13_gram99_run0Rows.map Grid.ofRows
private theorem box18909_13_gram99_run0_eq : (box18909_13_gram97_right.bind (run row18909Orientation.signs 8 0x63906052502121303210925321539051)) = box18909_13_gram99_run0 := by decide +kernel

private theorem box18909_13_gram99_run : box18909_13_gram97_right.bind (run row18909Orientation.signs 8 0x63906052502121303210925321539051) = box18909_13_gram99_run0 :=
  box18909_13_gram99_run0_eq

private def box18909_13_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram99_run0 0 0 1 9 (71126324172602) false).map Grid.toRows)
private def box18909_13_gram99_left : Option (Grid 12) := box18909_13_gram99_leftRows.map Grid.ofRows
private theorem box18909_13_gram99_left_eq : splitChild? row18909Orientation.signs box18909_13_gram99_run0 0 0 1 9 (71126324172602) false = box18909_13_gram99_left := by decide +kernel

private def box18909_13_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram99_run0 0 0 1 9 (71126324172602) true).map Grid.toRows)
private def box18909_13_gram99_right : Option (Grid 12) := box18909_13_gram99_rightRows.map Grid.ofRows
private theorem box18909_13_gram99_right_eq : splitChild? row18909Orientation.signs box18909_13_gram99_run0 0 0 1 9 (71126324172602) true = box18909_13_gram99_right := by decide +kernel

private def box18909_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram99_left.bind (run row18909Orientation.signs 24 0x312021966195619464539253639261526532639163903210619465936493925321536052503163905491539143919031))).map Grid.toRows)
private def box18909_13_gram100_run0 : Option (Grid 12) := box18909_13_gram100_run0Rows.map Grid.ofRows
private theorem box18909_13_gram100_run0_eq : (box18909_13_gram99_left.bind (run row18909Orientation.signs 24 0x312021966195619464539253639261526532639163903210619465936493925321536052503163905491539143919031)) = box18909_13_gram100_run0 := by decide +kernel

private theorem box18909_13_gram100_run : box18909_13_gram99_left.bind (run row18909Orientation.signs 24 0x312021966195619464539253639261526532639163903210619465936493925321536052503163905491539143919031) = box18909_13_gram100_run0 :=
  box18909_13_gram100_run0_eq

def box18909_13_gram100 : Tree 12 := .close 24 0x312021966195619464539253639261526532639163903210619465936493925321536052503163905491539143919031
private theorem box18909_13_gram100_checked : box18909_13_gram100.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram99_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram100_run (by decide +kernel)

private def box18909_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram99_right.bind (run row18909Orientation.signs 23 0x31202196619565946194619364539253639265326391639032106194659364939253215360925491539143919051))).map Grid.toRows)
private def box18909_13_gram101_run0 : Option (Grid 12) := box18909_13_gram101_run0Rows.map Grid.ofRows
private theorem box18909_13_gram101_run0_eq : (box18909_13_gram99_right.bind (run row18909Orientation.signs 23 0x31202196619565946194619364539253639265326391639032106194659364939253215360925491539143919051)) = box18909_13_gram101_run0 := by decide +kernel

private theorem box18909_13_gram101_run : box18909_13_gram99_right.bind (run row18909Orientation.signs 23 0x31202196619565946194619364539253639265326391639032106194659364939253215360925491539143919051) = box18909_13_gram101_run0 :=
  box18909_13_gram101_run0_eq

def box18909_13_gram101 : Tree 12 := .close 23 0x31202196619565946194619364539253639265326391639032106194659364939253215360925491539143919051
private theorem box18909_13_gram101_checked : box18909_13_gram101.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram99_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram101_run (by decide +kernel)

def box18909_13_gram99 : Tree 12 := .split 8 0x63906052502121303210925321539051 1 9 (71126324172602) box18909_13_gram100 box18909_13_gram101
private theorem box18909_13_gram99_checked : box18909_13_gram99.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram97_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram99_run box18909_13_gram99_left_eq box18909_13_gram99_right_eq box18909_13_gram100_checked box18909_13_gram101_checked

def box18909_13_gram97 : Tree 12 := .split 9 0x213032102153502121303210215353914391 5 9 (52626001453871) box18909_13_gram98 box18909_13_gram99
private theorem box18909_13_gram97_checked : box18909_13_gram97.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram95_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram97_run box18909_13_gram97_left_eq box18909_13_gram97_right_eq box18909_13_gram98_checked box18909_13_gram99_checked

def box18909_13_gram95 : Tree 12 := .split 3 0x435154919051 3 9 (-83229669951612) box18909_13_gram96 box18909_13_gram97
private theorem box18909_13_gram95_checked : box18909_13_gram95.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram75_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram95_run box18909_13_gram95_left_eq box18909_13_gram95_right_eq box18909_13_gram96_checked box18909_13_gram97_checked

def box18909_13_gram75 : Tree 12 := .split 0 0x0 1 9 (56644980149177) box18909_13_gram76 box18909_13_gram95
theorem box18909_13_gram75_checked : box18909_13_gram75.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram75_run box18909_13_gram75_left_eq box18909_13_gram75_right_eq box18909_13_gram76_checked box18909_13_gram95_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
