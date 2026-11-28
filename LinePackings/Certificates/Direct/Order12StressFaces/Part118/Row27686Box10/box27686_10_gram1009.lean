module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram981_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_10_gram1009_run0 : Option (Grid 12) := box27686_10_gram1009_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1009_run0_eq : (box27686_10_gram981_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_10_gram1009_run0 := by decide +kernel

private theorem box27686_10_gram1009_run : box27686_10_gram981_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_10_gram1009_run0 :=
  box27686_10_gram1009_run0_eq

private def box27686_10_gram1009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1009_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram1009_left : Option (Grid 12) := box27686_10_gram1009_leftRows.map Grid.ofRows
private theorem box27686_10_gram1009_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1009_run0 0 0 1 10 (135756195730783) false = box27686_10_gram1009_left := by decide +kernel

private def box27686_10_gram1009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1009_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram1009_right : Option (Grid 12) := box27686_10_gram1009_rightRows.map Grid.ofRows
private theorem box27686_10_gram1009_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1009_run0 0 0 1 10 (135756195730783) true = box27686_10_gram1009_right := by decide +kernel

private def box27686_10_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1009_left.bind (run row27686Orientation.signs 4 0x75a154a1a4712130))).map Grid.toRows)
private def box27686_10_gram1010_run0 : Option (Grid 12) := box27686_10_gram1010_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1010_run0_eq : (box27686_10_gram1009_left.bind (run row27686Orientation.signs 4 0x75a154a1a4712130)) = box27686_10_gram1010_run0 := by decide +kernel

private theorem box27686_10_gram1010_run : box27686_10_gram1009_left.bind (run row27686Orientation.signs 4 0x75a154a1a4712130) = box27686_10_gram1010_run0 :=
  box27686_10_gram1010_run0_eq

private def box27686_10_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1010_run0 0 0 3 7 (73581334389453) false).map Grid.toRows)
private def box27686_10_gram1010_left : Option (Grid 12) := box27686_10_gram1010_leftRows.map Grid.ofRows
private theorem box27686_10_gram1010_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1010_run0 0 0 3 7 (73581334389453) false = box27686_10_gram1010_left := by decide +kernel

private def box27686_10_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1010_run0 0 0 3 7 (73581334389453) true).map Grid.toRows)
private def box27686_10_gram1010_right : Option (Grid 12) := box27686_10_gram1010_rightRows.map Grid.ofRows
private theorem box27686_10_gram1010_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1010_run0 0 0 3 7 (73581334389453) true = box27686_10_gram1010_right := by decide +kernel

private def box27686_10_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1010_left.bind (run row27686Orientation.signs 21 0x32105273213032102130632032106072213032102173765321306320321043a721736072a37153717031))).map Grid.toRows)
private def box27686_10_gram1011_run0 : Option (Grid 12) := box27686_10_gram1011_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1011_run0_eq : (box27686_10_gram1010_left.bind (run row27686Orientation.signs 21 0x32105273213032102130632032106072213032102173765321306320321043a721736072a37153717031)) = box27686_10_gram1011_run0 := by decide +kernel

private theorem box27686_10_gram1011_run : box27686_10_gram1010_left.bind (run row27686Orientation.signs 21 0x32105273213032102130632032106072213032102173765321306320321043a721736072a37153717031) = box27686_10_gram1011_run0 :=
  box27686_10_gram1011_run0_eq

private def box27686_10_gram1011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1011_run0 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram1011_left : Option (Grid 12) := box27686_10_gram1011_leftRows.map Grid.ofRows
private theorem box27686_10_gram1011_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1011_run0 0 0 1 7 (-30660818386996) false = box27686_10_gram1011_left := by decide +kernel

private def box27686_10_gram1011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1011_run0 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram1011_right : Option (Grid 12) := box27686_10_gram1011_rightRows.map Grid.ofRows
private theorem box27686_10_gram1011_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1011_run0 0 0 1 7 (-30660818386996) true = box27686_10_gram1011_right := by decide +kernel

private def box27686_10_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1011_left.bind (run row27686Orientation.signs 32 0x312032a7218661a5a6858675617587a385a375a382a38573a2738173a3828732826185418490321086b996b898b6984086b996b898b696718671762184a0984086b998b6617581732173807387a1967186717621984032106175a273827381732173762184a0321061a521738073765387a1a621321061a5a2732173537197314031a621321084a761a587a3a2732173a073a6539143a072635275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_10_gram1012_run0 : Option (Grid 12) := box27686_10_gram1012_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1012_run0_eq : (box27686_10_gram1011_left.bind (run row27686Orientation.signs 32 0x312032a7218661a5a6858675617587a385a375a382a38573a2738173a3828732826185418490321086b996b898b6984086b996b898b696718671762184a0984086b998b6617581732173807387a1967186717621984032106175a273827381732173762184a0321061a521738073765387a1a621321061a5a2732173537197314031a621321084a761a587a3a2732173a073a6539143a072635275a1a4715471a371537143717031)) = box27686_10_gram1012_run0 := by decide +kernel

private def box27686_10_gram1012_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1012_run0.bind (run row27686Orientation.signs 32 0x312032a7218661a5a6858675617587a385a375a382a38573a2738173a3828732826185418490321086b996b898b6984086b996b898b696718671762184a0984086b998b6617581732173807387a1967186717621984032106175a273827381732173762184a03210))).map Grid.toRows)
private def box27686_10_gram1012_run32 : Option (Grid 12) := box27686_10_gram1012_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1012_run32_eq : (box27686_10_gram1012_run0.bind (run row27686Orientation.signs 32 0x312032a7218661a5a6858675617587a385a375a382a38573a2738173a3828732826185418490321086b996b898b6984086b996b898b696718671762184a0984086b998b6617581732173807387a1967186717621984032106175a273827381732173762184a03210)) = box27686_10_gram1012_run32 := by decide +kernel

private def box27686_10_gram1012_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1012_run32.bind (run row27686Orientation.signs 20 0x312032a7218661a5a6858675617587a385a375a382a38573a2738173a38287328261854184903210))).map Grid.toRows)
private def box27686_10_gram1012_run64 : Option (Grid 12) := box27686_10_gram1012_run64Rows.map Grid.ofRows
private theorem box27686_10_gram1012_run64_eq : (box27686_10_gram1012_run32.bind (run row27686Orientation.signs 20 0x312032a7218661a5a6858675617587a385a375a382a38573a2738173a38287328261854184903210)) = box27686_10_gram1012_run64 := by decide +kernel

private theorem box27686_10_gram1012_run : box27686_10_gram1011_left.bind (run row27686Orientation.signs 84 0x312032a7218661a5a6858675617587a385a375a382a38573a2738173a3828732826185418490321086b996b898b6984086b996b898b696718671762184a0984086b998b6617581732173807387a1967186717621984032106175a273827381732173762184a0321061a521738073765387a1a621321061a5a2732173537197314031a621321084a761a587a3a2732173a073a6539143a072635275a1a4715471a371537143717031) = box27686_10_gram1012_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x312032a7218661a5a6858675617587a385a375a382a38573a2738173a3828732826185418490321086b996b898b6984086b996b898b696718671762184a0984086b998b6617581732173807387a1967186717621984032106175a273827381732173762184a0321061a521738073765387a1a621321061a5a2732173537197314031a621321084a761a587a3a2732173a073a6539143a072635275a1a4715471a371537143717031 box27686_10_gram1012_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x312032a7218661a5a6858675617587a385a375a382a38573a2738173a3828732826185418490321086b996b898b6984086b996b898b696718671762184a0984086b998b6617581732173807387a1967186717621984032106175a273827381732173762184a03210 box27686_10_gram1012_run32_eq (box27686_10_gram1012_run64_eq))

def box27686_10_gram1012 : Tree 12 := .close 84 0x312032a7218661a5a6858675617587a385a375a382a38573a2738173a3828732826185418490321086b996b898b6984086b996b898b696718671762184a0984086b998b6617581732173807387a1967186717621984032106175a273827381732173762184a0321061a521738073765387a1a621321061a5a2732173537197314031a621321084a761a587a3a2732173a073a6539143a072635275a1a4715471a371537143717031
private theorem box27686_10_gram1012_checked : box27686_10_gram1012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1011_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1012_run (by decide +kernel)

private def box27686_10_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1011_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675957495a375a39753a3826371826195419731a94086b996b898b6a273817386719840964096b898b664a561a587a38173a0738073914384a2a382a372a0728732a67186718261403176216021984096402130321043a742a764a561a587a382a3a27342738173807384a2a382a37287328432a671647182618621762160212130321042a7617587a382a3a27342738173a3727621213032106175a974a2738273403176212130321043a761a587a32173a6537653635287a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_10_gram1013_run0 : Option (Grid 12) := box27686_10_gram1013_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1013_run0_eq : (box27686_10_gram1011_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675957495a375a39753a3826371826195419731a94086b996b898b6a273817386719840964096b898b664a561a587a38173a0738073914384a2a382a372a0728732a67186718261403176216021984096402130321043a742a764a561a587a382a3a27342738173807384a2a382a37287328432a671647182618621762160212130321042a7617587a382a3a27342738173a3727621213032106175a974a2738273403176212130321043a761a587a32173a6537653635287a175a1a4715471a371537143717031)) = box27686_10_gram1013_run0 := by decide +kernel

private def box27686_10_gram1013_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1013_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675957495a375a39753a3826371826195419731a94086b996b898b6a273817386719840964096b898b664a561a587a38173a0738073914384a2a382a372a0728732a67186718261403176216021984096402130321043a742a764a561a587a382a3a27342738173807384a2a382a37287328432a671647182618621762160212130321042a76175))).map Grid.toRows)
private def box27686_10_gram1013_run32 : Option (Grid 12) := box27686_10_gram1013_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1013_run32_eq : (box27686_10_gram1013_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675957495a375a39753a3826371826195419731a94086b996b898b6a273817386719840964096b898b664a561a587a38173a0738073914384a2a382a372a0728732a67186718261403176216021984096402130321043a742a764a561a587a382a3a27342738173807384a2a382a37287328432a671647182618621762160212130321042a76175)) = box27686_10_gram1013_run32 := by decide +kernel

private def box27686_10_gram1013_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1013_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675957495a375a39753a3826371826195419731a94086b996b898b6a273817386719840964096b898b664a561a587a38173a0738073914384a2a382a372a0728732a67186718261))).map Grid.toRows)
private def box27686_10_gram1013_run64 : Option (Grid 12) := box27686_10_gram1013_run64Rows.map Grid.ofRows
private theorem box27686_10_gram1013_run64_eq : (box27686_10_gram1013_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675957495a375a39753a3826371826195419731a94086b996b898b6a273817386719840964096b898b664a561a587a38173a0738073914384a2a382a372a0728732a67186718261)) = box27686_10_gram1013_run64 := by decide +kernel

private def box27686_10_gram1013_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1013_run64.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69675957495a375a3))).map Grid.toRows)
private def box27686_10_gram1013_run96 : Option (Grid 12) := box27686_10_gram1013_run96Rows.map Grid.ofRows
private theorem box27686_10_gram1013_run96_eq : (box27686_10_gram1013_run64.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69675957495a375a3)) = box27686_10_gram1013_run96 := by decide +kernel

private theorem box27686_10_gram1013_run : box27686_10_gram1011_right.bind (run row27686Orientation.signs 104 0x63b996b8b39898b69675957495a375a39753a3826371826195419731a94086b996b898b6a273817386719840964096b898b664a561a587a38173a0738073914384a2a382a372a0728732a67186718261403176216021984096402130321043a742a764a561a587a382a3a27342738173807384a2a382a37287328432a671647182618621762160212130321042a7617587a382a3a27342738173a3727621213032106175a974a2738273403176212130321043a761a587a32173a6537653635287a175a1a4715471a371537143717031) = box27686_10_gram1013_run96 :=
  run_from_eq row27686Orientation.signs 32 72 0x63b996b8b39898b69675957495a375a39753a3826371826195419731a94086b996b898b6a273817386719840964096b898b664a561a587a38173a0738073914384a2a382a372a0728732a67186718261403176216021984096402130321043a742a764a561a587a382a3a27342738173807384a2a382a37287328432a671647182618621762160212130321042a7617587a382a3a27342738173a3727621213032106175a974a2738273403176212130321043a761a587a32173a6537653635287a175a1a4715471a371537143717031 box27686_10_gram1013_run0_eq (run_from_eq row27686Orientation.signs 32 40 0x63b996b8b39898b69675957495a375a39753a3826371826195419731a94086b996b898b6a273817386719840964096b898b664a561a587a38173a0738073914384a2a382a372a0728732a67186718261403176216021984096402130321043a742a764a561a587a382a3a27342738173807384a2a382a37287328432a671647182618621762160212130321042a76175 box27686_10_gram1013_run32_eq (run_from_eq row27686Orientation.signs 32 8 0x63b996b8b39898b69675957495a375a39753a3826371826195419731a94086b996b898b6a273817386719840964096b898b664a561a587a38173a0738073914384a2a382a372a0728732a67186718261 box27686_10_gram1013_run64_eq (box27686_10_gram1013_run96_eq)))

def box27686_10_gram1013 : Tree 12 := .close 104 0x63b996b8b39898b69675957495a375a39753a3826371826195419731a94086b996b898b6a273817386719840964096b898b664a561a587a38173a0738073914384a2a382a372a0728732a67186718261403176216021984096402130321043a742a764a561a587a382a3a27342738173807384a2a382a37287328432a671647182618621762160212130321042a7617587a382a3a27342738173a3727621213032106175a974a2738273403176212130321043a761a587a32173a6537653635287a175a1a4715471a371537143717031
private theorem box27686_10_gram1013_checked : box27686_10_gram1013.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1011_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1013_run (by decide +kernel)

def box27686_10_gram1011 : Tree 12 := .split 21 0x32105273213032102130632032106072213032102173765321306320321043a721736072a37153717031 1 7 (-30660818386996) box27686_10_gram1012 box27686_10_gram1013
private theorem box27686_10_gram1011_checked : box27686_10_gram1011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1010_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1011_run box27686_10_gram1011_left_eq box27686_10_gram1011_right_eq box27686_10_gram1012_checked box27686_10_gram1013_checked

private def box27686_10_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1010_right.bind (run row27686Orientation.signs 3 0x43a7a273a371))).map Grid.toRows)
private def box27686_10_gram1014_run0 : Option (Grid 12) := box27686_10_gram1014_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1014_run0_eq : (box27686_10_gram1010_right.bind (run row27686Orientation.signs 3 0x43a7a273a371)) = box27686_10_gram1014_run0 := by decide +kernel

private theorem box27686_10_gram1014_run : box27686_10_gram1010_right.bind (run row27686Orientation.signs 3 0x43a7a273a371) = box27686_10_gram1014_run0 :=
  box27686_10_gram1014_run0_eq

private def box27686_10_gram1014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1014_run0 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram1014_left : Option (Grid 12) := box27686_10_gram1014_leftRows.map Grid.ofRows
private theorem box27686_10_gram1014_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1014_run0 0 0 1 7 (-30660818386996) false = box27686_10_gram1014_left := by decide +kernel

private def box27686_10_gram1014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1014_run0 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram1014_right : Option (Grid 12) := box27686_10_gram1014_rightRows.map Grid.ofRows
private theorem box27686_10_gram1014_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1014_run0 0 0 1 7 (-30660818386996) true = box27686_10_gram1014_right := by decide +kernel

private def box27686_10_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1014_left.bind (run row27686Orientation.signs 11 0x53715341403132709143a072607275a1547143717031))).map Grid.toRows)
private def box27686_10_gram1015_run0 : Option (Grid 12) := box27686_10_gram1015_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1015_run0_eq : (box27686_10_gram1014_left.bind (run row27686Orientation.signs 11 0x53715341403132709143a072607275a1547143717031)) = box27686_10_gram1015_run0 := by decide +kernel

private theorem box27686_10_gram1015_run : box27686_10_gram1014_left.bind (run row27686Orientation.signs 11 0x53715341403132709143a072607275a1547143717031) = box27686_10_gram1015_run0 :=
  box27686_10_gram1015_run0_eq

private def box27686_10_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1015_run0 0 0 1 10 (124078931581473) false).map Grid.toRows)
private def box27686_10_gram1015_left : Option (Grid 12) := box27686_10_gram1015_leftRows.map Grid.ofRows
private theorem box27686_10_gram1015_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1015_run0 0 0 1 10 (124078931581473) false = box27686_10_gram1015_left := by decide +kernel

private def box27686_10_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1015_run0 0 0 1 10 (124078931581473) true).map Grid.toRows)
private def box27686_10_gram1015_right : Option (Grid 12) := box27686_10_gram1015_rightRows.map Grid.ofRows
private theorem box27686_10_gram1015_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1015_run0 0 0 1 10 (124078931581473) true = box27686_10_gram1015_right := by decide +kernel

private def box27686_10_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1015_left.bind (run row27686Orientation.signs 32 0x826186b996b86175967186717621984061a5978382732173807397537653635287a184a19541a62184a032a061a584938193a27352732173a653914363525471537198a032a0a94043a7a2735273a073807387a175a1a471a3716320))).map Grid.toRows)
private def box27686_10_gram1016_run0 : Option (Grid 12) := box27686_10_gram1016_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1016_run0_eq : (box27686_10_gram1015_left.bind (run row27686Orientation.signs 32 0x826186b996b86175967186717621984061a5978382732173807397537653635287a184a19541a62184a032a061a584938193a27352732173a653914363525471537198a032a0a94043a7a2735273a073807387a175a1a471a3716320)) = box27686_10_gram1016_run0 := by decide +kernel

private def box27686_10_gram1016_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1016_run0.bind (run row27686Orientation.signs 14 0x826186b996b86175967186717621984061a597838273217380739753))).map Grid.toRows)
private def box27686_10_gram1016_run32 : Option (Grid 12) := box27686_10_gram1016_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1016_run32_eq : (box27686_10_gram1016_run0.bind (run row27686Orientation.signs 14 0x826186b996b86175967186717621984061a597838273217380739753)) = box27686_10_gram1016_run32 := by decide +kernel

private theorem box27686_10_gram1016_run : box27686_10_gram1015_left.bind (run row27686Orientation.signs 46 0x826186b996b86175967186717621984061a5978382732173807397537653635287a184a19541a62184a032a061a584938193a27352732173a653914363525471537198a032a0a94043a7a2735273a073807387a175a1a471a3716320) = box27686_10_gram1016_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x826186b996b86175967186717621984061a5978382732173807397537653635287a184a19541a62184a032a061a584938193a27352732173a653914363525471537198a032a0a94043a7a2735273a073807387a175a1a471a3716320 box27686_10_gram1016_run0_eq (box27686_10_gram1016_run32_eq)

def box27686_10_gram1016 : Tree 12 := .close 46 0x826186b996b86175967186717621984061a5978382732173807397537653635287a184a19541a62184a032a061a584938193a27352732173a653914363525471537198a032a0a94043a7a2735273a073807387a175a1a471a3716320
private theorem box27686_10_gram1016_checked : box27686_10_gram1016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1015_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1016_run (by decide +kernel)

private def box27686_10_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1015_right.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582a381939671957195418621762198a032a0a940974082a721a761a582a3a27382738173217380739753a65376539543635287a154715371954132a087a3a2735273a07375a1a471a3716320))).map Grid.toRows)
private def box27686_10_gram1017_run0 : Option (Grid 12) := box27686_10_gram1017_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1017_run0_eq : (box27686_10_gram1015_right.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582a381939671957195418621762198a032a0a940974082a721a761a582a3a27382738173217380739753a65376539543635287a154715371954132a087a3a2735273a07375a1a471a3716320)) = box27686_10_gram1017_run0 := by decide +kernel

private def box27686_10_gram1017_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1017_run0.bind (run row27686Orientation.signs 12 0x826186b996b898b69675617582a381939671957195418621))).map Grid.toRows)
private def box27686_10_gram1017_run32 : Option (Grid 12) := box27686_10_gram1017_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1017_run32_eq : (box27686_10_gram1017_run0.bind (run row27686Orientation.signs 12 0x826186b996b898b69675617582a381939671957195418621)) = box27686_10_gram1017_run32 := by decide +kernel

private theorem box27686_10_gram1017_run : box27686_10_gram1015_right.bind (run row27686Orientation.signs 44 0x826186b996b898b69675617582a381939671957195418621762198a032a0a940974082a721a761a582a3a27382738173217380739753a65376539543635287a154715371954132a087a3a2735273a07375a1a471a3716320) = box27686_10_gram1017_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x826186b996b898b69675617582a381939671957195418621762198a032a0a940974082a721a761a582a3a27382738173217380739753a65376539543635287a154715371954132a087a3a2735273a07375a1a471a3716320 box27686_10_gram1017_run0_eq (box27686_10_gram1017_run32_eq)

def box27686_10_gram1017 : Tree 12 := .close 44 0x826186b996b898b69675617582a381939671957195418621762198a032a0a940974082a721a761a582a3a27382738173217380739753a65376539543635287a154715371954132a087a3a2735273a07375a1a471a3716320
private theorem box27686_10_gram1017_checked : box27686_10_gram1017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1015_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1017_run (by decide +kernel)

def box27686_10_gram1015 : Tree 12 := .split 11 0x53715341403132709143a072607275a1547143717031 1 10 (124078931581473) box27686_10_gram1016 box27686_10_gram1017
private theorem box27686_10_gram1015_checked : box27686_10_gram1015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1014_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1015_run box27686_10_gram1015_left_eq box27686_10_gram1015_right_eq box27686_10_gram1016_checked box27686_10_gram1017_checked

private def box27686_10_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1014_right.bind (run row27686Orientation.signs 32 0x762161757621213032a0a273a07232a0a273a07232a0a27332a061a5a273a6537653a072635232a097406320a27352739143a07253719731403132a0a2732173a073a072607275a15471a37143717031))).map Grid.toRows)
private def box27686_10_gram1018_run0 : Option (Grid 12) := box27686_10_gram1018_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1018_run0_eq : (box27686_10_gram1014_right.bind (run row27686Orientation.signs 32 0x762161757621213032a0a273a07232a0a273a07232a0a27332a061a5a273a6537653a072635232a097406320a27352739143a07253719731403132a0a2732173a073a072607275a15471a37143717031)) = box27686_10_gram1018_run0 := by decide +kernel

private def box27686_10_gram1018_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1018_run0.bind (run row27686Orientation.signs 8 0x762161757621213032a0a273a07232a0))).map Grid.toRows)
private def box27686_10_gram1018_run32 : Option (Grid 12) := box27686_10_gram1018_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1018_run32_eq : (box27686_10_gram1018_run0.bind (run row27686Orientation.signs 8 0x762161757621213032a0a273a07232a0)) = box27686_10_gram1018_run32 := by decide +kernel

private theorem box27686_10_gram1018_run : box27686_10_gram1014_right.bind (run row27686Orientation.signs 40 0x762161757621213032a0a273a07232a0a273a07232a0a27332a061a5a273a6537653a072635232a097406320a27352739143a07253719731403132a0a2732173a073a072607275a15471a37143717031) = box27686_10_gram1018_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x762161757621213032a0a273a07232a0a273a07232a0a27332a061a5a273a6537653a072635232a097406320a27352739143a07253719731403132a0a2732173a073a072607275a15471a37143717031 box27686_10_gram1018_run0_eq (box27686_10_gram1018_run32_eq)

private def box27686_10_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1018_run32 0 0 1 10 (124078931581473) false).map Grid.toRows)
private def box27686_10_gram1018_left : Option (Grid 12) := box27686_10_gram1018_leftRows.map Grid.ofRows
private theorem box27686_10_gram1018_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1018_run32 0 0 1 10 (124078931581473) false = box27686_10_gram1018_left := by decide +kernel

private def box27686_10_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1018_run32 0 0 1 10 (124078931581473) true).map Grid.toRows)
private def box27686_10_gram1018_right : Option (Grid 12) := box27686_10_gram1018_rightRows.map Grid.ofRows
private theorem box27686_10_gram1018_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1018_run32 0 0 1 10 (124078931581473) true = box27686_10_gram1018_right := by decide +kernel

private def box27686_10_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1018_left.bind (run row27686Orientation.signs 25 0x8261213086b996b898b69675827381739753967186715371954132a0984084a7617587a38173a073807387a175a154a1a371))).map Grid.toRows)
private def box27686_10_gram1019_run0 : Option (Grid 12) := box27686_10_gram1019_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1019_run0_eq : (box27686_10_gram1018_left.bind (run row27686Orientation.signs 25 0x8261213086b996b898b69675827381739753967186715371954132a0984084a7617587a38173a073807387a175a154a1a371)) = box27686_10_gram1019_run0 := by decide +kernel

private theorem box27686_10_gram1019_run : box27686_10_gram1018_left.bind (run row27686Orientation.signs 25 0x8261213086b996b898b69675827381739753967186715371954132a0984084a7617587a38173a073807387a175a154a1a371) = box27686_10_gram1019_run0 :=
  box27686_10_gram1019_run0_eq

def box27686_10_gram1019 : Tree 12 := .close 25 0x8261213086b996b898b69675827381739753967186715371954132a0984084a7617587a38173a073807387a175a154a1a371
private theorem box27686_10_gram1019_checked : box27686_10_gram1019.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1018_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1019_run (by decide +kernel)

private def box27686_10_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1018_right.bind (run row27686Orientation.signs 28 0x63b8b39898b686a596756375957485739753a671537187619541854176212130321084a732a721a7617587a3a27387a175a154a1a471a371))).map Grid.toRows)
private def box27686_10_gram1020_run0 : Option (Grid 12) := box27686_10_gram1020_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1020_run0_eq : (box27686_10_gram1018_right.bind (run row27686Orientation.signs 28 0x63b8b39898b686a596756375957485739753a671537187619541854176212130321084a732a721a7617587a3a27387a175a154a1a471a371)) = box27686_10_gram1020_run0 := by decide +kernel

private theorem box27686_10_gram1020_run : box27686_10_gram1018_right.bind (run row27686Orientation.signs 28 0x63b8b39898b686a596756375957485739753a671537187619541854176212130321084a732a721a7617587a3a27387a175a154a1a471a371) = box27686_10_gram1020_run0 :=
  box27686_10_gram1020_run0_eq

def box27686_10_gram1020 : Tree 12 := .close 28 0x63b8b39898b686a596756375957485739753a671537187619541854176212130321084a732a721a7617587a3a27387a175a154a1a471a371
private theorem box27686_10_gram1020_checked : box27686_10_gram1020.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1018_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1020_run (by decide +kernel)

def box27686_10_gram1018 : Tree 12 := .split 40 0x762161757621213032a0a273a07232a0a273a07232a0a27332a061a5a273a6537653a072635232a097406320a27352739143a07253719731403132a0a2732173a073a072607275a15471a37143717031 1 10 (124078931581473) box27686_10_gram1019 box27686_10_gram1020
private theorem box27686_10_gram1018_checked : box27686_10_gram1018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1014_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1018_run box27686_10_gram1018_left_eq box27686_10_gram1018_right_eq box27686_10_gram1019_checked box27686_10_gram1020_checked

def box27686_10_gram1014 : Tree 12 := .split 3 0x43a7a273a371 1 7 (-30660818386996) box27686_10_gram1015 box27686_10_gram1018
private theorem box27686_10_gram1014_checked : box27686_10_gram1014.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1010_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1014_run box27686_10_gram1014_left_eq box27686_10_gram1014_right_eq box27686_10_gram1015_checked box27686_10_gram1018_checked

def box27686_10_gram1010 : Tree 12 := .split 4 0x75a154a1a4712130 3 7 (73581334389453) box27686_10_gram1011 box27686_10_gram1014
private theorem box27686_10_gram1010_checked : box27686_10_gram1010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1009_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1010_run box27686_10_gram1010_left_eq box27686_10_gram1010_right_eq box27686_10_gram1011_checked box27686_10_gram1014_checked

private def box27686_10_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1009_right.bind (run row27686Orientation.signs 32 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a2732130321021a7a273213032102130321021a7a27353712130321082a721a761a5a27387a175a154a1a471a3712130))).map Grid.toRows)
private def box27686_10_gram1021_run0 : Option (Grid 12) := box27686_10_gram1021_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1021_run0_eq : (box27686_10_gram1009_right.bind (run row27686Orientation.signs 32 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a2732130321021a7a273213032102130321021a7a27353712130321082a721a761a5a27387a175a154a1a471a3712130)) = box27686_10_gram1021_run0 := by decide +kernel

private def box27686_10_gram1021_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1021_run0.bind (run row27686Orientation.signs 5 0x21a7a2732130321021a7))).map Grid.toRows)
private def box27686_10_gram1021_run32 : Option (Grid 12) := box27686_10_gram1021_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1021_run32_eq : (box27686_10_gram1021_run0.bind (run row27686Orientation.signs 5 0x21a7a2732130321021a7)) = box27686_10_gram1021_run32 := by decide +kernel

private theorem box27686_10_gram1021_run : box27686_10_gram1009_right.bind (run row27686Orientation.signs 37 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a2732130321021a7a273213032102130321021a7a27353712130321082a721a761a5a27387a175a154a1a471a3712130) = box27686_10_gram1021_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a2732130321021a7a273213032102130321021a7a27353712130321082a721a761a5a27387a175a154a1a471a3712130 box27686_10_gram1021_run0_eq (box27686_10_gram1021_run32_eq)

private def box27686_10_gram1021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1021_run32 0 0 3 7 (73581334389453) false).map Grid.toRows)
private def box27686_10_gram1021_left : Option (Grid 12) := box27686_10_gram1021_leftRows.map Grid.ofRows
private theorem box27686_10_gram1021_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1021_run32 0 0 3 7 (73581334389453) false = box27686_10_gram1021_left := by decide +kernel

private def box27686_10_gram1021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1021_run32 0 0 3 7 (73581334389453) true).map Grid.toRows)
private def box27686_10_gram1021_right : Option (Grid 12) := box27686_10_gram1021_rightRows.map Grid.ofRows
private theorem box27686_10_gram1021_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1021_run32 0 0 3 7 (73581334389453) true = box27686_10_gram1021_right := by decide +kernel

private def box27686_10_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1021_left.bind (run row27686Orientation.signs 32 0x43a721a761a5957487a375a3a2738173a37287a1a62197402130321021a761a587a3a2738173a3724031a6212130321043a721a761a587a3a273a372a6212130321021a7a273a3722130321021a7a27382732130321021a787a3a273a37253712130321021a775a3a273a3722130321021a7a27376a2a3722130321021a7a273a3715371703121303210))).map Grid.toRows)
private def box27686_10_gram1022_run0 : Option (Grid 12) := box27686_10_gram1022_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1022_run0_eq : (box27686_10_gram1021_left.bind (run row27686Orientation.signs 32 0x43a721a761a5957487a375a3a2738173a37287a1a62197402130321021a761a587a3a2738173a3724031a6212130321043a721a761a587a3a273a372a6212130321021a7a273a3722130321021a7a27382732130321021a787a3a273a37253712130321021a775a3a273a3722130321021a7a27376a2a3722130321021a7a273a3715371703121303210)) = box27686_10_gram1022_run0 := by decide +kernel

private def box27686_10_gram1022_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1022_run0.bind (run row27686Orientation.signs 32 0x43a721a761a5957487a375a3a2738173a37287a1a62197402130321021a761a587a3a2738173a3724031a6212130321043a721a761a587a3a273a372a6212130321021a7a273a3722130))).map Grid.toRows)
private def box27686_10_gram1022_run32 : Option (Grid 12) := box27686_10_gram1022_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1022_run32_eq : (box27686_10_gram1022_run0.bind (run row27686Orientation.signs 32 0x43a721a761a5957487a375a3a2738173a37287a1a62197402130321021a761a587a3a2738173a3724031a6212130321043a721a761a587a3a273a372a6212130321021a7a273a3722130)) = box27686_10_gram1022_run32 := by decide +kernel

private def box27686_10_gram1022_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1022_run32.bind (run row27686Orientation.signs 5 0x43a721a761a5957487a3))).map Grid.toRows)
private def box27686_10_gram1022_run64 : Option (Grid 12) := box27686_10_gram1022_run64Rows.map Grid.ofRows
private theorem box27686_10_gram1022_run64_eq : (box27686_10_gram1022_run32.bind (run row27686Orientation.signs 5 0x43a721a761a5957487a3)) = box27686_10_gram1022_run64 := by decide +kernel

private theorem box27686_10_gram1022_run : box27686_10_gram1021_left.bind (run row27686Orientation.signs 69 0x43a721a761a5957487a375a3a2738173a37287a1a62197402130321021a761a587a3a2738173a3724031a6212130321043a721a761a587a3a273a372a6212130321021a7a273a3722130321021a7a27382732130321021a787a3a273a37253712130321021a775a3a273a3722130321021a7a27376a2a3722130321021a7a273a3715371703121303210) = box27686_10_gram1022_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x43a721a761a5957487a375a3a2738173a37287a1a62197402130321021a761a587a3a2738173a3724031a6212130321043a721a761a587a3a273a372a6212130321021a7a273a3722130321021a7a27382732130321021a787a3a273a37253712130321021a775a3a273a3722130321021a7a27376a2a3722130321021a7a273a3715371703121303210 box27686_10_gram1022_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x43a721a761a5957487a375a3a2738173a37287a1a62197402130321021a761a587a3a2738173a3724031a6212130321043a721a761a587a3a273a372a6212130321021a7a273a3722130 box27686_10_gram1022_run32_eq (box27686_10_gram1022_run64_eq))

private def box27686_10_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1022_run64 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram1022_left : Option (Grid 12) := box27686_10_gram1022_leftRows.map Grid.ofRows
private theorem box27686_10_gram1022_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1022_run64 0 0 1 7 (-30660818386996) false = box27686_10_gram1022_left := by decide +kernel

private def box27686_10_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1022_run64 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram1022_right : Option (Grid 12) := box27686_10_gram1022_rightRows.map Grid.ofRows
private theorem box27686_10_gram1022_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1022_run64 0 0 1 7 (-30660818386996) true = box27686_10_gram1022_right := by decide +kernel

private def box27686_10_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1022_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186217621984084a721a7617587a375a382a3a273817321738073975395439143a37287a175a15471a3715371437182615341703140318621762121303210))).map Grid.toRows)
private def box27686_10_gram1023_run0 : Option (Grid 12) := box27686_10_gram1023_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1023_run0_eq : (box27686_10_gram1022_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186217621984084a721a7617587a375a382a3a273817321738073975395439143a37287a175a15471a3715371437182615341703140318621762121303210)) = box27686_10_gram1023_run0 := by decide +kernel

private def box27686_10_gram1023_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1023_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671))).map Grid.toRows)
private def box27686_10_gram1023_run32 : Option (Grid 12) := box27686_10_gram1023_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1023_run32_eq : (box27686_10_gram1023_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671)) = box27686_10_gram1023_run32 := by decide +kernel

private theorem box27686_10_gram1023_run : box27686_10_gram1022_left.bind (run row27686Orientation.signs 36 0x86b996b898b69671973186217621984084a721a7617587a375a382a3a273817321738073975395439143a37287a175a15471a3715371437182615341703140318621762121303210) = box27686_10_gram1023_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b69671973186217621984084a721a7617587a375a382a3a273817321738073975395439143a37287a175a15471a3715371437182615341703140318621762121303210 box27686_10_gram1023_run0_eq (box27686_10_gram1023_run32_eq)

def box27686_10_gram1023 : Tree 12 := .close 36 0x86b996b898b69671973186217621984084a721a7617587a375a382a3a273817321738073975395439143a37287a175a15471a3715371437182615341703140318621762121303210
private theorem box27686_10_gram1023_checked : box27686_10_gram1023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1022_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1023_run (by decide +kernel)

private def box27686_10_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1022_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_10_gram1024_run0 : Option (Grid 12) := box27686_10_gram1024_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1024_run0_eq : (box27686_10_gram1022_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_10_gram1024_run0 := by decide +kernel

private theorem box27686_10_gram1024_run : box27686_10_gram1022_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_10_gram1024_run0 :=
  box27686_10_gram1024_run0_eq

def box27686_10_gram1024 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_10_gram1024_checked : box27686_10_gram1024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1022_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1024_run (by decide +kernel)

def box27686_10_gram1022 : Tree 12 := .split 69 0x43a721a761a5957487a375a3a2738173a37287a1a62197402130321021a761a587a3a2738173a3724031a6212130321043a721a761a587a3a273a372a6212130321021a7a273a3722130321021a7a27382732130321021a787a3a273a37253712130321021a775a3a273a3722130321021a7a27376a2a3722130321021a7a273a3715371703121303210 1 7 (-30660818386996) box27686_10_gram1023 box27686_10_gram1024
private theorem box27686_10_gram1022_checked : box27686_10_gram1022.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1021_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1022_run box27686_10_gram1022_left_eq box27686_10_gram1022_right_eq box27686_10_gram1023_checked box27686_10_gram1024_checked

private def box27686_10_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1021_right.bind (run row27686Orientation.signs 32 0x321032a7218681a561a5867587a385a375a382a38573a2738273a672a372867153417621a3212130321043a721a761a587a3a273a372a6212130321032a721a7a273a372a37121303210))).map Grid.toRows)
private def box27686_10_gram1025_run0 : Option (Grid 12) := box27686_10_gram1025_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1025_run0_eq : (box27686_10_gram1021_right.bind (run row27686Orientation.signs 32 0x321032a7218681a561a5867587a385a375a382a38573a2738273a672a372867153417621a3212130321043a721a761a587a3a273a372a6212130321032a721a7a273a372a37121303210)) = box27686_10_gram1025_run0 := by decide +kernel

private def box27686_10_gram1025_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1025_run0.bind (run row27686Orientation.signs 5 0x321032a7218681a561a5))).map Grid.toRows)
private def box27686_10_gram1025_run32 : Option (Grid 12) := box27686_10_gram1025_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1025_run32_eq : (box27686_10_gram1025_run0.bind (run row27686Orientation.signs 5 0x321032a7218681a561a5)) = box27686_10_gram1025_run32 := by decide +kernel

private theorem box27686_10_gram1025_run : box27686_10_gram1021_right.bind (run row27686Orientation.signs 37 0x321032a7218681a561a5867587a385a375a382a38573a2738273a672a372867153417621a3212130321043a721a761a587a3a273a372a6212130321032a721a7a273a372a37121303210) = box27686_10_gram1025_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x321032a7218681a561a5867587a385a375a382a38573a2738273a672a372867153417621a3212130321043a721a761a587a3a273a372a6212130321032a721a7a273a372a37121303210 box27686_10_gram1025_run0_eq (box27686_10_gram1025_run32_eq)

def box27686_10_gram1025 : Tree 12 := .close 37 0x321032a7218681a561a5867587a385a375a382a38573a2738273a672a372867153417621a3212130321043a721a761a587a3a273a372a6212130321032a721a7a273a372a37121303210
private theorem box27686_10_gram1025_checked : box27686_10_gram1025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1021_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1025_run (by decide +kernel)

def box27686_10_gram1021 : Tree 12 := .split 37 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a2732130321021a7a273213032102130321021a7a27353712130321082a721a761a5a27387a175a154a1a471a3712130 3 7 (73581334389453) box27686_10_gram1022 box27686_10_gram1025
private theorem box27686_10_gram1021_checked : box27686_10_gram1021.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1009_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1021_run box27686_10_gram1021_left_eq box27686_10_gram1021_right_eq box27686_10_gram1022_checked box27686_10_gram1025_checked

def box27686_10_gram1009 : Tree 12 := .split 2 0x32707031 1 10 (135756195730783) box27686_10_gram1010 box27686_10_gram1021
theorem box27686_10_gram1009_checked : box27686_10_gram1009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram981_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1009_run box27686_10_gram1009_left_eq box27686_10_gram1009_right_eq box27686_10_gram1010_checked box27686_10_gram1021_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
