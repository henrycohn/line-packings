module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1107_right.bind (run row27686Orientation.signs 2 0xa0727031))).map Grid.toRows)
private def box27686_13_gram1145_run0 : Option (Grid 12) := box27686_13_gram1145_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1145_run0_eq : (box27686_13_gram1107_right.bind (run row27686Orientation.signs 2 0xa0727031)) = box27686_13_gram1145_run0 := by decide +kernel

private theorem box27686_13_gram1145_run : box27686_13_gram1107_right.bind (run row27686Orientation.signs 2 0xa0727031) = box27686_13_gram1145_run0 :=
  box27686_13_gram1145_run0_eq

private def box27686_13_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1145_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram1145_left : Option (Grid 12) := box27686_13_gram1145_leftRows.map Grid.ofRows
private theorem box27686_13_gram1145_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1145_run0 0 0 1 10 (136710626180799) false = box27686_13_gram1145_left := by decide +kernel

private def box27686_13_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1145_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram1145_right : Option (Grid 12) := box27686_13_gram1145_rightRows.map Grid.ofRows
private theorem box27686_13_gram1145_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1145_run0 0 0 1 10 (136710626180799) true = box27686_13_gram1145_right := by decide +kernel

private def box27686_13_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1145_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_13_gram1146_run0 : Option (Grid 12) := box27686_13_gram1146_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1146_run0_eq : (box27686_13_gram1145_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_13_gram1146_run0 := by decide +kernel

private theorem box27686_13_gram1146_run : box27686_13_gram1145_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_13_gram1146_run0 :=
  box27686_13_gram1146_run0_eq

private def box27686_13_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1146_run0 0 0 3 7 (74595369451563) false).map Grid.toRows)
private def box27686_13_gram1146_left : Option (Grid 12) := box27686_13_gram1146_leftRows.map Grid.ofRows
private theorem box27686_13_gram1146_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1146_run0 0 0 3 7 (74595369451563) false = box27686_13_gram1146_left := by decide +kernel

private def box27686_13_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1146_run0 0 0 3 7 (74595369451563) true).map Grid.toRows)
private def box27686_13_gram1146_right : Option (Grid 12) := box27686_13_gram1146_rightRows.map Grid.ofRows
private theorem box27686_13_gram1146_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1146_run0 0 0 3 7 (74595369451563) true = box27686_13_gram1146_right := by decide +kernel

private def box27686_13_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1146_left.bind (run row27686Orientation.signs 11 0x213032102130321021302173321043a72173a3713270))).map Grid.toRows)
private def box27686_13_gram1147_run0 : Option (Grid 12) := box27686_13_gram1147_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1147_run0_eq : (box27686_13_gram1146_left.bind (run row27686Orientation.signs 11 0x213032102130321021302173321043a72173a3713270)) = box27686_13_gram1147_run0 := by decide +kernel

private theorem box27686_13_gram1147_run : box27686_13_gram1146_left.bind (run row27686Orientation.signs 11 0x213032102130321021302173321043a72173a3713270) = box27686_13_gram1147_run0 :=
  box27686_13_gram1147_run0_eq

private def box27686_13_gram1147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1147_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram1147_left : Option (Grid 12) := box27686_13_gram1147_leftRows.map Grid.ofRows
private theorem box27686_13_gram1147_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1147_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram1147_left := by decide +kernel

private def box27686_13_gram1147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1147_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram1147_right : Option (Grid 12) := box27686_13_gram1147_rightRows.map Grid.ofRows
private theorem box27686_13_gram1147_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1147_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram1147_right := by decide +kernel

private def box27686_13_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1147_left.bind (run row27686Orientation.signs 27 0x61a52173a65363523210a27352732173321021733210217353415471537140316320321087a321739143a072607275a1a37143717031))).map Grid.toRows)
private def box27686_13_gram1148_run0 : Option (Grid 12) := box27686_13_gram1148_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1148_run0_eq : (box27686_13_gram1147_left.bind (run row27686Orientation.signs 27 0x61a52173a65363523210a27352732173321021733210217353415471537140316320321087a321739143a072607275a1a37143717031)) = box27686_13_gram1148_run0 := by decide +kernel

private theorem box27686_13_gram1148_run : box27686_13_gram1147_left.bind (run row27686Orientation.signs 27 0x61a52173a65363523210a27352732173321021733210217353415471537140316320321087a321739143a072607275a1a37143717031) = box27686_13_gram1148_run0 :=
  box27686_13_gram1148_run0_eq

private def box27686_13_gram1148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1148_run0 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram1148_left : Option (Grid 12) := box27686_13_gram1148_leftRows.map Grid.ofRows
private theorem box27686_13_gram1148_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1148_run0 0 0 1 10 (125100074796425) false = box27686_13_gram1148_left := by decide +kernel

private def box27686_13_gram1148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1148_run0 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram1148_right : Option (Grid 12) := box27686_13_gram1148_rightRows.map Grid.ofRows
private theorem box27686_13_gram1148_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1148_run0 0 0 1 10 (125100074796425) true = box27686_13_gram1148_right := by decide +kernel

private def box27686_13_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1148_left.bind (run row27686Orientation.signs 32 0x90a898b6807387a196718671762186b996b861759783817387a1967186217621a940984084a761a58493a9839783827381738073975376539543914387a15471537195414031a621984084a743a761a587a3a2738173a073807387a175a1a471a371a621))).map Grid.toRows)
private def box27686_13_gram1149_run0 : Option (Grid 12) := box27686_13_gram1149_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1149_run0_eq : (box27686_13_gram1148_left.bind (run row27686Orientation.signs 32 0x90a898b6807387a196718671762186b996b861759783817387a1967186217621a940984084a761a58493a9839783827381738073975376539543914387a15471537195414031a621984084a743a761a587a3a2738173a073807387a175a1a471a371a621)) = box27686_13_gram1149_run0 := by decide +kernel

private def box27686_13_gram1149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1149_run0.bind (run row27686Orientation.signs 18 0x90a898b6807387a196718671762186b996b861759783817387a1967186217621a9409840))).map Grid.toRows)
private def box27686_13_gram1149_run32 : Option (Grid 12) := box27686_13_gram1149_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1149_run32_eq : (box27686_13_gram1149_run0.bind (run row27686Orientation.signs 18 0x90a898b6807387a196718671762186b996b861759783817387a1967186217621a9409840)) = box27686_13_gram1149_run32 := by decide +kernel

private theorem box27686_13_gram1149_run : box27686_13_gram1148_left.bind (run row27686Orientation.signs 50 0x90a898b6807387a196718671762186b996b861759783817387a1967186217621a940984084a761a58493a9839783827381738073975376539543914387a15471537195414031a621984084a743a761a587a3a2738173a073807387a175a1a471a371a621) = box27686_13_gram1149_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x90a898b6807387a196718671762186b996b861759783817387a1967186217621a940984084a761a58493a9839783827381738073975376539543914387a15471537195414031a621984084a743a761a587a3a2738173a073807387a175a1a471a371a621 box27686_13_gram1149_run0_eq (box27686_13_gram1149_run32_eq)

def box27686_13_gram1149 : Tree 12 := .close 50 0x90a898b6807387a196718671762186b996b861759783817387a1967186217621a940984084a761a58493a9839783827381738073975376539543914387a15471537195414031a621984084a743a761a587a3a2738173a073807387a175a1a471a371a621
private theorem box27686_13_gram1149_checked : box27686_13_gram1149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1148_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1149_run (by decide +kernel)

private def box27686_13_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1148_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762198a0a94061758173807387a1a05170515031762161a5217350739753765353719541a62132a061a587a3a273a07375a1a471a371))).map Grid.toRows)
private def box27686_13_gram1150_run0 : Option (Grid 12) := box27686_13_gram1150_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1150_run0_eq : (box27686_13_gram1148_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762198a0a94061758173807387a1a05170515031762161a5217350739753765353719541a62132a061a587a3a273a07375a1a471a371)) = box27686_13_gram1150_run0 := by decide +kernel

private theorem box27686_13_gram1150_run : box27686_13_gram1148_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762198a0a94061758173807387a1a05170515031762161a5217350739753765353719541a62132a061a587a3a273a07375a1a471a371) = box27686_13_gram1150_run0 :=
  box27686_13_gram1150_run0_eq

def box27686_13_gram1150 : Tree 12 := .close 32 0x86b996b898b696718671762198a0a94061758173807387a1a05170515031762161a5217350739753765353719541a62132a061a587a3a273a07375a1a471a371
private theorem box27686_13_gram1150_checked : box27686_13_gram1150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1148_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1150_run (by decide +kernel)

def box27686_13_gram1148 : Tree 12 := .split 27 0x61a52173a65363523210a27352732173321021733210217353415471537140316320321087a321739143a072607275a1a37143717031 1 10 (125100074796425) box27686_13_gram1149 box27686_13_gram1150
private theorem box27686_13_gram1148_checked : box27686_13_gram1148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1147_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1148_run box27686_13_gram1148_left_eq box27686_13_gram1148_right_eq box27686_13_gram1149_checked box27686_13_gram1150_checked

private def box27686_13_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1147_right.bind (run row27686Orientation.signs 31 0x96716175762161757621213032102130321061a5a974a6537653a072635253719731403121306320321043a7527321739143607275a15471a37143717031))).map Grid.toRows)
private def box27686_13_gram1151_run0 : Option (Grid 12) := box27686_13_gram1151_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1151_run0_eq : (box27686_13_gram1147_right.bind (run row27686Orientation.signs 31 0x96716175762161757621213032102130321061a5a974a6537653a072635253719731403121306320321043a7527321739143607275a15471a37143717031)) = box27686_13_gram1151_run0 := by decide +kernel

private theorem box27686_13_gram1151_run : box27686_13_gram1147_right.bind (run row27686Orientation.signs 31 0x96716175762161757621213032102130321061a5a974a6537653a072635253719731403121306320321043a7527321739143607275a15471a37143717031) = box27686_13_gram1151_run0 :=
  box27686_13_gram1151_run0_eq

private def box27686_13_gram1151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1151_run0 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram1151_left : Option (Grid 12) := box27686_13_gram1151_leftRows.map Grid.ofRows
private theorem box27686_13_gram1151_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1151_run0 0 0 1 10 (125100074796425) false = box27686_13_gram1151_left := by decide +kernel

private def box27686_13_gram1151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1151_run0 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram1151_right : Option (Grid 12) := box27686_13_gram1151_rightRows.map Grid.ofRows
private theorem box27686_13_gram1151_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1151_run0 0 0 1 10 (125100074796425) true = box27686_13_gram1151_right := by decide +kernel

private def box27686_13_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1151_left.bind (run row27686Orientation.signs 32 0x906490a3a382607264a1a681768186718261649086b996b898b69675957481739753a072a67186716471537195416021a940984084a7617587a380a3a27382738173a073807387a175a154a1a371))).map Grid.toRows)
private def box27686_13_gram1152_run0 : Option (Grid 12) := box27686_13_gram1152_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1152_run0_eq : (box27686_13_gram1151_left.bind (run row27686Orientation.signs 32 0x906490a3a382607264a1a681768186718261649086b996b898b69675957481739753a072a67186716471537195416021a940984084a7617587a380a3a27382738173a073807387a175a154a1a371)) = box27686_13_gram1152_run0 := by decide +kernel

private def box27686_13_gram1152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1152_run0.bind (run row27686Orientation.signs 7 0x906490a3a382607264a1a6817681))).map Grid.toRows)
private def box27686_13_gram1152_run32 : Option (Grid 12) := box27686_13_gram1152_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1152_run32_eq : (box27686_13_gram1152_run0.bind (run row27686Orientation.signs 7 0x906490a3a382607264a1a6817681)) = box27686_13_gram1152_run32 := by decide +kernel

private theorem box27686_13_gram1152_run : box27686_13_gram1151_left.bind (run row27686Orientation.signs 39 0x906490a3a382607264a1a681768186718261649086b996b898b69675957481739753a072a67186716471537195416021a940984084a7617587a380a3a27382738173a073807387a175a154a1a371) = box27686_13_gram1152_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x906490a3a382607264a1a681768186718261649086b996b898b69675957481739753a072a67186716471537195416021a940984084a7617587a380a3a27382738173a073807387a175a154a1a371 box27686_13_gram1152_run0_eq (box27686_13_gram1152_run32_eq)

def box27686_13_gram1152 : Tree 12 := .close 39 0x906490a3a382607264a1a681768186718261649086b996b898b69675957481739753a072a67186716471537195416021a940984084a7617587a380a3a27382738173a073807387a175a154a1a371
private theorem box27686_13_gram1152_checked : box27686_13_gram1152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1151_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1152_run (by decide +kernel)

private def box27686_13_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1151_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68671984086b996b884a798b696756175957487a38173807397539543a37286716371537153414031762198402130321084a743a721a76175957487a380a3a273a073807387a175a154a1a371))).map Grid.toRows)
private def box27686_13_gram1153_run0 : Option (Grid 12) := box27686_13_gram1153_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1153_run0_eq : (box27686_13_gram1151_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68671984086b996b884a798b696756175957487a38173807397539543a37286716371537153414031762198402130321084a743a721a76175957487a380a3a273a073807387a175a154a1a371)) = box27686_13_gram1153_run0 := by decide +kernel

private def box27686_13_gram1153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1153_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b68671984086b996b884a798b6))).map Grid.toRows)
private def box27686_13_gram1153_run32 : Option (Grid 12) := box27686_13_gram1153_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1153_run32_eq : (box27686_13_gram1153_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b68671984086b996b884a798b6)) = box27686_13_gram1153_run32 := by decide +kernel

private theorem box27686_13_gram1153_run : box27686_13_gram1151_right.bind (run row27686Orientation.signs 42 0x63b996b8b39898b68671984086b996b884a798b696756175957487a38173807397539543a37286716371537153414031762198402130321084a743a721a76175957487a380a3a273a073807387a175a154a1a371) = box27686_13_gram1153_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b996b8b39898b68671984086b996b884a798b696756175957487a38173807397539543a37286716371537153414031762198402130321084a743a721a76175957487a380a3a273a073807387a175a154a1a371 box27686_13_gram1153_run0_eq (box27686_13_gram1153_run32_eq)

def box27686_13_gram1153 : Tree 12 := .close 42 0x63b996b8b39898b68671984086b996b884a798b696756175957487a38173807397539543a37286716371537153414031762198402130321084a743a721a76175957487a380a3a273a073807387a175a154a1a371
private theorem box27686_13_gram1153_checked : box27686_13_gram1153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1151_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1153_run (by decide +kernel)

def box27686_13_gram1151 : Tree 12 := .split 31 0x96716175762161757621213032102130321061a5a974a6537653a072635253719731403121306320321043a7527321739143607275a15471a37143717031 1 10 (125100074796425) box27686_13_gram1152 box27686_13_gram1153
private theorem box27686_13_gram1151_checked : box27686_13_gram1151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1147_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1151_run box27686_13_gram1151_left_eq box27686_13_gram1151_right_eq box27686_13_gram1152_checked box27686_13_gram1153_checked

def box27686_13_gram1147 : Tree 12 := .split 11 0x213032102130321021302173321043a72173a3713270 1 7 (-32215663721436) box27686_13_gram1148 box27686_13_gram1151
private theorem box27686_13_gram1147_checked : box27686_13_gram1147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1146_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1147_run box27686_13_gram1147_left_eq box27686_13_gram1147_right_eq box27686_13_gram1148_checked box27686_13_gram1151_checked

private def box27686_13_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1146_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_13_gram1154_run0 : Option (Grid 12) := box27686_13_gram1154_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1154_run0_eq : (box27686_13_gram1146_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_13_gram1154_run0 := by decide +kernel

private theorem box27686_13_gram1154_run : box27686_13_gram1146_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_13_gram1154_run0 :=
  box27686_13_gram1154_run0_eq

private def box27686_13_gram1154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1154_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram1154_left : Option (Grid 12) := box27686_13_gram1154_leftRows.map Grid.ofRows
private theorem box27686_13_gram1154_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1154_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram1154_left := by decide +kernel

private def box27686_13_gram1154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1154_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram1154_right : Option (Grid 12) := box27686_13_gram1154_rightRows.map Grid.ofRows
private theorem box27686_13_gram1154_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1154_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram1154_right := by decide +kernel

private def box27686_13_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1154_left.bind (run row27686Orientation.signs 11 0x632021735371403132709143a072607275a143717031))).map Grid.toRows)
private def box27686_13_gram1155_run0 : Option (Grid 12) := box27686_13_gram1155_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1155_run0_eq : (box27686_13_gram1154_left.bind (run row27686Orientation.signs 11 0x632021735371403132709143a072607275a143717031)) = box27686_13_gram1155_run0 := by decide +kernel

private theorem box27686_13_gram1155_run : box27686_13_gram1154_left.bind (run row27686Orientation.signs 11 0x632021735371403132709143a072607275a143717031) = box27686_13_gram1155_run0 :=
  box27686_13_gram1155_run0_eq

private def box27686_13_gram1155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1155_run0 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram1155_left : Option (Grid 12) := box27686_13_gram1155_leftRows.map Grid.ofRows
private theorem box27686_13_gram1155_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1155_run0 0 0 1 10 (125100074796425) false = box27686_13_gram1155_left := by decide +kernel

private def box27686_13_gram1155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1155_run0 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram1155_right : Option (Grid 12) := box27686_13_gram1155_rightRows.map Grid.ofRows
private theorem box27686_13_gram1155_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1155_run0 0 0 1 10 (125100074796425) true = box27686_13_gram1155_right := by decide +kernel

private def box27686_13_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1155_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718671762196b861a5a621862161a576539571a621984061a59783a27382732173807387a184a1a621327061a58193a653635270519541503184a0984052738073507397539143547153719541403184a743a787a3a273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_13_gram1156_run0 : Option (Grid 12) := box27686_13_gram1156_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1156_run0_eq : (box27686_13_gram1155_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718671762196b861a5a621862161a576539571a621984061a59783a27382732173807387a184a1a621327061a58193a653635270519541503184a0984052738073507397539143547153719541403184a743a787a3a273a07387a175a154a1a471a371)) = box27686_13_gram1156_run0 := by decide +kernel

private def box27686_13_gram1156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1156_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b69675637596718671762196b861a5a621862161a576539571a621984061a59783a273827321738073))).map Grid.toRows)
private def box27686_13_gram1156_run32 : Option (Grid 12) := box27686_13_gram1156_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1156_run32_eq : (box27686_13_gram1156_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b69675637596718671762196b861a5a621862161a576539571a621984061a59783a273827321738073)) = box27686_13_gram1156_run32 := by decide +kernel

private theorem box27686_13_gram1156_run : box27686_13_gram1155_left.bind (run row27686Orientation.signs 56 0x63b996b8b39898b69675637596718671762196b861a5a621862161a576539571a621984061a59783a27382732173807387a184a1a621327061a58193a653635270519541503184a0984052738073507397539143547153719541403184a743a787a3a273a07387a175a154a1a471a371) = box27686_13_gram1156_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b69675637596718671762196b861a5a621862161a576539571a621984061a59783a27382732173807387a184a1a621327061a58193a653635270519541503184a0984052738073507397539143547153719541403184a743a787a3a273a07387a175a154a1a471a371 box27686_13_gram1156_run0_eq (box27686_13_gram1156_run32_eq)

def box27686_13_gram1156 : Tree 12 := .close 56 0x63b996b8b39898b69675637596718671762196b861a5a621862161a576539571a621984061a59783a27382732173807387a184a1a621327061a58193a653635270519541503184a0984052738073507397539143547153719541403184a743a787a3a273a07387a175a154a1a471a371
private theorem box27686_13_gram1156_checked : box27686_13_gram1156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1155_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1156_run (by decide +kernel)

private def box27686_13_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1155_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718671762198a0a94097406175819321738073a05170515031762198a032a021a761a5a2732173807350739753a6537653954363525371954132a0a94087a3a2735273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_13_gram1157_run0 : Option (Grid 12) := box27686_13_gram1157_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1157_run0_eq : (box27686_13_gram1155_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718671762198a0a94097406175819321738073a05170515031762198a032a021a761a5a2732173807350739753a6537653954363525371954132a0a94087a3a2735273a07375a154a1a471a371)) = box27686_13_gram1157_run0 := by decide +kernel

private def box27686_13_gram1157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1157_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b6637596718671762198a0a94097406175))).map Grid.toRows)
private def box27686_13_gram1157_run32 : Option (Grid 12) := box27686_13_gram1157_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1157_run32_eq : (box27686_13_gram1157_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b6637596718671762198a0a94097406175)) = box27686_13_gram1157_run32 := by decide +kernel

private theorem box27686_13_gram1157_run : box27686_13_gram1155_right.bind (run row27686Orientation.signs 44 0x63b996b8b39898b6637596718671762198a0a94097406175819321738073a05170515031762198a032a021a761a5a2732173807350739753a6537653954363525371954132a0a94087a3a2735273a07375a154a1a471a371) = box27686_13_gram1157_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b6637596718671762198a0a94097406175819321738073a05170515031762198a032a021a761a5a2732173807350739753a6537653954363525371954132a0a94087a3a2735273a07375a154a1a471a371 box27686_13_gram1157_run0_eq (box27686_13_gram1157_run32_eq)

def box27686_13_gram1157 : Tree 12 := .close 44 0x63b996b8b39898b6637596718671762198a0a94097406175819321738073a05170515031762198a032a021a761a5a2732173807350739753a6537653954363525371954132a0a94087a3a2735273a07375a154a1a471a371
private theorem box27686_13_gram1157_checked : box27686_13_gram1157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1155_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1157_run (by decide +kernel)

def box27686_13_gram1155 : Tree 12 := .split 11 0x632021735371403132709143a072607275a143717031 1 10 (125100074796425) box27686_13_gram1156 box27686_13_gram1157
private theorem box27686_13_gram1155_checked : box27686_13_gram1155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1154_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1155_run box27686_13_gram1155_left_eq box27686_13_gram1155_right_eq box27686_13_gram1156_checked box27686_13_gram1157_checked

private def box27686_13_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1154_right.bind (run row27686Orientation.signs 32 0x762161a5a62161a5a62161a5a2732173a6537653635232a0a2735273a072954132a097406320a2739143a07253714031327043a7a273a073607275a15471a37143717031))).map Grid.toRows)
private def box27686_13_gram1158_run0 : Option (Grid 12) := box27686_13_gram1158_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1158_run0_eq : (box27686_13_gram1154_right.bind (run row27686Orientation.signs 32 0x762161a5a62161a5a62161a5a2732173a6537653635232a0a2735273a072954132a097406320a2739143a07253714031327043a7a273a073607275a15471a37143717031)) = box27686_13_gram1158_run0 := by decide +kernel

private def box27686_13_gram1158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1158_run0.bind (run row27686Orientation.signs 2 0x762161a5))).map Grid.toRows)
private def box27686_13_gram1158_run32 : Option (Grid 12) := box27686_13_gram1158_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1158_run32_eq : (box27686_13_gram1158_run0.bind (run row27686Orientation.signs 2 0x762161a5)) = box27686_13_gram1158_run32 := by decide +kernel

private theorem box27686_13_gram1158_run : box27686_13_gram1154_right.bind (run row27686Orientation.signs 34 0x762161a5a62161a5a62161a5a2732173a6537653635232a0a2735273a072954132a097406320a2739143a07253714031327043a7a273a073607275a15471a37143717031) = box27686_13_gram1158_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x762161a5a62161a5a62161a5a2732173a6537653635232a0a2735273a072954132a097406320a2739143a07253714031327043a7a273a073607275a15471a37143717031 box27686_13_gram1158_run0_eq (box27686_13_gram1158_run32_eq)

private def box27686_13_gram1158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1158_run32 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram1158_left : Option (Grid 12) := box27686_13_gram1158_leftRows.map Grid.ofRows
private theorem box27686_13_gram1158_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1158_run32 0 0 1 10 (125100074796425) false = box27686_13_gram1158_left := by decide +kernel

private def box27686_13_gram1158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1158_run32 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram1158_right : Option (Grid 12) := box27686_13_gram1158_rightRows.map Grid.ofRows
private theorem box27686_13_gram1158_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1158_run32 0 0 1 10 (125100074796425) true = box27686_13_gram1158_right := by decide +kernel

private def box27686_13_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1158_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867163717621984086b996b898b6967561758173217380739753967186719541762132a0984084a7617587a380a3a2738173a0738073975387a175a154a1a371))).map Grid.toRows)
private def box27686_13_gram1159_run0 : Option (Grid 12) := box27686_13_gram1159_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1159_run0_eq : (box27686_13_gram1158_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867163717621984086b996b898b6967561758173217380739753967186719541762132a0984084a7617587a380a3a2738173a0738073975387a175a154a1a371)) = box27686_13_gram1159_run0 := by decide +kernel

private def box27686_13_gram1159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1159_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69675))).map Grid.toRows)
private def box27686_13_gram1159_run32 : Option (Grid 12) := box27686_13_gram1159_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1159_run32_eq : (box27686_13_gram1159_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69675)) = box27686_13_gram1159_run32 := by decide +kernel

private theorem box27686_13_gram1159_run : box27686_13_gram1158_left.bind (run row27686Orientation.signs 37 0x63b996b8b39898b69675867163717621984086b996b898b6967561758173217380739753967186719541762132a0984084a7617587a380a3a2738173a0738073975387a175a154a1a371) = box27686_13_gram1159_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b69675867163717621984086b996b898b6967561758173217380739753967186719541762132a0984084a7617587a380a3a2738173a0738073975387a175a154a1a371 box27686_13_gram1159_run0_eq (box27686_13_gram1159_run32_eq)

def box27686_13_gram1159 : Tree 12 := .close 37 0x63b996b8b39898b69675867163717621984086b996b898b6967561758173217380739753967186719541762132a0984084a7617587a380a3a2738173a0738073975387a175a154a1a371
private theorem box27686_13_gram1159_checked : box27686_13_gram1159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1158_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1159_run (by decide +kernel)

private def box27686_13_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1158_right.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696756375975386719541762198a0a9402130321032a721a7617587a380a3a07375a154a1a471a371))).map Grid.toRows)
private def box27686_13_gram1160_run0 : Option (Grid 12) := box27686_13_gram1160_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1160_run0_eq : (box27686_13_gram1158_right.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696756375975386719541762198a0a9402130321032a721a7617587a380a3a07375a154a1a471a371)) = box27686_13_gram1160_run0 := by decide +kernel

private theorem box27686_13_gram1160_run : box27686_13_gram1158_right.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696756375975386719541762198a0a9402130321032a721a7617587a380a3a07375a154a1a471a371) = box27686_13_gram1160_run0 :=
  box27686_13_gram1160_run0_eq

def box27686_13_gram1160 : Tree 12 := .close 24 0x63b996b8b39898b696756375975386719541762198a0a9402130321032a721a7617587a380a3a07375a154a1a471a371
private theorem box27686_13_gram1160_checked : box27686_13_gram1160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1158_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1160_run (by decide +kernel)

def box27686_13_gram1158 : Tree 12 := .split 34 0x762161a5a62161a5a62161a5a2732173a6537653635232a0a2735273a072954132a097406320a2739143a07253714031327043a7a273a073607275a15471a37143717031 1 10 (125100074796425) box27686_13_gram1159 box27686_13_gram1160
private theorem box27686_13_gram1158_checked : box27686_13_gram1158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1154_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1158_run box27686_13_gram1158_left_eq box27686_13_gram1158_right_eq box27686_13_gram1159_checked box27686_13_gram1160_checked

def box27686_13_gram1154 : Tree 12 := .split 2 0x43a7a371 1 7 (-32215663721436) box27686_13_gram1155 box27686_13_gram1158
private theorem box27686_13_gram1154_checked : box27686_13_gram1154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1146_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1154_run box27686_13_gram1154_left_eq box27686_13_gram1154_right_eq box27686_13_gram1155_checked box27686_13_gram1158_checked

def box27686_13_gram1146 : Tree 12 := .split 1 0xa471 3 7 (74595369451563) box27686_13_gram1147 box27686_13_gram1154
private theorem box27686_13_gram1146_checked : box27686_13_gram1146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1145_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1146_run box27686_13_gram1146_left_eq box27686_13_gram1146_right_eq box27686_13_gram1147_checked box27686_13_gram1154_checked

private def box27686_13_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1145_right.bind (run row27686Orientation.signs 26 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a273213032a0a273a03132a082a7a27387a175a1a471a371a031))).map Grid.toRows)
private def box27686_13_gram1161_run0 : Option (Grid 12) := box27686_13_gram1161_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1161_run0_eq : (box27686_13_gram1145_right.bind (run row27686Orientation.signs 26 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a273213032a0a273a03132a082a7a27387a175a1a471a371a031)) = box27686_13_gram1161_run0 := by decide +kernel

private theorem box27686_13_gram1161_run : box27686_13_gram1145_right.bind (run row27686Orientation.signs 26 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a273213032a0a273a03132a082a7a27387a175a1a471a371a031) = box27686_13_gram1161_run0 :=
  box27686_13_gram1161_run0_eq

private def box27686_13_gram1161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1161_run0 0 0 3 7 (74595369451563) false).map Grid.toRows)
private def box27686_13_gram1161_left : Option (Grid 12) := box27686_13_gram1161_leftRows.map Grid.ofRows
private theorem box27686_13_gram1161_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1161_run0 0 0 3 7 (74595369451563) false = box27686_13_gram1161_left := by decide +kernel

private def box27686_13_gram1161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1161_run0 0 0 3 7 (74595369451563) true).map Grid.toRows)
private def box27686_13_gram1161_right : Option (Grid 12) := box27686_13_gram1161_rightRows.map Grid.ofRows
private theorem box27686_13_gram1161_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1161_run0 0 0 3 7 (74595369451563) true = box27686_13_gram1161_right := by decide +kernel

private def box27686_13_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1161_left.bind (run row27686Orientation.signs 32 0x21a761a5a273a372a6212130321021a761a5a273a3722130321043a721a7a2737653a3726352a6212130321021a761a5a2735273a653a37263522130321021a7a2735273a37232a021306320321021a7a273a37232a021303210a2732173a073a0726072a3715371703121303210))).map Grid.toRows)
private def box27686_13_gram1162_run0 : Option (Grid 12) := box27686_13_gram1162_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1162_run0_eq : (box27686_13_gram1161_left.bind (run row27686Orientation.signs 32 0x21a761a5a273a372a6212130321021a761a5a273a3722130321043a721a7a2737653a3726352a6212130321021a761a5a2735273a653a37263522130321021a7a2735273a37232a021306320321021a7a273a37232a021303210a2732173a073a0726072a3715371703121303210)) = box27686_13_gram1162_run0 := by decide +kernel

private def box27686_13_gram1162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1162_run0.bind (run row27686Orientation.signs 23 0x21a761a5a273a372a6212130321021a761a5a273a3722130321043a721a7a2737653a3726352a6212130321021a7))).map Grid.toRows)
private def box27686_13_gram1162_run32 : Option (Grid 12) := box27686_13_gram1162_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1162_run32_eq : (box27686_13_gram1162_run0.bind (run row27686Orientation.signs 23 0x21a761a5a273a372a6212130321021a761a5a273a3722130321043a721a7a2737653a3726352a6212130321021a7)) = box27686_13_gram1162_run32 := by decide +kernel

private theorem box27686_13_gram1162_run : box27686_13_gram1161_left.bind (run row27686Orientation.signs 55 0x21a761a5a273a372a6212130321021a761a5a273a3722130321043a721a7a2737653a3726352a6212130321021a761a5a2735273a653a37263522130321021a7a2735273a37232a021306320321021a7a273a37232a021303210a2732173a073a0726072a3715371703121303210) = box27686_13_gram1162_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x21a761a5a273a372a6212130321021a761a5a273a3722130321043a721a7a2737653a3726352a6212130321021a761a5a2735273a653a37263522130321021a7a2735273a37232a021306320321021a7a273a37232a021303210a2732173a073a0726072a3715371703121303210 box27686_13_gram1162_run0_eq (box27686_13_gram1162_run32_eq)

private def box27686_13_gram1162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1162_run32 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram1162_left : Option (Grid 12) := box27686_13_gram1162_leftRows.map Grid.ofRows
private theorem box27686_13_gram1162_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1162_run32 0 0 1 7 (-32215663721436) false = box27686_13_gram1162_left := by decide +kernel

private def box27686_13_gram1162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1162_run32 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram1162_right : Option (Grid 12) := box27686_13_gram1162_rightRows.map Grid.ofRows
private theorem box27686_13_gram1162_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1162_run32 0 0 1 7 (-32215663721436) true = box27686_13_gram1162_right := by decide +kernel

private def box27686_13_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1162_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718621762163219840321084a721a7617587a375a382a380a3a27382732173a372537197314031762132a0617587a3a2732173a07380739143a372a07275a1a37143717031762121303210))).map Grid.toRows)
private def box27686_13_gram1163_run0 : Option (Grid 12) := box27686_13_gram1163_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1163_run0_eq : (box27686_13_gram1162_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718621762163219840321084a721a7617587a375a382a380a3a27382732173a372537197314031762132a0617587a3a2732173a07380739143a372a07275a1a37143717031762121303210)) = box27686_13_gram1163_run0 := by decide +kernel

private def box27686_13_gram1163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1163_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6967186217621632198403210))).map Grid.toRows)
private def box27686_13_gram1163_run32 : Option (Grid 12) := box27686_13_gram1163_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1163_run32_eq : (box27686_13_gram1163_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6967186217621632198403210)) = box27686_13_gram1163_run32 := by decide +kernel

private theorem box27686_13_gram1163_run : box27686_13_gram1162_left.bind (run row27686Orientation.signs 42 0x63b996b8b39898b696718621762163219840321084a721a7617587a375a382a380a3a27382732173a372537197314031762132a0617587a3a2732173a07380739143a372a07275a1a37143717031762121303210) = box27686_13_gram1163_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b996b8b39898b696718621762163219840321084a721a7617587a375a382a380a3a27382732173a372537197314031762132a0617587a3a2732173a07380739143a372a07275a1a37143717031762121303210 box27686_13_gram1163_run0_eq (box27686_13_gram1163_run32_eq)

def box27686_13_gram1163 : Tree 12 := .close 42 0x63b996b8b39898b696718621762163219840321084a721a7617587a375a382a380a3a27382732173a372537197314031762132a0617587a3a2732173a07380739143a372a07275a1a37143717031762121303210
private theorem box27686_13_gram1163_checked : box27686_13_gram1163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1162_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1163_run (by decide +kernel)

private def box27686_13_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1162_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_13_gram1164_run0 : Option (Grid 12) := box27686_13_gram1164_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1164_run0_eq : (box27686_13_gram1162_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_13_gram1164_run0 := by decide +kernel

private theorem box27686_13_gram1164_run : box27686_13_gram1162_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_13_gram1164_run0 :=
  box27686_13_gram1164_run0_eq

def box27686_13_gram1164 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_13_gram1164_checked : box27686_13_gram1164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1162_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1164_run (by decide +kernel)

def box27686_13_gram1162 : Tree 12 := .split 55 0x21a761a5a273a372a6212130321021a761a5a273a3722130321043a721a7a2737653a3726352a6212130321021a761a5a2735273a653a37263522130321021a7a2735273a37232a021306320321021a7a273a37232a021303210a2732173a073a0726072a3715371703121303210 1 7 (-32215663721436) box27686_13_gram1163 box27686_13_gram1164
private theorem box27686_13_gram1162_checked : box27686_13_gram1162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1161_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1162_run box27686_13_gram1162_left_eq box27686_13_gram1162_right_eq box27686_13_gram1163_checked box27686_13_gram1164_checked

private def box27686_13_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1161_right.bind (run row27686Orientation.signs 23 0x312032a721a7a273a372a3212130321021a7a273a37232a02130321032a721a7a273a073a372a072a37170313210))).map Grid.toRows)
private def box27686_13_gram1165_run0 : Option (Grid 12) := box27686_13_gram1165_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1165_run0_eq : (box27686_13_gram1161_right.bind (run row27686Orientation.signs 23 0x312032a721a7a273a372a3212130321021a7a273a37232a02130321032a721a7a273a073a372a072a37170313210)) = box27686_13_gram1165_run0 := by decide +kernel

private theorem box27686_13_gram1165_run : box27686_13_gram1161_right.bind (run row27686Orientation.signs 23 0x312032a721a7a273a372a3212130321021a7a273a37232a02130321032a721a7a273a073a372a072a37170313210) = box27686_13_gram1165_run0 :=
  box27686_13_gram1165_run0_eq

def box27686_13_gram1165 : Tree 12 := .close 23 0x312032a721a7a273a372a3212130321021a7a273a37232a02130321032a721a7a273a073a372a072a37170313210
private theorem box27686_13_gram1165_checked : box27686_13_gram1165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1161_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1165_run (by decide +kernel)

def box27686_13_gram1161 : Tree 12 := .split 26 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a273213032a0a273a03132a082a7a27387a175a1a471a371a031 3 7 (74595369451563) box27686_13_gram1162 box27686_13_gram1165
private theorem box27686_13_gram1161_checked : box27686_13_gram1161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1145_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1161_run box27686_13_gram1161_left_eq box27686_13_gram1161_right_eq box27686_13_gram1162_checked box27686_13_gram1165_checked

def box27686_13_gram1145 : Tree 12 := .split 2 0xa0727031 1 10 (136710626180799) box27686_13_gram1146 box27686_13_gram1161
theorem box27686_13_gram1145_checked : box27686_13_gram1145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1107_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1145_run box27686_13_gram1145_left_eq box27686_13_gram1145_right_eq box27686_13_gram1146_checked box27686_13_gram1161_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
