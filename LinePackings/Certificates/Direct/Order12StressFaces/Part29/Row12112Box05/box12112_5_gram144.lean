module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

/-! # Gram checks for row 12112 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_5_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram143_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_5_gram144_run0 : Option (Grid 12) := box12112_5_gram144_run0Rows.map Grid.ofRows
private theorem box12112_5_gram144_run0_eq : (box12112_5_gram143_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_5_gram144_run0 := by decide +kernel

private theorem box12112_5_gram144_run : box12112_5_gram143_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_5_gram144_run0 :=
  box12112_5_gram144_run0_eq

private def box12112_5_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram144_run0 0 0 3 6 (-12724333488769) false).map Grid.toRows)
private def box12112_5_gram144_left : Option (Grid 12) := box12112_5_gram144_leftRows.map Grid.ofRows
private theorem box12112_5_gram144_left_eq : splitChild? row12112Orientation.signs box12112_5_gram144_run0 0 0 3 6 (-12724333488769) false = box12112_5_gram144_left := by decide +kernel

private def box12112_5_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram144_run0 0 0 3 6 (-12724333488769) true).map Grid.toRows)
private def box12112_5_gram144_right : Option (Grid 12) := box12112_5_gram144_rightRows.map Grid.ofRows
private theorem box12112_5_gram144_right_eq : splitChild? row12112Orientation.signs box12112_5_gram144_run0 0 0 3 6 (-12724333488769) true = box12112_5_gram144_right := by decide +kernel

private def box12112_5_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram144_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_5_gram145_run0 : Option (Grid 12) := box12112_5_gram145_run0Rows.map Grid.ofRows
private theorem box12112_5_gram145_run0_eq : (box12112_5_gram144_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_5_gram145_run0 := by decide +kernel

private theorem box12112_5_gram145_run : box12112_5_gram144_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_5_gram145_run0 :=
  box12112_5_gram145_run0_eq

private def box12112_5_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram145_run0 0 0 2 8 (-134169114948801) false).map Grid.toRows)
private def box12112_5_gram145_left : Option (Grid 12) := box12112_5_gram145_leftRows.map Grid.ofRows
private theorem box12112_5_gram145_left_eq : splitChild? row12112Orientation.signs box12112_5_gram145_run0 0 0 2 8 (-134169114948801) false = box12112_5_gram145_left := by decide +kernel

private def box12112_5_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram145_run0 0 0 2 8 (-134169114948801) true).map Grid.toRows)
private def box12112_5_gram145_right : Option (Grid 12) := box12112_5_gram145_rightRows.map Grid.ofRows
private theorem box12112_5_gram145_right_eq : splitChild? row12112Orientation.signs box12112_5_gram145_run0 0 0 2 8 (-134169114948801) true = box12112_5_gram145_right := by decide +kernel

private theorem box12112_5_gram146_run : box12112_5_gram145_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram145_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram145_left

private def box12112_5_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram145_left 0 0 2 3 (31580955395950) false).map Grid.toRows)
private def box12112_5_gram146_left : Option (Grid 12) := box12112_5_gram146_leftRows.map Grid.ofRows
private theorem box12112_5_gram146_left_eq : splitChild? row12112Orientation.signs box12112_5_gram145_left 0 0 2 3 (31580955395950) false = box12112_5_gram146_left := by decide +kernel

private def box12112_5_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram145_left 0 0 2 3 (31580955395950) true).map Grid.toRows)
private def box12112_5_gram146_right : Option (Grid 12) := box12112_5_gram146_rightRows.map Grid.ofRows
private theorem box12112_5_gram146_right_eq : splitChild? row12112Orientation.signs box12112_5_gram145_left 0 0 2 3 (31580955395950) true = box12112_5_gram146_right := by decide +kernel

private def box12112_5_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram146_left.bind (run row12112Orientation.signs 23 0x76b3b263b372b263b372b263b163b372b263b372b276768372837263863251324210768351628652653261322130))).map Grid.toRows)
private def box12112_5_gram147_run0 : Option (Grid 12) := box12112_5_gram147_run0Rows.map Grid.ofRows
private theorem box12112_5_gram147_run0_eq : (box12112_5_gram146_left.bind (run row12112Orientation.signs 23 0x76b3b263b372b263b372b263b163b372b263b372b276768372837263863251324210768351628652653261322130)) = box12112_5_gram147_run0 := by decide +kernel

private theorem box12112_5_gram147_run : box12112_5_gram146_left.bind (run row12112Orientation.signs 23 0x76b3b263b372b263b372b263b163b372b263b372b276768372837263863251324210768351628652653261322130) = box12112_5_gram147_run0 :=
  box12112_5_gram147_run0_eq

private def box12112_5_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram147_run0 0 0 3 6 (-24814362619218) false).map Grid.toRows)
private def box12112_5_gram147_left : Option (Grid 12) := box12112_5_gram147_leftRows.map Grid.ofRows
private theorem box12112_5_gram147_left_eq : splitChild? row12112Orientation.signs box12112_5_gram147_run0 0 0 3 6 (-24814362619218) false = box12112_5_gram147_left := by decide +kernel

private def box12112_5_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram147_run0 0 0 3 6 (-24814362619218) true).map Grid.toRows)
private def box12112_5_gram147_right : Option (Grid 12) := box12112_5_gram147_rightRows.map Grid.ofRows
private theorem box12112_5_gram147_right_eq : splitChild? row12112Orientation.signs box12112_5_gram147_run0 0 0 3 6 (-24814362619218) true = box12112_5_gram147_right := by decide +kernel

private def box12112_5_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram147_left.bind (run row12112Orientation.signs 29 0xb2a3b263a253a3414310a3b7a1524031a7b8a2b8a8b5b87343b2b372425154ba7263b832b532b432425154ba76b3b2635163b372b53265326132))).map Grid.toRows)
private def box12112_5_gram148_run0 : Option (Grid 12) := box12112_5_gram148_run0Rows.map Grid.ofRows
private theorem box12112_5_gram148_run0_eq : (box12112_5_gram147_left.bind (run row12112Orientation.signs 29 0xb2a3b263a253a3414310a3b7a1524031a7b8a2b8a8b5b87343b2b372425154ba7263b832b532b432425154ba76b3b2635163b372b53265326132)) = box12112_5_gram148_run0 := by decide +kernel

private theorem box12112_5_gram148_run : box12112_5_gram147_left.bind (run row12112Orientation.signs 29 0xb2a3b263a253a3414310a3b7a1524031a7b8a2b8a8b5b87343b2b372425154ba7263b832b532b432425154ba76b3b2635163b372b53265326132) = box12112_5_gram148_run0 :=
  box12112_5_gram148_run0_eq

def box12112_5_gram148 : Tree 12 := .close 29 0xb2a3b263a253a3414310a3b7a1524031a7b8a2b8a8b5b87343b2b372425154ba7263b832b532b432425154ba76b3b2635163b372b53265326132
private theorem box12112_5_gram148_checked : box12112_5_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram147_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram148_run (by decide +kernel)

private def box12112_5_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram147_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b432b132425154ba42a5b372a152b832b43281325132425154baa2b85386a8b5b8738673b563b263726381635163b372b83286326532))).map Grid.toRows)
private def box12112_5_gram149_run0 : Option (Grid 12) := box12112_5_gram149_run0Rows.map Grid.ofRows
private theorem box12112_5_gram149_run0_eq : (box12112_5_gram147_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b432b132425154ba42a5b372a152b832b43281325132425154baa2b85386a8b5b8738673b563b263726381635163b372b83286326532)) = box12112_5_gram149_run0 := by decide +kernel

private theorem box12112_5_gram149_run : box12112_5_gram147_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b432b132425154ba42a5b372a152b832b43281325132425154baa2b85386a8b5b8738673b563b263726381635163b372b83286326532) = box12112_5_gram149_run0 :=
  box12112_5_gram149_run0_eq

def box12112_5_gram149 : Tree 12 := .close 32 0x51baa1b8a8b5b1a4b873b432b132425154ba42a5b372a152b832b43281325132425154baa2b85386a8b5b8738673b563b263726381635163b372b83286326532
private theorem box12112_5_gram149_checked : box12112_5_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram147_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram149_run (by decide +kernel)

def box12112_5_gram147 : Tree 12 := .split 23 0x76b3b263b372b263b372b263b163b372b263b372b276768372837263863251324210768351628652653261322130 3 6 (-24814362619218) box12112_5_gram148 box12112_5_gram149
private theorem box12112_5_gram147_checked : box12112_5_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram146_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram147_run box12112_5_gram147_left_eq box12112_5_gram147_right_eq box12112_5_gram148_checked box12112_5_gram149_checked

private def box12112_5_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram146_right.bind (run row12112Orientation.signs 15 0x728575327285753272857521728372635163516286526532613251322130))).map Grid.toRows)
private def box12112_5_gram150_run0 : Option (Grid 12) := box12112_5_gram150_run0Rows.map Grid.ofRows
private theorem box12112_5_gram150_run0_eq : (box12112_5_gram146_right.bind (run row12112Orientation.signs 15 0x728575327285753272857521728372635163516286526532613251322130)) = box12112_5_gram150_run0 := by decide +kernel

private theorem box12112_5_gram150_run : box12112_5_gram146_right.bind (run row12112Orientation.signs 15 0x728575327285753272857521728372635163516286526532613251322130) = box12112_5_gram150_run0 :=
  box12112_5_gram150_run0_eq

private def box12112_5_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram150_run0 0 0 3 6 (-24814362619218) false).map Grid.toRows)
private def box12112_5_gram150_left : Option (Grid 12) := box12112_5_gram150_leftRows.map Grid.ofRows
private theorem box12112_5_gram150_left_eq : splitChild? row12112Orientation.signs box12112_5_gram150_run0 0 0 3 6 (-24814362619218) false = box12112_5_gram150_left := by decide +kernel

private def box12112_5_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram150_run0 0 0 3 6 (-24814362619218) true).map Grid.toRows)
private def box12112_5_gram150_right : Option (Grid 12) := box12112_5_gram150_rightRows.map Grid.ofRows
private theorem box12112_5_gram150_right_eq : splitChild? row12112Orientation.signs box12112_5_gram150_run0 0 0 3 6 (-24814362619218) true = box12112_5_gram150_right := by decide +kernel

private def box12112_5_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram150_left.bind (run row12112Orientation.signs 8 0xb1659362906275327132613260329271))).map Grid.toRows)
private def box12112_5_gram151_run0 : Option (Grid 12) := box12112_5_gram151_run0Rows.map Grid.ofRows
private theorem box12112_5_gram151_run0_eq : (box12112_5_gram150_left.bind (run row12112Orientation.signs 8 0xb1659362906275327132613260329271)) = box12112_5_gram151_run0 := by decide +kernel

private theorem box12112_5_gram151_run : box12112_5_gram150_left.bind (run row12112Orientation.signs 8 0xb1659362906275327132613260329271) = box12112_5_gram151_run0 :=
  box12112_5_gram151_run0_eq

private def box12112_5_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram151_run0 0 0 2 8 (-145956960933886) false).map Grid.toRows)
private def box12112_5_gram151_left : Option (Grid 12) := box12112_5_gram151_leftRows.map Grid.ofRows
private theorem box12112_5_gram151_left_eq : splitChild? row12112Orientation.signs box12112_5_gram151_run0 0 0 2 8 (-145956960933886) false = box12112_5_gram151_left := by decide +kernel

private def box12112_5_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram151_run0 0 0 2 8 (-145956960933886) true).map Grid.toRows)
private def box12112_5_gram151_right : Option (Grid 12) := box12112_5_gram151_rightRows.map Grid.ofRows
private theorem box12112_5_gram151_right_eq : splitChild? row12112Orientation.signs box12112_5_gram151_run0 0 0 2 8 (-145956960933886) true = box12112_5_gram151_right := by decide +kernel

private def box12112_5_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram151_left.bind (run row12112Orientation.signs 32 0x63106098619790869783768391838063869293628632927190716198829681969286728581939183869293627532713270329271928672857283918386328132))).map Grid.toRows)
private def box12112_5_gram152_run0 : Option (Grid 12) := box12112_5_gram152_run0Rows.map Grid.ofRows
private theorem box12112_5_gram152_run0_eq : (box12112_5_gram151_left.bind (run row12112Orientation.signs 32 0x63106098619790869783768391838063869293628632927190716198829681969286728581939183869293627532713270329271928672857283918386328132)) = box12112_5_gram152_run0 := by decide +kernel

private theorem box12112_5_gram152_run : box12112_5_gram151_left.bind (run row12112Orientation.signs 32 0x63106098619790869783768391838063869293628632927190716198829681969286728581939183869293627532713270329271928672857283918386328132) = box12112_5_gram152_run0 :=
  box12112_5_gram152_run0_eq

def box12112_5_gram152 : Tree 12 := .close 32 0x63106098619790869783768391838063869293628632927190716198829681969286728581939183869293627532713270329271928672857283918386328132
private theorem box12112_5_gram152_checked : box12112_5_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram151_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram152_run (by decide +kernel)

private def box12112_5_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram151_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b263b3729172713251329286b2767683728353828632))).map Grid.toRows)
private def box12112_5_gram153_run0 : Option (Grid 12) := box12112_5_gram153_run0Rows.map Grid.ofRows
private theorem box12112_5_gram153_run0_eq : (box12112_5_gram151_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b263b3729172713251329286b2767683728353828632)) = box12112_5_gram153_run0 := by decide +kernel

private theorem box12112_5_gram153_run : box12112_5_gram151_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b263b3729172713251329286b2767683728353828632) = box12112_5_gram153_run0 :=
  box12112_5_gram153_run0_eq

def box12112_5_gram153 : Tree 12 := .close 15 0x21b7b1a5a194b563b263b3729172713251329286b2767683728353828632
private theorem box12112_5_gram153_checked : box12112_5_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram151_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram153_run (by decide +kernel)

def box12112_5_gram151 : Tree 12 := .split 8 0xb1659362906275327132613260329271 2 8 (-145956960933886) box12112_5_gram152 box12112_5_gram153
private theorem box12112_5_gram151_checked : box12112_5_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram150_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram151_run box12112_5_gram151_left_eq box12112_5_gram151_right_eq box12112_5_gram152_checked box12112_5_gram153_checked

private def box12112_5_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram150_right.bind (run row12112Orientation.signs 8 0xb1659062865275326532613260329271))).map Grid.toRows)
private def box12112_5_gram154_run0 : Option (Grid 12) := box12112_5_gram154_run0Rows.map Grid.ofRows
private theorem box12112_5_gram154_run0_eq : (box12112_5_gram150_right.bind (run row12112Orientation.signs 8 0xb1659062865275326532613260329271)) = box12112_5_gram154_run0 := by decide +kernel

private theorem box12112_5_gram154_run : box12112_5_gram150_right.bind (run row12112Orientation.signs 8 0xb1659062865275326532613260329271) = box12112_5_gram154_run0 :=
  box12112_5_gram154_run0_eq

private def box12112_5_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram154_run0 0 0 2 8 (-145956960933886) false).map Grid.toRows)
private def box12112_5_gram154_left : Option (Grid 12) := box12112_5_gram154_leftRows.map Grid.ofRows
private theorem box12112_5_gram154_left_eq : splitChild? row12112Orientation.signs box12112_5_gram154_run0 0 0 2 8 (-145956960933886) false = box12112_5_gram154_left := by decide +kernel

private def box12112_5_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram154_run0 0 0 2 8 (-145956960933886) true).map Grid.toRows)
private def box12112_5_gram154_right : Option (Grid 12) := box12112_5_gram154_rightRows.map Grid.ofRows
private theorem box12112_5_gram154_right_eq : splitChild? row12112Orientation.signs box12112_5_gram154_run0 0 0 2 8 (-145956960933886) true = box12112_5_gram154_right := by decide +kernel

private def box12112_5_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram154_left.bind (run row12112Orientation.signs 32 0x849184618690619881969086608291728062907186909286908690658163806395829562713292719071869070329071728591839362753271327032928672857283508286328132))).map Grid.toRows)
private def box12112_5_gram155_run0 : Option (Grid 12) := box12112_5_gram155_run0Rows.map Grid.ofRows
private theorem box12112_5_gram155_run0_eq : (box12112_5_gram154_left.bind (run row12112Orientation.signs 32 0x849184618690619881969086608291728062907186909286908690658163806395829562713292719071869070329071728591839362753271327032928672857283508286328132)) = box12112_5_gram155_run0 := by decide +kernel

private def box12112_5_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram155_run0.bind (run row12112Orientation.signs 4 0x8491846186906198))).map Grid.toRows)
private def box12112_5_gram155_run32 : Option (Grid 12) := box12112_5_gram155_run32Rows.map Grid.ofRows
private theorem box12112_5_gram155_run32_eq : (box12112_5_gram155_run0.bind (run row12112Orientation.signs 4 0x8491846186906198)) = box12112_5_gram155_run32 := by decide +kernel

private theorem box12112_5_gram155_run : box12112_5_gram154_left.bind (run row12112Orientation.signs 36 0x849184618690619881969086608291728062907186909286908690658163806395829562713292719071869070329071728591839362753271327032928672857283508286328132) = box12112_5_gram155_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x849184618690619881969086608291728062907186909286908690658163806395829562713292719071869070329071728591839362753271327032928672857283508286328132 box12112_5_gram155_run0_eq (box12112_5_gram155_run32_eq)

def box12112_5_gram155 : Tree 12 := .close 36 0x849184618690619881969086608291728062907186909286908690658163806395829562713292719071869070329071728591839362753271327032928672857283508286328132
private theorem box12112_5_gram155_checked : box12112_5_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram154_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram155_run (by decide +kernel)

private def box12112_5_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram154_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b263b37291726532713251329286b2767683728353828632))).map Grid.toRows)
private def box12112_5_gram156_run0 : Option (Grid 12) := box12112_5_gram156_run0Rows.map Grid.ofRows
private theorem box12112_5_gram156_run0_eq : (box12112_5_gram154_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b263b37291726532713251329286b2767683728353828632)) = box12112_5_gram156_run0 := by decide +kernel

private theorem box12112_5_gram156_run : box12112_5_gram154_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b263b37291726532713251329286b2767683728353828632) = box12112_5_gram156_run0 :=
  box12112_5_gram156_run0_eq

def box12112_5_gram156 : Tree 12 := .close 16 0x21b7b1a5a194b563b263b37291726532713251329286b2767683728353828632
private theorem box12112_5_gram156_checked : box12112_5_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram154_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram156_run (by decide +kernel)

def box12112_5_gram154 : Tree 12 := .split 8 0xb1659062865275326532613260329271 2 8 (-145956960933886) box12112_5_gram155 box12112_5_gram156
private theorem box12112_5_gram154_checked : box12112_5_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram150_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram154_run box12112_5_gram154_left_eq box12112_5_gram154_right_eq box12112_5_gram155_checked box12112_5_gram156_checked

def box12112_5_gram150 : Tree 12 := .split 15 0x728575327285753272857521728372635163516286526532613251322130 3 6 (-24814362619218) box12112_5_gram151 box12112_5_gram154
private theorem box12112_5_gram150_checked : box12112_5_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram146_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram150_run box12112_5_gram150_left_eq box12112_5_gram150_right_eq box12112_5_gram151_checked box12112_5_gram154_checked

def box12112_5_gram146 : Tree 12 := .split 0 0x0 2 3 (31580955395950) box12112_5_gram147 box12112_5_gram150
private theorem box12112_5_gram146_checked : box12112_5_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram145_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram146_run box12112_5_gram146_left_eq box12112_5_gram146_right_eq box12112_5_gram147_checked box12112_5_gram150_checked

private def box12112_5_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram145_right.bind (run row12112Orientation.signs 32 0xa2b8b3875386a8b5b873b263b832b387b873b563b263b832b387b873b263b832b387b873b26351b2b832b132b387b873b563b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372b173b263b372b276768372837263863276838652))).map Grid.toRows)
private def box12112_5_gram157_run0 : Option (Grid 12) := box12112_5_gram157_run0Rows.map Grid.ofRows
private theorem box12112_5_gram157_run0_eq : (box12112_5_gram145_right.bind (run row12112Orientation.signs 32 0xa2b8b3875386a8b5b873b263b832b387b873b563b263b832b387b873b263b832b387b873b26351b2b832b132b387b873b563b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372b173b263b372b276768372837263863276838652)) = box12112_5_gram157_run0 := by decide +kernel

private def box12112_5_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram157_run0.bind (run row12112Orientation.signs 18 0xa2b8b3875386a8b5b873b263b832b387b873b563b263b832b387b873b263b832b387b873))).map Grid.toRows)
private def box12112_5_gram157_run32 : Option (Grid 12) := box12112_5_gram157_run32Rows.map Grid.ofRows
private theorem box12112_5_gram157_run32_eq : (box12112_5_gram157_run0.bind (run row12112Orientation.signs 18 0xa2b8b3875386a8b5b873b263b832b387b873b563b263b832b387b873b263b832b387b873)) = box12112_5_gram157_run32 := by decide +kernel

private theorem box12112_5_gram157_run : box12112_5_gram145_right.bind (run row12112Orientation.signs 50 0xa2b8b3875386a8b5b873b263b832b387b873b563b263b832b387b873b263b832b387b873b26351b2b832b132b387b873b563b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372b173b263b372b276768372837263863276838652) = box12112_5_gram157_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xa2b8b3875386a8b5b873b263b832b387b873b563b263b832b387b873b263b832b387b873b26351b2b832b132b387b873b563b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372b173b263b372b276768372837263863276838652 box12112_5_gram157_run0_eq (box12112_5_gram157_run32_eq)

private def box12112_5_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram157_run32 0 0 2 3 (31580955395950) false).map Grid.toRows)
private def box12112_5_gram157_left : Option (Grid 12) := box12112_5_gram157_leftRows.map Grid.ofRows
private theorem box12112_5_gram157_left_eq : splitChild? row12112Orientation.signs box12112_5_gram157_run32 0 0 2 3 (31580955395950) false = box12112_5_gram157_left := by decide +kernel

private def box12112_5_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram157_run32 0 0 2 3 (31580955395950) true).map Grid.toRows)
private def box12112_5_gram157_right : Option (Grid 12) := box12112_5_gram157_rightRows.map Grid.ofRows
private theorem box12112_5_gram157_right_eq : splitChild? row12112Orientation.signs box12112_5_gram157_run32 0 0 2 3 (31580955395950) true = box12112_5_gram157_right := by decide +kernel

private def box12112_5_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram157_left.bind (run row12112Orientation.signs 23 0xb1a5b563a152b5326532b13251322130a2b832b7b3875386a8b586b37283b873b563b2635163b832863265326132))).map Grid.toRows)
private def box12112_5_gram158_run0 : Option (Grid 12) := box12112_5_gram158_run0Rows.map Grid.ofRows
private theorem box12112_5_gram158_run0_eq : (box12112_5_gram157_left.bind (run row12112Orientation.signs 23 0xb1a5b563a152b5326532b13251322130a2b832b7b3875386a8b586b37283b873b563b2635163b832863265326132)) = box12112_5_gram158_run0 := by decide +kernel

private theorem box12112_5_gram158_run : box12112_5_gram157_left.bind (run row12112Orientation.signs 23 0xb1a5b563a152b5326532b13251322130a2b832b7b3875386a8b586b37283b873b563b2635163b832863265326132) = box12112_5_gram158_run0 :=
  box12112_5_gram158_run0_eq

def box12112_5_gram158 : Tree 12 := .close 23 0xb1a5b563a152b5326532b13251322130a2b832b7b3875386a8b586b37283b873b563b2635163b832863265326132
private theorem box12112_5_gram158_checked : box12112_5_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram157_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram158_run (by decide +kernel)

private def box12112_5_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram157_right.bind (run row12112Orientation.signs 7 0x51bab1a5a152b532b13251322130))).map Grid.toRows)
private def box12112_5_gram159_run0 : Option (Grid 12) := box12112_5_gram159_run0Rows.map Grid.ofRows
private theorem box12112_5_gram159_run0_eq : (box12112_5_gram157_right.bind (run row12112Orientation.signs 7 0x51bab1a5a152b532b13251322130)) = box12112_5_gram159_run0 := by decide +kernel

private theorem box12112_5_gram159_run : box12112_5_gram157_right.bind (run row12112Orientation.signs 7 0x51bab1a5a152b532b13251322130) = box12112_5_gram159_run0 :=
  box12112_5_gram159_run0_eq

def box12112_5_gram159 : Tree 12 := .close 7 0x51bab1a5a152b532b13251322130
private theorem box12112_5_gram159_checked : box12112_5_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram157_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram159_run (by decide +kernel)

def box12112_5_gram157 : Tree 12 := .split 50 0xa2b8b3875386a8b5b873b263b832b387b873b563b263b832b387b873b263b832b387b873b26351b2b832b132b387b873b563b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372b173b263b372b276768372837263863276838652 2 3 (31580955395950) box12112_5_gram158 box12112_5_gram159
private theorem box12112_5_gram157_checked : box12112_5_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram145_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram157_run box12112_5_gram157_left_eq box12112_5_gram157_right_eq box12112_5_gram158_checked box12112_5_gram159_checked

def box12112_5_gram145 : Tree 12 := .split 1 0x6532 2 8 (-134169114948801) box12112_5_gram146 box12112_5_gram157
private theorem box12112_5_gram145_checked : box12112_5_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram144_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram145_run box12112_5_gram145_left_eq box12112_5_gram145_right_eq box12112_5_gram146_checked box12112_5_gram157_checked

private def box12112_5_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram144_right.bind (run row12112Orientation.signs 3 0x516265326132))).map Grid.toRows)
private def box12112_5_gram160_run0 : Option (Grid 12) := box12112_5_gram160_run0Rows.map Grid.ofRows
private theorem box12112_5_gram160_run0_eq : (box12112_5_gram144_right.bind (run row12112Orientation.signs 3 0x516265326132)) = box12112_5_gram160_run0 := by decide +kernel

private theorem box12112_5_gram160_run : box12112_5_gram144_right.bind (run row12112Orientation.signs 3 0x516265326132) = box12112_5_gram160_run0 :=
  box12112_5_gram160_run0_eq

private def box12112_5_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram160_run0 0 0 2 8 (-134169114948801) false).map Grid.toRows)
private def box12112_5_gram160_left : Option (Grid 12) := box12112_5_gram160_leftRows.map Grid.ofRows
private theorem box12112_5_gram160_left_eq : splitChild? row12112Orientation.signs box12112_5_gram160_run0 0 0 2 8 (-134169114948801) false = box12112_5_gram160_left := by decide +kernel

private def box12112_5_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram160_run0 0 0 2 8 (-134169114948801) true).map Grid.toRows)
private def box12112_5_gram160_right : Option (Grid 12) := box12112_5_gram160_rightRows.map Grid.ofRows
private theorem box12112_5_gram160_right_eq : splitChild? row12112Orientation.signs box12112_5_gram160_run0 0 0 2 8 (-134169114948801) true = box12112_5_gram160_right := by decide +kernel

private theorem box12112_5_gram161_run : box12112_5_gram160_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram160_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram160_left

private def box12112_5_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram160_left 0 0 2 3 (31580955395950) false).map Grid.toRows)
private def box12112_5_gram161_left : Option (Grid 12) := box12112_5_gram161_leftRows.map Grid.ofRows
private theorem box12112_5_gram161_left_eq : splitChild? row12112Orientation.signs box12112_5_gram160_left 0 0 2 3 (31580955395950) false = box12112_5_gram161_left := by decide +kernel

private def box12112_5_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram160_left 0 0 2 3 (31580955395950) true).map Grid.toRows)
private def box12112_5_gram161_right : Option (Grid 12) := box12112_5_gram161_rightRows.map Grid.ofRows
private theorem box12112_5_gram161_right_eq : splitChild? row12112Orientation.signs box12112_5_gram160_left 0 0 2 3 (31580955395950) true = box12112_5_gram161_right := by decide +kernel

private def box12112_5_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram161_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4a152b432b1325132a2b8a8b542a5b873b563b263b372425154baa2b8a8b5b873b863b563b263b372b263b37281327283726381638632b1657683b26351638652653261322130))).map Grid.toRows)
private def box12112_5_gram162_run0 : Option (Grid 12) := box12112_5_gram162_run0Rows.map Grid.ofRows
private theorem box12112_5_gram162_run0_eq : (box12112_5_gram161_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4a152b432b1325132a2b8a8b542a5b873b563b263b372425154baa2b8a8b5b873b863b563b263b372b263b37281327283726381638632b1657683b26351638652653261322130)) = box12112_5_gram162_run0 := by decide +kernel

private def box12112_5_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram162_run0.bind (run row12112Orientation.signs 6 0x51baa1b8b1a4a152b432b132))).map Grid.toRows)
private def box12112_5_gram162_run32 : Option (Grid 12) := box12112_5_gram162_run32Rows.map Grid.ofRows
private theorem box12112_5_gram162_run32_eq : (box12112_5_gram162_run0.bind (run row12112Orientation.signs 6 0x51baa1b8b1a4a152b432b132)) = box12112_5_gram162_run32 := by decide +kernel

private theorem box12112_5_gram162_run : box12112_5_gram161_left.bind (run row12112Orientation.signs 38 0x51baa1b8b1a4a152b432b1325132a2b8a8b542a5b873b563b263b372425154baa2b8a8b5b873b863b563b263b372b263b37281327283726381638632b1657683b26351638652653261322130) = box12112_5_gram162_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x51baa1b8b1a4a152b432b1325132a2b8a8b542a5b873b563b263b372425154baa2b8a8b5b873b863b563b263b372b263b37281327283726381638632b1657683b26351638652653261322130 box12112_5_gram162_run0_eq (box12112_5_gram162_run32_eq)

def box12112_5_gram162 : Tree 12 := .close 38 0x51baa1b8b1a4a152b432b1325132a2b8a8b542a5b873b563b263b372425154baa2b8a8b5b873b863b563b263b372b263b37281327283726381638632b1657683b26351638652653261322130
private theorem box12112_5_gram162_checked : box12112_5_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram161_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram162_run (by decide +kernel)

private def box12112_5_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram161_right.bind (run row12112Orientation.signs 20 0x7285753272857532728575327521728550327521728372635063b162865281326132513260322130))).map Grid.toRows)
private def box12112_5_gram163_run0 : Option (Grid 12) := box12112_5_gram163_run0Rows.map Grid.ofRows
private theorem box12112_5_gram163_run0_eq : (box12112_5_gram161_right.bind (run row12112Orientation.signs 20 0x7285753272857532728575327521728550327521728372635063b162865281326132513260322130)) = box12112_5_gram163_run0 := by decide +kernel

private theorem box12112_5_gram163_run : box12112_5_gram161_right.bind (run row12112Orientation.signs 20 0x7285753272857532728575327521728550327521728372635063b162865281326132513260322130) = box12112_5_gram163_run0 :=
  box12112_5_gram163_run0_eq

private def box12112_5_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram163_run0 0 0 3 6 (-634304358320) false).map Grid.toRows)
private def box12112_5_gram163_left : Option (Grid 12) := box12112_5_gram163_leftRows.map Grid.ofRows
private theorem box12112_5_gram163_left_eq : splitChild? row12112Orientation.signs box12112_5_gram163_run0 0 0 3 6 (-634304358320) false = box12112_5_gram163_left := by decide +kernel

private def box12112_5_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram163_run0 0 0 3 6 (-634304358320) true).map Grid.toRows)
private def box12112_5_gram163_right : Option (Grid 12) := box12112_5_gram163_rightRows.map Grid.ofRows
private theorem box12112_5_gram163_right_eq : splitChild? row12112Orientation.signs box12112_5_gram163_run0 0 0 3 6 (-634304358320) true = box12112_5_gram163_right := by decide +kernel

private def box12112_5_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram163_left.bind (run row12112Orientation.signs 7 0xb263936290627532653260329271))).map Grid.toRows)
private def box12112_5_gram164_run0 : Option (Grid 12) := box12112_5_gram164_run0Rows.map Grid.ofRows
private theorem box12112_5_gram164_run0_eq : (box12112_5_gram163_left.bind (run row12112Orientation.signs 7 0xb263936290627532653260329271)) = box12112_5_gram164_run0 := by decide +kernel

private theorem box12112_5_gram164_run : box12112_5_gram163_left.bind (run row12112Orientation.signs 7 0xb263936290627532653260329271) = box12112_5_gram164_run0 :=
  box12112_5_gram164_run0_eq

private def box12112_5_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram164_run0 0 0 2 8 (-145956960933886) false).map Grid.toRows)
private def box12112_5_gram164_left : Option (Grid 12) := box12112_5_gram164_leftRows.map Grid.ofRows
private theorem box12112_5_gram164_left_eq : splitChild? row12112Orientation.signs box12112_5_gram164_run0 0 0 2 8 (-145956960933886) false = box12112_5_gram164_left := by decide +kernel

private def box12112_5_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram164_run0 0 0 2 8 (-145956960933886) true).map Grid.toRows)
private def box12112_5_gram164_right : Option (Grid 12) := box12112_5_gram164_rightRows.map Grid.ofRows
private theorem box12112_5_gram164_right_eq : splitChild? row12112Orientation.signs box12112_5_gram164_run0 0 0 2 8 (-145956960933886) true = box12112_5_gram164_right := by decide +kernel

private def box12112_5_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram164_left.bind (run row12112Orientation.signs 27 0x61b7b1a576b37683b563b372b1727132b3218690b1a5b563b263b37290717285b263b3727532713270327285a1947283918380528132))).map Grid.toRows)
private def box12112_5_gram165_run0 : Option (Grid 12) := box12112_5_gram165_run0Rows.map Grid.ofRows
private theorem box12112_5_gram165_run0_eq : (box12112_5_gram164_left.bind (run row12112Orientation.signs 27 0x61b7b1a576b37683b563b372b1727132b3218690b1a5b563b263b37290717285b263b3727532713270327285a1947283918380528132)) = box12112_5_gram165_run0 := by decide +kernel

private theorem box12112_5_gram165_run : box12112_5_gram164_left.bind (run row12112Orientation.signs 27 0x61b7b1a576b37683b563b372b1727132b3218690b1a5b563b263b37290717285b263b3727532713270327285a1947283918380528132) = box12112_5_gram165_run0 :=
  box12112_5_gram165_run0_eq

def box12112_5_gram165 : Tree 12 := .close 27 0x61b7b1a576b37683b563b372b1727132b3218690b1a5b563b263b37290717285b263b3727532713270327285a1947283918380528132
private theorem box12112_5_gram165_checked : box12112_5_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram164_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram165_run (by decide +kernel)

private def box12112_5_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram164_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372713251325386b276a19476837283918386328132))).map Grid.toRows)
private def box12112_5_gram166_run0 : Option (Grid 12) := box12112_5_gram166_run0Rows.map Grid.ofRows
private theorem box12112_5_gram166_run0_eq : (box12112_5_gram164_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372713251325386b276a19476837283918386328132)) = box12112_5_gram166_run0 := by decide +kernel

private theorem box12112_5_gram166_run : box12112_5_gram164_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372713251325386b276a19476837283918386328132) = box12112_5_gram166_run0 :=
  box12112_5_gram166_run0_eq

def box12112_5_gram166 : Tree 12 := .close 15 0x21b7b1a5b563b263b372713251325386b276a19476837283918386328132
private theorem box12112_5_gram166_checked : box12112_5_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram164_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram166_run (by decide +kernel)

def box12112_5_gram164 : Tree 12 := .split 7 0xb263936290627532653260329271 2 8 (-145956960933886) box12112_5_gram165 box12112_5_gram166
private theorem box12112_5_gram164_checked : box12112_5_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram163_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram164_run box12112_5_gram164_left_eq box12112_5_gram164_right_eq box12112_5_gram165_checked box12112_5_gram166_checked

private def box12112_5_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram163_right.bind (run row12112Orientation.signs 26 0xb1a5b563b372a152b132a2b1b1a57285b5637563b263b372b13276b3b263b372b263b372b263b372a1949183b263936265329271))).map Grid.toRows)
private def box12112_5_gram167_run0 : Option (Grid 12) := box12112_5_gram167_run0Rows.map Grid.ofRows
private theorem box12112_5_gram167_run0_eq : (box12112_5_gram163_right.bind (run row12112Orientation.signs 26 0xb1a5b563b372a152b132a2b1b1a57285b5637563b263b372b13276b3b263b372b263b372b263b372a1949183b263936265329271)) = box12112_5_gram167_run0 := by decide +kernel

private theorem box12112_5_gram167_run : box12112_5_gram163_right.bind (run row12112Orientation.signs 26 0xb1a5b563b372a152b132a2b1b1a57285b5637563b263b372b13276b3b263b372b263b372b263b372a1949183b263936265329271) = box12112_5_gram167_run0 :=
  box12112_5_gram167_run0_eq

def box12112_5_gram167 : Tree 12 := .close 26 0xb1a5b563b372a152b132a2b1b1a57285b5637563b263b372b13276b3b263b372b263b372b263b372a1949183b263936265329271
private theorem box12112_5_gram167_checked : box12112_5_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram163_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram167_run (by decide +kernel)

def box12112_5_gram163 : Tree 12 := .split 20 0x7285753272857532728575327521728550327521728372635063b162865281326132513260322130 3 6 (-634304358320) box12112_5_gram164 box12112_5_gram167
private theorem box12112_5_gram163_checked : box12112_5_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram161_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram163_run box12112_5_gram163_left_eq box12112_5_gram163_right_eq box12112_5_gram164_checked box12112_5_gram167_checked

def box12112_5_gram161 : Tree 12 := .split 0 0x0 2 3 (31580955395950) box12112_5_gram162 box12112_5_gram163
private theorem box12112_5_gram161_checked : box12112_5_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram160_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram161_run box12112_5_gram161_left_eq box12112_5_gram161_right_eq box12112_5_gram162_checked box12112_5_gram163_checked

private def box12112_5_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram160_right.bind (run row12112Orientation.signs 32 0x8251213051ba32b8a1b8a187a8b5b1a482b3b873b563b263b832b432b13281325132a7b84298b387a1875386a8b542a586b382b3b873b563b263b832a7b8a2b8b387a8b5b873b563b2635163b8326532b3875386b873b263b832b387b873b863b263b3729283b173b263b37293626532813253869286b2767683728372638163863276838652))).map Grid.toRows)
private def box12112_5_gram168_run0 : Option (Grid 12) := box12112_5_gram168_run0Rows.map Grid.ofRows
private theorem box12112_5_gram168_run0_eq : (box12112_5_gram160_right.bind (run row12112Orientation.signs 32 0x8251213051ba32b8a1b8a187a8b5b1a482b3b873b563b263b832b432b13281325132a7b84298b387a1875386a8b542a586b382b3b873b563b263b832a7b8a2b8b387a8b5b873b563b2635163b8326532b3875386b873b263b832b387b873b863b263b3729283b173b263b37293626532813253869286b2767683728372638163863276838652)) = box12112_5_gram168_run0 := by decide +kernel

private def box12112_5_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram168_run0.bind (run row12112Orientation.signs 32 0x8251213051ba32b8a1b8a187a8b5b1a482b3b873b563b263b832b432b13281325132a7b84298b387a1875386a8b542a586b382b3b873b563b263b832a7b8a2b8b387a8b5b873))).map Grid.toRows)
private def box12112_5_gram168_run32 : Option (Grid 12) := box12112_5_gram168_run32Rows.map Grid.ofRows
private theorem box12112_5_gram168_run32_eq : (box12112_5_gram168_run0.bind (run row12112Orientation.signs 32 0x8251213051ba32b8a1b8a187a8b5b1a482b3b873b563b263b832b432b13281325132a7b84298b387a1875386a8b542a586b382b3b873b563b263b832a7b8a2b8b387a8b5b873)) = box12112_5_gram168_run32 := by decide +kernel

private def box12112_5_gram168_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram168_run32.bind (run row12112Orientation.signs 3 0x8251213051ba))).map Grid.toRows)
private def box12112_5_gram168_run64 : Option (Grid 12) := box12112_5_gram168_run64Rows.map Grid.ofRows
private theorem box12112_5_gram168_run64_eq : (box12112_5_gram168_run32.bind (run row12112Orientation.signs 3 0x8251213051ba)) = box12112_5_gram168_run64 := by decide +kernel

private theorem box12112_5_gram168_run : box12112_5_gram160_right.bind (run row12112Orientation.signs 67 0x8251213051ba32b8a1b8a187a8b5b1a482b3b873b563b263b832b432b13281325132a7b84298b387a1875386a8b542a586b382b3b873b563b263b832a7b8a2b8b387a8b5b873b563b2635163b8326532b3875386b873b263b832b387b873b863b263b3729283b173b263b37293626532813253869286b2767683728372638163863276838652) = box12112_5_gram168_run64 :=
  run_from_eq row12112Orientation.signs 32 35 0x8251213051ba32b8a1b8a187a8b5b1a482b3b873b563b263b832b432b13281325132a7b84298b387a1875386a8b542a586b382b3b873b563b263b832a7b8a2b8b387a8b5b873b563b2635163b8326532b3875386b873b263b832b387b873b863b263b3729283b173b263b37293626532813253869286b2767683728372638163863276838652 box12112_5_gram168_run0_eq (run_from_eq row12112Orientation.signs 32 3 0x8251213051ba32b8a1b8a187a8b5b1a482b3b873b563b263b832b432b13281325132a7b84298b387a1875386a8b542a586b382b3b873b563b263b832a7b8a2b8b387a8b5b873 box12112_5_gram168_run32_eq (box12112_5_gram168_run64_eq))

def box12112_5_gram168 : Tree 12 := .close 67 0x8251213051ba32b8a1b8a187a8b5b1a482b3b873b563b263b832b432b13281325132a7b84298b387a1875386a8b542a586b382b3b873b563b263b832a7b8a2b8b387a8b5b873b563b2635163b8326532b3875386b873b263b832b387b873b863b263b3729283b173b263b37293626532813253869286b2767683728372638163863276838652
private theorem box12112_5_gram168_checked : box12112_5_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram160_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram168_run (by decide +kernel)

def box12112_5_gram160 : Tree 12 := .split 3 0x516265326132 2 8 (-134169114948801) box12112_5_gram161 box12112_5_gram168
private theorem box12112_5_gram160_checked : box12112_5_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram144_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram160_run box12112_5_gram160_left_eq box12112_5_gram160_right_eq box12112_5_gram161_checked box12112_5_gram168_checked

def box12112_5_gram144 : Tree 12 := .split 1 0x2130 3 6 (-12724333488769) box12112_5_gram145 box12112_5_gram160
theorem box12112_5_gram144_checked : box12112_5_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram143_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram144_run box12112_5_gram144_left_eq box12112_5_gram144_right_eq box12112_5_gram145_checked box12112_5_gram160_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
