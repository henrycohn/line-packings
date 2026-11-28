module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

/-! # Gram checks for row 12112 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_4_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram139_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_4_gram140_run0 : Option (Grid 12) := box12112_4_gram140_run0Rows.map Grid.ofRows
private theorem box12112_4_gram140_run0_eq : (box12112_4_gram139_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_4_gram140_run0 := by decide +kernel

private theorem box12112_4_gram140_run : box12112_4_gram139_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_4_gram140_run0 :=
  box12112_4_gram140_run0_eq

private def box12112_4_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram140_run0 0 0 3 6 (-13151546745596) false).map Grid.toRows)
private def box12112_4_gram140_left : Option (Grid 12) := box12112_4_gram140_leftRows.map Grid.ofRows
private theorem box12112_4_gram140_left_eq : splitChild? row12112Orientation.signs box12112_4_gram140_run0 0 0 3 6 (-13151546745596) false = box12112_4_gram140_left := by decide +kernel

private def box12112_4_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram140_run0 0 0 3 6 (-13151546745596) true).map Grid.toRows)
private def box12112_4_gram140_right : Option (Grid 12) := box12112_4_gram140_rightRows.map Grid.ofRows
private theorem box12112_4_gram140_right_eq : splitChild? row12112Orientation.signs box12112_4_gram140_run0 0 0 3 6 (-13151546745596) true = box12112_4_gram140_right := by decide +kernel

private def box12112_4_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram140_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_4_gram141_run0 : Option (Grid 12) := box12112_4_gram141_run0Rows.map Grid.ofRows
private theorem box12112_4_gram141_run0_eq : (box12112_4_gram140_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_4_gram141_run0 := by decide +kernel

private theorem box12112_4_gram141_run : box12112_4_gram140_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_4_gram141_run0 :=
  box12112_4_gram141_run0_eq

private def box12112_4_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram141_run0 0 0 2 8 (-133852244287611) false).map Grid.toRows)
private def box12112_4_gram141_left : Option (Grid 12) := box12112_4_gram141_leftRows.map Grid.ofRows
private theorem box12112_4_gram141_left_eq : splitChild? row12112Orientation.signs box12112_4_gram141_run0 0 0 2 8 (-133852244287611) false = box12112_4_gram141_left := by decide +kernel

private def box12112_4_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram141_run0 0 0 2 8 (-133852244287611) true).map Grid.toRows)
private def box12112_4_gram141_right : Option (Grid 12) := box12112_4_gram141_rightRows.map Grid.ofRows
private theorem box12112_4_gram141_right_eq : splitChild? row12112Orientation.signs box12112_4_gram141_run0 0 0 2 8 (-133852244287611) true = box12112_4_gram141_right := by decide +kernel

private theorem box12112_4_gram142_run : box12112_4_gram141_left.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram141_left :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram141_left

private def box12112_4_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram141_left 0 0 2 3 (31168712773726) false).map Grid.toRows)
private def box12112_4_gram142_left : Option (Grid 12) := box12112_4_gram142_leftRows.map Grid.ofRows
private theorem box12112_4_gram142_left_eq : splitChild? row12112Orientation.signs box12112_4_gram141_left 0 0 2 3 (31168712773726) false = box12112_4_gram142_left := by decide +kernel

private def box12112_4_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram141_left 0 0 2 3 (31168712773726) true).map Grid.toRows)
private def box12112_4_gram142_right : Option (Grid 12) := box12112_4_gram142_rightRows.map Grid.ofRows
private theorem box12112_4_gram142_right_eq : splitChild? row12112Orientation.signs box12112_4_gram141_left 0 0 2 3 (31168712773726) true = box12112_4_gram142_right := by decide +kernel

private def box12112_4_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram142_left.bind (run row12112Orientation.signs 32 0xb1a4a152b432b13242314310a2b8a8b5b87343b24251403154ba43b2b432425154bab832b432425154bab263b372b532b263b372b263b372b263b372b276b1657683728372638632513242107683516351628652653261322130))).map Grid.toRows)
private def box12112_4_gram143_run0 : Option (Grid 12) := box12112_4_gram143_run0Rows.map Grid.ofRows
private theorem box12112_4_gram143_run0_eq : (box12112_4_gram142_left.bind (run row12112Orientation.signs 32 0xb1a4a152b432b13242314310a2b8a8b5b87343b24251403154ba43b2b432425154bab832b432425154bab263b372b532b263b372b263b372b263b372b276b1657683728372638632513242107683516351628652653261322130)) = box12112_4_gram143_run0 := by decide +kernel

private def box12112_4_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram143_run0.bind (run row12112Orientation.signs 13 0xb1a4a152b432b13242314310a2b8a8b5b87343b24251403154ba))).map Grid.toRows)
private def box12112_4_gram143_run32 : Option (Grid 12) := box12112_4_gram143_run32Rows.map Grid.ofRows
private theorem box12112_4_gram143_run32_eq : (box12112_4_gram143_run0.bind (run row12112Orientation.signs 13 0xb1a4a152b432b13242314310a2b8a8b5b87343b24251403154ba)) = box12112_4_gram143_run32 := by decide +kernel

private theorem box12112_4_gram143_run : box12112_4_gram142_left.bind (run row12112Orientation.signs 45 0xb1a4a152b432b13242314310a2b8a8b5b87343b24251403154ba43b2b432425154bab832b432425154bab263b372b532b263b372b263b372b263b372b276b1657683728372638632513242107683516351628652653261322130) = box12112_4_gram143_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb1a4a152b432b13242314310a2b8a8b5b87343b24251403154ba43b2b432425154bab832b432425154bab263b372b532b263b372b263b372b263b372b276b1657683728372638632513242107683516351628652653261322130 box12112_4_gram143_run0_eq (box12112_4_gram143_run32_eq)

def box12112_4_gram143 : Tree 12 := .close 45 0xb1a4a152b432b13242314310a2b8a8b5b87343b24251403154ba43b2b432425154bab832b432425154bab263b372b532b263b372b263b372b263b372b276b1657683728372638632513242107683516351628652653261322130
private theorem box12112_4_gram143_checked : box12112_4_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram142_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram143_run (by decide +kernel)

private def box12112_4_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram142_right.bind (run row12112Orientation.signs 16 0x7285753272857532728575217283726351635162506286526532613251322130))).map Grid.toRows)
private def box12112_4_gram144_run0 : Option (Grid 12) := box12112_4_gram144_run0Rows.map Grid.ofRows
private theorem box12112_4_gram144_run0_eq : (box12112_4_gram142_right.bind (run row12112Orientation.signs 16 0x7285753272857532728575217283726351635162506286526532613251322130)) = box12112_4_gram144_run0 := by decide +kernel

private theorem box12112_4_gram144_run : box12112_4_gram142_right.bind (run row12112Orientation.signs 16 0x7285753272857532728575217283726351635162506286526532613251322130) = box12112_4_gram144_run0 :=
  box12112_4_gram144_run0_eq

private def box12112_4_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram144_run0 0 0 3 6 (-25255047837343) false).map Grid.toRows)
private def box12112_4_gram144_left : Option (Grid 12) := box12112_4_gram144_leftRows.map Grid.ofRows
private theorem box12112_4_gram144_left_eq : splitChild? row12112Orientation.signs box12112_4_gram144_run0 0 0 3 6 (-25255047837343) false = box12112_4_gram144_left := by decide +kernel

private def box12112_4_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram144_run0 0 0 3 6 (-25255047837343) true).map Grid.toRows)
private def box12112_4_gram144_right : Option (Grid 12) := box12112_4_gram144_rightRows.map Grid.ofRows
private theorem box12112_4_gram144_right_eq : splitChild? row12112Orientation.signs box12112_4_gram144_run0 0 0 3 6 (-25255047837343) true = box12112_4_gram144_right := by decide +kernel

private def box12112_4_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram144_left.bind (run row12112Orientation.signs 8 0xb1659362906275327132613260329271))).map Grid.toRows)
private def box12112_4_gram145_run0 : Option (Grid 12) := box12112_4_gram145_run0Rows.map Grid.ofRows
private theorem box12112_4_gram145_run0_eq : (box12112_4_gram144_left.bind (run row12112Orientation.signs 8 0xb1659362906275327132613260329271)) = box12112_4_gram145_run0 := by decide +kernel

private theorem box12112_4_gram145_run : box12112_4_gram144_left.bind (run row12112Orientation.signs 8 0xb1659362906275327132613260329271) = box12112_4_gram145_run0 :=
  box12112_4_gram145_run0_eq

private def box12112_4_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram145_run0 0 0 2 8 (-145662115723984) false).map Grid.toRows)
private def box12112_4_gram145_left : Option (Grid 12) := box12112_4_gram145_leftRows.map Grid.ofRows
private theorem box12112_4_gram145_left_eq : splitChild? row12112Orientation.signs box12112_4_gram145_run0 0 0 2 8 (-145662115723984) false = box12112_4_gram145_left := by decide +kernel

private def box12112_4_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram145_run0 0 0 2 8 (-145662115723984) true).map Grid.toRows)
private def box12112_4_gram145_right : Option (Grid 12) := box12112_4_gram145_rightRows.map Grid.ofRows
private theorem box12112_4_gram145_right_eq : splitChild? row12112Orientation.signs box12112_4_gram145_run0 0 0 2 8 (-145662115723984) true = box12112_4_gram145_right := by decide +kernel

private def box12112_4_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram145_left.bind (run row12112Orientation.signs 32 0x6310609861979086978376839183806386929362713272819271907161987296819692867285819376839183869293627532713270329271928672857283918386328132))).map Grid.toRows)
private def box12112_4_gram146_run0 : Option (Grid 12) := box12112_4_gram146_run0Rows.map Grid.ofRows
private theorem box12112_4_gram146_run0_eq : (box12112_4_gram145_left.bind (run row12112Orientation.signs 32 0x6310609861979086978376839183806386929362713272819271907161987296819692867285819376839183869293627532713270329271928672857283918386328132)) = box12112_4_gram146_run0 := by decide +kernel

private def box12112_4_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram146_run0.bind (run row12112Orientation.signs 2 0x63106098))).map Grid.toRows)
private def box12112_4_gram146_run32 : Option (Grid 12) := box12112_4_gram146_run32Rows.map Grid.ofRows
private theorem box12112_4_gram146_run32_eq : (box12112_4_gram146_run0.bind (run row12112Orientation.signs 2 0x63106098)) = box12112_4_gram146_run32 := by decide +kernel

private theorem box12112_4_gram146_run : box12112_4_gram145_left.bind (run row12112Orientation.signs 34 0x6310609861979086978376839183806386929362713272819271907161987296819692867285819376839183869293627532713270329271928672857283918386328132) = box12112_4_gram146_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x6310609861979086978376839183806386929362713272819271907161987296819692867285819376839183869293627532713270329271928672857283918386328132 box12112_4_gram146_run0_eq (box12112_4_gram146_run32_eq)

def box12112_4_gram146 : Tree 12 := .close 34 0x6310609861979086978376839183806386929362713272819271907161987296819692867285819376839183869293627532713270329271928672857283918386328132
private theorem box12112_4_gram146_checked : box12112_4_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram145_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram146_run (by decide +kernel)

private def box12112_4_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram145_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b263b37291726532713251329286b276768372838632))).map Grid.toRows)
private def box12112_4_gram147_run0 : Option (Grid 12) := box12112_4_gram147_run0Rows.map Grid.ofRows
private theorem box12112_4_gram147_run0_eq : (box12112_4_gram145_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b263b37291726532713251329286b276768372838632)) = box12112_4_gram147_run0 := by decide +kernel

private theorem box12112_4_gram147_run : box12112_4_gram145_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b263b37291726532713251329286b276768372838632) = box12112_4_gram147_run0 :=
  box12112_4_gram147_run0_eq

def box12112_4_gram147 : Tree 12 := .close 15 0x21b7b1a5a194b563b263b37291726532713251329286b276768372838632
private theorem box12112_4_gram147_checked : box12112_4_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram145_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram147_run (by decide +kernel)

def box12112_4_gram145 : Tree 12 := .split 8 0xb1659362906275327132613260329271 2 8 (-145662115723984) box12112_4_gram146 box12112_4_gram147
private theorem box12112_4_gram145_checked : box12112_4_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram144_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram145_run box12112_4_gram145_left_eq box12112_4_gram145_right_eq box12112_4_gram146_checked box12112_4_gram147_checked

private def box12112_4_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram144_right.bind (run row12112Orientation.signs 8 0xb1659362906286526532613260329271))).map Grid.toRows)
private def box12112_4_gram148_run0 : Option (Grid 12) := box12112_4_gram148_run0Rows.map Grid.ofRows
private theorem box12112_4_gram148_run0_eq : (box12112_4_gram144_right.bind (run row12112Orientation.signs 8 0xb1659362906286526532613260329271)) = box12112_4_gram148_run0 := by decide +kernel

private theorem box12112_4_gram148_run : box12112_4_gram144_right.bind (run row12112Orientation.signs 8 0xb1659362906286526532613260329271) = box12112_4_gram148_run0 :=
  box12112_4_gram148_run0_eq

private def box12112_4_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram148_run0 0 0 2 8 (-145662115723984) false).map Grid.toRows)
private def box12112_4_gram148_left : Option (Grid 12) := box12112_4_gram148_leftRows.map Grid.ofRows
private theorem box12112_4_gram148_left_eq : splitChild? row12112Orientation.signs box12112_4_gram148_run0 0 0 2 8 (-145662115723984) false = box12112_4_gram148_left := by decide +kernel

private def box12112_4_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram148_run0 0 0 2 8 (-145662115723984) true).map Grid.toRows)
private def box12112_4_gram148_right : Option (Grid 12) := box12112_4_gram148_rightRows.map Grid.ofRows
private theorem box12112_4_gram148_right_eq : splitChild? row12112Orientation.signs box12112_4_gram148_run0 0 0 2 8 (-145662115723984) true = box12112_4_gram148_right := by decide +kernel

private def box12112_4_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram148_left.bind (run row12112Orientation.signs 29 0x84918461619881969183936286909286908690658163806395829562927190718690713270329071728575327132703272839183508286328132))).map Grid.toRows)
private def box12112_4_gram149_run0 : Option (Grid 12) := box12112_4_gram149_run0Rows.map Grid.ofRows
private theorem box12112_4_gram149_run0_eq : (box12112_4_gram148_left.bind (run row12112Orientation.signs 29 0x84918461619881969183936286909286908690658163806395829562927190718690713270329071728575327132703272839183508286328132)) = box12112_4_gram149_run0 := by decide +kernel

private theorem box12112_4_gram149_run : box12112_4_gram148_left.bind (run row12112Orientation.signs 29 0x84918461619881969183936286909286908690658163806395829562927190718690713270329071728575327132703272839183508286328132) = box12112_4_gram149_run0 :=
  box12112_4_gram149_run0_eq

def box12112_4_gram149 : Tree 12 := .close 29 0x84918461619881969183936286909286908690658163806395829562927190718690713270329071728575327132703272839183508286328132
private theorem box12112_4_gram149_checked : box12112_4_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram148_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram149_run (by decide +kernel)

private def box12112_4_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram148_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a1949183b563b263b37271325132b27676837283538286328132))).map Grid.toRows)
private def box12112_4_gram150_run0 : Option (Grid 12) := box12112_4_gram150_run0Rows.map Grid.ofRows
private theorem box12112_4_gram150_run0_eq : (box12112_4_gram148_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a1949183b563b263b37271325132b27676837283538286328132)) = box12112_4_gram150_run0 := by decide +kernel

private theorem box12112_4_gram150_run : box12112_4_gram148_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a1949183b563b263b37271325132b27676837283538286328132) = box12112_4_gram150_run0 :=
  box12112_4_gram150_run0_eq

def box12112_4_gram150 : Tree 12 := .close 15 0x21b7b1a5a1949183b563b263b37271325132b27676837283538286328132
private theorem box12112_4_gram150_checked : box12112_4_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram148_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram150_run (by decide +kernel)

def box12112_4_gram148 : Tree 12 := .split 8 0xb1659362906286526532613260329271 2 8 (-145662115723984) box12112_4_gram149 box12112_4_gram150
private theorem box12112_4_gram148_checked : box12112_4_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram144_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram148_run box12112_4_gram148_left_eq box12112_4_gram148_right_eq box12112_4_gram149_checked box12112_4_gram150_checked

def box12112_4_gram144 : Tree 12 := .split 16 0x7285753272857532728575217283726351635162506286526532613251322130 3 6 (-25255047837343) box12112_4_gram145 box12112_4_gram148
private theorem box12112_4_gram144_checked : box12112_4_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram142_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram144_run box12112_4_gram144_left_eq box12112_4_gram144_right_eq box12112_4_gram145_checked box12112_4_gram148_checked

def box12112_4_gram142 : Tree 12 := .split 0 0x0 2 3 (31168712773726) box12112_4_gram143 box12112_4_gram144
private theorem box12112_4_gram142_checked : box12112_4_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram141_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram142_run box12112_4_gram142_left_eq box12112_4_gram142_right_eq box12112_4_gram143_checked box12112_4_gram144_checked

private def box12112_4_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram141_right.bind (run row12112Orientation.signs 32 0xa2b8b387a8b5b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b26351b2b832b132b387b873b563b263b8326532b3875386b873b263b372b832b263b372b263b372b173b263b372b276768372837263863276838652))).map Grid.toRows)
private def box12112_4_gram151_run0 : Option (Grid 12) := box12112_4_gram151_run0Rows.map Grid.ofRows
private theorem box12112_4_gram151_run0_eq : (box12112_4_gram141_right.bind (run row12112Orientation.signs 32 0xa2b8b387a8b5b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b26351b2b832b132b387b873b563b263b8326532b3875386b873b263b372b832b263b372b263b372b173b263b372b276768372837263863276838652)) = box12112_4_gram151_run0 := by decide +kernel

private def box12112_4_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram151_run0.bind (run row12112Orientation.signs 18 0xa2b8b387a8b5b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832))).map Grid.toRows)
private def box12112_4_gram151_run32 : Option (Grid 12) := box12112_4_gram151_run32Rows.map Grid.ofRows
private theorem box12112_4_gram151_run32_eq : (box12112_4_gram151_run0.bind (run row12112Orientation.signs 18 0xa2b8b387a8b5b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832)) = box12112_4_gram151_run32 := by decide +kernel

private theorem box12112_4_gram151_run : box12112_4_gram141_right.bind (run row12112Orientation.signs 50 0xa2b8b387a8b5b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b26351b2b832b132b387b873b563b263b8326532b3875386b873b263b372b832b263b372b263b372b173b263b372b276768372837263863276838652) = box12112_4_gram151_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xa2b8b387a8b5b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b26351b2b832b132b387b873b563b263b8326532b3875386b873b263b372b832b263b372b263b372b173b263b372b276768372837263863276838652 box12112_4_gram151_run0_eq (box12112_4_gram151_run32_eq)

private def box12112_4_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram151_run32 0 0 2 3 (31168712773726) false).map Grid.toRows)
private def box12112_4_gram151_left : Option (Grid 12) := box12112_4_gram151_leftRows.map Grid.ofRows
private theorem box12112_4_gram151_left_eq : splitChild? row12112Orientation.signs box12112_4_gram151_run32 0 0 2 3 (31168712773726) false = box12112_4_gram151_left := by decide +kernel

private def box12112_4_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram151_run32 0 0 2 3 (31168712773726) true).map Grid.toRows)
private def box12112_4_gram151_right : Option (Grid 12) := box12112_4_gram151_rightRows.map Grid.ofRows
private theorem box12112_4_gram151_right_eq : splitChild? row12112Orientation.signs box12112_4_gram151_run32 0 0 2 3 (31168712773726) true = box12112_4_gram151_right := by decide +kernel

private def box12112_4_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram151_left.bind (run row12112Orientation.signs 9 0xb283b873b26332b7b3877283b873b263b832))).map Grid.toRows)
private def box12112_4_gram152_run0 : Option (Grid 12) := box12112_4_gram152_run0Rows.map Grid.ofRows
private theorem box12112_4_gram152_run0_eq : (box12112_4_gram151_left.bind (run row12112Orientation.signs 9 0xb283b873b26332b7b3877283b873b263b832)) = box12112_4_gram152_run0 := by decide +kernel

private theorem box12112_4_gram152_run : box12112_4_gram151_left.bind (run row12112Orientation.signs 9 0xb283b873b26332b7b3877283b873b263b832) = box12112_4_gram152_run0 :=
  box12112_4_gram152_run0_eq

def box12112_4_gram152 : Tree 12 := .close 9 0xb283b873b26332b7b3877283b873b263b832
private theorem box12112_4_gram152_checked : box12112_4_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram151_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram152_run (by decide +kernel)

private def box12112_4_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram151_right.bind (run row12112Orientation.signs 6 0xb1a5a152b532b13251322130))).map Grid.toRows)
private def box12112_4_gram153_run0 : Option (Grid 12) := box12112_4_gram153_run0Rows.map Grid.ofRows
private theorem box12112_4_gram153_run0_eq : (box12112_4_gram151_right.bind (run row12112Orientation.signs 6 0xb1a5a152b532b13251322130)) = box12112_4_gram153_run0 := by decide +kernel

private theorem box12112_4_gram153_run : box12112_4_gram151_right.bind (run row12112Orientation.signs 6 0xb1a5a152b532b13251322130) = box12112_4_gram153_run0 :=
  box12112_4_gram153_run0_eq

def box12112_4_gram153 : Tree 12 := .close 6 0xb1a5a152b532b13251322130
private theorem box12112_4_gram153_checked : box12112_4_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram151_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram153_run (by decide +kernel)

def box12112_4_gram151 : Tree 12 := .split 50 0xa2b8b387a8b5b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b26351b2b832b132b387b873b563b263b8326532b3875386b873b263b372b832b263b372b263b372b173b263b372b276768372837263863276838652 2 3 (31168712773726) box12112_4_gram152 box12112_4_gram153
private theorem box12112_4_gram151_checked : box12112_4_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram141_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram151_run box12112_4_gram151_left_eq box12112_4_gram151_right_eq box12112_4_gram152_checked box12112_4_gram153_checked

def box12112_4_gram141 : Tree 12 := .split 1 0x6532 2 8 (-133852244287611) box12112_4_gram142 box12112_4_gram151
private theorem box12112_4_gram141_checked : box12112_4_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram140_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram141_run box12112_4_gram141_left_eq box12112_4_gram141_right_eq box12112_4_gram142_checked box12112_4_gram151_checked

private def box12112_4_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram140_right.bind (run row12112Orientation.signs 4 0xb263516265326132))).map Grid.toRows)
private def box12112_4_gram154_run0 : Option (Grid 12) := box12112_4_gram154_run0Rows.map Grid.ofRows
private theorem box12112_4_gram154_run0_eq : (box12112_4_gram140_right.bind (run row12112Orientation.signs 4 0xb263516265326132)) = box12112_4_gram154_run0 := by decide +kernel

private theorem box12112_4_gram154_run : box12112_4_gram140_right.bind (run row12112Orientation.signs 4 0xb263516265326132) = box12112_4_gram154_run0 :=
  box12112_4_gram154_run0_eq

private def box12112_4_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram154_run0 0 0 2 8 (-133852244287611) false).map Grid.toRows)
private def box12112_4_gram154_left : Option (Grid 12) := box12112_4_gram154_leftRows.map Grid.ofRows
private theorem box12112_4_gram154_left_eq : splitChild? row12112Orientation.signs box12112_4_gram154_run0 0 0 2 8 (-133852244287611) false = box12112_4_gram154_left := by decide +kernel

private def box12112_4_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram154_run0 0 0 2 8 (-133852244287611) true).map Grid.toRows)
private def box12112_4_gram154_right : Option (Grid 12) := box12112_4_gram154_rightRows.map Grid.ofRows
private theorem box12112_4_gram154_right_eq : splitChild? row12112Orientation.signs box12112_4_gram154_run0 0 0 2 8 (-133852244287611) true = box12112_4_gram154_right := by decide +kernel

private theorem box12112_4_gram155_run : box12112_4_gram154_left.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram154_left :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram154_left

private def box12112_4_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram154_left 0 0 2 3 (31168712773726) false).map Grid.toRows)
private def box12112_4_gram155_left : Option (Grid 12) := box12112_4_gram155_leftRows.map Grid.ofRows
private theorem box12112_4_gram155_left_eq : splitChild? row12112Orientation.signs box12112_4_gram154_left 0 0 2 3 (31168712773726) false = box12112_4_gram155_left := by decide +kernel

private def box12112_4_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram154_left 0 0 2 3 (31168712773726) true).map Grid.toRows)
private def box12112_4_gram155_right : Option (Grid 12) := box12112_4_gram155_rightRows.map Grid.ofRows
private theorem box12112_4_gram155_right_eq : splitChild? row12112Orientation.signs box12112_4_gram154_left 0 0 2 3 (31168712773726) true = box12112_4_gram155_right := by decide +kernel

private def box12112_4_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram155_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a1324251a34154ba42a543b2b372a352a152b432425154baa2b8a3b6a8b5b873b563b263b372b8325132b1305386b2635163b063b37272837263863242107683b2638652653261322130))).map Grid.toRows)
private def box12112_4_gram156_run0 : Option (Grid 12) := box12112_4_gram156_run0Rows.map Grid.ofRows
private theorem box12112_4_gram156_run0_eq : (box12112_4_gram155_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a1324251a34154ba42a543b2b372a352a152b432425154baa2b8a3b6a8b5b873b563b263b372b8325132b1305386b2635163b063b37272837263863242107683b2638652653261322130)) = box12112_4_gram156_run0 := by decide +kernel

private def box12112_4_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram156_run0.bind (run row12112Orientation.signs 8 0xb1a4b432b132a1324251a34154ba42a5))).map Grid.toRows)
private def box12112_4_gram156_run32 : Option (Grid 12) := box12112_4_gram156_run32Rows.map Grid.ofRows
private theorem box12112_4_gram156_run32_eq : (box12112_4_gram156_run0.bind (run row12112Orientation.signs 8 0xb1a4b432b132a1324251a34154ba42a5)) = box12112_4_gram156_run32 := by decide +kernel

private theorem box12112_4_gram156_run : box12112_4_gram155_left.bind (run row12112Orientation.signs 40 0xb1a4b432b132a1324251a34154ba42a543b2b372a352a152b432425154baa2b8a3b6a8b5b873b563b263b372b8325132b1305386b2635163b063b37272837263863242107683b2638652653261322130) = box12112_4_gram156_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb1a4b432b132a1324251a34154ba42a543b2b372a352a152b432425154baa2b8a3b6a8b5b873b563b263b372b8325132b1305386b2635163b063b37272837263863242107683b2638652653261322130 box12112_4_gram156_run0_eq (box12112_4_gram156_run32_eq)

def box12112_4_gram156 : Tree 12 := .close 40 0xb1a4b432b132a1324251a34154ba42a543b2b372a352a152b432425154baa2b8a3b6a8b5b873b563b263b372b8325132b1305386b2635163b063b37272837263863242107683b2638652653261322130
private theorem box12112_4_gram156_checked : box12112_4_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram155_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram156_run (by decide +kernel)

private def box12112_4_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram155_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b3727285753272857532728575327285753275217285752172837263b162813251322130))).map Grid.toRows)
private def box12112_4_gram157_run0 : Option (Grid 12) := box12112_4_gram157_run0Rows.map Grid.ofRows
private theorem box12112_4_gram157_run0_eq : (box12112_4_gram155_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b3727285753272857532728575327285753275217285752172837263b162813251322130)) = box12112_4_gram157_run0 := by decide +kernel

private theorem box12112_4_gram157_run : box12112_4_gram155_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b3727285753272857532728575327285753275217285752172837263b162813251322130) = box12112_4_gram157_run0 :=
  box12112_4_gram157_run0_eq

private def box12112_4_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram157_run0 0 0 3 6 (-1048045653849) false).map Grid.toRows)
private def box12112_4_gram157_left : Option (Grid 12) := box12112_4_gram157_leftRows.map Grid.ofRows
private theorem box12112_4_gram157_left_eq : splitChild? row12112Orientation.signs box12112_4_gram157_run0 0 0 3 6 (-1048045653849) false = box12112_4_gram157_left := by decide +kernel

private def box12112_4_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram157_run0 0 0 3 6 (-1048045653849) true).map Grid.toRows)
private def box12112_4_gram157_right : Option (Grid 12) := box12112_4_gram157_rightRows.map Grid.ofRows
private theorem box12112_4_gram157_right_eq : splitChild? row12112Orientation.signs box12112_4_gram157_run0 0 0 3 6 (-1048045653849) true = box12112_4_gram157_right := by decide +kernel

private def box12112_4_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram157_left.bind (run row12112Orientation.signs 16 0x51bab1a5a152b132a2b1b1a5b563b372b132a1949183b263b372936265329271))).map Grid.toRows)
private def box12112_4_gram158_run0 : Option (Grid 12) := box12112_4_gram158_run0Rows.map Grid.ofRows
private theorem box12112_4_gram158_run0_eq : (box12112_4_gram157_left.bind (run row12112Orientation.signs 16 0x51bab1a5a152b132a2b1b1a5b563b372b132a1949183b263b372936265329271)) = box12112_4_gram158_run0 := by decide +kernel

private theorem box12112_4_gram158_run : box12112_4_gram157_left.bind (run row12112Orientation.signs 16 0x51bab1a5a152b132a2b1b1a5b563b372b132a1949183b263b372936265329271) = box12112_4_gram158_run0 :=
  box12112_4_gram158_run0_eq

def box12112_4_gram158 : Tree 12 := .close 16 0x51bab1a5a152b132a2b1b1a5b563b372b132a1949183b263b372936265329271
private theorem box12112_4_gram158_checked : box12112_4_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram157_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram158_run (by decide +kernel)

private def box12112_4_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram157_right.bind (run row12112Orientation.signs 18 0xb1a5b563b372a152b132a2b1b1a5b563b263b372b132a1949183b263b372936265329271))).map Grid.toRows)
private def box12112_4_gram159_run0 : Option (Grid 12) := box12112_4_gram159_run0Rows.map Grid.ofRows
private theorem box12112_4_gram159_run0_eq : (box12112_4_gram157_right.bind (run row12112Orientation.signs 18 0xb1a5b563b372a152b132a2b1b1a5b563b263b372b132a1949183b263b372936265329271)) = box12112_4_gram159_run0 := by decide +kernel

private theorem box12112_4_gram159_run : box12112_4_gram157_right.bind (run row12112Orientation.signs 18 0xb1a5b563b372a152b132a2b1b1a5b563b263b372b132a1949183b263b372936265329271) = box12112_4_gram159_run0 :=
  box12112_4_gram159_run0_eq

def box12112_4_gram159 : Tree 12 := .close 18 0xb1a5b563b372a152b132a2b1b1a5b563b263b372b132a1949183b263b372936265329271
private theorem box12112_4_gram159_checked : box12112_4_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram157_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram159_run (by decide +kernel)

def box12112_4_gram157 : Tree 12 := .split 29 0xb263b372b263b372b263b372b263b372b263b372b263b3727285753272857532728575327285753275217285752172837263b162813251322130 3 6 (-1048045653849) box12112_4_gram158 box12112_4_gram159
private theorem box12112_4_gram157_checked : box12112_4_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram155_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram157_run box12112_4_gram157_left_eq box12112_4_gram157_right_eq box12112_4_gram158_checked box12112_4_gram159_checked

def box12112_4_gram155 : Tree 12 := .split 0 0x0 2 3 (31168712773726) box12112_4_gram156 box12112_4_gram157
private theorem box12112_4_gram155_checked : box12112_4_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram154_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram155_run box12112_4_gram155_left_eq box12112_4_gram155_right_eq box12112_4_gram156_checked box12112_4_gram157_checked

private def box12112_4_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram154_right.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4b432b1324298b387a187a8b542a582b3b873b563b263b8325132a7b8a2b8b3875386a8b5b873b563b2635163b832b387b873b263b832b387b873b863b263b3879283b873b173b863b37293626532813253869286b2767683728372638163863276838652))).map Grid.toRows)
private def box12112_4_gram160_run0 : Option (Grid 12) := box12112_4_gram160_run0Rows.map Grid.ofRows
private theorem box12112_4_gram160_run0_eq : (box12112_4_gram154_right.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4b432b1324298b387a187a8b542a582b3b873b563b263b8325132a7b8a2b8b3875386a8b5b873b563b2635163b832b387b873b263b832b387b873b863b263b3879283b873b173b863b37293626532813253869286b2767683728372638163863276838652)) = box12112_4_gram160_run0 := by decide +kernel

private def box12112_4_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram160_run0.bind (run row12112Orientation.signs 21 0x51baa1b8b1a4b432b1324298b387a187a8b542a582b3b873b563b263b8325132a7b8a2b8b3875386a8b5))).map Grid.toRows)
private def box12112_4_gram160_run32 : Option (Grid 12) := box12112_4_gram160_run32Rows.map Grid.ofRows
private theorem box12112_4_gram160_run32_eq : (box12112_4_gram160_run0.bind (run row12112Orientation.signs 21 0x51baa1b8b1a4b432b1324298b387a187a8b542a582b3b873b563b263b8325132a7b8a2b8b3875386a8b5)) = box12112_4_gram160_run32 := by decide +kernel

private theorem box12112_4_gram160_run : box12112_4_gram154_right.bind (run row12112Orientation.signs 53 0x51baa1b8b1a4b432b1324298b387a187a8b542a582b3b873b563b263b8325132a7b8a2b8b3875386a8b5b873b563b2635163b832b387b873b263b832b387b873b863b263b3879283b873b173b863b37293626532813253869286b2767683728372638163863276838652) = box12112_4_gram160_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x51baa1b8b1a4b432b1324298b387a187a8b542a582b3b873b563b263b8325132a7b8a2b8b3875386a8b5b873b563b2635163b832b387b873b263b832b387b873b863b263b3879283b873b173b863b37293626532813253869286b2767683728372638163863276838652 box12112_4_gram160_run0_eq (box12112_4_gram160_run32_eq)

def box12112_4_gram160 : Tree 12 := .close 53 0x51baa1b8b1a4b432b1324298b387a187a8b542a582b3b873b563b263b8325132a7b8a2b8b3875386a8b5b873b563b2635163b832b387b873b263b832b387b873b863b263b3879283b873b173b863b37293626532813253869286b2767683728372638163863276838652
private theorem box12112_4_gram160_checked : box12112_4_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram154_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram160_run (by decide +kernel)

def box12112_4_gram154 : Tree 12 := .split 4 0xb263516265326132 2 8 (-133852244287611) box12112_4_gram155 box12112_4_gram160
private theorem box12112_4_gram154_checked : box12112_4_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram140_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram154_run box12112_4_gram154_left_eq box12112_4_gram154_right_eq box12112_4_gram155_checked box12112_4_gram160_checked

def box12112_4_gram140 : Tree 12 := .split 1 0x2130 3 6 (-13151546745596) box12112_4_gram141 box12112_4_gram154
theorem box12112_4_gram140_checked : box12112_4_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram139_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram140_run box12112_4_gram140_left_eq box12112_4_gram140_right_eq box12112_4_gram141_checked box12112_4_gram154_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
