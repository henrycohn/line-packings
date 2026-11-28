module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

/-! # Gram checks for row 12112 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_12_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram163_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130))).map Grid.toRows)
private def box12112_12_gram205_run0 : Option (Grid 12) := box12112_12_gram205_run0Rows.map Grid.ofRows
private theorem box12112_12_gram205_run0_eq : (box12112_12_gram163_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130)) = box12112_12_gram205_run0 := by decide +kernel

private theorem box12112_12_gram205_run : box12112_12_gram163_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130) = box12112_12_gram205_run0 :=
  box12112_12_gram205_run0_eq

private def box12112_12_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram205_run0 0 0 3 6 (-9700476232996) false).map Grid.toRows)
private def box12112_12_gram205_left : Option (Grid 12) := box12112_12_gram205_leftRows.map Grid.ofRows
private theorem box12112_12_gram205_left_eq : splitChild? row12112Orientation.signs box12112_12_gram205_run0 0 0 3 6 (-9700476232996) false = box12112_12_gram205_left := by decide +kernel

private def box12112_12_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram205_run0 0 0 3 6 (-9700476232996) true).map Grid.toRows)
private def box12112_12_gram205_right : Option (Grid 12) := box12112_12_gram205_rightRows.map Grid.ofRows
private theorem box12112_12_gram205_right_eq : splitChild? row12112Orientation.signs box12112_12_gram205_run0 0 0 3 6 (-9700476232996) true = box12112_12_gram205_right := by decide +kernel

private def box12112_12_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram205_left.bind (run row12112Orientation.signs 2 0x72639362))).map Grid.toRows)
private def box12112_12_gram206_run0 : Option (Grid 12) := box12112_12_gram206_run0Rows.map Grid.ofRows
private theorem box12112_12_gram206_run0_eq : (box12112_12_gram205_left.bind (run row12112Orientation.signs 2 0x72639362)) = box12112_12_gram206_run0 := by decide +kernel

private theorem box12112_12_gram206_run : box12112_12_gram205_left.bind (run row12112Orientation.signs 2 0x72639362) = box12112_12_gram206_run0 :=
  box12112_12_gram206_run0_eq

private def box12112_12_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram206_run0 0 0 2 8 (-136392300865727) false).map Grid.toRows)
private def box12112_12_gram206_left : Option (Grid 12) := box12112_12_gram206_leftRows.map Grid.ofRows
private theorem box12112_12_gram206_left_eq : splitChild? row12112Orientation.signs box12112_12_gram206_run0 0 0 2 8 (-136392300865727) false = box12112_12_gram206_left := by decide +kernel

private def box12112_12_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram206_run0 0 0 2 8 (-136392300865727) true).map Grid.toRows)
private def box12112_12_gram206_right : Option (Grid 12) := box12112_12_gram206_rightRows.map Grid.ofRows
private theorem box12112_12_gram206_right_eq : splitChild? row12112Orientation.signs box12112_12_gram206_run0 0 0 2 8 (-136392300865727) true = box12112_12_gram206_right := by decide +kernel

private def box12112_12_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram206_left.bind (run row12112Orientation.signs 5 0x72857521728391838132))).map Grid.toRows)
private def box12112_12_gram207_run0 : Option (Grid 12) := box12112_12_gram207_run0Rows.map Grid.ofRows
private theorem box12112_12_gram207_run0_eq : (box12112_12_gram206_left.bind (run row12112Orientation.signs 5 0x72857521728391838132)) = box12112_12_gram207_run0 := by decide +kernel

private theorem box12112_12_gram207_run : box12112_12_gram206_left.bind (run row12112Orientation.signs 5 0x72857521728391838132) = box12112_12_gram207_run0 :=
  box12112_12_gram207_run0_eq

private def box12112_12_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram207_run0 0 0 2 3 (63264826445424) false).map Grid.toRows)
private def box12112_12_gram207_left : Option (Grid 12) := box12112_12_gram207_leftRows.map Grid.ofRows
private theorem box12112_12_gram207_left_eq : splitChild? row12112Orientation.signs box12112_12_gram207_run0 0 0 2 3 (63264826445424) false = box12112_12_gram207_left := by decide +kernel

private def box12112_12_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram207_run0 0 0 2 3 (63264826445424) true).map Grid.toRows)
private def box12112_12_gram207_right : Option (Grid 12) := box12112_12_gram207_rightRows.map Grid.ofRows
private theorem box12112_12_gram207_right_eq : splitChild? row12112Orientation.signs box12112_12_gram207_run0 0 0 2 3 (63264826445424) true = box12112_12_gram207_right := by decide +kernel

private def box12112_12_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram207_left.bind (run row12112Orientation.signs 17 0x82969286869286328296927172857283918371839362815286327532813251322130))).map Grid.toRows)
private def box12112_12_gram208_run0 : Option (Grid 12) := box12112_12_gram208_run0Rows.map Grid.ofRows
private theorem box12112_12_gram208_run0_eq : (box12112_12_gram207_left.bind (run row12112Orientation.signs 17 0x82969286869286328296927172857283918371839362815286327532813251322130)) = box12112_12_gram208_run0 := by decide +kernel

private theorem box12112_12_gram208_run : box12112_12_gram207_left.bind (run row12112Orientation.signs 17 0x82969286869286328296927172857283918371839362815286327532813251322130) = box12112_12_gram208_run0 :=
  box12112_12_gram208_run0_eq

def box12112_12_gram208 : Tree 12 := .close 17 0x82969286869286328296927172857283918371839362815286327532813251322130
private theorem box12112_12_gram208_checked : box12112_12_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram207_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram208_run (by decide +kernel)

private def box12112_12_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram207_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130))).map Grid.toRows)
private def box12112_12_gram209_run0 : Option (Grid 12) := box12112_12_gram209_run0Rows.map Grid.ofRows
private theorem box12112_12_gram209_run0_eq : (box12112_12_gram207_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130)) = box12112_12_gram209_run0 := by decide +kernel

private theorem box12112_12_gram209_run : box12112_12_gram207_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130) = box12112_12_gram209_run0 :=
  box12112_12_gram209_run0_eq

def box12112_12_gram209 : Tree 12 := .close 8 0x92869285869295628632653292712130
private theorem box12112_12_gram209_checked : box12112_12_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram207_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram209_run (by decide +kernel)

def box12112_12_gram207 : Tree 12 := .split 5 0x72857521728391838132 2 3 (63264826445424) box12112_12_gram208 box12112_12_gram209
private theorem box12112_12_gram207_checked : box12112_12_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram206_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram207_run box12112_12_gram207_left_eq box12112_12_gram207_right_eq box12112_12_gram208_checked box12112_12_gram209_checked

private theorem box12112_12_gram210_run : box12112_12_gram206_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram206_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram206_right

private def box12112_12_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram206_right 0 0 2 3 (63264826445424) false).map Grid.toRows)
private def box12112_12_gram210_left : Option (Grid 12) := box12112_12_gram210_leftRows.map Grid.ofRows
private theorem box12112_12_gram210_left_eq : splitChild? row12112Orientation.signs box12112_12_gram206_right 0 0 2 3 (63264826445424) false = box12112_12_gram210_left := by decide +kernel

private def box12112_12_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram206_right 0 0 2 3 (63264826445424) true).map Grid.toRows)
private def box12112_12_gram210_right : Option (Grid 12) := box12112_12_gram210_rightRows.map Grid.ofRows
private theorem box12112_12_gram210_right_eq : splitChild? row12112Orientation.signs box12112_12_gram206_right 0 0 2 3 (63264826445424) true = box12112_12_gram210_right := by decide +kernel

private def box12112_12_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram210_left.bind (run row12112Orientation.signs 6 0x865281526532513292712130))).map Grid.toRows)
private def box12112_12_gram211_run0 : Option (Grid 12) := box12112_12_gram211_run0Rows.map Grid.ofRows
private theorem box12112_12_gram211_run0_eq : (box12112_12_gram210_left.bind (run row12112Orientation.signs 6 0x865281526532513292712130)) = box12112_12_gram211_run0 := by decide +kernel

private theorem box12112_12_gram211_run : box12112_12_gram210_left.bind (run row12112Orientation.signs 6 0x865281526532513292712130) = box12112_12_gram211_run0 :=
  box12112_12_gram211_run0_eq

private def box12112_12_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram211_run0 0 0 3 6 (-21694348053361) false).map Grid.toRows)
private def box12112_12_gram211_left : Option (Grid 12) := box12112_12_gram211_leftRows.map Grid.ofRows
private theorem box12112_12_gram211_left_eq : splitChild? row12112Orientation.signs box12112_12_gram211_run0 0 0 3 6 (-21694348053361) false = box12112_12_gram211_left := by decide +kernel

private def box12112_12_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram211_run0 0 0 3 6 (-21694348053361) true).map Grid.toRows)
private def box12112_12_gram211_right : Option (Grid 12) := box12112_12_gram211_rightRows.map Grid.ofRows
private theorem box12112_12_gram211_right_eq : splitChild? row12112Orientation.signs box12112_12_gram211_run0 0 0 3 6 (-21694348053361) true = box12112_12_gram211_right := by decide +kernel

private def box12112_12_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram211_left.bind (run row12112Orientation.signs 5 0x93629062653261326032))).map Grid.toRows)
private def box12112_12_gram212_run0 : Option (Grid 12) := box12112_12_gram212_run0Rows.map Grid.ofRows
private theorem box12112_12_gram212_run0_eq : (box12112_12_gram211_left.bind (run row12112Orientation.signs 5 0x93629062653261326032)) = box12112_12_gram212_run0 := by decide +kernel

private theorem box12112_12_gram212_run : box12112_12_gram211_left.bind (run row12112Orientation.signs 5 0x93629062653261326032) = box12112_12_gram212_run0 :=
  box12112_12_gram212_run0_eq

private def box12112_12_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram212_run0 0 0 2 8 (-124759481587752) false).map Grid.toRows)
private def box12112_12_gram212_left : Option (Grid 12) := box12112_12_gram212_leftRows.map Grid.ofRows
private theorem box12112_12_gram212_left_eq : splitChild? row12112Orientation.signs box12112_12_gram212_run0 0 0 2 8 (-124759481587752) false = box12112_12_gram212_left := by decide +kernel

private def box12112_12_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram212_run0 0 0 2 8 (-124759481587752) true).map Grid.toRows)
private def box12112_12_gram212_right : Option (Grid 12) := box12112_12_gram212_rightRows.map Grid.ofRows
private theorem box12112_12_gram212_right_eq : splitChild? row12112Orientation.signs box12112_12_gram212_run0 0 0 2 8 (-124759481587752) true = box12112_12_gram212_right := by decide +kernel

private def box12112_12_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram212_left.bind (run row12112Orientation.signs 25 0x6198819691838163869293629271928671328690728390717285906570639582956292717521768372839183508286328132))).map Grid.toRows)
private def box12112_12_gram213_run0 : Option (Grid 12) := box12112_12_gram213_run0Rows.map Grid.ofRows
private theorem box12112_12_gram213_run0_eq : (box12112_12_gram212_left.bind (run row12112Orientation.signs 25 0x6198819691838163869293629271928671328690728390717285906570639582956292717521768372839183508286328132)) = box12112_12_gram213_run0 := by decide +kernel

private theorem box12112_12_gram213_run : box12112_12_gram212_left.bind (run row12112Orientation.signs 25 0x6198819691838163869293629271928671328690728390717285906570639582956292717521768372839183508286328132) = box12112_12_gram213_run0 :=
  box12112_12_gram213_run0_eq

def box12112_12_gram213 : Tree 12 := .close 25 0x6198819691838163869293629271928671328690728390717285906570639582956292717521768372839183508286328132
private theorem box12112_12_gram213_checked : box12112_12_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram212_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram213_run (by decide +kernel)

private def box12112_12_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram212_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b37271329286b276b1657683728365825382518286328132))).map Grid.toRows)
private def box12112_12_gram214_run0 : Option (Grid 12) := box12112_12_gram214_run0Rows.map Grid.ofRows
private theorem box12112_12_gram214_run0_eq : (box12112_12_gram212_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b37271329286b276b1657683728365825382518286328132)) = box12112_12_gram214_run0 := by decide +kernel

private theorem box12112_12_gram214_run : box12112_12_gram212_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b37271329286b276b1657683728365825382518286328132) = box12112_12_gram214_run0 :=
  box12112_12_gram214_run0_eq

def box12112_12_gram214 : Tree 12 := .close 18 0x21b7b1a5a194b563b2639182b37271329286b276b1657683728365825382518286328132
private theorem box12112_12_gram214_checked : box12112_12_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram212_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram214_run (by decide +kernel)

def box12112_12_gram212 : Tree 12 := .split 5 0x93629062653261326032 2 8 (-124759481587752) box12112_12_gram213 box12112_12_gram214
private theorem box12112_12_gram212_checked : box12112_12_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram211_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram212_run box12112_12_gram212_left_eq box12112_12_gram212_right_eq box12112_12_gram213_checked box12112_12_gram214_checked

private def box12112_12_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram211_right.bind (run row12112Orientation.signs 6 0x936290628652653261326032))).map Grid.toRows)
private def box12112_12_gram215_run0 : Option (Grid 12) := box12112_12_gram215_run0Rows.map Grid.ofRows
private theorem box12112_12_gram215_run0_eq : (box12112_12_gram211_right.bind (run row12112Orientation.signs 6 0x936290628652653261326032)) = box12112_12_gram215_run0 := by decide +kernel

private theorem box12112_12_gram215_run : box12112_12_gram211_right.bind (run row12112Orientation.signs 6 0x936290628652653261326032) = box12112_12_gram215_run0 :=
  box12112_12_gram215_run0_eq

private def box12112_12_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram215_run0 0 0 2 8 (-124759481587752) false).map Grid.toRows)
private def box12112_12_gram215_left : Option (Grid 12) := box12112_12_gram215_leftRows.map Grid.ofRows
private theorem box12112_12_gram215_left_eq : splitChild? row12112Orientation.signs box12112_12_gram215_run0 0 0 2 8 (-124759481587752) false = box12112_12_gram215_left := by decide +kernel

private def box12112_12_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram215_run0 0 0 2 8 (-124759481587752) true).map Grid.toRows)
private def box12112_12_gram215_right : Option (Grid 12) := box12112_12_gram215_rightRows.map Grid.ofRows
private theorem box12112_12_gram215_right_eq : splitChild? row12112Orientation.signs box12112_12_gram215_run0 0 0 2 8 (-124759481587752) true = box12112_12_gram215_right := by decide +kernel

private def box12112_12_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram215_left.bind (run row12112Orientation.signs 32 0x8641869084906198819690869183936284918690928691839362906281329271907186909286816380637132703286907283907172857063752176837283918386328132))).map Grid.toRows)
private def box12112_12_gram216_run0 : Option (Grid 12) := box12112_12_gram216_run0Rows.map Grid.ofRows
private theorem box12112_12_gram216_run0_eq : (box12112_12_gram215_left.bind (run row12112Orientation.signs 32 0x8641869084906198819690869183936284918690928691839362906281329271907186909286816380637132703286907283907172857063752176837283918386328132)) = box12112_12_gram216_run0 := by decide +kernel

private def box12112_12_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram216_run0.bind (run row12112Orientation.signs 2 0x86418690))).map Grid.toRows)
private def box12112_12_gram216_run32 : Option (Grid 12) := box12112_12_gram216_run32Rows.map Grid.ofRows
private theorem box12112_12_gram216_run32_eq : (box12112_12_gram216_run0.bind (run row12112Orientation.signs 2 0x86418690)) = box12112_12_gram216_run32 := by decide +kernel

private theorem box12112_12_gram216_run : box12112_12_gram215_left.bind (run row12112Orientation.signs 34 0x8641869084906198819690869183936284918690928691839362906281329271907186909286816380637132703286907283907172857063752176837283918386328132) = box12112_12_gram216_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x8641869084906198819690869183936284918690928691839362906281329271907186909286816380637132703286907283907172857063752176837283918386328132 box12112_12_gram216_run0_eq (box12112_12_gram216_run32_eq)

def box12112_12_gram216 : Tree 12 := .close 34 0x8641869084906198819690869183936284918690928691839362906281329271907186909286816380637132703286907283907172857063752176837283918386328132
private theorem box12112_12_gram216_checked : box12112_12_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram215_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram216_run (by decide +kernel)

private def box12112_12_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram215_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b3729286b276b16576837283718365825382518286328132))).map Grid.toRows)
private def box12112_12_gram217_run0 : Option (Grid 12) := box12112_12_gram217_run0Rows.map Grid.ofRows
private theorem box12112_12_gram217_run0_eq : (box12112_12_gram215_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b3729286b276b16576837283718365825382518286328132)) = box12112_12_gram217_run0 := by decide +kernel

private theorem box12112_12_gram217_run : box12112_12_gram215_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b3729286b276b16576837283718365825382518286328132) = box12112_12_gram217_run0 :=
  box12112_12_gram217_run0_eq

def box12112_12_gram217 : Tree 12 := .close 18 0x21b7b1a5a194b563b2639182b3729286b276b16576837283718365825382518286328132
private theorem box12112_12_gram217_checked : box12112_12_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram215_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram217_run (by decide +kernel)

def box12112_12_gram215 : Tree 12 := .split 6 0x936290628652653261326032 2 8 (-124759481587752) box12112_12_gram216 box12112_12_gram217
private theorem box12112_12_gram215_checked : box12112_12_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram211_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram215_run box12112_12_gram215_left_eq box12112_12_gram215_right_eq box12112_12_gram216_checked box12112_12_gram217_checked

def box12112_12_gram211 : Tree 12 := .split 6 0x865281526532513292712130 3 6 (-21694348053361) box12112_12_gram212 box12112_12_gram215
private theorem box12112_12_gram211_checked : box12112_12_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram210_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram211_run box12112_12_gram211_left_eq box12112_12_gram211_right_eq box12112_12_gram212_checked box12112_12_gram215_checked

private def box12112_12_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram210_right.bind (run row12112Orientation.signs 6 0x927172839183863281322130))).map Grid.toRows)
private def box12112_12_gram218_run0 : Option (Grid 12) := box12112_12_gram218_run0Rows.map Grid.ofRows
private theorem box12112_12_gram218_run0_eq : (box12112_12_gram210_right.bind (run row12112Orientation.signs 6 0x927172839183863281322130)) = box12112_12_gram218_run0 := by decide +kernel

private theorem box12112_12_gram218_run : box12112_12_gram210_right.bind (run row12112Orientation.signs 6 0x927172839183863281322130) = box12112_12_gram218_run0 :=
  box12112_12_gram218_run0_eq

private def box12112_12_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram218_run0 0 0 3 6 (-21694348053361) false).map Grid.toRows)
private def box12112_12_gram218_left : Option (Grid 12) := box12112_12_gram218_leftRows.map Grid.ofRows
private theorem box12112_12_gram218_left_eq : splitChild? row12112Orientation.signs box12112_12_gram218_run0 0 0 3 6 (-21694348053361) false = box12112_12_gram218_left := by decide +kernel

private def box12112_12_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram218_run0 0 0 3 6 (-21694348053361) true).map Grid.toRows)
private def box12112_12_gram218_right : Option (Grid 12) := box12112_12_gram218_rightRows.map Grid.ofRows
private theorem box12112_12_gram218_right_eq : splitChild? row12112Orientation.signs box12112_12_gram218_run0 0 0 3 6 (-21694348053361) true = box12112_12_gram218_right := by decide +kernel

private def box12112_12_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram218_left.bind (run row12112Orientation.signs 11 0x92868695928595829562865265988296956286326532))).map Grid.toRows)
private def box12112_12_gram219_run0 : Option (Grid 12) := box12112_12_gram219_run0Rows.map Grid.ofRows
private theorem box12112_12_gram219_run0_eq : (box12112_12_gram218_left.bind (run row12112Orientation.signs 11 0x92868695928595829562865265988296956286326532)) = box12112_12_gram219_run0 := by decide +kernel

private theorem box12112_12_gram219_run : box12112_12_gram218_left.bind (run row12112Orientation.signs 11 0x92868695928595829562865265988296956286326532) = box12112_12_gram219_run0 :=
  box12112_12_gram219_run0_eq

def box12112_12_gram219 : Tree 12 := .close 11 0x92868695928595829562865265988296956286326532
private theorem box12112_12_gram219_checked : box12112_12_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram218_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram219_run (by decide +kernel)

private def box12112_12_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram218_right.bind (run row12112Orientation.signs 19 0x6198819691838163869061989386816380638690867390717063903176839183936261326032))).map Grid.toRows)
private def box12112_12_gram220_run0 : Option (Grid 12) := box12112_12_gram220_run0Rows.map Grid.ofRows
private theorem box12112_12_gram220_run0_eq : (box12112_12_gram218_right.bind (run row12112Orientation.signs 19 0x6198819691838163869061989386816380638690867390717063903176839183936261326032)) = box12112_12_gram220_run0 := by decide +kernel

private theorem box12112_12_gram220_run : box12112_12_gram218_right.bind (run row12112Orientation.signs 19 0x6198819691838163869061989386816380638690867390717063903176839183936261326032) = box12112_12_gram220_run0 :=
  box12112_12_gram220_run0_eq

def box12112_12_gram220 : Tree 12 := .close 19 0x6198819691838163869061989386816380638690867390717063903176839183936261326032
private theorem box12112_12_gram220_checked : box12112_12_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram218_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram220_run (by decide +kernel)

def box12112_12_gram218 : Tree 12 := .split 6 0x927172839183863281322130 3 6 (-21694348053361) box12112_12_gram219 box12112_12_gram220
private theorem box12112_12_gram218_checked : box12112_12_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram210_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram218_run box12112_12_gram218_left_eq box12112_12_gram218_right_eq box12112_12_gram219_checked box12112_12_gram220_checked

def box12112_12_gram210 : Tree 12 := .split 0 0x0 2 3 (63264826445424) box12112_12_gram211 box12112_12_gram218
private theorem box12112_12_gram210_checked : box12112_12_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram206_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram210_run box12112_12_gram210_left_eq box12112_12_gram210_right_eq box12112_12_gram211_checked box12112_12_gram218_checked

def box12112_12_gram206 : Tree 12 := .split 2 0x72639362 2 8 (-136392300865727) box12112_12_gram207 box12112_12_gram210
private theorem box12112_12_gram206_checked : box12112_12_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram205_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram206_run box12112_12_gram206_left_eq box12112_12_gram206_right_eq box12112_12_gram207_checked box12112_12_gram210_checked

private def box12112_12_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram205_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_12_gram221_run0 : Option (Grid 12) := box12112_12_gram221_run0Rows.map Grid.ofRows
private theorem box12112_12_gram221_run0_eq : (box12112_12_gram205_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_12_gram221_run0 := by decide +kernel

private theorem box12112_12_gram221_run : box12112_12_gram205_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_12_gram221_run0 :=
  box12112_12_gram221_run0_eq

private def box12112_12_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram221_run0 0 0 2 8 (-136392300865727) false).map Grid.toRows)
private def box12112_12_gram221_left : Option (Grid 12) := box12112_12_gram221_leftRows.map Grid.ofRows
private theorem box12112_12_gram221_left_eq : splitChild? row12112Orientation.signs box12112_12_gram221_run0 0 0 2 8 (-136392300865727) false = box12112_12_gram221_left := by decide +kernel

private def box12112_12_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram221_run0 0 0 2 8 (-136392300865727) true).map Grid.toRows)
private def box12112_12_gram221_right : Option (Grid 12) := box12112_12_gram221_rightRows.map Grid.ofRows
private theorem box12112_12_gram221_right_eq : splitChild? row12112Orientation.signs box12112_12_gram221_run0 0 0 2 8 (-136392300865727) true = box12112_12_gram221_right := by decide +kernel

private def box12112_12_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram221_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283))).map Grid.toRows)
private def box12112_12_gram222_run0 : Option (Grid 12) := box12112_12_gram222_run0Rows.map Grid.ofRows
private theorem box12112_12_gram222_run0_eq : (box12112_12_gram221_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283)) = box12112_12_gram222_run0 := by decide +kernel

private theorem box12112_12_gram222_run : box12112_12_gram221_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283) = box12112_12_gram222_run0 :=
  box12112_12_gram222_run0_eq

private def box12112_12_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram222_run0 0 0 2 3 (63264826445424) false).map Grid.toRows)
private def box12112_12_gram222_left : Option (Grid 12) := box12112_12_gram222_leftRows.map Grid.ofRows
private theorem box12112_12_gram222_left_eq : splitChild? row12112Orientation.signs box12112_12_gram222_run0 0 0 2 3 (63264826445424) false = box12112_12_gram222_left := by decide +kernel

private def box12112_12_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram222_run0 0 0 2 3 (63264826445424) true).map Grid.toRows)
private def box12112_12_gram222_right : Option (Grid 12) := box12112_12_gram222_rightRows.map Grid.ofRows
private theorem box12112_12_gram222_right_eq : splitChild? row12112Orientation.signs box12112_12_gram222_run0 0 0 2 3 (63264826445424) true = box12112_12_gram222_right := by decide +kernel

private def box12112_12_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram222_left.bind (run row12112Orientation.signs 32 0x91646483846343218690849064804210429692869086869064809086906284919071869092869183936290627132869092869071869086737632703290714031728570324391752172857283918371839362906281528052863275328132613251326032503292712130))).map Grid.toRows)
private def box12112_12_gram223_run0 : Option (Grid 12) := box12112_12_gram223_run0Rows.map Grid.ofRows
private theorem box12112_12_gram223_run0_eq : (box12112_12_gram222_left.bind (run row12112Orientation.signs 32 0x91646483846343218690849064804210429692869086869064809086906284919071869092869183936290627132869092869071869086737632703290714031728570324391752172857283918371839362906281528052863275328132613251326032503292712130)) = box12112_12_gram223_run0 := by decide +kernel

private def box12112_12_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram223_run0.bind (run row12112Orientation.signs 21 0x916464838463432186908490648042104296928690868690648090869062849190718690928691839362))).map Grid.toRows)
private def box12112_12_gram223_run32 : Option (Grid 12) := box12112_12_gram223_run32Rows.map Grid.ofRows
private theorem box12112_12_gram223_run32_eq : (box12112_12_gram223_run0.bind (run row12112Orientation.signs 21 0x916464838463432186908490648042104296928690868690648090869062849190718690928691839362)) = box12112_12_gram223_run32 := by decide +kernel

private theorem box12112_12_gram223_run : box12112_12_gram222_left.bind (run row12112Orientation.signs 53 0x91646483846343218690849064804210429692869086869064809086906284919071869092869183936290627132869092869071869086737632703290714031728570324391752172857283918371839362906281528052863275328132613251326032503292712130) = box12112_12_gram223_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x91646483846343218690849064804210429692869086869064809086906284919071869092869183936290627132869092869071869086737632703290714031728570324391752172857283918371839362906281528052863275328132613251326032503292712130 box12112_12_gram223_run0_eq (box12112_12_gram223_run32_eq)

def box12112_12_gram223 : Tree 12 := .close 53 0x91646483846343218690849064804210429692869086869064809086906284919071869092869183936290627132869092869071869086737632703290714031728570324391752172857283918371839362906281528052863275328132613251326032503292712130
private theorem box12112_12_gram223_checked : box12112_12_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram222_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram223_run (by decide +kernel)

private def box12112_12_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram222_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_12_gram224_run0 : Option (Grid 12) := box12112_12_gram224_run0Rows.map Grid.ofRows
private theorem box12112_12_gram224_run0_eq : (box12112_12_gram222_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_12_gram224_run0 := by decide +kernel

private theorem box12112_12_gram224_run : box12112_12_gram222_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_12_gram224_run0 :=
  box12112_12_gram224_run0_eq

def box12112_12_gram224 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_12_gram224_checked : box12112_12_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram222_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram224_run (by decide +kernel)

def box12112_12_gram222 : Tree 12 := .split 7 0x7285752172857521728575217283 2 3 (63264826445424) box12112_12_gram223 box12112_12_gram224
private theorem box12112_12_gram222_checked : box12112_12_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram221_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram222_run box12112_12_gram222_left_eq box12112_12_gram222_right_eq box12112_12_gram223_checked box12112_12_gram224_checked

private theorem box12112_12_gram225_run : box12112_12_gram221_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram221_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram221_right

private def box12112_12_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram221_right 0 0 2 3 (63264826445424) false).map Grid.toRows)
private def box12112_12_gram225_left : Option (Grid 12) := box12112_12_gram225_leftRows.map Grid.ofRows
private theorem box12112_12_gram225_left_eq : splitChild? row12112Orientation.signs box12112_12_gram221_right 0 0 2 3 (63264826445424) false = box12112_12_gram225_left := by decide +kernel

private def box12112_12_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram221_right 0 0 2 3 (63264826445424) true).map Grid.toRows)
private def box12112_12_gram225_right : Option (Grid 12) := box12112_12_gram225_rightRows.map Grid.ofRows
private theorem box12112_12_gram225_right_eq : splitChild? row12112Orientation.signs box12112_12_gram221_right 0 0 2 3 (63264826445424) true = box12112_12_gram225_right := by decide +kernel

private def box12112_12_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram225_left.bind (run row12112Orientation.signs 10 0x75217285b1658652815265326132513250322130))).map Grid.toRows)
private def box12112_12_gram226_run0 : Option (Grid 12) := box12112_12_gram226_run0Rows.map Grid.ofRows
private theorem box12112_12_gram226_run0_eq : (box12112_12_gram225_left.bind (run row12112Orientation.signs 10 0x75217285b1658652815265326132513250322130)) = box12112_12_gram226_run0 := by decide +kernel

private theorem box12112_12_gram226_run : box12112_12_gram225_left.bind (run row12112Orientation.signs 10 0x75217285b1658652815265326132513250322130) = box12112_12_gram226_run0 :=
  box12112_12_gram226_run0_eq

private def box12112_12_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram226_run0 0 0 3 6 (2293395587369) false).map Grid.toRows)
private def box12112_12_gram226_left : Option (Grid 12) := box12112_12_gram226_leftRows.map Grid.ofRows
private theorem box12112_12_gram226_left_eq : splitChild? row12112Orientation.signs box12112_12_gram226_run0 0 0 3 6 (2293395587369) false = box12112_12_gram226_left := by decide +kernel

private def box12112_12_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram226_run0 0 0 3 6 (2293395587369) true).map Grid.toRows)
private def box12112_12_gram226_right : Option (Grid 12) := box12112_12_gram226_rightRows.map Grid.ofRows
private theorem box12112_12_gram226_right_eq : splitChild? row12112Orientation.signs box12112_12_gram226_run0 0 0 3 6 (2293395587369) true = box12112_12_gram226_right := by decide +kernel

private def box12112_12_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram226_left.bind (run row12112Orientation.signs 4 0x7285b06365326032))).map Grid.toRows)
private def box12112_12_gram227_run0 : Option (Grid 12) := box12112_12_gram227_run0Rows.map Grid.ofRows
private theorem box12112_12_gram227_run0_eq : (box12112_12_gram226_left.bind (run row12112Orientation.signs 4 0x7285b06365326032)) = box12112_12_gram227_run0 := by decide +kernel

private theorem box12112_12_gram227_run : box12112_12_gram226_left.bind (run row12112Orientation.signs 4 0x7285b06365326032) = box12112_12_gram227_run0 :=
  box12112_12_gram227_run0_eq

private def box12112_12_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram227_run0 0 0 2 8 (-124759481587752) false).map Grid.toRows)
private def box12112_12_gram227_left : Option (Grid 12) := box12112_12_gram227_leftRows.map Grid.ofRows
private theorem box12112_12_gram227_left_eq : splitChild? row12112Orientation.signs box12112_12_gram227_run0 0 0 2 8 (-124759481587752) false = box12112_12_gram227_left := by decide +kernel

private def box12112_12_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram227_run0 0 0 2 8 (-124759481587752) true).map Grid.toRows)
private def box12112_12_gram227_right : Option (Grid 12) := box12112_12_gram227_rightRows.map Grid.ofRows
private theorem box12112_12_gram227_right_eq : splitChild? row12112Orientation.signs box12112_12_gram227_run0 0 0 2 8 (-124759481587752) true = box12112_12_gram227_right := by decide +kernel

private def box12112_12_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram227_left.bind (run row12112Orientation.signs 32 0xb194b983b873b372b172b962713272b1b2719271b321b1a5a1949183b563b263b372b1729362b263b37271327283b263b387728592717521b8607283805286328132))).map Grid.toRows)
private def box12112_12_gram228_run0 : Option (Grid 12) := box12112_12_gram228_run0Rows.map Grid.ofRows
private theorem box12112_12_gram228_run0_eq : (box12112_12_gram227_left.bind (run row12112Orientation.signs 32 0xb194b983b873b372b172b962713272b1b2719271b321b1a5a1949183b563b263b372b1729362b263b37271327283b263b387728592717521b8607283805286328132)) = box12112_12_gram228_run0 := by decide +kernel

private def box12112_12_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram228_run0.bind (run row12112Orientation.signs 1 0xb194))).map Grid.toRows)
private def box12112_12_gram228_run32 : Option (Grid 12) := box12112_12_gram228_run32Rows.map Grid.ofRows
private theorem box12112_12_gram228_run32_eq : (box12112_12_gram228_run0.bind (run row12112Orientation.signs 1 0xb194)) = box12112_12_gram228_run32 := by decide +kernel

private theorem box12112_12_gram228_run : box12112_12_gram227_left.bind (run row12112Orientation.signs 33 0xb194b983b873b372b172b962713272b1b2719271b321b1a5a1949183b563b263b372b1729362b263b37271327283b263b387728592717521b8607283805286328132) = box12112_12_gram228_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb194b983b873b372b172b962713272b1b2719271b321b1a5a1949183b563b263b372b1729362b263b37271327283b263b387728592717521b8607283805286328132 box12112_12_gram228_run0_eq (box12112_12_gram228_run32_eq)

def box12112_12_gram228 : Tree 12 := .close 33 0xb194b983b873b372b172b962713272b1b2719271b321b1a5a1949183b563b263b372b1729362b263b37271327283b263b387728592717521b8607283805286328132
private theorem box12112_12_gram228_checked : box12112_12_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram227_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram228_run (by decide +kernel)

private def box12112_12_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram227_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b3727132b276a194768372839182518286328132))).map Grid.toRows)
private def box12112_12_gram229_run0 : Option (Grid 12) := box12112_12_gram229_run0Rows.map Grid.ofRows
private theorem box12112_12_gram229_run0_eq : (box12112_12_gram227_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b3727132b276a194768372839182518286328132)) = box12112_12_gram229_run0 := by decide +kernel

private theorem box12112_12_gram229_run : box12112_12_gram227_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b3727132b276a194768372839182518286328132) = box12112_12_gram229_run0 :=
  box12112_12_gram229_run0_eq

def box12112_12_gram229 : Tree 12 := .close 14 0x21b7b1a5b563b263b3727132b276a194768372839182518286328132
private theorem box12112_12_gram229_checked : box12112_12_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram227_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram229_run (by decide +kernel)

def box12112_12_gram227 : Tree 12 := .split 4 0x7285b06365326032 2 8 (-124759481587752) box12112_12_gram228 box12112_12_gram229
private theorem box12112_12_gram227_checked : box12112_12_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram226_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram227_run box12112_12_gram227_left_eq box12112_12_gram227_right_eq box12112_12_gram228_checked box12112_12_gram229_checked

private def box12112_12_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram226_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_12_gram230_run0 : Option (Grid 12) := box12112_12_gram230_run0Rows.map Grid.ofRows
private theorem box12112_12_gram230_run0_eq : (box12112_12_gram226_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_12_gram230_run0 := by decide +kernel

private theorem box12112_12_gram230_run : box12112_12_gram226_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_12_gram230_run0 :=
  box12112_12_gram230_run0_eq

private def box12112_12_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram230_run0 0 0 2 8 (-124759481587752) false).map Grid.toRows)
private def box12112_12_gram230_left : Option (Grid 12) := box12112_12_gram230_leftRows.map Grid.ofRows
private theorem box12112_12_gram230_left_eq : splitChild? row12112Orientation.signs box12112_12_gram230_run0 0 0 2 8 (-124759481587752) false = box12112_12_gram230_left := by decide +kernel

private def box12112_12_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram230_run0 0 0 2 8 (-124759481587752) true).map Grid.toRows)
private def box12112_12_gram230_right : Option (Grid 12) := box12112_12_gram230_rightRows.map Grid.ofRows
private theorem box12112_12_gram230_right_eq : splitChild? row12112Orientation.signs box12112_12_gram230_run0 0 0 2 8 (-124759481587752) true = box12112_12_gram230_right := by decide +kernel

private def box12112_12_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram230_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a1949183b563b263b3729362b263b372713292717283b2637285752172838132))).map Grid.toRows)
private def box12112_12_gram231_run0 : Option (Grid 12) := box12112_12_gram231_run0Rows.map Grid.ofRows
private theorem box12112_12_gram231_run0_eq : (box12112_12_gram230_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a1949183b563b263b3729362b263b372713292717283b2637285752172838132)) = box12112_12_gram231_run0 := by decide +kernel

private theorem box12112_12_gram231_run : box12112_12_gram230_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a1949183b563b263b3729362b263b372713292717283b2637285752172838132) = box12112_12_gram231_run0 :=
  box12112_12_gram231_run0_eq

def box12112_12_gram231 : Tree 12 := .close 18 0x21b7b1a5a1949183b563b263b3729362b263b372713292717283b2637285752172838132
private theorem box12112_12_gram231_checked : box12112_12_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram230_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram231_run (by decide +kernel)

private def box12112_12_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram230_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372b276a1947683728371839182518286328132))).map Grid.toRows)
private def box12112_12_gram232_run0 : Option (Grid 12) := box12112_12_gram232_run0Rows.map Grid.ofRows
private theorem box12112_12_gram232_run0_eq : (box12112_12_gram230_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372b276a1947683728371839182518286328132)) = box12112_12_gram232_run0 := by decide +kernel

private theorem box12112_12_gram232_run : box12112_12_gram230_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372b276a1947683728371839182518286328132) = box12112_12_gram232_run0 :=
  box12112_12_gram232_run0_eq

def box12112_12_gram232 : Tree 12 := .close 14 0x21b7b1a5b563b263b372b276a1947683728371839182518286328132
private theorem box12112_12_gram232_checked : box12112_12_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram230_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram232_run (by decide +kernel)

def box12112_12_gram230 : Tree 12 := .split 1 0x7285 2 8 (-124759481587752) box12112_12_gram231 box12112_12_gram232
private theorem box12112_12_gram230_checked : box12112_12_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram226_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram230_run box12112_12_gram230_left_eq box12112_12_gram230_right_eq box12112_12_gram231_checked box12112_12_gram232_checked

def box12112_12_gram226 : Tree 12 := .split 10 0x75217285b1658652815265326132513250322130 3 6 (2293395587369) box12112_12_gram227 box12112_12_gram230
private theorem box12112_12_gram226_checked : box12112_12_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram225_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram226_run box12112_12_gram226_left_eq box12112_12_gram226_right_eq box12112_12_gram227_checked box12112_12_gram230_checked

private def box12112_12_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram225_right.bind (run row12112Orientation.signs 12 0x927176837283718372638652815286326532813251322130))).map Grid.toRows)
private def box12112_12_gram233_run0 : Option (Grid 12) := box12112_12_gram233_run0Rows.map Grid.ofRows
private theorem box12112_12_gram233_run0_eq : (box12112_12_gram225_right.bind (run row12112Orientation.signs 12 0x927176837283718372638652815286326532813251322130)) = box12112_12_gram233_run0 := by decide +kernel

private theorem box12112_12_gram233_run : box12112_12_gram225_right.bind (run row12112Orientation.signs 12 0x927176837283718372638652815286326532813251322130) = box12112_12_gram233_run0 :=
  box12112_12_gram233_run0_eq

private def box12112_12_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram233_run0 0 0 3 6 (2293395587369) false).map Grid.toRows)
private def box12112_12_gram233_left : Option (Grid 12) := box12112_12_gram233_leftRows.map Grid.ofRows
private theorem box12112_12_gram233_left_eq : splitChild? row12112Orientation.signs box12112_12_gram233_run0 0 0 3 6 (2293395587369) false = box12112_12_gram233_left := by decide +kernel

private def box12112_12_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram233_run0 0 0 3 6 (2293395587369) true).map Grid.toRows)
private def box12112_12_gram233_right : Option (Grid 12) := box12112_12_gram233_rightRows.map Grid.ofRows
private theorem box12112_12_gram233_right_eq : splitChild? row12112Orientation.signs box12112_12_gram233_run0 0 0 3 6 (2293395587369) true = box12112_12_gram233_right := by decide +kernel

private def box12112_12_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram233_left.bind (run row12112Orientation.signs 32 0x873171b681969186b1a56194768391837183b56381636582b372b17293625132869064805386b2637263806365829052503284919071869095869286b3767683918371838163806395629362906292719071869092867183816380639071869070639071a1947683918370639362b162906286327632653261326032))).map Grid.toRows)
private def box12112_12_gram234_run0 : Option (Grid 12) := box12112_12_gram234_run0Rows.map Grid.ofRows
private theorem box12112_12_gram234_run0_eq : (box12112_12_gram233_left.bind (run row12112Orientation.signs 32 0x873171b681969186b1a56194768391837183b56381636582b372b17293625132869064805386b2637263806365829052503284919071869095869286b3767683918371838163806395629362906292719071869092867183816380639071869070639071a1947683918370639362b162906286327632653261326032)) = box12112_12_gram234_run0 := by decide +kernel

private def box12112_12_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram234_run0.bind (run row12112Orientation.signs 30 0x873171b681969186b1a56194768391837183b56381636582b372b17293625132869064805386b2637263806365829052503284919071869095869286))).map Grid.toRows)
private def box12112_12_gram234_run32 : Option (Grid 12) := box12112_12_gram234_run32Rows.map Grid.ofRows
private theorem box12112_12_gram234_run32_eq : (box12112_12_gram234_run0.bind (run row12112Orientation.signs 30 0x873171b681969186b1a56194768391837183b56381636582b372b17293625132869064805386b2637263806365829052503284919071869095869286)) = box12112_12_gram234_run32 := by decide +kernel

private theorem box12112_12_gram234_run : box12112_12_gram233_left.bind (run row12112Orientation.signs 62 0x873171b681969186b1a56194768391837183b56381636582b372b17293625132869064805386b2637263806365829052503284919071869095869286b3767683918371838163806395629362906292719071869092867183816380639071869070639071a1947683918370639362b162906286327632653261326032) = box12112_12_gram234_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x873171b681969186b1a56194768391837183b56381636582b372b17293625132869064805386b2637263806365829052503284919071869095869286b3767683918371838163806395629362906292719071869092867183816380639071869070639071a1947683918370639362b162906286327632653261326032 box12112_12_gram234_run0_eq (box12112_12_gram234_run32_eq)

def box12112_12_gram234 : Tree 12 := .close 62 0x873171b681969186b1a56194768391837183b56381636582b372b17293625132869064805386b2637263806365829052503284919071869095869286b3767683918371838163806395629362906292719071869092867183816380639071869070639071a1947683918370639362b162906286327632653261326032
private theorem box12112_12_gram234_checked : box12112_12_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram233_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram234_run (by decide +kernel)

private def box12112_12_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram233_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5b563b2637263b372b1727132a19476839183b2637263b3729362927186907683b26372638063b37271329071869076837183b26372638163806390718690b37676837183816380639071869071838163806390718690918370639362927190717683918370639362b1629062653261326032))).map Grid.toRows)
private def box12112_12_gram235_run0 : Option (Grid 12) := box12112_12_gram235_run0Rows.map Grid.ofRows
private theorem box12112_12_gram235_run0_eq : (box12112_12_gram233_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5b563b2637263b372b1727132a19476839183b2637263b3729362927186907683b26372638063b37271329071869076837183b26372638163806390718690b37676837183816380639071869071838163806390718690918370639362927190717683918370639362b1629062653261326032)) = box12112_12_gram235_run0 := by decide +kernel

private def box12112_12_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram235_run0.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5b563b2637263b372b1727132a19476839183b2637263b3729362927186907683b26372638063b37271329071869076837183))).map Grid.toRows)
private def box12112_12_gram235_run32 : Option (Grid 12) := box12112_12_gram235_run32Rows.map Grid.ofRows
private theorem box12112_12_gram235_run32_eq : (box12112_12_gram235_run0.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5b563b2637263b372b1727132a19476839183b2637263b3729362927186907683b26372638063b37271329071869076837183)) = box12112_12_gram235_run32 := by decide +kernel

private def box12112_12_gram235_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram235_run32.bind (run row12112Orientation.signs 9 0xa1b2b1a2a152a2b1a25151bab1a5b563b263))).map Grid.toRows)
private def box12112_12_gram235_run64 : Option (Grid 12) := box12112_12_gram235_run64Rows.map Grid.ofRows
private theorem box12112_12_gram235_run64_eq : (box12112_12_gram235_run32.bind (run row12112Orientation.signs 9 0xa1b2b1a2a152a2b1a25151bab1a5b563b263)) = box12112_12_gram235_run64 := by decide +kernel

private theorem box12112_12_gram235_run : box12112_12_gram233_right.bind (run row12112Orientation.signs 73 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5b563b2637263b372b1727132a19476839183b2637263b3729362927186907683b26372638063b37271329071869076837183b26372638163806390718690b37676837183816380639071869071838163806390718690918370639362927190717683918370639362b1629062653261326032) = box12112_12_gram235_run64 :=
  run_from_eq row12112Orientation.signs 32 41 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5b563b2637263b372b1727132a19476839183b2637263b3729362927186907683b26372638063b37271329071869076837183b26372638163806390718690b37676837183816380639071869071838163806390718690918370639362927190717683918370639362b1629062653261326032 box12112_12_gram235_run0_eq (run_from_eq row12112Orientation.signs 32 9 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5b563b2637263b372b1727132a19476839183b2637263b3729362927186907683b26372638063b37271329071869076837183 box12112_12_gram235_run32_eq (box12112_12_gram235_run64_eq))

def box12112_12_gram235 : Tree 12 := .close 73 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5b563b2637263b372b1727132a19476839183b2637263b3729362927186907683b26372638063b37271329071869076837183b26372638163806390718690b37676837183816380639071869071838163806390718690918370639362927190717683918370639362b1629062653261326032
private theorem box12112_12_gram235_checked : box12112_12_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram233_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram235_run (by decide +kernel)

def box12112_12_gram233 : Tree 12 := .split 12 0x927176837283718372638652815286326532813251322130 3 6 (2293395587369) box12112_12_gram234 box12112_12_gram235
private theorem box12112_12_gram233_checked : box12112_12_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram225_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram233_run box12112_12_gram233_left_eq box12112_12_gram233_right_eq box12112_12_gram234_checked box12112_12_gram235_checked

def box12112_12_gram225 : Tree 12 := .split 0 0x0 2 3 (63264826445424) box12112_12_gram226 box12112_12_gram233
private theorem box12112_12_gram225_checked : box12112_12_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram221_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram225_run box12112_12_gram225_left_eq box12112_12_gram225_right_eq box12112_12_gram226_checked box12112_12_gram233_checked

def box12112_12_gram221 : Tree 12 := .split 1 0x8673 2 8 (-136392300865727) box12112_12_gram222 box12112_12_gram225
private theorem box12112_12_gram221_checked : box12112_12_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram205_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram221_run box12112_12_gram221_left_eq box12112_12_gram221_right_eq box12112_12_gram222_checked box12112_12_gram225_checked

def box12112_12_gram205 : Tree 12 := .split 8 0x51329271512072835063653260322130 3 6 (-9700476232996) box12112_12_gram206 box12112_12_gram221
theorem box12112_12_gram205_checked : box12112_12_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram163_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram205_run box12112_12_gram205_left_eq box12112_12_gram205_right_eq box12112_12_gram206_checked box12112_12_gram221_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
