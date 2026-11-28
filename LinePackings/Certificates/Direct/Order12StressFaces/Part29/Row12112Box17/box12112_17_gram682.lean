module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_17_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram640_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_17_gram682_run0 : Option (Grid 12) := box12112_17_gram682_run0Rows.map Grid.ofRows
private theorem box12112_17_gram682_run0_eq : (box12112_17_gram640_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_17_gram682_run0 := by decide +kernel

private theorem box12112_17_gram682_run : box12112_17_gram640_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_17_gram682_run0 :=
  box12112_17_gram682_run0_eq

private def box12112_17_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram682_run0 0 0 2 8 (-68858685215995) false).map Grid.toRows)
private def box12112_17_gram682_left : Option (Grid 12) := box12112_17_gram682_leftRows.map Grid.ofRows
private theorem box12112_17_gram682_left_eq : splitChild? row12112Orientation.signs box12112_17_gram682_run0 0 0 2 8 (-68858685215995) false = box12112_17_gram682_left := by decide +kernel

private def box12112_17_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram682_run0 0 0 2 8 (-68858685215995) true).map Grid.toRows)
private def box12112_17_gram682_right : Option (Grid 12) := box12112_17_gram682_rightRows.map Grid.ofRows
private theorem box12112_17_gram682_right_eq : splitChild? row12112Orientation.signs box12112_17_gram682_run0 0 0 2 8 (-68858685215995) true = box12112_17_gram682_right := by decide +kernel

private def box12112_17_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram682_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_17_gram683_run0 : Option (Grid 12) := box12112_17_gram683_run0Rows.map Grid.ofRows
private theorem box12112_17_gram683_run0_eq : (box12112_17_gram682_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_17_gram683_run0 := by decide +kernel

private theorem box12112_17_gram683_run : box12112_17_gram682_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_17_gram683_run0 :=
  box12112_17_gram683_run0_eq

private def box12112_17_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram683_run0 0 0 2 3 (55229946933649) false).map Grid.toRows)
private def box12112_17_gram683_left : Option (Grid 12) := box12112_17_gram683_leftRows.map Grid.ofRows
private theorem box12112_17_gram683_left_eq : splitChild? row12112Orientation.signs box12112_17_gram683_run0 0 0 2 3 (55229946933649) false = box12112_17_gram683_left := by decide +kernel

private def box12112_17_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram683_run0 0 0 2 3 (55229946933649) true).map Grid.toRows)
private def box12112_17_gram683_right : Option (Grid 12) := box12112_17_gram683_rightRows.map Grid.ofRows
private theorem box12112_17_gram683_right_eq : splitChild? row12112Orientation.signs box12112_17_gram683_run0 0 0 2 3 (55229946933649) true = box12112_17_gram683_right := by decide +kernel

private def box12112_17_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram683_left.bind (run row12112Orientation.signs 22 0x1083816361828132817070837032728372857563806276838632826586328265865286326532613260322130))).map Grid.toRows)
private def box12112_17_gram684_run0 : Option (Grid 12) := box12112_17_gram684_run0Rows.map Grid.ofRows
private theorem box12112_17_gram684_run0_eq : (box12112_17_gram683_left.bind (run row12112Orientation.signs 22 0x1083816361828132817070837032728372857563806276838632826586328265865286326532613260322130)) = box12112_17_gram684_run0 := by decide +kernel

private theorem box12112_17_gram684_run : box12112_17_gram683_left.bind (run row12112Orientation.signs 22 0x1083816361828132817070837032728372857563806276838632826586328265865286326532613260322130) = box12112_17_gram684_run0 :=
  box12112_17_gram684_run0_eq

def box12112_17_gram684 : Tree 12 := .close 22 0x1083816361828132817070837032728372857563806276838632826586328265865286326532613260322130
private theorem box12112_17_gram684_checked : box12112_17_gram684.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram683_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram684_run (by decide +kernel)

private def box12112_17_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram683_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_17_gram685_run0 : Option (Grid 12) := box12112_17_gram685_run0Rows.map Grid.ofRows
private theorem box12112_17_gram685_run0_eq : (box12112_17_gram683_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_17_gram685_run0 := by decide +kernel

private theorem box12112_17_gram685_run : box12112_17_gram683_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_17_gram685_run0 :=
  box12112_17_gram685_run0_eq

private def box12112_17_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram685_run0 0 0 3 6 (87880863369495) false).map Grid.toRows)
private def box12112_17_gram685_left : Option (Grid 12) := box12112_17_gram685_leftRows.map Grid.ofRows
private theorem box12112_17_gram685_left_eq : splitChild? row12112Orientation.signs box12112_17_gram685_run0 0 0 3 6 (87880863369495) false = box12112_17_gram685_left := by decide +kernel

private def box12112_17_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram685_run0 0 0 3 6 (87880863369495) true).map Grid.toRows)
private def box12112_17_gram685_right : Option (Grid 12) := box12112_17_gram685_rightRows.map Grid.ofRows
private theorem box12112_17_gram685_right_eq : splitChild? row12112Orientation.signs box12112_17_gram685_run0 0 0 3 6 (87880863369495) true = box12112_17_gram685_right := by decide +kernel

private def box12112_17_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram685_left.bind (run row12112Orientation.signs 5 0x51207683506365326032))).map Grid.toRows)
private def box12112_17_gram686_run0 : Option (Grid 12) := box12112_17_gram686_run0Rows.map Grid.ofRows
private theorem box12112_17_gram686_run0_eq : (box12112_17_gram685_left.bind (run row12112Orientation.signs 5 0x51207683506365326032)) = box12112_17_gram686_run0 := by decide +kernel

private theorem box12112_17_gram686_run : box12112_17_gram685_left.bind (run row12112Orientation.signs 5 0x51207683506365326032) = box12112_17_gram686_run0 :=
  box12112_17_gram686_run0_eq

private def box12112_17_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram686_run0 0 0 2 8 (-91901038730147) false).map Grid.toRows)
private def box12112_17_gram686_left : Option (Grid 12) := box12112_17_gram686_leftRows.map Grid.ofRows
private theorem box12112_17_gram686_left_eq : splitChild? row12112Orientation.signs box12112_17_gram686_run0 0 0 2 8 (-91901038730147) false = box12112_17_gram686_left := by decide +kernel

private def box12112_17_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram686_run0 0 0 2 8 (-91901038730147) true).map Grid.toRows)
private def box12112_17_gram686_right : Option (Grid 12) := box12112_17_gram686_rightRows.map Grid.ofRows
private theorem box12112_17_gram686_right_eq : splitChild? row12112Orientation.signs box12112_17_gram686_run0 0 0 2 8 (-91901038730147) true = box12112_17_gram686_right := by decide +kernel

private theorem box12112_17_gram687_run : box12112_17_gram686_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram686_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram686_left

private def box12112_17_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram686_left 0 0 2 3 (71457931306628) false).map Grid.toRows)
private def box12112_17_gram687_left : Option (Grid 12) := box12112_17_gram687_leftRows.map Grid.ofRows
private theorem box12112_17_gram687_left_eq : splitChild? row12112Orientation.signs box12112_17_gram686_left 0 0 2 3 (71457931306628) false = box12112_17_gram687_left := by decide +kernel

private def box12112_17_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram686_left 0 0 2 3 (71457931306628) true).map Grid.toRows)
private def box12112_17_gram687_right : Option (Grid 12) := box12112_17_gram687_rightRows.map Grid.ofRows
private theorem box12112_17_gram687_right_eq : splitChild? row12112Orientation.signs box12112_17_gram686_left 0 0 2 3 (71457931306628) true = box12112_17_gram687_right := by decide +kernel

private def box12112_17_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram687_left.bind (run row12112Orientation.signs 6 0x865286326532638286526532))).map Grid.toRows)
private def box12112_17_gram688_run0 : Option (Grid 12) := box12112_17_gram688_run0Rows.map Grid.ofRows
private theorem box12112_17_gram688_run0_eq : (box12112_17_gram687_left.bind (run row12112Orientation.signs 6 0x865286326532638286526532)) = box12112_17_gram688_run0 := by decide +kernel

private theorem box12112_17_gram688_run : box12112_17_gram687_left.bind (run row12112Orientation.signs 6 0x865286326532638286526532) = box12112_17_gram688_run0 :=
  box12112_17_gram688_run0_eq

def box12112_17_gram688 : Tree 12 := .close 6 0x865286326532638286526532
private theorem box12112_17_gram688_checked : box12112_17_gram688.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram687_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram688_run (by decide +kernel)

private def box12112_17_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram687_right.bind (run row12112Orientation.signs 8 0x9271b160728575637263b06361322130))).map Grid.toRows)
private def box12112_17_gram689_run0 : Option (Grid 12) := box12112_17_gram689_run0Rows.map Grid.ofRows
private theorem box12112_17_gram689_run0_eq : (box12112_17_gram687_right.bind (run row12112Orientation.signs 8 0x9271b160728575637263b06361322130)) = box12112_17_gram689_run0 := by decide +kernel

private theorem box12112_17_gram689_run : box12112_17_gram687_right.bind (run row12112Orientation.signs 8 0x9271b160728575637263b06361322130) = box12112_17_gram689_run0 :=
  box12112_17_gram689_run0_eq

private def box12112_17_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram689_run0 0 0 3 6 (75957669076354) false).map Grid.toRows)
private def box12112_17_gram689_left : Option (Grid 12) := box12112_17_gram689_leftRows.map Grid.ofRows
private theorem box12112_17_gram689_left_eq : splitChild? row12112Orientation.signs box12112_17_gram689_run0 0 0 3 6 (75957669076354) false = box12112_17_gram689_left := by decide +kernel

private def box12112_17_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram689_run0 0 0 3 6 (75957669076354) true).map Grid.toRows)
private def box12112_17_gram689_right : Option (Grid 12) := box12112_17_gram689_rightRows.map Grid.ofRows
private theorem box12112_17_gram689_right_eq : splitChild? row12112Orientation.signs box12112_17_gram689_run0 0 0 3 6 (75957669076354) true = box12112_17_gram689_right := by decide +kernel

private def box12112_17_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram689_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b3724391421093629271403172857563726343917683b2639362916265326132))).map Grid.toRows)
private def box12112_17_gram690_run0 : Option (Grid 12) := box12112_17_gram690_run0Rows.map Grid.ofRows
private theorem box12112_17_gram690_run0_eq : (box12112_17_gram689_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b3724391421093629271403172857563726343917683b2639362916265326132)) = box12112_17_gram690_run0 := by decide +kernel

private theorem box12112_17_gram690_run : box12112_17_gram689_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b3724391421093629271403172857563726343917683b2639362916265326132) = box12112_17_gram690_run0 :=
  box12112_17_gram690_run0_eq

private def box12112_17_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram690_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram690_left : Option (Grid 12) := box12112_17_gram690_leftRows.map Grid.ofRows
private theorem box12112_17_gram690_left_eq : splitChild? row12112Orientation.signs box12112_17_gram690_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram690_left := by decide +kernel

private def box12112_17_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram690_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram690_right : Option (Grid 12) := box12112_17_gram690_rightRows.map Grid.ofRows
private theorem box12112_17_gram690_right_eq : splitChild? row12112Orientation.signs box12112_17_gram690_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram690_right := by decide +kernel

private def box12112_17_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram690_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b263b3727285))).map Grid.toRows)
private def box12112_17_gram691_run0 : Option (Grid 12) := box12112_17_gram691_run0Rows.map Grid.ofRows
private theorem box12112_17_gram691_run0_eq : (box12112_17_gram690_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b263b3727285)) = box12112_17_gram691_run0 := by decide +kernel

private theorem box12112_17_gram691_run : box12112_17_gram690_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b263b3727285) = box12112_17_gram691_run0 :=
  box12112_17_gram691_run0_eq

private def box12112_17_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram691_run0 0 0 2 3 (79571923493118) false).map Grid.toRows)
private def box12112_17_gram691_left : Option (Grid 12) := box12112_17_gram691_leftRows.map Grid.ofRows
private theorem box12112_17_gram691_left_eq : splitChild? row12112Orientation.signs box12112_17_gram691_run0 0 0 2 3 (79571923493118) false = box12112_17_gram691_left := by decide +kernel

private def box12112_17_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram691_run0 0 0 2 3 (79571923493118) true).map Grid.toRows)
private def box12112_17_gram691_right : Option (Grid 12) := box12112_17_gram691_rightRows.map Grid.ofRows
private theorem box12112_17_gram691_right_eq : splitChild? row12112Orientation.signs box12112_17_gram691_run0 0 0 2 3 (79571923493118) true = box12112_17_gram691_right := by decide +kernel

private def box12112_17_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram691_left.bind (run row12112Orientation.signs 24 0xb172b142b432713242b14351425154ba51bab1a5a1947283b563b2635382b372b17291626532b4327132513243212130))).map Grid.toRows)
private def box12112_17_gram692_run0 : Option (Grid 12) := box12112_17_gram692_run0Rows.map Grid.ofRows
private theorem box12112_17_gram692_run0_eq : (box12112_17_gram691_left.bind (run row12112Orientation.signs 24 0xb172b142b432713242b14351425154ba51bab1a5a1947283b563b2635382b372b17291626532b4327132513243212130)) = box12112_17_gram692_run0 := by decide +kernel

private theorem box12112_17_gram692_run : box12112_17_gram691_left.bind (run row12112Orientation.signs 24 0xb172b142b432713242b14351425154ba51bab1a5a1947283b563b2635382b372b17291626532b4327132513243212130) = box12112_17_gram692_run0 :=
  box12112_17_gram692_run0_eq

def box12112_17_gram692 : Tree 12 := .close 24 0xb172b142b432713242b14351425154ba51bab1a5a1947283b563b2635382b372b17291626532b4327132513243212130
private theorem box12112_17_gram692_checked : box12112_17_gram692.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram691_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram692_run (by decide +kernel)

private def box12112_17_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram691_right.bind (run row12112Orientation.signs 14 0xb241b4214296b1a4a194b172b4324321643042106032403143212130))).map Grid.toRows)
private def box12112_17_gram693_run0 : Option (Grid 12) := box12112_17_gram693_run0Rows.map Grid.ofRows
private theorem box12112_17_gram693_run0_eq : (box12112_17_gram691_right.bind (run row12112Orientation.signs 14 0xb241b4214296b1a4a194b172b4324321643042106032403143212130)) = box12112_17_gram693_run0 := by decide +kernel

private theorem box12112_17_gram693_run : box12112_17_gram691_right.bind (run row12112Orientation.signs 14 0xb241b4214296b1a4a194b172b4324321643042106032403143212130) = box12112_17_gram693_run0 :=
  box12112_17_gram693_run0_eq

def box12112_17_gram693 : Tree 12 := .close 14 0xb241b4214296b1a4a194b172b4324321643042106032403143212130
private theorem box12112_17_gram693_checked : box12112_17_gram693.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram691_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram693_run (by decide +kernel)

def box12112_17_gram691 : Tree 12 := .split 9 0xb263b372b263b372b263b372b263b3727285 2 3 (79571923493118) box12112_17_gram692 box12112_17_gram693
private theorem box12112_17_gram691_checked : box12112_17_gram691.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram690_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram691_run box12112_17_gram691_left_eq box12112_17_gram691_right_eq box12112_17_gram692_checked box12112_17_gram693_checked

private def box12112_17_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram690_right.bind (run row12112Orientation.signs 23 0xb194b983b963b863b453b372b1729362863271324321549642857283b563b26372639582658263825382b3728652))).map Grid.toRows)
private def box12112_17_gram694_run0 : Option (Grid 12) := box12112_17_gram694_run0Rows.map Grid.ofRows
private theorem box12112_17_gram694_run0_eq : (box12112_17_gram690_right.bind (run row12112Orientation.signs 23 0xb194b983b963b863b453b372b1729362863271324321549642857283b563b26372639582658263825382b3728652)) = box12112_17_gram694_run0 := by decide +kernel

private theorem box12112_17_gram694_run : box12112_17_gram690_right.bind (run row12112Orientation.signs 23 0xb194b983b963b863b453b372b1729362863271324321549642857283b563b26372639582658263825382b3728652) = box12112_17_gram694_run0 :=
  box12112_17_gram694_run0_eq

def box12112_17_gram694 : Tree 12 := .close 23 0xb194b983b963b863b453b372b1729362863271324321549642857283b563b26372639582658263825382b3728652
private theorem box12112_17_gram694_checked : box12112_17_gram694.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram690_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram694_run (by decide +kernel)

def box12112_17_gram690 : Tree 12 := .split 21 0xb263b372b263b372b263b3724391421093629271403172857563726343917683b2639362916265326132 2 8 (-103422215487223) box12112_17_gram691 box12112_17_gram694
private theorem box12112_17_gram690_checked : box12112_17_gram690.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram689_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram690_run box12112_17_gram690_left_eq box12112_17_gram690_right_eq box12112_17_gram691_checked box12112_17_gram694_checked

private def box12112_17_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram689_right.bind (run row12112Orientation.signs 32 0xb241b421423042636453b4324321421054ba4296b172b4324031432164304210b563b263b372403143214210b263b3724391403172857563b26372639362439192717683726393629162653261326032))).map Grid.toRows)
private def box12112_17_gram695_run0 : Option (Grid 12) := box12112_17_gram695_run0Rows.map Grid.ofRows
private theorem box12112_17_gram695_run0_eq : (box12112_17_gram689_right.bind (run row12112Orientation.signs 32 0xb241b421423042636453b4324321421054ba4296b172b4324031432164304210b563b263b372403143214210b263b3724391403172857563b26372639362439192717683726393629162653261326032)) = box12112_17_gram695_run0 := by decide +kernel

private def box12112_17_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram695_run0.bind (run row12112Orientation.signs 8 0xb241b421423042636453b43243214210))).map Grid.toRows)
private def box12112_17_gram695_run32 : Option (Grid 12) := box12112_17_gram695_run32Rows.map Grid.ofRows
private theorem box12112_17_gram695_run32_eq : (box12112_17_gram695_run0.bind (run row12112Orientation.signs 8 0xb241b421423042636453b43243214210)) = box12112_17_gram695_run32 := by decide +kernel

private theorem box12112_17_gram695_run : box12112_17_gram689_right.bind (run row12112Orientation.signs 40 0xb241b421423042636453b4324321421054ba4296b172b4324031432164304210b563b263b372403143214210b263b3724391403172857563b26372639362439192717683726393629162653261326032) = box12112_17_gram695_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb241b421423042636453b4324321421054ba4296b172b4324031432164304210b563b263b372403143214210b263b3724391403172857563b26372639362439192717683726393629162653261326032 box12112_17_gram695_run0_eq (box12112_17_gram695_run32_eq)

def box12112_17_gram695 : Tree 12 := .close 40 0xb241b421423042636453b4324321421054ba4296b172b4324031432164304210b563b263b372403143214210b263b3724391403172857563b26372639362439192717683726393629162653261326032
private theorem box12112_17_gram695_checked : box12112_17_gram695.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram689_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram695_run (by decide +kernel)

def box12112_17_gram689 : Tree 12 := .split 8 0x9271b160728575637263b06361322130 3 6 (75957669076354) box12112_17_gram690 box12112_17_gram695
private theorem box12112_17_gram689_checked : box12112_17_gram689.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram687_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram689_run box12112_17_gram689_left_eq box12112_17_gram689_right_eq box12112_17_gram690_checked box12112_17_gram695_checked

def box12112_17_gram687 : Tree 12 := .split 0 0x0 2 3 (71457931306628) box12112_17_gram688 box12112_17_gram689
private theorem box12112_17_gram687_checked : box12112_17_gram687.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram686_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram687_run box12112_17_gram687_left_eq box12112_17_gram687_right_eq box12112_17_gram688_checked box12112_17_gram689_checked

private def box12112_17_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram686_right.bind (run row12112Orientation.signs 5 0x20636382608286528632))).map Grid.toRows)
private def box12112_17_gram696_run0 : Option (Grid 12) := box12112_17_gram696_run0Rows.map Grid.ofRows
private theorem box12112_17_gram696_run0_eq : (box12112_17_gram686_right.bind (run row12112Orientation.signs 5 0x20636382608286528632)) = box12112_17_gram696_run0 := by decide +kernel

private theorem box12112_17_gram696_run : box12112_17_gram686_right.bind (run row12112Orientation.signs 5 0x20636382608286528632) = box12112_17_gram696_run0 :=
  box12112_17_gram696_run0_eq

def box12112_17_gram696 : Tree 12 := .close 5 0x20636382608286528632
private theorem box12112_17_gram696_checked : box12112_17_gram696.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram686_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram696_run (by decide +kernel)

def box12112_17_gram686 : Tree 12 := .split 5 0x51207683506365326032 2 8 (-91901038730147) box12112_17_gram687 box12112_17_gram696
private theorem box12112_17_gram686_checked : box12112_17_gram686.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram685_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram686_run box12112_17_gram686_left_eq box12112_17_gram686_right_eq box12112_17_gram687_checked box12112_17_gram696_checked

private def box12112_17_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram685_right.bind (run row12112Orientation.signs 10 0xb120512076837263b06350638652653261326032))).map Grid.toRows)
private def box12112_17_gram697_run0 : Option (Grid 12) := box12112_17_gram697_run0Rows.map Grid.ofRows
private theorem box12112_17_gram697_run0_eq : (box12112_17_gram685_right.bind (run row12112Orientation.signs 10 0xb120512076837263b06350638652653261326032)) = box12112_17_gram697_run0 := by decide +kernel

private theorem box12112_17_gram697_run : box12112_17_gram685_right.bind (run row12112Orientation.signs 10 0xb120512076837263b06350638652653261326032) = box12112_17_gram697_run0 :=
  box12112_17_gram697_run0_eq

private def box12112_17_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram697_run0 0 0 2 8 (-91901038730147) false).map Grid.toRows)
private def box12112_17_gram697_left : Option (Grid 12) := box12112_17_gram697_leftRows.map Grid.ofRows
private theorem box12112_17_gram697_left_eq : splitChild? row12112Orientation.signs box12112_17_gram697_run0 0 0 2 8 (-91901038730147) false = box12112_17_gram697_left := by decide +kernel

private def box12112_17_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram697_run0 0 0 2 8 (-91901038730147) true).map Grid.toRows)
private def box12112_17_gram697_right : Option (Grid 12) := box12112_17_gram697_rightRows.map Grid.ofRows
private theorem box12112_17_gram697_right_eq : splitChild? row12112Orientation.signs box12112_17_gram697_run0 0 0 2 8 (-91901038730147) true = box12112_17_gram697_right := by decide +kernel

private theorem box12112_17_gram698_run : box12112_17_gram697_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram697_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram697_left

private def box12112_17_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram697_left 0 0 2 3 (71457931306628) false).map Grid.toRows)
private def box12112_17_gram698_left : Option (Grid 12) := box12112_17_gram698_leftRows.map Grid.ofRows
private theorem box12112_17_gram698_left_eq : splitChild? row12112Orientation.signs box12112_17_gram697_left 0 0 2 3 (71457931306628) false = box12112_17_gram698_left := by decide +kernel

private def box12112_17_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram697_left 0 0 2 3 (71457931306628) true).map Grid.toRows)
private def box12112_17_gram698_right : Option (Grid 12) := box12112_17_gram698_rightRows.map Grid.ofRows
private theorem box12112_17_gram698_right_eq : splitChild? row12112Orientation.signs box12112_17_gram697_left 0 0 2 3 (71457931306628) true = box12112_17_gram698_right := by decide +kernel

private def box12112_17_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram698_left.bind (run row12112Orientation.signs 8 0x10838162806281528632513260322130))).map Grid.toRows)
private def box12112_17_gram699_run0 : Option (Grid 12) := box12112_17_gram699_run0Rows.map Grid.ofRows
private theorem box12112_17_gram699_run0_eq : (box12112_17_gram698_left.bind (run row12112Orientation.signs 8 0x10838162806281528632513260322130)) = box12112_17_gram699_run0 := by decide +kernel

private theorem box12112_17_gram699_run : box12112_17_gram698_left.bind (run row12112Orientation.signs 8 0x10838162806281528632513260322130) = box12112_17_gram699_run0 :=
  box12112_17_gram699_run0_eq

def box12112_17_gram699 : Tree 12 := .close 8 0x10838162806281528632513260322130
private theorem box12112_17_gram699_checked : box12112_17_gram699.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram698_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram699_run (by decide +kernel)

private def box12112_17_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram698_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b3624210b263b372403143917285b263b372b36293629271752172857563b263726391626132513292712130))).map Grid.toRows)
private def box12112_17_gram700_run0 : Option (Grid 12) := box12112_17_gram700_run0Rows.map Grid.ofRows
private theorem box12112_17_gram700_run0_eq : (box12112_17_gram698_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b3624210b263b372403143917285b263b372b36293629271752172857563b263726391626132513292712130)) = box12112_17_gram700_run0 := by decide +kernel

private def box12112_17_gram700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram700_run0.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_17_gram700_run32 : Option (Grid 12) := box12112_17_gram700_run32Rows.map Grid.ofRows
private theorem box12112_17_gram700_run32_eq : (box12112_17_gram700_run0.bind (run row12112Orientation.signs 1 0xb263)) = box12112_17_gram700_run32 := by decide +kernel

private theorem box12112_17_gram700_run : box12112_17_gram698_right.bind (run row12112Orientation.signs 33 0xb263b372b362b263b372b362b263b372b362b263b372b3624210b263b372403143917285b263b372b36293629271752172857563b263726391626132513292712130) = box12112_17_gram700_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb263b372b362b263b372b362b263b372b362b263b372b3624210b263b372403143917285b263b372b36293629271752172857563b263726391626132513292712130 box12112_17_gram700_run0_eq (box12112_17_gram700_run32_eq)

private def box12112_17_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram700_run32 0 0 3 6 (99804057662636) false).map Grid.toRows)
private def box12112_17_gram700_left : Option (Grid 12) := box12112_17_gram700_leftRows.map Grid.ofRows
private theorem box12112_17_gram700_left_eq : splitChild? row12112Orientation.signs box12112_17_gram700_run32 0 0 3 6 (99804057662636) false = box12112_17_gram700_left := by decide +kernel

private def box12112_17_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram700_run32 0 0 3 6 (99804057662636) true).map Grid.toRows)
private def box12112_17_gram700_right : Option (Grid 12) := box12112_17_gram700_rightRows.map Grid.ofRows
private theorem box12112_17_gram700_right_eq : splitChild? row12112Orientation.signs box12112_17_gram700_run32 0 0 3 6 (99804057662636) true = box12112_17_gram700_right := by decide +kernel

private def box12112_17_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram700_left.bind (run row12112Orientation.signs 29 0xb241b4214296b263b453b372b172b13264514351425154bab563b362b4324321b2637263b372b3624391728576837563b2639362916265326132))).map Grid.toRows)
private def box12112_17_gram701_run0 : Option (Grid 12) := box12112_17_gram701_run0Rows.map Grid.ofRows
private theorem box12112_17_gram701_run0_eq : (box12112_17_gram700_left.bind (run row12112Orientation.signs 29 0xb241b4214296b263b453b372b172b13264514351425154bab563b362b4324321b2637263b372b3624391728576837563b2639362916265326132)) = box12112_17_gram701_run0 := by decide +kernel

private theorem box12112_17_gram701_run : box12112_17_gram700_left.bind (run row12112Orientation.signs 29 0xb241b4214296b263b453b372b172b13264514351425154bab563b362b4324321b2637263b372b3624391728576837563b2639362916265326132) = box12112_17_gram701_run0 :=
  box12112_17_gram701_run0_eq

def box12112_17_gram701 : Tree 12 := .close 29 0xb241b4214296b263b453b372b172b13264514351425154bab563b362b4324321b2637263b372b3624391728576837563b2639362916265326132
private theorem box12112_17_gram701_checked : box12112_17_gram701.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram700_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram701_run (by decide +kernel)

private def box12112_17_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram700_right.bind (run row12112Orientation.signs 31 0xb1a4a194a982b172a152b43292714321a2b8a8b572b3b873b563b263b582b372b3624391a2517285b8737563b26372635182b372b3629162816265326132))).map Grid.toRows)
private def box12112_17_gram702_run0 : Option (Grid 12) := box12112_17_gram702_run0Rows.map Grid.ofRows
private theorem box12112_17_gram702_run0_eq : (box12112_17_gram700_right.bind (run row12112Orientation.signs 31 0xb1a4a194a982b172a152b43292714321a2b8a8b572b3b873b563b263b582b372b3624391a2517285b8737563b26372635182b372b3629162816265326132)) = box12112_17_gram702_run0 := by decide +kernel

private theorem box12112_17_gram702_run : box12112_17_gram700_right.bind (run row12112Orientation.signs 31 0xb1a4a194a982b172a152b43292714321a2b8a8b572b3b873b563b263b582b372b3624391a2517285b8737563b26372635182b372b3629162816265326132) = box12112_17_gram702_run0 :=
  box12112_17_gram702_run0_eq

def box12112_17_gram702 : Tree 12 := .close 31 0xb1a4a194a982b172a152b43292714321a2b8a8b572b3b873b563b263b582b372b3624391a2517285b8737563b26372635182b372b3629162816265326132
private theorem box12112_17_gram702_checked : box12112_17_gram702.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram700_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram702_run (by decide +kernel)

def box12112_17_gram700 : Tree 12 := .split 33 0xb263b372b362b263b372b362b263b372b362b263b372b3624210b263b372403143917285b263b372b36293629271752172857563b263726391626132513292712130 3 6 (99804057662636) box12112_17_gram701 box12112_17_gram702
private theorem box12112_17_gram700_checked : box12112_17_gram700.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram698_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram700_run box12112_17_gram700_left_eq box12112_17_gram700_right_eq box12112_17_gram701_checked box12112_17_gram702_checked

def box12112_17_gram698 : Tree 12 := .split 0 0x0 2 3 (71457931306628) box12112_17_gram699 box12112_17_gram700
private theorem box12112_17_gram698_checked : box12112_17_gram698.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram697_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram698_run box12112_17_gram698_left_eq box12112_17_gram698_right_eq box12112_17_gram699_checked box12112_17_gram700_checked

private def box12112_17_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram697_right.bind (run row12112Orientation.signs 3 0x218381628632))).map Grid.toRows)
private def box12112_17_gram703_run0 : Option (Grid 12) := box12112_17_gram703_run0Rows.map Grid.ofRows
private theorem box12112_17_gram703_run0_eq : (box12112_17_gram697_right.bind (run row12112Orientation.signs 3 0x218381628632)) = box12112_17_gram703_run0 := by decide +kernel

private theorem box12112_17_gram703_run : box12112_17_gram697_right.bind (run row12112Orientation.signs 3 0x218381628632) = box12112_17_gram703_run0 :=
  box12112_17_gram703_run0_eq

def box12112_17_gram703 : Tree 12 := .close 3 0x218381628632
private theorem box12112_17_gram703_checked : box12112_17_gram703.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram697_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram703_run (by decide +kernel)

def box12112_17_gram697 : Tree 12 := .split 10 0xb120512076837263b06350638652653261326032 2 8 (-91901038730147) box12112_17_gram698 box12112_17_gram703
private theorem box12112_17_gram697_checked : box12112_17_gram697.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram685_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram697_run box12112_17_gram697_left_eq box12112_17_gram697_right_eq box12112_17_gram698_checked box12112_17_gram703_checked

def box12112_17_gram685 : Tree 12 := .split 1 0x2130 3 6 (87880863369495) box12112_17_gram686 box12112_17_gram697
private theorem box12112_17_gram685_checked : box12112_17_gram685.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram683_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram685_run box12112_17_gram685_left_eq box12112_17_gram685_right_eq box12112_17_gram686_checked box12112_17_gram697_checked

def box12112_17_gram683 : Tree 12 := .split 1 0x6582 2 3 (55229946933649) box12112_17_gram684 box12112_17_gram685
private theorem box12112_17_gram683_checked : box12112_17_gram683.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram682_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram683_run box12112_17_gram683_left_eq box12112_17_gram683_right_eq box12112_17_gram684_checked box12112_17_gram685_checked

private theorem box12112_17_gram704_run : box12112_17_gram682_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram682_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram682_right

private def box12112_17_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram682_right 0 0 2 3 (55229946933649) false).map Grid.toRows)
private def box12112_17_gram704_left : Option (Grid 12) := box12112_17_gram704_leftRows.map Grid.ofRows
private theorem box12112_17_gram704_left_eq : splitChild? row12112Orientation.signs box12112_17_gram682_right 0 0 2 3 (55229946933649) false = box12112_17_gram704_left := by decide +kernel

private def box12112_17_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram682_right 0 0 2 3 (55229946933649) true).map Grid.toRows)
private def box12112_17_gram704_right : Option (Grid 12) := box12112_17_gram704_rightRows.map Grid.ofRows
private theorem box12112_17_gram704_right_eq : splitChild? row12112Orientation.signs box12112_17_gram682_right 0 0 2 3 (55229946933649) true = box12112_17_gram704_right := by decide +kernel

private def box12112_17_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram704_left.bind (run row12112Orientation.signs 9 0x827672837263635286207683658286326032))).map Grid.toRows)
private def box12112_17_gram705_run0 : Option (Grid 12) := box12112_17_gram705_run0Rows.map Grid.ofRows
private theorem box12112_17_gram705_run0_eq : (box12112_17_gram704_left.bind (run row12112Orientation.signs 9 0x827672837263635286207683658286326032)) = box12112_17_gram705_run0 := by decide +kernel

private theorem box12112_17_gram705_run : box12112_17_gram704_left.bind (run row12112Orientation.signs 9 0x827672837263635286207683658286326032) = box12112_17_gram705_run0 :=
  box12112_17_gram705_run0_eq

def box12112_17_gram705 : Tree 12 := .close 9 0x827672837263635286207683658286326032
private theorem box12112_17_gram705_checked : box12112_17_gram705.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram704_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram705_run (by decide +kernel)

private def box12112_17_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram704_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130))).map Grid.toRows)
private def box12112_17_gram706_run0 : Option (Grid 12) := box12112_17_gram706_run0Rows.map Grid.ofRows
private theorem box12112_17_gram706_run0_eq : (box12112_17_gram704_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130)) = box12112_17_gram706_run0 := by decide +kernel

private theorem box12112_17_gram706_run : box12112_17_gram704_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130) = box12112_17_gram706_run0 :=
  box12112_17_gram706_run0_eq

def box12112_17_gram706 : Tree 12 := .close 8 0x10838163618280628132613260322130
private theorem box12112_17_gram706_checked : box12112_17_gram706.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram704_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram706_run (by decide +kernel)

def box12112_17_gram704 : Tree 12 := .split 0 0x0 2 3 (55229946933649) box12112_17_gram705 box12112_17_gram706
private theorem box12112_17_gram704_checked : box12112_17_gram704.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram682_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram704_run box12112_17_gram704_left_eq box12112_17_gram704_right_eq box12112_17_gram705_checked box12112_17_gram706_checked

def box12112_17_gram682 : Tree 12 := .split 2 0x61308673 2 8 (-68858685215995) box12112_17_gram683 box12112_17_gram704
theorem box12112_17_gram682_checked : box12112_17_gram682.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram640_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram682_run box12112_17_gram682_left_eq box12112_17_gram682_right_eq box12112_17_gram683_checked box12112_17_gram704_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
