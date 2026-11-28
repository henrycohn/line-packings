module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

/-! # Gram checks for row 18909 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_7_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram114_left.bind (run row18909Orientation.signs 3 0x913263979083))).map Grid.toRows)
private def box18909_7_gram115_run0 : Option (Grid 12) := box18909_7_gram115_run0Rows.map Grid.ofRows
private theorem box18909_7_gram115_run0_eq : (box18909_7_gram114_left.bind (run row18909Orientation.signs 3 0x913263979083)) = box18909_7_gram115_run0 := by decide +kernel

private theorem box18909_7_gram115_run : box18909_7_gram114_left.bind (run row18909Orientation.signs 3 0x913263979083) = box18909_7_gram115_run0 :=
  box18909_7_gram115_run0_eq

private def box18909_7_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram115_run0 0 0 5 9 (126883562376494) false).map Grid.toRows)
private def box18909_7_gram115_left : Option (Grid 12) := box18909_7_gram115_leftRows.map Grid.ofRows
private theorem box18909_7_gram115_left_eq : splitChild? row18909Orientation.signs box18909_7_gram115_run0 0 0 5 9 (126883562376494) false = box18909_7_gram115_left := by decide +kernel

private def box18909_7_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram115_run0 0 0 5 9 (126883562376494) true).map Grid.toRows)
private def box18909_7_gram115_right : Option (Grid 12) := box18909_7_gram115_rightRows.map Grid.ofRows
private theorem box18909_7_gram115_right_eq : splitChild? row18909Orientation.signs box18909_7_gram115_run0 0 0 5 9 (126883562376494) true = box18909_7_gram115_right := by decide +kernel

private theorem box18909_7_gram116_run : box18909_7_gram115_left.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram115_left :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram115_left

private def box18909_7_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram115_left 0 0 1 9 (79035750451130) false).map Grid.toRows)
private def box18909_7_gram116_left : Option (Grid 12) := box18909_7_gram116_leftRows.map Grid.ofRows
private theorem box18909_7_gram116_left_eq : splitChild? row18909Orientation.signs box18909_7_gram115_left 0 0 1 9 (79035750451130) false = box18909_7_gram116_left := by decide +kernel

private def box18909_7_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram115_left 0 0 1 9 (79035750451130) true).map Grid.toRows)
private def box18909_7_gram116_right : Option (Grid 12) := box18909_7_gram116_rightRows.map Grid.ofRows
private theorem box18909_7_gram116_right_eq : splitChild? row18909Orientation.signs box18909_7_gram115_left 0 0 1 9 (79035750451130) true = box18909_7_gram116_right := by decide +kernel

private theorem box18909_7_gram117_run : box18909_7_gram116_left.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram116_left :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram116_left

private def box18909_7_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram116_left 0 0 3 9 (-160344178163677) false).map Grid.toRows)
private def box18909_7_gram117_left : Option (Grid 12) := box18909_7_gram117_leftRows.map Grid.ofRows
private theorem box18909_7_gram117_left_eq : splitChild? row18909Orientation.signs box18909_7_gram116_left 0 0 3 9 (-160344178163677) false = box18909_7_gram117_left := by decide +kernel

private def box18909_7_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram116_left 0 0 3 9 (-160344178163677) true).map Grid.toRows)
private def box18909_7_gram117_right : Option (Grid 12) := box18909_7_gram117_rightRows.map Grid.ofRows
private theorem box18909_7_gram117_right_eq : splitChild? row18909Orientation.signs box18909_7_gram116_left 0 0 3 9 (-160344178163677) true = box18909_7_gram117_right := by decide +kernel

private def box18909_7_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram117_left.bind (run row18909Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18909_7_gram118_run0 : Option (Grid 12) := box18909_7_gram118_run0Rows.map Grid.ofRows
private theorem box18909_7_gram118_run0_eq : (box18909_7_gram117_left.bind (run row18909Orientation.signs 1 0x9043)) = box18909_7_gram118_run0 := by decide +kernel

private theorem box18909_7_gram118_run : box18909_7_gram117_left.bind (run row18909Orientation.signs 1 0x9043) = box18909_7_gram118_run0 :=
  box18909_7_gram118_run0_eq

def box18909_7_gram118 : Tree 12 := .close 1 0x9043
private theorem box18909_7_gram118_checked : box18909_7_gram118.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram117_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram118_run (by decide +kernel)

private theorem box18909_7_gram119_run : box18909_7_gram117_right.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram117_right :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram117_right

private def box18909_7_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram117_right 0 0 5 9 (93062991606863) false).map Grid.toRows)
private def box18909_7_gram119_left : Option (Grid 12) := box18909_7_gram119_leftRows.map Grid.ofRows
private theorem box18909_7_gram119_left_eq : splitChild? row18909Orientation.signs box18909_7_gram117_right 0 0 5 9 (93062991606863) false = box18909_7_gram119_left := by decide +kernel

private def box18909_7_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram117_right 0 0 5 9 (93062991606863) true).map Grid.toRows)
private def box18909_7_gram119_right : Option (Grid 12) := box18909_7_gram119_rightRows.map Grid.ofRows
private theorem box18909_7_gram119_right_eq : splitChild? row18909Orientation.signs box18909_7_gram117_right 0 0 5 9 (93062991606863) true = box18909_7_gram119_right := by decide +kernel

private def box18909_7_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram119_left.bind (run row18909Orientation.signs 24 0x60525031539775a1a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a1957593))).map Grid.toRows)
private def box18909_7_gram120_run0 : Option (Grid 12) := box18909_7_gram120_run0Rows.map Grid.ofRows
private theorem box18909_7_gram120_run0_eq : (box18909_7_gram119_left.bind (run row18909Orientation.signs 24 0x60525031539775a1a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a1957593)) = box18909_7_gram120_run0 := by decide +kernel

private theorem box18909_7_gram120_run : box18909_7_gram119_left.bind (run row18909Orientation.signs 24 0x60525031539775a1a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a1957593) = box18909_7_gram120_run0 :=
  box18909_7_gram120_run0_eq

private def box18909_7_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram120_run0 0 0 1 9 (50091175961955) false).map Grid.toRows)
private def box18909_7_gram120_left : Option (Grid 12) := box18909_7_gram120_leftRows.map Grid.ofRows
private theorem box18909_7_gram120_left_eq : splitChild? row18909Orientation.signs box18909_7_gram120_run0 0 0 1 9 (50091175961955) false = box18909_7_gram120_left := by decide +kernel

private def box18909_7_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram120_run0 0 0 1 9 (50091175961955) true).map Grid.toRows)
private def box18909_7_gram120_right : Option (Grid 12) := box18909_7_gram120_rightRows.map Grid.ofRows
private theorem box18909_7_gram120_right_eq : splitChild? row18909Orientation.signs box18909_7_gram120_run0 0 0 1 9 (50091175961955) true = box18909_7_gram120_right := by decide +kernel

private def box18909_7_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram120_left.bind (run row18909Orientation.signs 32 0x21303210639021536052653275a1a971a951905150316390539792a5a195605275a16591a291a971a95192519051503161205397a19575a1a971a1956194725375914391))).map Grid.toRows)
private def box18909_7_gram121_run0 : Option (Grid 12) := box18909_7_gram121_run0Rows.map Grid.ofRows
private theorem box18909_7_gram121_run0_eq : (box18909_7_gram120_left.bind (run row18909Orientation.signs 32 0x21303210639021536052653275a1a971a951905150316390539792a5a195605275a16591a291a971a95192519051503161205397a19575a1a971a1956194725375914391)) = box18909_7_gram121_run0 := by decide +kernel

private def box18909_7_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram121_run0.bind (run row18909Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box18909_7_gram121_run32 : Option (Grid 12) := box18909_7_gram121_run32Rows.map Grid.ofRows
private theorem box18909_7_gram121_run32_eq : (box18909_7_gram121_run0.bind (run row18909Orientation.signs 2 0x21303210)) = box18909_7_gram121_run32 := by decide +kernel

private theorem box18909_7_gram121_run : box18909_7_gram120_left.bind (run row18909Orientation.signs 34 0x21303210639021536052653275a1a971a951905150316390539792a5a195605275a16591a291a971a95192519051503161205397a19575a1a971a1956194725375914391) = box18909_7_gram121_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x21303210639021536052653275a1a971a951905150316390539792a5a195605275a16591a291a971a95192519051503161205397a19575a1a971a1956194725375914391 box18909_7_gram121_run0_eq (box18909_7_gram121_run32_eq)

private def box18909_7_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram121_run32 0 0 3 9 (-137144582048528) false).map Grid.toRows)
private def box18909_7_gram121_left : Option (Grid 12) := box18909_7_gram121_leftRows.map Grid.ofRows
private theorem box18909_7_gram121_left_eq : splitChild? row18909Orientation.signs box18909_7_gram121_run32 0 0 3 9 (-137144582048528) false = box18909_7_gram121_left := by decide +kernel

private def box18909_7_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram121_run32 0 0 3 9 (-137144582048528) true).map Grid.toRows)
private def box18909_7_gram121_right : Option (Grid 12) := box18909_7_gram121_rightRows.map Grid.ofRows
private theorem box18909_7_gram121_right_eq : splitChild? row18909Orientation.signs box18909_7_gram121_run32 0 0 3 9 (-137144582048528) true = box18909_7_gram121_right := by decide +kernel

private def box18909_7_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram121_left.bind (run row18909Orientation.signs 14 0x312032a52153a27121303210a397539772a575937293925321533210))).map Grid.toRows)
private def box18909_7_gram122_run0 : Option (Grid 12) := box18909_7_gram122_run0Rows.map Grid.ofRows
private theorem box18909_7_gram122_run0_eq : (box18909_7_gram121_left.bind (run row18909Orientation.signs 14 0x312032a52153a27121303210a397539772a575937293925321533210)) = box18909_7_gram122_run0 := by decide +kernel

private theorem box18909_7_gram122_run : box18909_7_gram121_left.bind (run row18909Orientation.signs 14 0x312032a52153a27121303210a397539772a575937293925321533210) = box18909_7_gram122_run0 :=
  box18909_7_gram122_run0_eq

def box18909_7_gram122 : Tree 12 := .close 14 0x312032a52153a27121303210a397539772a575937293925321533210
private theorem box18909_7_gram122_checked : box18909_7_gram122.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram121_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram122_run (by decide +kernel)

private def box18909_7_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram121_right.bind (run row18909Orientation.signs 30 0x639598532153653285912130321063959853215365328591213032106395985365328591213032109853854154312153814332105397759321536152))).map Grid.toRows)
private def box18909_7_gram123_run0 : Option (Grid 12) := box18909_7_gram123_run0Rows.map Grid.ofRows
private theorem box18909_7_gram123_run0_eq : (box18909_7_gram121_right.bind (run row18909Orientation.signs 30 0x639598532153653285912130321063959853215365328591213032106395985365328591213032109853854154312153814332105397759321536152)) = box18909_7_gram123_run0 := by decide +kernel

private theorem box18909_7_gram123_run : box18909_7_gram121_right.bind (run row18909Orientation.signs 30 0x639598532153653285912130321063959853215365328591213032106395985365328591213032109853854154312153814332105397759321536152) = box18909_7_gram123_run0 :=
  box18909_7_gram123_run0_eq

private def box18909_7_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram123_run0 0 0 5 9 (76152706222048) false).map Grid.toRows)
private def box18909_7_gram123_left : Option (Grid 12) := box18909_7_gram123_leftRows.map Grid.ofRows
private theorem box18909_7_gram123_left_eq : splitChild? row18909Orientation.signs box18909_7_gram123_run0 0 0 5 9 (76152706222048) false = box18909_7_gram123_left := by decide +kernel

private def box18909_7_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram123_run0 0 0 5 9 (76152706222048) true).map Grid.toRows)
private def box18909_7_gram123_right : Option (Grid 12) := box18909_7_gram123_rightRows.map Grid.ofRows
private theorem box18909_7_gram123_right_eq : splitChild? row18909Orientation.signs box18909_7_gram123_run0 0 0 5 9 (76152706222048) true = box18909_7_gram123_right := by decide +kernel

private def box18909_7_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram123_left.bind (run row18909Orientation.signs 32 0x80969086869598656084854360526532859143519051405154315031438086baa6b85397a8b65496a69586956495639598538143653275a1a891a6918591a971a951435140518541549664956395a1956195985364536532859154913210))).map Grid.toRows)
private def box18909_7_gram124_run0 : Option (Grid 12) := box18909_7_gram124_run0Rows.map Grid.ofRows
private theorem box18909_7_gram124_run0_eq : (box18909_7_gram123_left.bind (run row18909Orientation.signs 32 0x80969086869598656084854360526532859143519051405154315031438086baa6b85397a8b65496a69586956495639598538143653275a1a891a6918591a971a951435140518541549664956395a1956195985364536532859154913210)) = box18909_7_gram124_run0 := by decide +kernel

private def box18909_7_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram124_run0.bind (run row18909Orientation.signs 15 0x809690868695986560848543605265328591435190514051543150314380))).map Grid.toRows)
private def box18909_7_gram124_run32 : Option (Grid 12) := box18909_7_gram124_run32Rows.map Grid.ofRows
private theorem box18909_7_gram124_run32_eq : (box18909_7_gram124_run0.bind (run row18909Orientation.signs 15 0x809690868695986560848543605265328591435190514051543150314380)) = box18909_7_gram124_run32 := by decide +kernel

private theorem box18909_7_gram124_run : box18909_7_gram123_left.bind (run row18909Orientation.signs 47 0x80969086869598656084854360526532859143519051405154315031438086baa6b85397a8b65496a69586956495639598538143653275a1a891a6918591a971a951435140518541549664956395a1956195985364536532859154913210) = box18909_7_gram124_run32 :=
  run_from_eq row18909Orientation.signs 32 15 0x80969086869598656084854360526532859143519051405154315031438086baa6b85397a8b65496a69586956495639598538143653275a1a891a6918591a971a951435140518541549664956395a1956195985364536532859154913210 box18909_7_gram124_run0_eq (box18909_7_gram124_run32_eq)

def box18909_7_gram124 : Tree 12 := .close 47 0x80969086869598656084854360526532859143519051405154315031438086baa6b85397a8b65496a69586956495639598538143653275a1a891a6918591a971a951435140518541549664956395a1956195985364536532859154913210
private theorem box18909_7_gram124_checked : box18909_7_gram124.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram123_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram124_run (by decide +kernel)

private def box18909_7_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram123_right.bind (run row18909Orientation.signs 10 0xa052a231a03121303210a397a1952195a052a951))).map Grid.toRows)
private def box18909_7_gram125_run0 : Option (Grid 12) := box18909_7_gram125_run0Rows.map Grid.ofRows
private theorem box18909_7_gram125_run0_eq : (box18909_7_gram123_right.bind (run row18909Orientation.signs 10 0xa052a231a03121303210a397a1952195a052a951)) = box18909_7_gram125_run0 := by decide +kernel

private theorem box18909_7_gram125_run : box18909_7_gram123_right.bind (run row18909Orientation.signs 10 0xa052a231a03121303210a397a1952195a052a951) = box18909_7_gram125_run0 :=
  box18909_7_gram125_run0_eq

def box18909_7_gram125 : Tree 12 := .close 10 0xa052a231a03121303210a397a1952195a052a951
private theorem box18909_7_gram125_checked : box18909_7_gram125.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram123_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram125_run (by decide +kernel)

def box18909_7_gram123 : Tree 12 := .split 30 0x639598532153653285912130321063959853215365328591213032106395985365328591213032109853854154312153814332105397759321536152 5 9 (76152706222048) box18909_7_gram124 box18909_7_gram125
private theorem box18909_7_gram123_checked : box18909_7_gram123.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram121_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram123_run box18909_7_gram123_left_eq box18909_7_gram123_right_eq box18909_7_gram124_checked box18909_7_gram125_checked

def box18909_7_gram121 : Tree 12 := .split 34 0x21303210639021536052653275a1a971a951905150316390539792a5a195605275a16591a291a971a95192519051503161205397a19575a1a971a1956194725375914391 3 9 (-137144582048528) box18909_7_gram122 box18909_7_gram123
private theorem box18909_7_gram121_checked : box18909_7_gram121.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram120_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram121_run box18909_7_gram121_left_eq box18909_7_gram121_right_eq box18909_7_gram122_checked box18909_7_gram123_checked

private def box18909_7_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram120_right.bind (run row18909Orientation.signs 25 0x5397215375a19051213032105397a395a1957593215375a1a971213032105397a195215375a1a971a397a19554914391a971))).map Grid.toRows)
private def box18909_7_gram126_run0 : Option (Grid 12) := box18909_7_gram126_run0Rows.map Grid.ofRows
private theorem box18909_7_gram126_run0_eq : (box18909_7_gram120_right.bind (run row18909Orientation.signs 25 0x5397215375a19051213032105397a395a1957593215375a1a971213032105397a195215375a1a971a397a19554914391a971)) = box18909_7_gram126_run0 := by decide +kernel

private theorem box18909_7_gram126_run : box18909_7_gram120_right.bind (run row18909Orientation.signs 25 0x5397215375a19051213032105397a395a1957593215375a1a971213032105397a195215375a1a971a397a19554914391a971) = box18909_7_gram126_run0 :=
  box18909_7_gram126_run0_eq

private def box18909_7_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram126_run0 0 0 3 9 (-137144582048528) false).map Grid.toRows)
private def box18909_7_gram126_left : Option (Grid 12) := box18909_7_gram126_leftRows.map Grid.ofRows
private theorem box18909_7_gram126_left_eq : splitChild? row18909Orientation.signs box18909_7_gram126_run0 0 0 3 9 (-137144582048528) false = box18909_7_gram126_left := by decide +kernel

private def box18909_7_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram126_run0 0 0 3 9 (-137144582048528) true).map Grid.toRows)
private def box18909_7_gram126_right : Option (Grid 12) := box18909_7_gram126_rightRows.map Grid.ofRows
private theorem box18909_7_gram126_right_eq : splitChild? row18909Orientation.signs box18909_7_gram126_run0 0 0 3 9 (-137144582048528) true = box18909_7_gram126_right := by decide +kernel

private def box18909_7_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram126_left.bind (run row18909Orientation.signs 17 0x3210329772a521a5a195a9757593a293925391535391a971a9519351953121303210))).map Grid.toRows)
private def box18909_7_gram127_run0 : Option (Grid 12) := box18909_7_gram127_run0Rows.map Grid.ofRows
private theorem box18909_7_gram127_run0_eq : (box18909_7_gram126_left.bind (run row18909Orientation.signs 17 0x3210329772a521a5a195a9757593a293925391535391a971a9519351953121303210)) = box18909_7_gram127_run0 := by decide +kernel

private theorem box18909_7_gram127_run : box18909_7_gram126_left.bind (run row18909Orientation.signs 17 0x3210329772a521a5a195a9757593a293925391535391a971a9519351953121303210) = box18909_7_gram127_run0 :=
  box18909_7_gram127_run0_eq

def box18909_7_gram127 : Tree 12 := .close 17 0x3210329772a521a5a195a9757593a293925391535391a971a9519351953121303210
private theorem box18909_7_gram127_checked : box18909_7_gram127.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram126_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram127_run (by decide +kernel)

private def box18909_7_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram126_right.bind (run row18909Orientation.signs 26 0x6052659160315031632121303210539721966395619561947593645392536152653275a163916395a195619464536532a9716390))).map Grid.toRows)
private def box18909_7_gram128_run0 : Option (Grid 12) := box18909_7_gram128_run0Rows.map Grid.ofRows
private theorem box18909_7_gram128_run0_eq : (box18909_7_gram126_right.bind (run row18909Orientation.signs 26 0x6052659160315031632121303210539721966395619561947593645392536152653275a163916395a195619464536532a9716390)) = box18909_7_gram128_run0 := by decide +kernel

private theorem box18909_7_gram128_run : box18909_7_gram126_right.bind (run row18909Orientation.signs 26 0x6052659160315031632121303210539721966395619561947593645392536152653275a163916395a195619464536532a9716390) = box18909_7_gram128_run0 :=
  box18909_7_gram128_run0_eq

def box18909_7_gram128 : Tree 12 := .close 26 0x6052659160315031632121303210539721966395619561947593645392536152653275a163916395a195619464536532a9716390
private theorem box18909_7_gram128_checked : box18909_7_gram128.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram126_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram128_run (by decide +kernel)

def box18909_7_gram126 : Tree 12 := .split 25 0x5397215375a19051213032105397a395a1957593215375a1a971213032105397a195215375a1a971a397a19554914391a971 3 9 (-137144582048528) box18909_7_gram127 box18909_7_gram128
private theorem box18909_7_gram126_checked : box18909_7_gram126.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram120_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram126_run box18909_7_gram126_left_eq box18909_7_gram126_right_eq box18909_7_gram127_checked box18909_7_gram128_checked

def box18909_7_gram120 : Tree 12 := .split 24 0x60525031539775a1a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a195a971a1957593 1 9 (50091175961955) box18909_7_gram121 box18909_7_gram126
private theorem box18909_7_gram120_checked : box18909_7_gram120.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram119_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram120_run box18909_7_gram120_left_eq box18909_7_gram120_right_eq box18909_7_gram121_checked box18909_7_gram126_checked

private def box18909_7_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram119_right.bind (run row18909Orientation.signs 32 0xa3975397a19570939253215375a1a971a95190515031213032105397a1957593215375a1a971213032105397a195215375a1a971a951213032105397a1957593215375a1a971a9515397a19575a1a971a951a195a971a951a195a971a1957593))).map Grid.toRows)
private def box18909_7_gram129_run0 : Option (Grid 12) := box18909_7_gram129_run0Rows.map Grid.ofRows
private theorem box18909_7_gram129_run0_eq : (box18909_7_gram119_right.bind (run row18909Orientation.signs 32 0xa3975397a19570939253215375a1a971a95190515031213032105397a1957593215375a1a971213032105397a195215375a1a971a951213032105397a1957593215375a1a971a9515397a19575a1a971a951a195a971a951a195a971a1957593)) = box18909_7_gram129_run0 := by decide +kernel

private def box18909_7_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram129_run0.bind (run row18909Orientation.signs 16 0xa3975397a19570939253215375a1a971a95190515031213032105397a1957593))).map Grid.toRows)
private def box18909_7_gram129_run32 : Option (Grid 12) := box18909_7_gram129_run32Rows.map Grid.ofRows
private theorem box18909_7_gram129_run32_eq : (box18909_7_gram129_run0.bind (run row18909Orientation.signs 16 0xa3975397a19570939253215375a1a971a95190515031213032105397a1957593)) = box18909_7_gram129_run32 := by decide +kernel

private theorem box18909_7_gram129_run : box18909_7_gram119_right.bind (run row18909Orientation.signs 48 0xa3975397a19570939253215375a1a971a95190515031213032105397a1957593215375a1a971213032105397a195215375a1a971a951213032105397a1957593215375a1a971a9515397a19575a1a971a951a195a971a951a195a971a1957593) = box18909_7_gram129_run32 :=
  run_from_eq row18909Orientation.signs 32 16 0xa3975397a19570939253215375a1a971a95190515031213032105397a1957593215375a1a971213032105397a195215375a1a971a951213032105397a1957593215375a1a971a9515397a19575a1a971a951a195a971a951a195a971a1957593 box18909_7_gram129_run0_eq (box18909_7_gram129_run32_eq)

private def box18909_7_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram129_run32 0 0 1 9 (50091175961955) false).map Grid.toRows)
private def box18909_7_gram129_left : Option (Grid 12) := box18909_7_gram129_leftRows.map Grid.ofRows
private theorem box18909_7_gram129_left_eq : splitChild? row18909Orientation.signs box18909_7_gram129_run32 0 0 1 9 (50091175961955) false = box18909_7_gram129_left := by decide +kernel

private def box18909_7_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram129_run32 0 0 1 9 (50091175961955) true).map Grid.toRows)
private def box18909_7_gram129_right : Option (Grid 12) := box18909_7_gram129_rightRows.map Grid.ofRows
private theorem box18909_7_gram129_right_eq : splitChild? row18909Orientation.signs box18909_7_gram129_run32 0 0 1 9 (50091175961955) true = box18909_7_gram129_right := by decide +kernel

private def box18909_7_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram129_left.bind (run row18909Orientation.signs 10 0xa052a031a397a195a253a052a291a971a9519251))).map Grid.toRows)
private def box18909_7_gram130_run0 : Option (Grid 12) := box18909_7_gram130_run0Rows.map Grid.ofRows
private theorem box18909_7_gram130_run0_eq : (box18909_7_gram129_left.bind (run row18909Orientation.signs 10 0xa052a031a397a195a253a052a291a971a9519251)) = box18909_7_gram130_run0 := by decide +kernel

private theorem box18909_7_gram130_run : box18909_7_gram129_left.bind (run row18909Orientation.signs 10 0xa052a031a397a195a253a052a291a971a9519251) = box18909_7_gram130_run0 :=
  box18909_7_gram130_run0_eq

def box18909_7_gram130 : Tree 12 := .close 10 0xa052a031a397a195a253a052a291a971a9519251
private theorem box18909_7_gram130_checked : box18909_7_gram130.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram129_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram130_run (by decide +kernel)

private def box18909_7_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram129_right.bind (run row18909Orientation.signs 22 0x312032a5a210a397a195a052a971a951a231a031a397a195a093a073a352a291a971a9519051503121303210))).map Grid.toRows)
private def box18909_7_gram131_run0 : Option (Grid 12) := box18909_7_gram131_run0Rows.map Grid.ofRows
private theorem box18909_7_gram131_run0_eq : (box18909_7_gram129_right.bind (run row18909Orientation.signs 22 0x312032a5a210a397a195a052a971a951a231a031a397a195a093a073a352a291a971a9519051503121303210)) = box18909_7_gram131_run0 := by decide +kernel

private theorem box18909_7_gram131_run : box18909_7_gram129_right.bind (run row18909Orientation.signs 22 0x312032a5a210a397a195a052a971a951a231a031a397a195a093a073a352a291a971a9519051503121303210) = box18909_7_gram131_run0 :=
  box18909_7_gram131_run0_eq

def box18909_7_gram131 : Tree 12 := .close 22 0x312032a5a210a397a195a052a971a951a231a031a397a195a093a073a352a291a971a9519051503121303210
private theorem box18909_7_gram131_checked : box18909_7_gram131.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram129_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram131_run (by decide +kernel)

def box18909_7_gram129 : Tree 12 := .split 48 0xa3975397a19570939253215375a1a971a95190515031213032105397a1957593215375a1a971213032105397a195215375a1a971a951213032105397a1957593215375a1a971a9515397a19575a1a971a951a195a971a951a195a971a1957593 1 9 (50091175961955) box18909_7_gram130 box18909_7_gram131
private theorem box18909_7_gram129_checked : box18909_7_gram129.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram119_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram129_run box18909_7_gram129_left_eq box18909_7_gram129_right_eq box18909_7_gram130_checked box18909_7_gram131_checked

def box18909_7_gram119 : Tree 12 := .split 0 0x0 5 9 (93062991606863) box18909_7_gram120 box18909_7_gram129
private theorem box18909_7_gram119_checked : box18909_7_gram119.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram117_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram119_run box18909_7_gram119_left_eq box18909_7_gram119_right_eq box18909_7_gram120_checked box18909_7_gram129_checked

def box18909_7_gram117 : Tree 12 := .split 0 0x0 3 9 (-160344178163677) box18909_7_gram118 box18909_7_gram119
private theorem box18909_7_gram117_checked : box18909_7_gram117.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram116_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram117_run box18909_7_gram117_left_eq box18909_7_gram117_right_eq box18909_7_gram118_checked box18909_7_gram119_checked

private def box18909_7_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram116_right.bind (run row18909Orientation.signs 22 0x312032a5a23121303210a195a97575939153215375a1539193515341a397a195915354914391a97193519531))).map Grid.toRows)
private def box18909_7_gram132_run0 : Option (Grid 12) := box18909_7_gram132_run0Rows.map Grid.ofRows
private theorem box18909_7_gram132_run0_eq : (box18909_7_gram116_right.bind (run row18909Orientation.signs 22 0x312032a5a23121303210a195a97575939153215375a1539193515341a397a195915354914391a97193519531)) = box18909_7_gram132_run0 := by decide +kernel

private theorem box18909_7_gram132_run : box18909_7_gram116_right.bind (run row18909Orientation.signs 22 0x312032a5a23121303210a195a97575939153215375a1539193515341a397a195915354914391a97193519531) = box18909_7_gram132_run0 :=
  box18909_7_gram132_run0_eq

def box18909_7_gram132 : Tree 12 := .close 22 0x312032a5a23121303210a195a97575939153215375a1539193515341a397a195915354914391a97193519531
private theorem box18909_7_gram132_checked : box18909_7_gram132.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram116_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram132_run (by decide +kernel)

def box18909_7_gram116 : Tree 12 := .split 0 0x0 1 9 (79035750451130) box18909_7_gram117 box18909_7_gram132
private theorem box18909_7_gram116_checked : box18909_7_gram116.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram115_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram116_run box18909_7_gram116_left_eq box18909_7_gram116_right_eq box18909_7_gram117_checked box18909_7_gram132_checked

private theorem box18909_7_gram133_run : box18909_7_gram115_right.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram115_right :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram115_right

private def box18909_7_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram115_right 0 0 1 9 (73152969691355) false).map Grid.toRows)
private def box18909_7_gram133_left : Option (Grid 12) := box18909_7_gram133_leftRows.map Grid.ofRows
private theorem box18909_7_gram133_left_eq : splitChild? row18909Orientation.signs box18909_7_gram115_right 0 0 1 9 (73152969691355) false = box18909_7_gram133_left := by decide +kernel

private def box18909_7_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram115_right 0 0 1 9 (73152969691355) true).map Grid.toRows)
private def box18909_7_gram133_right : Option (Grid 12) := box18909_7_gram133_rightRows.map Grid.ofRows
private theorem box18909_7_gram133_right_eq : splitChild? row18909Orientation.signs box18909_7_gram115_right 0 0 1 9 (73152969691355) true = box18909_7_gram133_right := by decide +kernel

private theorem box18909_7_gram134_run : box18909_7_gram133_left.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram133_left :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram133_left

private def box18909_7_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram133_left 0 0 3 9 (-160344178163677) false).map Grid.toRows)
private def box18909_7_gram134_left : Option (Grid 12) := box18909_7_gram134_leftRows.map Grid.ofRows
private theorem box18909_7_gram134_left_eq : splitChild? row18909Orientation.signs box18909_7_gram133_left 0 0 3 9 (-160344178163677) false = box18909_7_gram134_left := by decide +kernel

private def box18909_7_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram133_left 0 0 3 9 (-160344178163677) true).map Grid.toRows)
private def box18909_7_gram134_right : Option (Grid 12) := box18909_7_gram134_rightRows.map Grid.ofRows
private theorem box18909_7_gram134_right_eq : splitChild? row18909Orientation.signs box18909_7_gram133_left 0 0 3 9 (-160344178163677) true = box18909_7_gram134_right := by decide +kernel

private def box18909_7_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram134_left.bind (run row18909Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18909_7_gram135_run0 : Option (Grid 12) := box18909_7_gram135_run0Rows.map Grid.ofRows
private theorem box18909_7_gram135_run0_eq : (box18909_7_gram134_left.bind (run row18909Orientation.signs 1 0x9043)) = box18909_7_gram135_run0 := by decide +kernel

private theorem box18909_7_gram135_run : box18909_7_gram134_left.bind (run row18909Orientation.signs 1 0x9043) = box18909_7_gram135_run0 :=
  box18909_7_gram135_run0_eq

def box18909_7_gram135 : Tree 12 := .close 1 0x9043
private theorem box18909_7_gram135_checked : box18909_7_gram135.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram134_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram135_run (by decide +kernel)

private def box18909_7_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram134_right.bind (run row18909Orientation.signs 2 0xa951a175))).map Grid.toRows)
private def box18909_7_gram136_run0 : Option (Grid 12) := box18909_7_gram136_run0Rows.map Grid.ofRows
private theorem box18909_7_gram136_run0_eq : (box18909_7_gram134_right.bind (run row18909Orientation.signs 2 0xa951a175)) = box18909_7_gram136_run0 := by decide +kernel

private theorem box18909_7_gram136_run : box18909_7_gram134_right.bind (run row18909Orientation.signs 2 0xa951a175) = box18909_7_gram136_run0 :=
  box18909_7_gram136_run0_eq

private def box18909_7_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram136_run0 0 0 5 9 (157972786133702) false).map Grid.toRows)
private def box18909_7_gram136_left : Option (Grid 12) := box18909_7_gram136_leftRows.map Grid.ofRows
private theorem box18909_7_gram136_left_eq : splitChild? row18909Orientation.signs box18909_7_gram136_run0 0 0 5 9 (157972786133702) false = box18909_7_gram136_left := by decide +kernel

private def box18909_7_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram136_run0 0 0 5 9 (157972786133702) true).map Grid.toRows)
private def box18909_7_gram136_right : Option (Grid 12) := box18909_7_gram136_rightRows.map Grid.ofRows
private theorem box18909_7_gram136_right_eq : splitChild? row18909Orientation.signs box18909_7_gram136_run0 0 0 5 9 (157972786133702) true = box18909_7_gram136_right := by decide +kernel

private def box18909_7_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram136_left.bind (run row18909Orientation.signs 9 0xa253a2313210a397a195a971a951a1952195))).map Grid.toRows)
private def box18909_7_gram137_run0 : Option (Grid 12) := box18909_7_gram137_run0Rows.map Grid.ofRows
private theorem box18909_7_gram137_run0_eq : (box18909_7_gram136_left.bind (run row18909Orientation.signs 9 0xa253a2313210a397a195a971a951a1952195)) = box18909_7_gram137_run0 := by decide +kernel

private theorem box18909_7_gram137_run : box18909_7_gram136_left.bind (run row18909Orientation.signs 9 0xa253a2313210a397a195a971a951a1952195) = box18909_7_gram137_run0 :=
  box18909_7_gram137_run0_eq

def box18909_7_gram137 : Tree 12 := .close 9 0xa253a2313210a397a195a971a951a1952195
private theorem box18909_7_gram137_checked : box18909_7_gram137.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram136_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram137_run (by decide +kernel)

private def box18909_7_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram136_right.bind (run row18909Orientation.signs 2 0x31202195))).map Grid.toRows)
private def box18909_7_gram138_run0 : Option (Grid 12) := box18909_7_gram138_run0Rows.map Grid.ofRows
private theorem box18909_7_gram138_run0_eq : (box18909_7_gram136_right.bind (run row18909Orientation.signs 2 0x31202195)) = box18909_7_gram138_run0 := by decide +kernel

private theorem box18909_7_gram138_run : box18909_7_gram136_right.bind (run row18909Orientation.signs 2 0x31202195) = box18909_7_gram138_run0 :=
  box18909_7_gram138_run0_eq

def box18909_7_gram138 : Tree 12 := .close 2 0x31202195
private theorem box18909_7_gram138_checked : box18909_7_gram138.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram136_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram138_run (by decide +kernel)

def box18909_7_gram136 : Tree 12 := .split 2 0xa951a175 5 9 (157972786133702) box18909_7_gram137 box18909_7_gram138
private theorem box18909_7_gram136_checked : box18909_7_gram136.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram134_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram136_run box18909_7_gram136_left_eq box18909_7_gram136_right_eq box18909_7_gram137_checked box18909_7_gram138_checked

def box18909_7_gram134 : Tree 12 := .split 0 0x0 3 9 (-160344178163677) box18909_7_gram135 box18909_7_gram136
private theorem box18909_7_gram134_checked : box18909_7_gram134.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram133_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram134_run box18909_7_gram134_left_eq box18909_7_gram134_right_eq box18909_7_gram135_checked box18909_7_gram136_checked

private theorem box18909_7_gram139_run : box18909_7_gram133_right.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram133_right :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram133_right

private def box18909_7_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram133_right 0 0 3 9 (-150893600286795) false).map Grid.toRows)
private def box18909_7_gram139_left : Option (Grid 12) := box18909_7_gram139_leftRows.map Grid.ofRows
private theorem box18909_7_gram139_left_eq : splitChild? row18909Orientation.signs box18909_7_gram133_right 0 0 3 9 (-150893600286795) false = box18909_7_gram139_left := by decide +kernel

private def box18909_7_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram133_right 0 0 3 9 (-150893600286795) true).map Grid.toRows)
private def box18909_7_gram139_right : Option (Grid 12) := box18909_7_gram139_rightRows.map Grid.ofRows
private theorem box18909_7_gram139_right_eq : splitChild? row18909Orientation.signs box18909_7_gram133_right 0 0 3 9 (-150893600286795) true = box18909_7_gram139_right := by decide +kernel

private def box18909_7_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram139_left.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_7_gram140_run0 : Option (Grid 12) := box18909_7_gram140_run0Rows.map Grid.ofRows
private theorem box18909_7_gram140_run0_eq : (box18909_7_gram139_left.bind (run row18909Orientation.signs 1 0x9031)) = box18909_7_gram140_run0 := by decide +kernel

private theorem box18909_7_gram140_run : box18909_7_gram139_left.bind (run row18909Orientation.signs 1 0x9031) = box18909_7_gram140_run0 :=
  box18909_7_gram140_run0_eq

def box18909_7_gram140 : Tree 12 := .close 1 0x9031
private theorem box18909_7_gram140_checked : box18909_7_gram140.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram139_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram140_run (by decide +kernel)

private def box18909_7_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram139_right.bind (run row18909Orientation.signs 3 0x913095329031))).map Grid.toRows)
private def box18909_7_gram141_run0 : Option (Grid 12) := box18909_7_gram141_run0Rows.map Grid.ofRows
private theorem box18909_7_gram141_run0_eq : (box18909_7_gram139_right.bind (run row18909Orientation.signs 3 0x913095329031)) = box18909_7_gram141_run0 := by decide +kernel

private theorem box18909_7_gram141_run : box18909_7_gram139_right.bind (run row18909Orientation.signs 3 0x913095329031) = box18909_7_gram141_run0 :=
  box18909_7_gram141_run0_eq

private def box18909_7_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram141_run0 0 0 5 9 (157416465939127) false).map Grid.toRows)
private def box18909_7_gram141_left : Option (Grid 12) := box18909_7_gram141_leftRows.map Grid.ofRows
private theorem box18909_7_gram141_left_eq : splitChild? row18909Orientation.signs box18909_7_gram141_run0 0 0 5 9 (157416465939127) false = box18909_7_gram141_left := by decide +kernel

private def box18909_7_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram141_run0 0 0 5 9 (157416465939127) true).map Grid.toRows)
private def box18909_7_gram141_right : Option (Grid 12) := box18909_7_gram141_rightRows.map Grid.ofRows
private theorem box18909_7_gram141_right_eq : splitChild? row18909Orientation.signs box18909_7_gram141_run0 0 0 5 9 (157416465939127) true = box18909_7_gram141_right := by decide +kernel

private def box18909_7_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram141_left.bind (run row18909Orientation.signs 1 0xa195))).map Grid.toRows)
private def box18909_7_gram142_run0 : Option (Grid 12) := box18909_7_gram142_run0Rows.map Grid.ofRows
private theorem box18909_7_gram142_run0_eq : (box18909_7_gram141_left.bind (run row18909Orientation.signs 1 0xa195)) = box18909_7_gram142_run0 := by decide +kernel

private theorem box18909_7_gram142_run : box18909_7_gram141_left.bind (run row18909Orientation.signs 1 0xa195) = box18909_7_gram142_run0 :=
  box18909_7_gram142_run0_eq

private def box18909_7_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram142_run0 0 0 1 9 (95637937450478) false).map Grid.toRows)
private def box18909_7_gram142_left : Option (Grid 12) := box18909_7_gram142_leftRows.map Grid.ofRows
private theorem box18909_7_gram142_left_eq : splitChild? row18909Orientation.signs box18909_7_gram142_run0 0 0 1 9 (95637937450478) false = box18909_7_gram142_left := by decide +kernel

private def box18909_7_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram142_run0 0 0 1 9 (95637937450478) true).map Grid.toRows)
private def box18909_7_gram142_right : Option (Grid 12) := box18909_7_gram142_rightRows.map Grid.ofRows
private theorem box18909_7_gram142_right_eq : splitChild? row18909Orientation.signs box18909_7_gram142_run0 0 0 1 9 (95637937450478) true = box18909_7_gram142_right := by decide +kernel

private def box18909_7_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram142_left.bind (run row18909Orientation.signs 11 0x10a3a352a052a231a031a397a097a1957093a971a951))).map Grid.toRows)
private def box18909_7_gram143_run0 : Option (Grid 12) := box18909_7_gram143_run0Rows.map Grid.ofRows
private theorem box18909_7_gram143_run0_eq : (box18909_7_gram142_left.bind (run row18909Orientation.signs 11 0x10a3a352a052a231a031a397a097a1957093a971a951)) = box18909_7_gram143_run0 := by decide +kernel

private theorem box18909_7_gram143_run : box18909_7_gram142_left.bind (run row18909Orientation.signs 11 0x10a3a352a052a231a031a397a097a1957093a971a951) = box18909_7_gram143_run0 :=
  box18909_7_gram143_run0_eq

def box18909_7_gram143 : Tree 12 := .close 11 0x10a3a352a052a231a031a397a097a1957093a971a951
private theorem box18909_7_gram143_checked : box18909_7_gram143.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram142_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram143_run (by decide +kernel)

private def box18909_7_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram142_right.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_7_gram144_run0 : Option (Grid 12) := box18909_7_gram144_run0Rows.map Grid.ofRows
private theorem box18909_7_gram144_run0_eq : (box18909_7_gram142_right.bind (run row18909Orientation.signs 1 0x9031)) = box18909_7_gram144_run0 := by decide +kernel

private theorem box18909_7_gram144_run : box18909_7_gram142_right.bind (run row18909Orientation.signs 1 0x9031) = box18909_7_gram144_run0 :=
  box18909_7_gram144_run0_eq

def box18909_7_gram144 : Tree 12 := .close 1 0x9031
private theorem box18909_7_gram144_checked : box18909_7_gram144.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram142_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram144_run (by decide +kernel)

def box18909_7_gram142 : Tree 12 := .split 1 0xa195 1 9 (95637937450478) box18909_7_gram143 box18909_7_gram144
private theorem box18909_7_gram142_checked : box18909_7_gram142.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram141_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram142_run box18909_7_gram142_left_eq box18909_7_gram142_right_eq box18909_7_gram143_checked box18909_7_gram144_checked

private def box18909_7_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram141_right.bind (run row18909Orientation.signs 10 0x1053536250212130321063953295219565929251))).map Grid.toRows)
private def box18909_7_gram145_run0 : Option (Grid 12) := box18909_7_gram145_run0Rows.map Grid.ofRows
private theorem box18909_7_gram145_run0_eq : (box18909_7_gram141_right.bind (run row18909Orientation.signs 10 0x1053536250212130321063953295219565929251)) = box18909_7_gram145_run0 := by decide +kernel

private theorem box18909_7_gram145_run : box18909_7_gram141_right.bind (run row18909Orientation.signs 10 0x1053536250212130321063953295219565929251) = box18909_7_gram145_run0 :=
  box18909_7_gram145_run0_eq

def box18909_7_gram145 : Tree 12 := .close 10 0x1053536250212130321063953295219565929251
private theorem box18909_7_gram145_checked : box18909_7_gram145.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram141_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram145_run (by decide +kernel)

def box18909_7_gram141 : Tree 12 := .split 3 0x913095329031 5 9 (157416465939127) box18909_7_gram142 box18909_7_gram145
private theorem box18909_7_gram141_checked : box18909_7_gram141.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram139_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram141_run box18909_7_gram141_left_eq box18909_7_gram141_right_eq box18909_7_gram142_checked box18909_7_gram145_checked

def box18909_7_gram139 : Tree 12 := .split 0 0x0 3 9 (-150893600286795) box18909_7_gram140 box18909_7_gram141
private theorem box18909_7_gram139_checked : box18909_7_gram139.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram133_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram139_run box18909_7_gram139_left_eq box18909_7_gram139_right_eq box18909_7_gram140_checked box18909_7_gram141_checked

def box18909_7_gram133 : Tree 12 := .split 0 0x0 1 9 (73152969691355) box18909_7_gram134 box18909_7_gram139
private theorem box18909_7_gram133_checked : box18909_7_gram133.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram115_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram133_run box18909_7_gram133_left_eq box18909_7_gram133_right_eq box18909_7_gram134_checked box18909_7_gram139_checked

def box18909_7_gram115 : Tree 12 := .split 3 0x913263979083 5 9 (126883562376494) box18909_7_gram116 box18909_7_gram133
theorem box18909_7_gram115_checked : box18909_7_gram115.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram114_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram115_run box18909_7_gram115_left_eq box18909_7_gram115_right_eq box18909_7_gram116_checked box18909_7_gram133_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
