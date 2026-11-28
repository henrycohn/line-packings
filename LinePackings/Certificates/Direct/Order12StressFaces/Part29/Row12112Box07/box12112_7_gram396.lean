module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

/-! # Gram checks for row 12112 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_7_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram306_right.bind (run row12112Orientation.signs 15 0x728332102130321021303210613021303210425365826032823172302130))).map Grid.toRows)
private def box12112_7_gram396_run0 : Option (Grid 12) := box12112_7_gram396_run0Rows.map Grid.ofRows
private theorem box12112_7_gram396_run0_eq : (box12112_7_gram306_right.bind (run row12112Orientation.signs 15 0x728332102130321021303210613021303210425365826032823172302130)) = box12112_7_gram396_run0 := by decide +kernel

private theorem box12112_7_gram396_run : box12112_7_gram306_right.bind (run row12112Orientation.signs 15 0x728332102130321021303210613021303210425365826032823172302130) = box12112_7_gram396_run0 :=
  box12112_7_gram396_run0_eq

private def box12112_7_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram396_run0 0 0 3 6 (60510983868484) false).map Grid.toRows)
private def box12112_7_gram396_left : Option (Grid 12) := box12112_7_gram396_leftRows.map Grid.ofRows
private theorem box12112_7_gram396_left_eq : splitChild? row12112Orientation.signs box12112_7_gram396_run0 0 0 3 6 (60510983868484) false = box12112_7_gram396_left := by decide +kernel

private def box12112_7_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram396_run0 0 0 3 6 (60510983868484) true).map Grid.toRows)
private def box12112_7_gram396_right : Option (Grid 12) := box12112_7_gram396_rightRows.map Grid.ofRows
private theorem box12112_7_gram396_right_eq : splitChild? row12112Orientation.signs box12112_7_gram396_run0 0 0 3 6 (60510983868484) true = box12112_7_gram396_right := by decide +kernel

private def box12112_7_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram396_left.bind (run row12112Orientation.signs 5 0x75215132516265326132))).map Grid.toRows)
private def box12112_7_gram397_run0 : Option (Grid 12) := box12112_7_gram397_run0Rows.map Grid.ofRows
private theorem box12112_7_gram397_run0_eq : (box12112_7_gram396_left.bind (run row12112Orientation.signs 5 0x75215132516265326132)) = box12112_7_gram397_run0 := by decide +kernel

private theorem box12112_7_gram397_run : box12112_7_gram396_left.bind (run row12112Orientation.signs 5 0x75215132516265326132) = box12112_7_gram397_run0 :=
  box12112_7_gram397_run0_eq

private def box12112_7_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram397_run0 0 0 3 6 (36385210052191) false).map Grid.toRows)
private def box12112_7_gram397_left : Option (Grid 12) := box12112_7_gram397_leftRows.map Grid.ofRows
private theorem box12112_7_gram397_left_eq : splitChild? row12112Orientation.signs box12112_7_gram397_run0 0 0 3 6 (36385210052191) false = box12112_7_gram397_left := by decide +kernel

private def box12112_7_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram397_run0 0 0 3 6 (36385210052191) true).map Grid.toRows)
private def box12112_7_gram397_right : Option (Grid 12) := box12112_7_gram397_rightRows.map Grid.ofRows
private theorem box12112_7_gram397_right_eq : splitChild? row12112Orientation.signs box12112_7_gram397_run0 0 0 3 6 (36385210052191) true = box12112_7_gram397_right := by decide +kernel

private def box12112_7_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram397_left.bind (run row12112Orientation.signs 2 0x93629271))).map Grid.toRows)
private def box12112_7_gram398_run0 : Option (Grid 12) := box12112_7_gram398_run0Rows.map Grid.ofRows
private theorem box12112_7_gram398_run0_eq : (box12112_7_gram397_left.bind (run row12112Orientation.signs 2 0x93629271)) = box12112_7_gram398_run0 := by decide +kernel

private theorem box12112_7_gram398_run : box12112_7_gram397_left.bind (run row12112Orientation.signs 2 0x93629271) = box12112_7_gram398_run0 :=
  box12112_7_gram398_run0_eq

private def box12112_7_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram398_run0 0 0 2 8 (-132375370416800) false).map Grid.toRows)
private def box12112_7_gram398_left : Option (Grid 12) := box12112_7_gram398_leftRows.map Grid.ofRows
private theorem box12112_7_gram398_left_eq : splitChild? row12112Orientation.signs box12112_7_gram398_run0 0 0 2 8 (-132375370416800) false = box12112_7_gram398_left := by decide +kernel

private def box12112_7_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram398_run0 0 0 2 8 (-132375370416800) true).map Grid.toRows)
private def box12112_7_gram398_right : Option (Grid 12) := box12112_7_gram398_rightRows.map Grid.ofRows
private theorem box12112_7_gram398_right_eq : splitChild? row12112Orientation.signs box12112_7_gram398_run0 0 0 2 8 (-132375370416800) true = box12112_7_gram398_right := by decide +kernel

private def box12112_7_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram398_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_7_gram399_run0 : Option (Grid 12) := box12112_7_gram399_run0Rows.map Grid.ofRows
private theorem box12112_7_gram399_run0_eq : (box12112_7_gram398_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_7_gram399_run0 := by decide +kernel

private theorem box12112_7_gram399_run : box12112_7_gram398_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_7_gram399_run0 :=
  box12112_7_gram399_run0_eq

def box12112_7_gram399 : Tree 12 := .close 1 0x8032
private theorem box12112_7_gram399_checked : box12112_7_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram398_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram399_run (by decide +kernel)

private def box12112_7_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram398_right.bind (run row12112Orientation.signs 7 0x9071703290317285918386928132))).map Grid.toRows)
private def box12112_7_gram400_run0 : Option (Grid 12) := box12112_7_gram400_run0Rows.map Grid.ofRows
private theorem box12112_7_gram400_run0_eq : (box12112_7_gram398_right.bind (run row12112Orientation.signs 7 0x9071703290317285918386928132)) = box12112_7_gram400_run0 := by decide +kernel

private theorem box12112_7_gram400_run : box12112_7_gram398_right.bind (run row12112Orientation.signs 7 0x9071703290317285918386928132) = box12112_7_gram400_run0 :=
  box12112_7_gram400_run0_eq

private def box12112_7_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram400_run0 0 0 3 6 (24322323144044) false).map Grid.toRows)
private def box12112_7_gram400_left : Option (Grid 12) := box12112_7_gram400_leftRows.map Grid.ofRows
private theorem box12112_7_gram400_left_eq : splitChild? row12112Orientation.signs box12112_7_gram400_run0 0 0 3 6 (24322323144044) false = box12112_7_gram400_left := by decide +kernel

private def box12112_7_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram400_run0 0 0 3 6 (24322323144044) true).map Grid.toRows)
private def box12112_7_gram400_right : Option (Grid 12) := box12112_7_gram400_rightRows.map Grid.ofRows
private theorem box12112_7_gram400_right_eq : splitChild? row12112Orientation.signs box12112_7_gram400_run0 0 0 3 6 (24322323144044) true = box12112_7_gram400_right := by decide +kernel

private def box12112_7_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram400_left.bind (run row12112Orientation.signs 32 0x632060988096908680636082905292719071869092869183806350639582658295629362905290718690928670635063958295629271907190318690768391839063706393628632763265326032))).map Grid.toRows)
private def box12112_7_gram401_run0 : Option (Grid 12) := box12112_7_gram401_run0Rows.map Grid.ofRows
private theorem box12112_7_gram401_run0_eq : (box12112_7_gram400_left.bind (run row12112Orientation.signs 32 0x632060988096908680636082905292719071869092869183806350639582658295629362905290718690928670635063958295629271907190318690768391839063706393628632763265326032)) = box12112_7_gram401_run0 := by decide +kernel

private def box12112_7_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram401_run0.bind (run row12112Orientation.signs 7 0x6320609880969086806360829052))).map Grid.toRows)
private def box12112_7_gram401_run32 : Option (Grid 12) := box12112_7_gram401_run32Rows.map Grid.ofRows
private theorem box12112_7_gram401_run32_eq : (box12112_7_gram401_run0.bind (run row12112Orientation.signs 7 0x6320609880969086806360829052)) = box12112_7_gram401_run32 := by decide +kernel

private theorem box12112_7_gram401_run : box12112_7_gram400_left.bind (run row12112Orientation.signs 39 0x632060988096908680636082905292719071869092869183806350639582658295629362905290718690928670635063958295629271907190318690768391839063706393628632763265326032) = box12112_7_gram401_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x632060988096908680636082905292719071869092869183806350639582658295629362905290718690928670635063958295629271907190318690768391839063706393628632763265326032 box12112_7_gram401_run0_eq (box12112_7_gram401_run32_eq)

def box12112_7_gram401 : Tree 12 := .close 39 0x632060988096908680636082905292719071869092869183806350639582658295629362905290718690928670635063958295629271907190318690768391839063706393628632763265326032
private theorem box12112_7_gram401_checked : box12112_7_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram400_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram401_run (by decide +kernel)

private def box12112_7_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram400_right.bind (run row12112Orientation.signs 7 0x4031439190717063936276326032))).map Grid.toRows)
private def box12112_7_gram402_run0 : Option (Grid 12) := box12112_7_gram402_run0Rows.map Grid.ofRows
private theorem box12112_7_gram402_run0_eq : (box12112_7_gram400_right.bind (run row12112Orientation.signs 7 0x4031439190717063936276326032)) = box12112_7_gram402_run0 := by decide +kernel

private theorem box12112_7_gram402_run : box12112_7_gram400_right.bind (run row12112Orientation.signs 7 0x4031439190717063936276326032) = box12112_7_gram402_run0 :=
  box12112_7_gram402_run0_eq

private def box12112_7_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram402_run0 0 0 2 3 (88335401330442) false).map Grid.toRows)
private def box12112_7_gram402_left : Option (Grid 12) := box12112_7_gram402_leftRows.map Grid.ofRows
private theorem box12112_7_gram402_left_eq : splitChild? row12112Orientation.signs box12112_7_gram402_run0 0 0 2 3 (88335401330442) false = box12112_7_gram402_left := by decide +kernel

private def box12112_7_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram402_run0 0 0 2 3 (88335401330442) true).map Grid.toRows)
private def box12112_7_gram402_right : Option (Grid 12) := box12112_7_gram402_rightRows.map Grid.ofRows
private theorem box12112_7_gram402_right_eq : splitChild? row12112Orientation.signs box12112_7_gram402_run0 0 0 2 3 (88335401330442) true = box12112_7_gram402_right := by decide +kernel

private def box12112_7_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram402_left.bind (run row12112Orientation.signs 20 0x91646491648164309183816384914391869091839362906281528632813261325132603292712130))).map Grid.toRows)
private def box12112_7_gram403_run0 : Option (Grid 12) := box12112_7_gram403_run0Rows.map Grid.ofRows
private theorem box12112_7_gram403_run0_eq : (box12112_7_gram402_left.bind (run row12112Orientation.signs 20 0x91646491648164309183816384914391869091839362906281528632813261325132603292712130)) = box12112_7_gram403_run0 := by decide +kernel

private theorem box12112_7_gram403_run : box12112_7_gram402_left.bind (run row12112Orientation.signs 20 0x91646491648164309183816384914391869091839362906281528632813261325132603292712130) = box12112_7_gram403_run0 :=
  box12112_7_gram403_run0_eq

def box12112_7_gram403 : Tree 12 := .close 20 0x91646491648164309183816384914391869091839362906281528632813261325132603292712130
private theorem box12112_7_gram403_checked : box12112_7_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram402_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram403_run (by decide +kernel)

private def box12112_7_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram402_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_7_gram404_run0 : Option (Grid 12) := box12112_7_gram404_run0Rows.map Grid.ofRows
private theorem box12112_7_gram404_run0_eq : (box12112_7_gram402_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_7_gram404_run0 := by decide +kernel

private theorem box12112_7_gram404_run : box12112_7_gram402_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_7_gram404_run0 :=
  box12112_7_gram404_run0_eq

def box12112_7_gram404 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_7_gram404_checked : box12112_7_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram402_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram404_run (by decide +kernel)

def box12112_7_gram402 : Tree 12 := .split 7 0x4031439190717063936276326032 2 3 (88335401330442) box12112_7_gram403 box12112_7_gram404
private theorem box12112_7_gram402_checked : box12112_7_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram400_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram402_run box12112_7_gram402_left_eq box12112_7_gram402_right_eq box12112_7_gram403_checked box12112_7_gram404_checked

def box12112_7_gram400 : Tree 12 := .split 7 0x9071703290317285918386928132 3 6 (24322323144044) box12112_7_gram401 box12112_7_gram402
private theorem box12112_7_gram400_checked : box12112_7_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram398_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram400_run box12112_7_gram400_left_eq box12112_7_gram400_right_eq box12112_7_gram401_checked box12112_7_gram402_checked

def box12112_7_gram398 : Tree 12 := .split 2 0x93629271 2 8 (-132375370416800) box12112_7_gram399 box12112_7_gram400
private theorem box12112_7_gram398_checked : box12112_7_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram397_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram398_run box12112_7_gram398_left_eq box12112_7_gram398_right_eq box12112_7_gram399_checked box12112_7_gram400_checked

private def box12112_7_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram397_right.bind (run row12112Orientation.signs 2 0x8653b162))).map Grid.toRows)
private def box12112_7_gram405_run0 : Option (Grid 12) := box12112_7_gram405_run0Rows.map Grid.ofRows
private theorem box12112_7_gram405_run0_eq : (box12112_7_gram397_right.bind (run row12112Orientation.signs 2 0x8653b162)) = box12112_7_gram405_run0 := by decide +kernel

private theorem box12112_7_gram405_run : box12112_7_gram397_right.bind (run row12112Orientation.signs 2 0x8653b162) = box12112_7_gram405_run0 :=
  box12112_7_gram405_run0_eq

private def box12112_7_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram405_run0 0 0 2 8 (-132375370416800) false).map Grid.toRows)
private def box12112_7_gram405_left : Option (Grid 12) := box12112_7_gram405_leftRows.map Grid.ofRows
private theorem box12112_7_gram405_left_eq : splitChild? row12112Orientation.signs box12112_7_gram405_run0 0 0 2 8 (-132375370416800) false = box12112_7_gram405_left := by decide +kernel

private def box12112_7_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram405_run0 0 0 2 8 (-132375370416800) true).map Grid.toRows)
private def box12112_7_gram405_right : Option (Grid 12) := box12112_7_gram405_rightRows.map Grid.ofRows
private theorem box12112_7_gram405_right_eq : splitChild? row12112Orientation.signs box12112_7_gram405_run0 0 0 2 8 (-132375370416800) true = box12112_7_gram405_right := by decide +kernel

private def box12112_7_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram405_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_7_gram406_run0 : Option (Grid 12) := box12112_7_gram406_run0Rows.map Grid.ofRows
private theorem box12112_7_gram406_run0_eq : (box12112_7_gram405_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_7_gram406_run0 := by decide +kernel

private theorem box12112_7_gram406_run : box12112_7_gram405_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_7_gram406_run0 :=
  box12112_7_gram406_run0_eq

def box12112_7_gram406 : Tree 12 := .close 1 0x8032
private theorem box12112_7_gram406_checked : box12112_7_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram405_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram406_run (by decide +kernel)

private def box12112_7_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram405_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263927172858132))).map Grid.toRows)
private def box12112_7_gram407_run0 : Option (Grid 12) := box12112_7_gram407_run0Rows.map Grid.ofRows
private theorem box12112_7_gram407_run0_eq : (box12112_7_gram405_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263927172858132)) = box12112_7_gram407_run0 := by decide +kernel

private theorem box12112_7_gram407_run : box12112_7_gram405_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263927172858132) = box12112_7_gram407_run0 :=
  box12112_7_gram407_run0_eq

private def box12112_7_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram407_run0 0 0 3 6 (48448096960337) false).map Grid.toRows)
private def box12112_7_gram407_left : Option (Grid 12) := box12112_7_gram407_leftRows.map Grid.ofRows
private theorem box12112_7_gram407_left_eq : splitChild? row12112Orientation.signs box12112_7_gram407_run0 0 0 3 6 (48448096960337) false = box12112_7_gram407_left := by decide +kernel

private def box12112_7_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram407_run0 0 0 3 6 (48448096960337) true).map Grid.toRows)
private def box12112_7_gram407_right : Option (Grid 12) := box12112_7_gram407_rightRows.map Grid.ofRows
private theorem box12112_7_gram407_right_eq : splitChild? row12112Orientation.signs box12112_7_gram407_run0 0 0 3 6 (48448096960337) true = box12112_7_gram407_right := by decide +kernel

private def box12112_7_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram407_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37240318690b263b372b263b37243919071a1949183b2637063b3729362906276326032))).map Grid.toRows)
private def box12112_7_gram408_run0 : Option (Grid 12) := box12112_7_gram408_run0Rows.map Grid.ofRows
private theorem box12112_7_gram408_run0_eq : (box12112_7_gram407_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37240318690b263b372b263b37243919071a1949183b2637063b3729362906276326032)) = box12112_7_gram408_run0 := by decide +kernel

private def box12112_7_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram408_run0.bind (run row12112Orientation.signs 3 0xb263b372b263))).map Grid.toRows)
private def box12112_7_gram408_run32 : Option (Grid 12) := box12112_7_gram408_run32Rows.map Grid.ofRows
private theorem box12112_7_gram408_run32_eq : (box12112_7_gram408_run0.bind (run row12112Orientation.signs 3 0xb263b372b263)) = box12112_7_gram408_run32 := by decide +kernel

private theorem box12112_7_gram408_run : box12112_7_gram407_left.bind (run row12112Orientation.signs 35 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37240318690b263b372b263b37243919071a1949183b2637063b3729362906276326032) = box12112_7_gram408_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37240318690b263b372b263b37243919071a1949183b2637063b3729362906276326032 box12112_7_gram408_run0_eq (box12112_7_gram408_run32_eq)

private def box12112_7_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram408_run32 0 0 2 3 (88335401330442) false).map Grid.toRows)
private def box12112_7_gram408_left : Option (Grid 12) := box12112_7_gram408_leftRows.map Grid.ofRows
private theorem box12112_7_gram408_left_eq : splitChild? row12112Orientation.signs box12112_7_gram408_run32 0 0 2 3 (88335401330442) false = box12112_7_gram408_left := by decide +kernel

private def box12112_7_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram408_run32 0 0 2 3 (88335401330442) true).map Grid.toRows)
private def box12112_7_gram408_right : Option (Grid 12) := box12112_7_gram408_rightRows.map Grid.ofRows
private theorem box12112_7_gram408_right_eq : splitChild? row12112Orientation.signs box12112_7_gram408_run32 0 0 2 3 (88335401330442) true = box12112_7_gram408_right := by decide +kernel

private def box12112_7_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram408_left.bind (run row12112Orientation.signs 32 0xb142b43242b14251432154ba51ba42a5b1a5b563b263b372b172a152b432a2b143915461b3214210b1a57285728391837183b563b263b372b172936281526532813261325132927175212130))).map Grid.toRows)
private def box12112_7_gram409_run0 : Option (Grid 12) := box12112_7_gram409_run0Rows.map Grid.ofRows
private theorem box12112_7_gram409_run0_eq : (box12112_7_gram408_left.bind (run row12112Orientation.signs 32 0xb142b43242b14251432154ba51ba42a5b1a5b563b263b372b172a152b432a2b143915461b3214210b1a57285728391837183b563b263b372b172936281526532813261325132927175212130)) = box12112_7_gram409_run0 := by decide +kernel

private def box12112_7_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram409_run0.bind (run row12112Orientation.signs 6 0xb142b43242b14251432154ba))).map Grid.toRows)
private def box12112_7_gram409_run32 : Option (Grid 12) := box12112_7_gram409_run32Rows.map Grid.ofRows
private theorem box12112_7_gram409_run32_eq : (box12112_7_gram409_run0.bind (run row12112Orientation.signs 6 0xb142b43242b14251432154ba)) = box12112_7_gram409_run32 := by decide +kernel

private theorem box12112_7_gram409_run : box12112_7_gram408_left.bind (run row12112Orientation.signs 38 0xb142b43242b14251432154ba51ba42a5b1a5b563b263b372b172a152b432a2b143915461b3214210b1a57285728391837183b563b263b372b172936281526532813261325132927175212130) = box12112_7_gram409_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb142b43242b14251432154ba51ba42a5b1a5b563b263b372b172a152b432a2b143915461b3214210b1a57285728391837183b563b263b372b172936281526532813261325132927175212130 box12112_7_gram409_run0_eq (box12112_7_gram409_run32_eq)

def box12112_7_gram409 : Tree 12 := .close 38 0xb142b43242b14251432154ba51ba42a5b1a5b563b263b372b172a152b432a2b143915461b3214210b1a57285728391837183b563b263b372b172936281526532813261325132927175212130
private theorem box12112_7_gram409_checked : box12112_7_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram408_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram409_run (by decide +kernel)

private def box12112_7_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram408_right.bind (run row12112Orientation.signs 7 0x6198819691838632813261322130))).map Grid.toRows)
private def box12112_7_gram410_run0 : Option (Grid 12) := box12112_7_gram410_run0Rows.map Grid.ofRows
private theorem box12112_7_gram410_run0_eq : (box12112_7_gram408_right.bind (run row12112Orientation.signs 7 0x6198819691838632813261322130)) = box12112_7_gram410_run0 := by decide +kernel

private theorem box12112_7_gram410_run : box12112_7_gram408_right.bind (run row12112Orientation.signs 7 0x6198819691838632813261322130) = box12112_7_gram410_run0 :=
  box12112_7_gram410_run0_eq

def box12112_7_gram410 : Tree 12 := .close 7 0x6198819691838632813261322130
private theorem box12112_7_gram410_checked : box12112_7_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram408_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram410_run (by decide +kernel)

def box12112_7_gram408 : Tree 12 := .split 35 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37240318690b263b372b263b37243919071a1949183b2637063b3729362906276326032 2 3 (88335401330442) box12112_7_gram409 box12112_7_gram410
private theorem box12112_7_gram408_checked : box12112_7_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram407_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram408_run box12112_7_gram408_left_eq box12112_7_gram408_right_eq box12112_7_gram409_checked box12112_7_gram410_checked

private def box12112_7_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram407_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b37290718690b2637063b372907176839183b26370639362906276326032))).map Grid.toRows)
private def box12112_7_gram411_run0 : Option (Grid 12) := box12112_7_gram411_run0Rows.map Grid.ofRows
private theorem box12112_7_gram411_run0_eq : (box12112_7_gram407_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b37290718690b2637063b372907176839183b26370639362906276326032)) = box12112_7_gram411_run0 := by decide +kernel

private theorem box12112_7_gram411_run : box12112_7_gram407_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b37290718690b2637063b372907176839183b26370639362906276326032) = box12112_7_gram411_run0 :=
  box12112_7_gram411_run0_eq

private def box12112_7_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram411_run0 0 0 2 3 (88335401330442) false).map Grid.toRows)
private def box12112_7_gram411_left : Option (Grid 12) := box12112_7_gram411_leftRows.map Grid.ofRows
private theorem box12112_7_gram411_left_eq : splitChild? row12112Orientation.signs box12112_7_gram411_run0 0 0 2 3 (88335401330442) false = box12112_7_gram411_left := by decide +kernel

private def box12112_7_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram411_run0 0 0 2 3 (88335401330442) true).map Grid.toRows)
private def box12112_7_gram411_right : Option (Grid 12) := box12112_7_gram411_rightRows.map Grid.ofRows
private theorem box12112_7_gram411_right_eq : splitChild? row12112Orientation.signs box12112_7_gram411_run0 0 0 2 3 (88335401330442) true = box12112_7_gram411_right := by decide +kernel

private def box12112_7_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram411_left.bind (run row12112Orientation.signs 19 0x21a551a4a1b2a152a2b15461a251b1a5a1949183b563b263b372b17265328132613251322130))).map Grid.toRows)
private def box12112_7_gram412_run0 : Option (Grid 12) := box12112_7_gram412_run0Rows.map Grid.ofRows
private theorem box12112_7_gram412_run0_eq : (box12112_7_gram411_left.bind (run row12112Orientation.signs 19 0x21a551a4a1b2a152a2b15461a251b1a5a1949183b563b263b372b17265328132613251322130)) = box12112_7_gram412_run0 := by decide +kernel

private theorem box12112_7_gram412_run : box12112_7_gram411_left.bind (run row12112Orientation.signs 19 0x21a551a4a1b2a152a2b15461a251b1a5a1949183b563b263b372b17265328132613251322130) = box12112_7_gram412_run0 :=
  box12112_7_gram412_run0_eq

def box12112_7_gram412 : Tree 12 := .close 19 0x21a551a4a1b2a152a2b15461a251b1a5a1949183b563b263b372b17265328132613251322130
private theorem box12112_7_gram412_checked : box12112_7_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram411_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram412_run (by decide +kernel)

private def box12112_7_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram411_right.bind (run row12112Orientation.signs 16 0x8196819391839362816261329271869032109286728390628632813260322130))).map Grid.toRows)
private def box12112_7_gram413_run0 : Option (Grid 12) := box12112_7_gram413_run0Rows.map Grid.ofRows
private theorem box12112_7_gram413_run0_eq : (box12112_7_gram411_right.bind (run row12112Orientation.signs 16 0x8196819391839362816261329271869032109286728390628632813260322130)) = box12112_7_gram413_run0 := by decide +kernel

private theorem box12112_7_gram413_run : box12112_7_gram411_right.bind (run row12112Orientation.signs 16 0x8196819391839362816261329271869032109286728390628632813260322130) = box12112_7_gram413_run0 :=
  box12112_7_gram413_run0_eq

def box12112_7_gram413 : Tree 12 := .close 16 0x8196819391839362816261329271869032109286728390628632813260322130
private theorem box12112_7_gram413_checked : box12112_7_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram411_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram413_run (by decide +kernel)

def box12112_7_gram411 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b372b263b372b263b37290718690b2637063b372907176839183b26370639362906276326032 2 3 (88335401330442) box12112_7_gram412 box12112_7_gram413
private theorem box12112_7_gram411_checked : box12112_7_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram407_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram411_run box12112_7_gram411_left_eq box12112_7_gram411_right_eq box12112_7_gram412_checked box12112_7_gram413_checked

def box12112_7_gram407 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b372b263927172858132 3 6 (48448096960337) box12112_7_gram408 box12112_7_gram411
private theorem box12112_7_gram407_checked : box12112_7_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram405_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram407_run box12112_7_gram407_left_eq box12112_7_gram407_right_eq box12112_7_gram408_checked box12112_7_gram411_checked

def box12112_7_gram405 : Tree 12 := .split 2 0x8653b162 2 8 (-132375370416800) box12112_7_gram406 box12112_7_gram407
private theorem box12112_7_gram405_checked : box12112_7_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram397_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram405_run box12112_7_gram405_left_eq box12112_7_gram405_right_eq box12112_7_gram406_checked box12112_7_gram407_checked

def box12112_7_gram397 : Tree 12 := .split 5 0x75215132516265326132 3 6 (36385210052191) box12112_7_gram398 box12112_7_gram405
private theorem box12112_7_gram397_checked : box12112_7_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram396_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram397_run box12112_7_gram397_left_eq box12112_7_gram397_right_eq box12112_7_gram398_checked box12112_7_gram405_checked

private def box12112_7_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram396_right.bind (run row12112Orientation.signs 7 0x9271917275215132516265326132))).map Grid.toRows)
private def box12112_7_gram414_run0 : Option (Grid 12) := box12112_7_gram414_run0Rows.map Grid.ofRows
private theorem box12112_7_gram414_run0_eq : (box12112_7_gram396_right.bind (run row12112Orientation.signs 7 0x9271917275215132516265326132)) = box12112_7_gram414_run0 := by decide +kernel

private theorem box12112_7_gram414_run : box12112_7_gram396_right.bind (run row12112Orientation.signs 7 0x9271917275215132516265326132) = box12112_7_gram414_run0 :=
  box12112_7_gram414_run0_eq

private def box12112_7_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram414_run0 0 0 3 6 (84636757684777) false).map Grid.toRows)
private def box12112_7_gram414_left : Option (Grid 12) := box12112_7_gram414_leftRows.map Grid.ofRows
private theorem box12112_7_gram414_left_eq : splitChild? row12112Orientation.signs box12112_7_gram414_run0 0 0 3 6 (84636757684777) false = box12112_7_gram414_left := by decide +kernel

private def box12112_7_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram414_run0 0 0 3 6 (84636757684777) true).map Grid.toRows)
private def box12112_7_gram414_right : Option (Grid 12) := box12112_7_gram414_rightRows.map Grid.ofRows
private theorem box12112_7_gram414_right_eq : splitChild? row12112Orientation.signs box12112_7_gram414_run0 0 0 3 6 (84636757684777) true = box12112_7_gram414_right := by decide +kernel

private def box12112_7_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram414_left.bind (run row12112Orientation.signs 2 0xb1626132))).map Grid.toRows)
private def box12112_7_gram415_run0 : Option (Grid 12) := box12112_7_gram415_run0Rows.map Grid.ofRows
private theorem box12112_7_gram415_run0_eq : (box12112_7_gram414_left.bind (run row12112Orientation.signs 2 0xb1626132)) = box12112_7_gram415_run0 := by decide +kernel

private theorem box12112_7_gram415_run : box12112_7_gram414_left.bind (run row12112Orientation.signs 2 0xb1626132) = box12112_7_gram415_run0 :=
  box12112_7_gram415_run0_eq

private def box12112_7_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram415_run0 0 0 2 8 (-132375370416800) false).map Grid.toRows)
private def box12112_7_gram415_left : Option (Grid 12) := box12112_7_gram415_leftRows.map Grid.ofRows
private theorem box12112_7_gram415_left_eq : splitChild? row12112Orientation.signs box12112_7_gram415_run0 0 0 2 8 (-132375370416800) false = box12112_7_gram415_left := by decide +kernel

private def box12112_7_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram415_run0 0 0 2 8 (-132375370416800) true).map Grid.toRows)
private def box12112_7_gram415_right : Option (Grid 12) := box12112_7_gram415_rightRows.map Grid.ofRows
private theorem box12112_7_gram415_right_eq : splitChild? row12112Orientation.signs box12112_7_gram415_run0 0 0 2 8 (-132375370416800) true = box12112_7_gram415_right := by decide +kernel

private def box12112_7_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram415_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_7_gram416_run0 : Option (Grid 12) := box12112_7_gram416_run0Rows.map Grid.ofRows
private theorem box12112_7_gram416_run0_eq : (box12112_7_gram415_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_7_gram416_run0 := by decide +kernel

private theorem box12112_7_gram416_run : box12112_7_gram415_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_7_gram416_run0 :=
  box12112_7_gram416_run0_eq

def box12112_7_gram416 : Tree 12 := .close 1 0x8032
private theorem box12112_7_gram416_checked : box12112_7_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram415_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram416_run (by decide +kernel)

private def box12112_7_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram415_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_7_gram417_run0 : Option (Grid 12) := box12112_7_gram417_run0Rows.map Grid.ofRows
private theorem box12112_7_gram417_run0_eq : (box12112_7_gram415_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_7_gram417_run0 := by decide +kernel

private theorem box12112_7_gram417_run : box12112_7_gram415_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_7_gram417_run0 :=
  box12112_7_gram417_run0_eq

private def box12112_7_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram417_run0 0 0 3 6 (72573870776630) false).map Grid.toRows)
private def box12112_7_gram417_left : Option (Grid 12) := box12112_7_gram417_leftRows.map Grid.ofRows
private theorem box12112_7_gram417_left_eq : splitChild? row12112Orientation.signs box12112_7_gram417_run0 0 0 3 6 (72573870776630) false = box12112_7_gram417_left := by decide +kernel

private def box12112_7_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram417_run0 0 0 3 6 (72573870776630) true).map Grid.toRows)
private def box12112_7_gram417_right : Option (Grid 12) := box12112_7_gram417_rightRows.map Grid.ofRows
private theorem box12112_7_gram417_right_eq : splitChild? row12112Orientation.signs box12112_7_gram417_run0 0 0 3 6 (72573870776630) true = box12112_7_gram417_right := by decide +kernel

private def box12112_7_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram417_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b372b263b372b263))).map Grid.toRows)
private def box12112_7_gram418_run0 : Option (Grid 12) := box12112_7_gram418_run0Rows.map Grid.ofRows
private theorem box12112_7_gram418_run0_eq : (box12112_7_gram417_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b372b263b372b263)) = box12112_7_gram418_run0 := by decide +kernel

private theorem box12112_7_gram418_run : box12112_7_gram417_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b372b263b372b263) = box12112_7_gram418_run0 :=
  box12112_7_gram418_run0_eq

private def box12112_7_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram418_run0 0 0 2 3 (88335401330442) false).map Grid.toRows)
private def box12112_7_gram418_left : Option (Grid 12) := box12112_7_gram418_leftRows.map Grid.ofRows
private theorem box12112_7_gram418_left_eq : splitChild? row12112Orientation.signs box12112_7_gram418_run0 0 0 2 3 (88335401330442) false = box12112_7_gram418_left := by decide +kernel

private def box12112_7_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram418_run0 0 0 2 3 (88335401330442) true).map Grid.toRows)
private def box12112_7_gram418_right : Option (Grid 12) := box12112_7_gram418_rightRows.map Grid.ofRows
private theorem box12112_7_gram418_right_eq : splitChild? row12112Orientation.signs box12112_7_gram418_run0 0 0 2 3 (88335401330442) true = box12112_7_gram418_right := by decide +kernel

private def box12112_7_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram418_left.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b17291626532613251322130))).map Grid.toRows)
private def box12112_7_gram419_run0 : Option (Grid 12) := box12112_7_gram419_run0Rows.map Grid.ofRows
private theorem box12112_7_gram419_run0_eq : (box12112_7_gram418_left.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b17291626532613251322130)) = box12112_7_gram419_run0 := by decide +kernel

private theorem box12112_7_gram419_run : box12112_7_gram418_left.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b17291626532613251322130) = box12112_7_gram419_run0 :=
  box12112_7_gram419_run0_eq

def box12112_7_gram419 : Tree 12 := .close 16 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b17291626532613251322130
private theorem box12112_7_gram419_checked : box12112_7_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram418_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram419_run (by decide +kernel)

private def box12112_7_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram418_right.bind (run row12112Orientation.signs 32 0x326442b3b2634263b372436242b164916451435142512130321054bab1a5728572839183b563b2634253b372b17293626532b4328132613251324391546175212130421032107285a19472839183b2634253b37293626532813261325132927175212130))).map Grid.toRows)
private def box12112_7_gram420_run0 : Option (Grid 12) := box12112_7_gram420_run0Rows.map Grid.ofRows
private theorem box12112_7_gram420_run0_eq : (box12112_7_gram418_right.bind (run row12112Orientation.signs 32 0x326442b3b2634263b372436242b164916451435142512130321054bab1a5728572839183b563b2634253b372b17293626532b4328132613251324391546175212130421032107285a19472839183b2634253b37293626532813261325132927175212130)) = box12112_7_gram420_run0 := by decide +kernel

private def box12112_7_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram420_run0.bind (run row12112Orientation.signs 18 0x326442b3b2634263b372436242b164916451435142512130321054bab1a5728572839183))).map Grid.toRows)
private def box12112_7_gram420_run32 : Option (Grid 12) := box12112_7_gram420_run32Rows.map Grid.ofRows
private theorem box12112_7_gram420_run32_eq : (box12112_7_gram420_run0.bind (run row12112Orientation.signs 18 0x326442b3b2634263b372436242b164916451435142512130321054bab1a5728572839183)) = box12112_7_gram420_run32 := by decide +kernel

private theorem box12112_7_gram420_run : box12112_7_gram418_right.bind (run row12112Orientation.signs 50 0x326442b3b2634263b372436242b164916451435142512130321054bab1a5728572839183b563b2634253b372b17293626532b4328132613251324391546175212130421032107285a19472839183b2634253b37293626532813261325132927175212130) = box12112_7_gram420_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x326442b3b2634263b372436242b164916451435142512130321054bab1a5728572839183b563b2634253b372b17293626532b4328132613251324391546175212130421032107285a19472839183b2634253b37293626532813261325132927175212130 box12112_7_gram420_run0_eq (box12112_7_gram420_run32_eq)

def box12112_7_gram420 : Tree 12 := .close 50 0x326442b3b2634263b372436242b164916451435142512130321054bab1a5728572839183b563b2634253b372b17293626532b4328132613251324391546175212130421032107285a19472839183b2634253b37293626532813261325132927175212130
private theorem box12112_7_gram420_checked : box12112_7_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram418_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram420_run (by decide +kernel)

def box12112_7_gram418 : Tree 12 := .split 13 0xb263b372b263b372b263b372b263b372b263b372b263b372b263 2 3 (88335401330442) box12112_7_gram419 box12112_7_gram420
private theorem box12112_7_gram418_checked : box12112_7_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram417_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram418_run box12112_7_gram418_left_eq box12112_7_gram418_right_eq box12112_7_gram419_checked box12112_7_gram420_checked

private def box12112_7_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram417_right.bind (run row12112Orientation.signs 14 0xb263b372b263b3724031b263b3724391a1947683b263936291626132))).map Grid.toRows)
private def box12112_7_gram421_run0 : Option (Grid 12) := box12112_7_gram421_run0Rows.map Grid.ofRows
private theorem box12112_7_gram421_run0_eq : (box12112_7_gram417_right.bind (run row12112Orientation.signs 14 0xb263b372b263b3724031b263b3724391a1947683b263936291626132)) = box12112_7_gram421_run0 := by decide +kernel

private theorem box12112_7_gram421_run : box12112_7_gram417_right.bind (run row12112Orientation.signs 14 0xb263b372b263b3724031b263b3724391a1947683b263936291626132) = box12112_7_gram421_run0 :=
  box12112_7_gram421_run0_eq

private def box12112_7_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram421_run0 0 0 2 3 (88335401330442) false).map Grid.toRows)
private def box12112_7_gram421_left : Option (Grid 12) := box12112_7_gram421_leftRows.map Grid.ofRows
private theorem box12112_7_gram421_left_eq : splitChild? row12112Orientation.signs box12112_7_gram421_run0 0 0 2 3 (88335401330442) false = box12112_7_gram421_left := by decide +kernel

private def box12112_7_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram421_run0 0 0 2 3 (88335401330442) true).map Grid.toRows)
private def box12112_7_gram421_right : Option (Grid 12) := box12112_7_gram421_rightRows.map Grid.ofRows
private theorem box12112_7_gram421_right_eq : splitChild? row12112Orientation.signs box12112_7_gram421_run0 0 0 2 3 (88335401330442) true = box12112_7_gram421_right := by decide +kernel

private def box12112_7_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram421_left.bind (run row12112Orientation.signs 13 0xb1a2a152a2b1a25151bab1a5b563b263b372b172653251322130))).map Grid.toRows)
private def box12112_7_gram422_run0 : Option (Grid 12) := box12112_7_gram422_run0Rows.map Grid.ofRows
private theorem box12112_7_gram422_run0_eq : (box12112_7_gram421_left.bind (run row12112Orientation.signs 13 0xb1a2a152a2b1a25151bab1a5b563b263b372b172653251322130)) = box12112_7_gram422_run0 := by decide +kernel

private theorem box12112_7_gram422_run : box12112_7_gram421_left.bind (run row12112Orientation.signs 13 0xb1a2a152a2b1a25151bab1a5b563b263b372b172653251322130) = box12112_7_gram422_run0 :=
  box12112_7_gram422_run0_eq

def box12112_7_gram422 : Tree 12 := .close 13 0xb1a2a152a2b1a25151bab1a5b563b263b372b172653251322130
private theorem box12112_7_gram422_checked : box12112_7_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram421_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram422_run (by decide +kernel)

private def box12112_7_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram421_right.bind (run row12112Orientation.signs 29 0xb241b42142104096b1a5b563b263b372b17290626532b4326432513260329071432121304210321072837183b263706342539162813260322130))).map Grid.toRows)
private def box12112_7_gram423_run0 : Option (Grid 12) := box12112_7_gram423_run0Rows.map Grid.ofRows
private theorem box12112_7_gram423_run0_eq : (box12112_7_gram421_right.bind (run row12112Orientation.signs 29 0xb241b42142104096b1a5b563b263b372b17290626532b4326432513260329071432121304210321072837183b263706342539162813260322130)) = box12112_7_gram423_run0 := by decide +kernel

private theorem box12112_7_gram423_run : box12112_7_gram421_right.bind (run row12112Orientation.signs 29 0xb241b42142104096b1a5b563b263b372b17290626532b4326432513260329071432121304210321072837183b263706342539162813260322130) = box12112_7_gram423_run0 :=
  box12112_7_gram423_run0_eq

def box12112_7_gram423 : Tree 12 := .close 29 0xb241b42142104096b1a5b563b263b372b17290626532b4326432513260329071432121304210321072837183b263706342539162813260322130
private theorem box12112_7_gram423_checked : box12112_7_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram421_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram423_run (by decide +kernel)

def box12112_7_gram421 : Tree 12 := .split 14 0xb263b372b263b3724031b263b3724391a1947683b263936291626132 2 3 (88335401330442) box12112_7_gram422 box12112_7_gram423
private theorem box12112_7_gram421_checked : box12112_7_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram417_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram421_run box12112_7_gram421_left_eq box12112_7_gram421_right_eq box12112_7_gram422_checked box12112_7_gram423_checked

def box12112_7_gram417 : Tree 12 := .split 1 0x7285 3 6 (72573870776630) box12112_7_gram418 box12112_7_gram421
private theorem box12112_7_gram417_checked : box12112_7_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram415_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram417_run box12112_7_gram417_left_eq box12112_7_gram417_right_eq box12112_7_gram418_checked box12112_7_gram421_checked

def box12112_7_gram415 : Tree 12 := .split 2 0xb1626132 2 8 (-132375370416800) box12112_7_gram416 box12112_7_gram417
private theorem box12112_7_gram415_checked : box12112_7_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram414_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram415_run box12112_7_gram415_left_eq box12112_7_gram415_right_eq box12112_7_gram416_checked box12112_7_gram417_checked

private def box12112_7_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram414_right.bind (run row12112Orientation.signs 5 0xb120a194b06391626132))).map Grid.toRows)
private def box12112_7_gram424_run0 : Option (Grid 12) := box12112_7_gram424_run0Rows.map Grid.ofRows
private theorem box12112_7_gram424_run0_eq : (box12112_7_gram414_right.bind (run row12112Orientation.signs 5 0xb120a194b06391626132)) = box12112_7_gram424_run0 := by decide +kernel

private theorem box12112_7_gram424_run : box12112_7_gram414_right.bind (run row12112Orientation.signs 5 0xb120a194b06391626132) = box12112_7_gram424_run0 :=
  box12112_7_gram424_run0_eq

private def box12112_7_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram424_run0 0 0 2 8 (-132375370416800) false).map Grid.toRows)
private def box12112_7_gram424_left : Option (Grid 12) := box12112_7_gram424_leftRows.map Grid.ofRows
private theorem box12112_7_gram424_left_eq : splitChild? row12112Orientation.signs box12112_7_gram424_run0 0 0 2 8 (-132375370416800) false = box12112_7_gram424_left := by decide +kernel

private def box12112_7_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram424_run0 0 0 2 8 (-132375370416800) true).map Grid.toRows)
private def box12112_7_gram424_right : Option (Grid 12) := box12112_7_gram424_rightRows.map Grid.ofRows
private theorem box12112_7_gram424_right_eq : splitChild? row12112Orientation.signs box12112_7_gram424_run0 0 0 2 8 (-132375370416800) true = box12112_7_gram424_right := by decide +kernel

private def box12112_7_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram424_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_7_gram425_run0 : Option (Grid 12) := box12112_7_gram425_run0Rows.map Grid.ofRows
private theorem box12112_7_gram425_run0_eq : (box12112_7_gram424_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_7_gram425_run0 := by decide +kernel

private theorem box12112_7_gram425_run : box12112_7_gram424_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_7_gram425_run0 :=
  box12112_7_gram425_run0_eq

def box12112_7_gram425 : Tree 12 := .close 1 0x8032
private theorem box12112_7_gram425_checked : box12112_7_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram424_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram425_run (by decide +kernel)

private theorem box12112_7_gram426_run : box12112_7_gram424_right.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram424_right :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram424_right

private def box12112_7_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram424_right 0 0 3 6 (96699644592924) false).map Grid.toRows)
private def box12112_7_gram426_left : Option (Grid 12) := box12112_7_gram426_leftRows.map Grid.ofRows
private theorem box12112_7_gram426_left_eq : splitChild? row12112Orientation.signs box12112_7_gram424_right 0 0 3 6 (96699644592924) false = box12112_7_gram426_left := by decide +kernel

private def box12112_7_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram424_right 0 0 3 6 (96699644592924) true).map Grid.toRows)
private def box12112_7_gram426_right : Option (Grid 12) := box12112_7_gram426_rightRows.map Grid.ofRows
private theorem box12112_7_gram426_right_eq : splitChild? row12112Orientation.signs box12112_7_gram424_right 0 0 3 6 (96699644592924) true = box12112_7_gram426_right := by decide +kernel

private def box12112_7_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram426_left.bind (run row12112Orientation.signs 13 0xb263b372b263b37242107285b263403143917683936291626132))).map Grid.toRows)
private def box12112_7_gram427_run0 : Option (Grid 12) := box12112_7_gram427_run0Rows.map Grid.ofRows
private theorem box12112_7_gram427_run0_eq : (box12112_7_gram426_left.bind (run row12112Orientation.signs 13 0xb263b372b263b37242107285b263403143917683936291626132)) = box12112_7_gram427_run0 := by decide +kernel

private theorem box12112_7_gram427_run : box12112_7_gram426_left.bind (run row12112Orientation.signs 13 0xb263b372b263b37242107285b263403143917683936291626132) = box12112_7_gram427_run0 :=
  box12112_7_gram427_run0_eq

private def box12112_7_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram427_run0 0 0 2 3 (88335401330442) false).map Grid.toRows)
private def box12112_7_gram427_left : Option (Grid 12) := box12112_7_gram427_leftRows.map Grid.ofRows
private theorem box12112_7_gram427_left_eq : splitChild? row12112Orientation.signs box12112_7_gram427_run0 0 0 2 3 (88335401330442) false = box12112_7_gram427_left := by decide +kernel

private def box12112_7_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram427_run0 0 0 2 3 (88335401330442) true).map Grid.toRows)
private def box12112_7_gram427_right : Option (Grid 12) := box12112_7_gram427_rightRows.map Grid.ofRows
private theorem box12112_7_gram427_right_eq : splitChild? row12112Orientation.signs box12112_7_gram427_run0 0 0 2 3 (88335401330442) true = box12112_7_gram427_right := by decide +kernel

private def box12112_7_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram427_left.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5b563b263b372b172b362653251322130))).map Grid.toRows)
private def box12112_7_gram428_run0 : Option (Grid 12) := box12112_7_gram428_run0Rows.map Grid.ofRows
private theorem box12112_7_gram428_run0_eq : (box12112_7_gram427_left.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5b563b263b372b172b362653251322130)) = box12112_7_gram428_run0 := by decide +kernel

private theorem box12112_7_gram428_run : box12112_7_gram427_left.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5b563b263b372b172b362653251322130) = box12112_7_gram428_run0 :=
  box12112_7_gram428_run0_eq

def box12112_7_gram428 : Tree 12 := .close 14 0xb1a2a152a2b1a25151bab1a5b563b263b372b172b362653251322130
private theorem box12112_7_gram428_checked : box12112_7_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram427_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram428_run (by decide +kernel)

private def box12112_7_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram427_right.bind (run row12112Orientation.signs 32 0xb42142104096b19442b3b263b972b372b172b962b3629062b4326032927190714321643042302130321072837183b26370634253b372b36281326032403143212130))).map Grid.toRows)
private def box12112_7_gram429_run0 : Option (Grid 12) := box12112_7_gram429_run0Rows.map Grid.ofRows
private theorem box12112_7_gram429_run0_eq : (box12112_7_gram427_right.bind (run row12112Orientation.signs 32 0xb42142104096b19442b3b263b972b372b172b962b3629062b4326032927190714321643042302130321072837183b26370634253b372b36281326032403143212130)) = box12112_7_gram429_run0 := by decide +kernel

private def box12112_7_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram429_run0.bind (run row12112Orientation.signs 1 0xb421))).map Grid.toRows)
private def box12112_7_gram429_run32 : Option (Grid 12) := box12112_7_gram429_run32Rows.map Grid.ofRows
private theorem box12112_7_gram429_run32_eq : (box12112_7_gram429_run0.bind (run row12112Orientation.signs 1 0xb421)) = box12112_7_gram429_run32 := by decide +kernel

private theorem box12112_7_gram429_run : box12112_7_gram427_right.bind (run row12112Orientation.signs 33 0xb42142104096b19442b3b263b972b372b172b962b3629062b4326032927190714321643042302130321072837183b26370634253b372b36281326032403143212130) = box12112_7_gram429_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb42142104096b19442b3b263b972b372b172b962b3629062b4326032927190714321643042302130321072837183b26370634253b372b36281326032403143212130 box12112_7_gram429_run0_eq (box12112_7_gram429_run32_eq)

def box12112_7_gram429 : Tree 12 := .close 33 0xb42142104096b19442b3b263b972b372b172b962b3629062b4326032927190714321643042302130321072837183b26370634253b372b36281326032403143212130
private theorem box12112_7_gram429_checked : box12112_7_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram427_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram429_run (by decide +kernel)

def box12112_7_gram427 : Tree 12 := .split 13 0xb263b372b263b37242107285b263403143917683936291626132 2 3 (88335401330442) box12112_7_gram428 box12112_7_gram429
private theorem box12112_7_gram427_checked : box12112_7_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram426_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram427_run box12112_7_gram427_left_eq box12112_7_gram427_right_eq box12112_7_gram428_checked box12112_7_gram429_checked

private def box12112_7_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram426_right.bind (run row12112Orientation.signs 30 0xa2b8a8b5b873b563b372b3624031b263b372b263b372b362b263b372b3624391b263b372b263b372b362936272857563b26372637683916265326132))).map Grid.toRows)
private def box12112_7_gram430_run0 : Option (Grid 12) := box12112_7_gram430_run0Rows.map Grid.ofRows
private theorem box12112_7_gram430_run0_eq : (box12112_7_gram426_right.bind (run row12112Orientation.signs 30 0xa2b8a8b5b873b563b372b3624031b263b372b263b372b362b263b372b3624391b263b372b263b372b362936272857563b26372637683916265326132)) = box12112_7_gram430_run0 := by decide +kernel

private theorem box12112_7_gram430_run : box12112_7_gram426_right.bind (run row12112Orientation.signs 30 0xa2b8a8b5b873b563b372b3624031b263b372b263b372b362b263b372b3624391b263b372b263b372b362936272857563b26372637683916265326132) = box12112_7_gram430_run0 :=
  box12112_7_gram430_run0_eq

private def box12112_7_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram430_run0 0 0 2 3 (88335401330442) false).map Grid.toRows)
private def box12112_7_gram430_left : Option (Grid 12) := box12112_7_gram430_leftRows.map Grid.ofRows
private theorem box12112_7_gram430_left_eq : splitChild? row12112Orientation.signs box12112_7_gram430_run0 0 0 2 3 (88335401330442) false = box12112_7_gram430_left := by decide +kernel

private def box12112_7_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram430_run0 0 0 2 3 (88335401330442) true).map Grid.toRows)
private def box12112_7_gram430_right : Option (Grid 12) := box12112_7_gram430_rightRows.map Grid.ofRows
private theorem box12112_7_gram430_right_eq : splitChild? row12112Orientation.signs box12112_7_gram430_run0 0 0 2 3 (88335401330442) true = box12112_7_gram430_right := by decide +kernel

private def box12112_7_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram430_left.bind (run row12112Orientation.signs 28 0xb941b421b980b48042304210b1a4b873b2638453b372b172b962b3629162b0629062a152b43261325132b032603292714031432121304210))).map Grid.toRows)
private def box12112_7_gram431_run0 : Option (Grid 12) := box12112_7_gram431_run0Rows.map Grid.ofRows
private theorem box12112_7_gram431_run0_eq : (box12112_7_gram430_left.bind (run row12112Orientation.signs 28 0xb941b421b980b48042304210b1a4b873b2638453b372b172b962b3629162b0629062a152b43261325132b032603292714031432121304210)) = box12112_7_gram431_run0 := by decide +kernel

private theorem box12112_7_gram431_run : box12112_7_gram430_left.bind (run row12112Orientation.signs 28 0xb941b421b980b48042304210b1a4b873b2638453b372b172b962b3629162b0629062a152b43261325132b032603292714031432121304210) = box12112_7_gram431_run0 :=
  box12112_7_gram431_run0_eq

def box12112_7_gram431 : Tree 12 := .close 28 0xb941b421b980b48042304210b1a4b873b2638453b372b172b962b3629162b0629062a152b43261325132b032603292714031432121304210
private theorem box12112_7_gram431_checked : box12112_7_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram430_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram431_run (by decide +kernel)

private def box12112_7_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram430_right.bind (run row12112Orientation.signs 20 0xb194b982b172b962b43242b1927143514251321054ba72837183b432b13281325132432121304210))).map Grid.toRows)
private def box12112_7_gram432_run0 : Option (Grid 12) := box12112_7_gram432_run0Rows.map Grid.ofRows
private theorem box12112_7_gram432_run0_eq : (box12112_7_gram430_right.bind (run row12112Orientation.signs 20 0xb194b982b172b962b43242b1927143514251321054ba72837183b432b13281325132432121304210)) = box12112_7_gram432_run0 := by decide +kernel

private theorem box12112_7_gram432_run : box12112_7_gram430_right.bind (run row12112Orientation.signs 20 0xb194b982b172b962b43242b1927143514251321054ba72837183b432b13281325132432121304210) = box12112_7_gram432_run0 :=
  box12112_7_gram432_run0_eq

def box12112_7_gram432 : Tree 12 := .close 20 0xb194b982b172b962b43242b1927143514251321054ba72837183b432b13281325132432121304210
private theorem box12112_7_gram432_checked : box12112_7_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram430_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram432_run (by decide +kernel)

def box12112_7_gram430 : Tree 12 := .split 30 0xa2b8a8b5b873b563b372b3624031b263b372b263b372b362b263b372b3624391b263b372b263b372b362936272857563b26372637683916265326132 2 3 (88335401330442) box12112_7_gram431 box12112_7_gram432
private theorem box12112_7_gram430_checked : box12112_7_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram426_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram430_run box12112_7_gram430_left_eq box12112_7_gram430_right_eq box12112_7_gram431_checked box12112_7_gram432_checked

def box12112_7_gram426 : Tree 12 := .split 0 0x0 3 6 (96699644592924) box12112_7_gram427 box12112_7_gram430
private theorem box12112_7_gram426_checked : box12112_7_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram424_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram426_run box12112_7_gram426_left_eq box12112_7_gram426_right_eq box12112_7_gram427_checked box12112_7_gram430_checked

def box12112_7_gram424 : Tree 12 := .split 5 0xb120a194b06391626132 2 8 (-132375370416800) box12112_7_gram425 box12112_7_gram426
private theorem box12112_7_gram424_checked : box12112_7_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram414_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram424_run box12112_7_gram424_left_eq box12112_7_gram424_right_eq box12112_7_gram425_checked box12112_7_gram426_checked

def box12112_7_gram414 : Tree 12 := .split 7 0x9271917275215132516265326132 3 6 (84636757684777) box12112_7_gram415 box12112_7_gram424
private theorem box12112_7_gram414_checked : box12112_7_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram396_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram414_run box12112_7_gram414_left_eq box12112_7_gram414_right_eq box12112_7_gram415_checked box12112_7_gram424_checked

def box12112_7_gram396 : Tree 12 := .split 15 0x728332102130321021303210613021303210425365826032823172302130 3 6 (60510983868484) box12112_7_gram397 box12112_7_gram414
theorem box12112_7_gram396_checked : box12112_7_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram306_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram396_run box12112_7_gram396_left_eq box12112_7_gram396_right_eq box12112_7_gram397_checked box12112_7_gram414_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
