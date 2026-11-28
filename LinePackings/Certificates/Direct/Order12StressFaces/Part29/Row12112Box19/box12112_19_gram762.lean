module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_19_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram714_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_19_gram762_run0 : Option (Grid 12) := box12112_19_gram762_run0Rows.map Grid.ofRows
private theorem box12112_19_gram762_run0_eq : (box12112_19_gram714_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_19_gram762_run0 := by decide +kernel

private theorem box12112_19_gram762_run : box12112_19_gram714_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_19_gram762_run0 :=
  box12112_19_gram762_run0_eq

private def box12112_19_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram762_run0 0 0 2 8 (-69766550867537) false).map Grid.toRows)
private def box12112_19_gram762_left : Option (Grid 12) := box12112_19_gram762_leftRows.map Grid.ofRows
private theorem box12112_19_gram762_left_eq : splitChild? row12112Orientation.signs box12112_19_gram762_run0 0 0 2 8 (-69766550867537) false = box12112_19_gram762_left := by decide +kernel

private def box12112_19_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram762_run0 0 0 2 8 (-69766550867537) true).map Grid.toRows)
private def box12112_19_gram762_right : Option (Grid 12) := box12112_19_gram762_rightRows.map Grid.ofRows
private theorem box12112_19_gram762_right_eq : splitChild? row12112Orientation.signs box12112_19_gram762_run0 0 0 2 8 (-69766550867537) true = box12112_19_gram762_right := by decide +kernel

private def box12112_19_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram762_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_19_gram763_run0 : Option (Grid 12) := box12112_19_gram763_run0Rows.map Grid.ofRows
private theorem box12112_19_gram763_run0_eq : (box12112_19_gram762_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_19_gram763_run0 := by decide +kernel

private theorem box12112_19_gram763_run : box12112_19_gram762_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_19_gram763_run0 :=
  box12112_19_gram763_run0_eq

private def box12112_19_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram763_run0 0 0 2 3 (56181675176522) false).map Grid.toRows)
private def box12112_19_gram763_left : Option (Grid 12) := box12112_19_gram763_leftRows.map Grid.ofRows
private theorem box12112_19_gram763_left_eq : splitChild? row12112Orientation.signs box12112_19_gram763_run0 0 0 2 3 (56181675176522) false = box12112_19_gram763_left := by decide +kernel

private def box12112_19_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram763_run0 0 0 2 3 (56181675176522) true).map Grid.toRows)
private def box12112_19_gram763_right : Option (Grid 12) := box12112_19_gram763_rightRows.map Grid.ofRows
private theorem box12112_19_gram763_right_eq : splitChild? row12112Orientation.signs box12112_19_gram763_run0 0 0 2 3 (56181675176522) true = box12112_19_gram763_right := by decide +kernel

private def box12112_19_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram763_left.bind (run row12112Orientation.signs 2 0x76838632))).map Grid.toRows)
private def box12112_19_gram764_run0 : Option (Grid 12) := box12112_19_gram764_run0Rows.map Grid.ofRows
private theorem box12112_19_gram764_run0_eq : (box12112_19_gram763_left.bind (run row12112Orientation.signs 2 0x76838632)) = box12112_19_gram764_run0 := by decide +kernel

private theorem box12112_19_gram764_run : box12112_19_gram763_left.bind (run row12112Orientation.signs 2 0x76838632) = box12112_19_gram764_run0 :=
  box12112_19_gram764_run0_eq

private def box12112_19_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram764_run0 0 0 3 6 (88537680917979) false).map Grid.toRows)
private def box12112_19_gram764_left : Option (Grid 12) := box12112_19_gram764_leftRows.map Grid.ofRows
private theorem box12112_19_gram764_left_eq : splitChild? row12112Orientation.signs box12112_19_gram764_run0 0 0 3 6 (88537680917979) false = box12112_19_gram764_left := by decide +kernel

private def box12112_19_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram764_run0 0 0 3 6 (88537680917979) true).map Grid.toRows)
private def box12112_19_gram764_right : Option (Grid 12) := box12112_19_gram764_rightRows.map Grid.ofRows
private theorem box12112_19_gram764_right_eq : splitChild? row12112Orientation.signs box12112_19_gram764_run0 0 0 3 6 (88537680917979) true = box12112_19_gram764_right := by decide +kernel

private def box12112_19_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram764_left.bind (run row12112Orientation.signs 8 0x63203286608380628652863265326032))).map Grid.toRows)
private def box12112_19_gram765_run0 : Option (Grid 12) := box12112_19_gram765_run0Rows.map Grid.ofRows
private theorem box12112_19_gram765_run0_eq : (box12112_19_gram764_left.bind (run row12112Orientation.signs 8 0x63203286608380628652863265326032)) = box12112_19_gram765_run0 := by decide +kernel

private theorem box12112_19_gram765_run : box12112_19_gram764_left.bind (run row12112Orientation.signs 8 0x63203286608380628652863265326032) = box12112_19_gram765_run0 :=
  box12112_19_gram765_run0_eq

def box12112_19_gram765 : Tree 12 := .close 8 0x63203286608380628652863265326032
private theorem box12112_19_gram765_checked : box12112_19_gram765.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram764_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram765_run (by decide +kernel)

private def box12112_19_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram764_right.bind (run row12112Orientation.signs 10 0x3276768372838632763272858265756372636532))).map Grid.toRows)
private def box12112_19_gram766_run0 : Option (Grid 12) := box12112_19_gram766_run0Rows.map Grid.ofRows
private theorem box12112_19_gram766_run0_eq : (box12112_19_gram764_right.bind (run row12112Orientation.signs 10 0x3276768372838632763272858265756372636532)) = box12112_19_gram766_run0 := by decide +kernel

private theorem box12112_19_gram766_run : box12112_19_gram764_right.bind (run row12112Orientation.signs 10 0x3276768372838632763272858265756372636532) = box12112_19_gram766_run0 :=
  box12112_19_gram766_run0_eq

def box12112_19_gram766 : Tree 12 := .close 10 0x3276768372838632763272858265756372636532
private theorem box12112_19_gram766_checked : box12112_19_gram766.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram764_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram766_run (by decide +kernel)

def box12112_19_gram764 : Tree 12 := .split 2 0x76838632 3 6 (88537680917979) box12112_19_gram765 box12112_19_gram766
private theorem box12112_19_gram764_checked : box12112_19_gram764.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram763_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram764_run box12112_19_gram764_left_eq box12112_19_gram764_right_eq box12112_19_gram765_checked box12112_19_gram766_checked

private def box12112_19_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram763_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_19_gram767_run0 : Option (Grid 12) := box12112_19_gram767_run0Rows.map Grid.ofRows
private theorem box12112_19_gram767_run0_eq : (box12112_19_gram763_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_19_gram767_run0 := by decide +kernel

private theorem box12112_19_gram767_run : box12112_19_gram763_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_19_gram767_run0 :=
  box12112_19_gram767_run0_eq

private def box12112_19_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram767_run0 0 0 3 6 (88537680917979) false).map Grid.toRows)
private def box12112_19_gram767_left : Option (Grid 12) := box12112_19_gram767_leftRows.map Grid.ofRows
private theorem box12112_19_gram767_left_eq : splitChild? row12112Orientation.signs box12112_19_gram767_run0 0 0 3 6 (88537680917979) false = box12112_19_gram767_left := by decide +kernel

private def box12112_19_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram767_run0 0 0 3 6 (88537680917979) true).map Grid.toRows)
private def box12112_19_gram767_right : Option (Grid 12) := box12112_19_gram767_rightRows.map Grid.ofRows
private theorem box12112_19_gram767_right_eq : splitChild? row12112Orientation.signs box12112_19_gram767_run0 0 0 3 6 (88537680917979) true = box12112_19_gram767_right := by decide +kernel

private def box12112_19_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram767_left.bind (run row12112Orientation.signs 6 0x756351207683506365326032))).map Grid.toRows)
private def box12112_19_gram768_run0 : Option (Grid 12) := box12112_19_gram768_run0Rows.map Grid.ofRows
private theorem box12112_19_gram768_run0_eq : (box12112_19_gram767_left.bind (run row12112Orientation.signs 6 0x756351207683506365326032)) = box12112_19_gram768_run0 := by decide +kernel

private theorem box12112_19_gram768_run : box12112_19_gram767_left.bind (run row12112Orientation.signs 6 0x756351207683506365326032) = box12112_19_gram768_run0 :=
  box12112_19_gram768_run0_eq

private def box12112_19_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram768_run0 0 0 2 8 (-92719166090921) false).map Grid.toRows)
private def box12112_19_gram768_left : Option (Grid 12) := box12112_19_gram768_leftRows.map Grid.ofRows
private theorem box12112_19_gram768_left_eq : splitChild? row12112Orientation.signs box12112_19_gram768_run0 0 0 2 8 (-92719166090921) false = box12112_19_gram768_left := by decide +kernel

private def box12112_19_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram768_run0 0 0 2 8 (-92719166090921) true).map Grid.toRows)
private def box12112_19_gram768_right : Option (Grid 12) := box12112_19_gram768_rightRows.map Grid.ofRows
private theorem box12112_19_gram768_right_eq : splitChild? row12112Orientation.signs box12112_19_gram768_run0 0 0 2 8 (-92719166090921) true = box12112_19_gram768_right := by decide +kernel

private def box12112_19_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram768_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_19_gram769_run0 : Option (Grid 12) := box12112_19_gram769_run0Rows.map Grid.ofRows
private theorem box12112_19_gram769_run0_eq : (box12112_19_gram768_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_19_gram769_run0 := by decide +kernel

private theorem box12112_19_gram769_run : box12112_19_gram768_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_19_gram769_run0 :=
  box12112_19_gram769_run0_eq

private def box12112_19_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram769_run0 0 0 2 3 (72341852554399) false).map Grid.toRows)
private def box12112_19_gram769_left : Option (Grid 12) := box12112_19_gram769_leftRows.map Grid.ofRows
private theorem box12112_19_gram769_left_eq : splitChild? row12112Orientation.signs box12112_19_gram769_run0 0 0 2 3 (72341852554399) false = box12112_19_gram769_left := by decide +kernel

private def box12112_19_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram769_run0 0 0 2 3 (72341852554399) true).map Grid.toRows)
private def box12112_19_gram769_right : Option (Grid 12) := box12112_19_gram769_rightRows.map Grid.ofRows
private theorem box12112_19_gram769_right_eq : splitChild? row12112Orientation.signs box12112_19_gram769_run0 0 0 2 3 (72341852554399) true = box12112_19_gram769_right := by decide +kernel

private def box12112_19_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram769_left.bind (run row12112Orientation.signs 27 0xb1a5a194b5636382b372b1729162518671838673b26381636182b3727632653281329271b1607283b2637263b0638152613251322130))).map Grid.toRows)
private def box12112_19_gram770_run0 : Option (Grid 12) := box12112_19_gram770_run0Rows.map Grid.ofRows
private theorem box12112_19_gram770_run0_eq : (box12112_19_gram769_left.bind (run row12112Orientation.signs 27 0xb1a5a194b5636382b372b1729162518671838673b26381636182b3727632653281329271b1607283b2637263b0638152613251322130)) = box12112_19_gram770_run0 := by decide +kernel

private theorem box12112_19_gram770_run : box12112_19_gram769_left.bind (run row12112Orientation.signs 27 0xb1a5a194b5636382b372b1729162518671838673b26381636182b3727632653281329271b1607283b2637263b0638152613251322130) = box12112_19_gram770_run0 :=
  box12112_19_gram770_run0_eq

def box12112_19_gram770 : Tree 12 := .close 27 0xb1a5a194b5636382b372b1729162518671838673b26381636182b3727632653281329271b1607283b2637263b0638152613251322130
private theorem box12112_19_gram770_checked : box12112_19_gram770.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram769_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram770_run (by decide +kernel)

private def box12112_19_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram769_right.bind (run row12112Orientation.signs 6 0x9271b1607263b06361322130))).map Grid.toRows)
private def box12112_19_gram771_run0 : Option (Grid 12) := box12112_19_gram771_run0Rows.map Grid.ofRows
private theorem box12112_19_gram771_run0_eq : (box12112_19_gram769_right.bind (run row12112Orientation.signs 6 0x9271b1607263b06361322130)) = box12112_19_gram771_run0 := by decide +kernel

private theorem box12112_19_gram771_run : box12112_19_gram769_right.bind (run row12112Orientation.signs 6 0x9271b1607263b06361322130) = box12112_19_gram771_run0 :=
  box12112_19_gram771_run0_eq

private def box12112_19_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram771_run0 0 0 3 6 (76643224788993) false).map Grid.toRows)
private def box12112_19_gram771_left : Option (Grid 12) := box12112_19_gram771_leftRows.map Grid.ofRows
private theorem box12112_19_gram771_left_eq : splitChild? row12112Orientation.signs box12112_19_gram771_run0 0 0 3 6 (76643224788993) false = box12112_19_gram771_left := by decide +kernel

private def box12112_19_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram771_run0 0 0 3 6 (76643224788993) true).map Grid.toRows)
private def box12112_19_gram771_right : Option (Grid 12) := box12112_19_gram771_rightRows.map Grid.ofRows
private theorem box12112_19_gram771_right_eq : splitChild? row12112Orientation.signs box12112_19_gram771_run0 0 0 3 6 (76643224788993) true = box12112_19_gram771_right := by decide +kernel

private def box12112_19_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram771_left.bind (run row12112Orientation.signs 16 0x4031421043914031936243919271728575637263a19476839362916265326132))).map Grid.toRows)
private def box12112_19_gram772_run0 : Option (Grid 12) := box12112_19_gram772_run0Rows.map Grid.ofRows
private theorem box12112_19_gram772_run0_eq : (box12112_19_gram771_left.bind (run row12112Orientation.signs 16 0x4031421043914031936243919271728575637263a19476839362916265326132)) = box12112_19_gram772_run0 := by decide +kernel

private theorem box12112_19_gram772_run : box12112_19_gram771_left.bind (run row12112Orientation.signs 16 0x4031421043914031936243919271728575637263a19476839362916265326132) = box12112_19_gram772_run0 :=
  box12112_19_gram772_run0_eq

private def box12112_19_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram772_run0 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram772_left : Option (Grid 12) := box12112_19_gram772_leftRows.map Grid.ofRows
private theorem box12112_19_gram772_left_eq : splitChild? row12112Orientation.signs box12112_19_gram772_run0 0 0 2 8 (-104195473702613) false = box12112_19_gram772_left := by decide +kernel

private def box12112_19_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram772_run0 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram772_right : Option (Grid 12) := box12112_19_gram772_rightRows.map Grid.ofRows
private theorem box12112_19_gram772_right_eq : splitChild? row12112Orientation.signs box12112_19_gram772_run0 0 0 2 8 (-104195473702613) true = box12112_19_gram772_right := by decide +kernel

private def box12112_19_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram772_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_19_gram773_run0 : Option (Grid 12) := box12112_19_gram773_run0Rows.map Grid.ofRows
private theorem box12112_19_gram773_run0_eq : (box12112_19_gram772_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263)) = box12112_19_gram773_run0 := by decide +kernel

private theorem box12112_19_gram773_run : box12112_19_gram772_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263) = box12112_19_gram773_run0 :=
  box12112_19_gram773_run0_eq

private def box12112_19_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram773_run0 0 0 2 3 (80421941243337) false).map Grid.toRows)
private def box12112_19_gram773_left : Option (Grid 12) := box12112_19_gram773_leftRows.map Grid.ofRows
private theorem box12112_19_gram773_left_eq : splitChild? row12112Orientation.signs box12112_19_gram773_run0 0 0 2 3 (80421941243337) false = box12112_19_gram773_left := by decide +kernel

private def box12112_19_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram773_run0 0 0 2 3 (80421941243337) true).map Grid.toRows)
private def box12112_19_gram773_right : Option (Grid 12) := box12112_19_gram773_rightRows.map Grid.ofRows
private theorem box12112_19_gram773_right_eq : splitChild? row12112Orientation.signs box12112_19_gram773_run0 0 0 2 3 (80421941243337) true = box12112_19_gram773_right := by decide +kernel

private def box12112_19_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram773_left.bind (run row12112Orientation.signs 29 0x42b3b463b26342636453425343b2b372b43243514251b32154bab1a5a1947283b563b263726342535382b372b17291626532b432513243212130))).map Grid.toRows)
private def box12112_19_gram774_run0 : Option (Grid 12) := box12112_19_gram774_run0Rows.map Grid.ofRows
private theorem box12112_19_gram774_run0_eq : (box12112_19_gram773_left.bind (run row12112Orientation.signs 29 0x42b3b463b26342636453425343b2b372b43243514251b32154bab1a5a1947283b563b263726342535382b372b17291626532b432513243212130)) = box12112_19_gram774_run0 := by decide +kernel

private theorem box12112_19_gram774_run : box12112_19_gram773_left.bind (run row12112Orientation.signs 29 0x42b3b463b26342636453425343b2b372b43243514251b32154bab1a5a1947283b563b263726342535382b372b17291626532b432513243212130) = box12112_19_gram774_run0 :=
  box12112_19_gram774_run0_eq

def box12112_19_gram774 : Tree 12 := .close 29 0x42b3b463b26342636453425343b2b372b43243514251b32154bab1a5a1947283b563b263726342535382b372b17291626532b432513243212130
private theorem box12112_19_gram774_checked : box12112_19_gram774.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram773_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram774_run (by decide +kernel)

private def box12112_19_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram773_right.bind (run row12112Orientation.signs 24 0xb241b4214263b43264514351425154bab5634253b372b172b4325461432142107283b2634253b3726532613251322130))).map Grid.toRows)
private def box12112_19_gram775_run0 : Option (Grid 12) := box12112_19_gram775_run0Rows.map Grid.ofRows
private theorem box12112_19_gram775_run0_eq : (box12112_19_gram773_right.bind (run row12112Orientation.signs 24 0xb241b4214263b43264514351425154bab5634253b372b172b4325461432142107283b2634253b3726532613251322130)) = box12112_19_gram775_run0 := by decide +kernel

private theorem box12112_19_gram775_run : box12112_19_gram773_right.bind (run row12112Orientation.signs 24 0xb241b4214263b43264514351425154bab5634253b372b172b4325461432142107283b2634253b3726532613251322130) = box12112_19_gram775_run0 :=
  box12112_19_gram775_run0_eq

def box12112_19_gram775 : Tree 12 := .close 24 0xb241b4214263b43264514351425154bab5634253b372b172b4325461432142107283b2634253b3726532613251322130
private theorem box12112_19_gram775_checked : box12112_19_gram775.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram773_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram775_run (by decide +kernel)

def box12112_19_gram773 : Tree 12 := .split 14 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263 2 3 (80421941243337) box12112_19_gram774 box12112_19_gram775
private theorem box12112_19_gram773_checked : box12112_19_gram773.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram772_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram773_run box12112_19_gram773_left_eq box12112_19_gram773_right_eq box12112_19_gram774_checked box12112_19_gram775_checked

private def box12112_19_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram772_right.bind (run row12112Orientation.signs 11 0x21b7b1a5b563b263b3726532713251327283b2635382))).map Grid.toRows)
private def box12112_19_gram776_run0 : Option (Grid 12) := box12112_19_gram776_run0Rows.map Grid.ofRows
private theorem box12112_19_gram776_run0_eq : (box12112_19_gram772_right.bind (run row12112Orientation.signs 11 0x21b7b1a5b563b263b3726532713251327283b2635382)) = box12112_19_gram776_run0 := by decide +kernel

private theorem box12112_19_gram776_run : box12112_19_gram772_right.bind (run row12112Orientation.signs 11 0x21b7b1a5b563b263b3726532713251327283b2635382) = box12112_19_gram776_run0 :=
  box12112_19_gram776_run0_eq

def box12112_19_gram776 : Tree 12 := .close 11 0x21b7b1a5b563b263b3726532713251327283b2635382
private theorem box12112_19_gram776_checked : box12112_19_gram776.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram772_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram776_run (by decide +kernel)

def box12112_19_gram772 : Tree 12 := .split 16 0x4031421043914031936243919271728575637263a19476839362916265326132 2 8 (-104195473702613) box12112_19_gram773 box12112_19_gram776
private theorem box12112_19_gram772_checked : box12112_19_gram772.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram771_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram772_run box12112_19_gram772_left_eq box12112_19_gram772_right_eq box12112_19_gram773_checked box12112_19_gram776_checked

private def box12112_19_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram771_right.bind (run row12112Orientation.signs 32 0xb172b142b432b241b421432142304296b1a440636453b172b43240314321421054ba4296b4324031432164304210b563b263b372403143214210b263b3724391403172857563b2637263b3729362439192717285a19476837563b263726393629162653261326032))).map Grid.toRows)
private def box12112_19_gram777_run0 : Option (Grid 12) := box12112_19_gram777_run0Rows.map Grid.ofRows
private theorem box12112_19_gram777_run0_eq : (box12112_19_gram771_right.bind (run row12112Orientation.signs 32 0xb172b142b432b241b421432142304296b1a440636453b172b43240314321421054ba4296b4324031432164304210b563b263b372403143214210b263b3724391403172857563b2637263b3729362439192717285a19476837563b263726393629162653261326032)) = box12112_19_gram777_run0 := by decide +kernel

private def box12112_19_gram777_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram777_run0.bind (run row12112Orientation.signs 20 0xb172b142b432b241b421432142304296b1a440636453b172b43240314321421054ba4296b4324031))).map Grid.toRows)
private def box12112_19_gram777_run32 : Option (Grid 12) := box12112_19_gram777_run32Rows.map Grid.ofRows
private theorem box12112_19_gram777_run32_eq : (box12112_19_gram777_run0.bind (run row12112Orientation.signs 20 0xb172b142b432b241b421432142304296b1a440636453b172b43240314321421054ba4296b4324031)) = box12112_19_gram777_run32 := by decide +kernel

private theorem box12112_19_gram777_run : box12112_19_gram771_right.bind (run row12112Orientation.signs 52 0xb172b142b432b241b421432142304296b1a440636453b172b43240314321421054ba4296b4324031432164304210b563b263b372403143214210b263b3724391403172857563b2637263b3729362439192717285a19476837563b263726393629162653261326032) = box12112_19_gram777_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb172b142b432b241b421432142304296b1a440636453b172b43240314321421054ba4296b4324031432164304210b563b263b372403143214210b263b3724391403172857563b2637263b3729362439192717285a19476837563b263726393629162653261326032 box12112_19_gram777_run0_eq (box12112_19_gram777_run32_eq)

def box12112_19_gram777 : Tree 12 := .close 52 0xb172b142b432b241b421432142304296b1a440636453b172b43240314321421054ba4296b4324031432164304210b563b263b372403143214210b263b3724391403172857563b2637263b3729362439192717285a19476837563b263726393629162653261326032
private theorem box12112_19_gram777_checked : box12112_19_gram777.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram771_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram777_run (by decide +kernel)

def box12112_19_gram771 : Tree 12 := .split 6 0x9271b1607263b06361322130 3 6 (76643224788993) box12112_19_gram772 box12112_19_gram777
private theorem box12112_19_gram771_checked : box12112_19_gram771.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram769_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram771_run box12112_19_gram771_left_eq box12112_19_gram771_right_eq box12112_19_gram772_checked box12112_19_gram777_checked

def box12112_19_gram769 : Tree 12 := .split 1 0x7285 2 3 (72341852554399) box12112_19_gram770 box12112_19_gram771
private theorem box12112_19_gram769_checked : box12112_19_gram769.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram768_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram769_run box12112_19_gram769_left_eq box12112_19_gram769_right_eq box12112_19_gram770_checked box12112_19_gram771_checked

private def box12112_19_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram768_right.bind (run row12112Orientation.signs 4 0x8263638286528632))).map Grid.toRows)
private def box12112_19_gram778_run0 : Option (Grid 12) := box12112_19_gram778_run0Rows.map Grid.ofRows
private theorem box12112_19_gram778_run0_eq : (box12112_19_gram768_right.bind (run row12112Orientation.signs 4 0x8263638286528632)) = box12112_19_gram778_run0 := by decide +kernel

private theorem box12112_19_gram778_run : box12112_19_gram768_right.bind (run row12112Orientation.signs 4 0x8263638286528632) = box12112_19_gram778_run0 :=
  box12112_19_gram778_run0_eq

def box12112_19_gram778 : Tree 12 := .close 4 0x8263638286528632
private theorem box12112_19_gram778_checked : box12112_19_gram778.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram768_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram778_run (by decide +kernel)

def box12112_19_gram768 : Tree 12 := .split 6 0x756351207683506365326032 2 8 (-92719166090921) box12112_19_gram769 box12112_19_gram778
private theorem box12112_19_gram768_checked : box12112_19_gram768.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram767_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram768_run box12112_19_gram768_left_eq box12112_19_gram768_right_eq box12112_19_gram769_checked box12112_19_gram778_checked

private def box12112_19_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram767_right.bind (run row12112Orientation.signs 12 0xb120512076837563b2637263b06350638652653261326032))).map Grid.toRows)
private def box12112_19_gram779_run0 : Option (Grid 12) := box12112_19_gram779_run0Rows.map Grid.ofRows
private theorem box12112_19_gram779_run0_eq : (box12112_19_gram767_right.bind (run row12112Orientation.signs 12 0xb120512076837563b2637263b06350638652653261326032)) = box12112_19_gram779_run0 := by decide +kernel

private theorem box12112_19_gram779_run : box12112_19_gram767_right.bind (run row12112Orientation.signs 12 0xb120512076837563b2637263b06350638652653261326032) = box12112_19_gram779_run0 :=
  box12112_19_gram779_run0_eq

private def box12112_19_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram779_run0 0 0 2 8 (-92719166090921) false).map Grid.toRows)
private def box12112_19_gram779_left : Option (Grid 12) := box12112_19_gram779_leftRows.map Grid.ofRows
private theorem box12112_19_gram779_left_eq : splitChild? row12112Orientation.signs box12112_19_gram779_run0 0 0 2 8 (-92719166090921) false = box12112_19_gram779_left := by decide +kernel

private def box12112_19_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram779_run0 0 0 2 8 (-92719166090921) true).map Grid.toRows)
private def box12112_19_gram779_right : Option (Grid 12) := box12112_19_gram779_rightRows.map Grid.ofRows
private theorem box12112_19_gram779_right_eq : splitChild? row12112Orientation.signs box12112_19_gram779_run0 0 0 2 8 (-92719166090921) true = box12112_19_gram779_right := by decide +kernel

private def box12112_19_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram779_left.bind (run row12112Orientation.signs 4 0xb3877285b873b362))).map Grid.toRows)
private def box12112_19_gram780_run0 : Option (Grid 12) := box12112_19_gram780_run0Rows.map Grid.ofRows
private theorem box12112_19_gram780_run0_eq : (box12112_19_gram779_left.bind (run row12112Orientation.signs 4 0xb3877285b873b362)) = box12112_19_gram780_run0 := by decide +kernel

private theorem box12112_19_gram780_run : box12112_19_gram779_left.bind (run row12112Orientation.signs 4 0xb3877285b873b362) = box12112_19_gram780_run0 :=
  box12112_19_gram780_run0_eq

private def box12112_19_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram780_run0 0 0 2 3 (72341852554399) false).map Grid.toRows)
private def box12112_19_gram780_left : Option (Grid 12) := box12112_19_gram780_leftRows.map Grid.ofRows
private theorem box12112_19_gram780_left_eq : splitChild? row12112Orientation.signs box12112_19_gram780_run0 0 0 2 3 (72341852554399) false = box12112_19_gram780_left := by decide +kernel

private def box12112_19_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram780_run0 0 0 2 3 (72341852554399) true).map Grid.toRows)
private def box12112_19_gram780_right : Option (Grid 12) := box12112_19_gram780_rightRows.map Grid.ofRows
private theorem box12112_19_gram780_right_eq : splitChild? row12112Orientation.signs box12112_19_gram780_run0 0 0 2 3 (72341852554399) true = box12112_19_gram780_right := by decide +kernel

private def box12112_19_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram780_left.bind (run row12112Orientation.signs 6 0x218381628152863261325132))).map Grid.toRows)
private def box12112_19_gram781_run0 : Option (Grid 12) := box12112_19_gram781_run0Rows.map Grid.ofRows
private theorem box12112_19_gram781_run0_eq : (box12112_19_gram780_left.bind (run row12112Orientation.signs 6 0x218381628152863261325132)) = box12112_19_gram781_run0 := by decide +kernel

private theorem box12112_19_gram781_run : box12112_19_gram780_left.bind (run row12112Orientation.signs 6 0x218381628152863261325132) = box12112_19_gram781_run0 :=
  box12112_19_gram781_run0_eq

def box12112_19_gram781 : Tree 12 := .close 6 0x218381628152863261325132
private theorem box12112_19_gram781_checked : box12112_19_gram781.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram780_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram781_run (by decide +kernel)

private def box12112_19_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram780_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b372b36243917285b263b372b36293629271752172857563b2637263916265326132513292712130))).map Grid.toRows)
private def box12112_19_gram782_run0 : Option (Grid 12) := box12112_19_gram782_run0Rows.map Grid.ofRows
private theorem box12112_19_gram782_run0_eq : (box12112_19_gram780_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b372b36243917285b263b372b36293629271752172857563b2637263916265326132513292712130)) = box12112_19_gram782_run0 := by decide +kernel

private def box12112_19_gram782_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram782_run0.bind (run row12112Orientation.signs 18 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362))).map Grid.toRows)
private def box12112_19_gram782_run32 : Option (Grid 12) := box12112_19_gram782_run32Rows.map Grid.ofRows
private theorem box12112_19_gram782_run32_eq : (box12112_19_gram782_run0.bind (run row12112Orientation.signs 18 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362)) = box12112_19_gram782_run32 := by decide +kernel

private theorem box12112_19_gram782_run : box12112_19_gram780_right.bind (run row12112Orientation.signs 50 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b372b36243917285b263b372b36293629271752172857563b2637263916265326132513292712130) = box12112_19_gram782_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b372b36243917285b263b372b36293629271752172857563b2637263916265326132513292712130 box12112_19_gram782_run0_eq (box12112_19_gram782_run32_eq)

private def box12112_19_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram782_run32 0 0 3 6 (100432137046965) false).map Grid.toRows)
private def box12112_19_gram782_left : Option (Grid 12) := box12112_19_gram782_leftRows.map Grid.ofRows
private theorem box12112_19_gram782_left_eq : splitChild? row12112Orientation.signs box12112_19_gram782_run32 0 0 3 6 (100432137046965) false = box12112_19_gram782_left := by decide +kernel

private def box12112_19_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram782_run32 0 0 3 6 (100432137046965) true).map Grid.toRows)
private def box12112_19_gram782_right : Option (Grid 12) := box12112_19_gram782_rightRows.map Grid.ofRows
private theorem box12112_19_gram782_right_eq : splitChild? row12112Orientation.signs box12112_19_gram782_run32 0 0 3 6 (100432137046965) true = box12112_19_gram782_right := by decide +kernel

private def box12112_19_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram782_left.bind (run row12112Orientation.signs 32 0xb1a5a1b4b1a4a194a954b172b43242b142514321421054ba4296b263b453b372b172b362b132645140314321421054bab563b2639582b372b362b43292714031432172857563b2637263b372b36243917683b26372639362916265326132))).map Grid.toRows)
private def box12112_19_gram783_run0 : Option (Grid 12) := box12112_19_gram783_run0Rows.map Grid.ofRows
private theorem box12112_19_gram783_run0_eq : (box12112_19_gram782_left.bind (run row12112Orientation.signs 32 0xb1a5a1b4b1a4a194a954b172b43242b142514321421054ba4296b263b453b372b172b362b132645140314321421054bab563b2639582b372b362b43292714031432172857563b2637263b372b36243917683b26372639362916265326132)) = box12112_19_gram783_run0 := by decide +kernel

private def box12112_19_gram783_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram783_run0.bind (run row12112Orientation.signs 15 0xb1a5a1b4b1a4a194a954b172b43242b142514321421054ba4296b263b453))).map Grid.toRows)
private def box12112_19_gram783_run32 : Option (Grid 12) := box12112_19_gram783_run32Rows.map Grid.ofRows
private theorem box12112_19_gram783_run32_eq : (box12112_19_gram783_run0.bind (run row12112Orientation.signs 15 0xb1a5a1b4b1a4a194a954b172b43242b142514321421054ba4296b263b453)) = box12112_19_gram783_run32 := by decide +kernel

private theorem box12112_19_gram783_run : box12112_19_gram782_left.bind (run row12112Orientation.signs 47 0xb1a5a1b4b1a4a194a954b172b43242b142514321421054ba4296b263b453b372b172b362b132645140314321421054bab563b2639582b372b362b43292714031432172857563b2637263b372b36243917683b26372639362916265326132) = box12112_19_gram783_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb1a5a1b4b1a4a194a954b172b43242b142514321421054ba4296b263b453b372b172b362b132645140314321421054bab563b2639582b372b362b43292714031432172857563b2637263b372b36243917683b26372639362916265326132 box12112_19_gram783_run0_eq (box12112_19_gram783_run32_eq)

def box12112_19_gram783 : Tree 12 := .close 47 0xb1a5a1b4b1a4a194a954b172b43242b142514321421054ba4296b263b453b372b172b362b132645140314321421054bab563b2639582b372b362b43292714031432172857563b2637263b372b36243917683b26372639362916265326132
private theorem box12112_19_gram783_checked : box12112_19_gram783.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram782_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram783_run (by decide +kernel)

private def box12112_19_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram782_right.bind (run row12112Orientation.signs 32 0x21b3b263b372b142b43242b14251b321b480421051bab1a472b3b873b563b263b0638453b582b372b172b362a152b43240314321a2b8a8b5b873b563b2637263b372b36243917285a19476837563b2637263b372b36293629162b0628062653261326032))).map Grid.toRows)
private def box12112_19_gram784_run0 : Option (Grid 12) := box12112_19_gram784_run0Rows.map Grid.ofRows
private theorem box12112_19_gram784_run0_eq : (box12112_19_gram782_right.bind (run row12112Orientation.signs 32 0x21b3b263b372b142b43242b14251b321b480421051bab1a472b3b873b563b263b0638453b582b372b172b362a152b43240314321a2b8a8b5b873b563b2637263b372b36243917285a19476837563b2637263b372b36293629162b0628062653261326032)) = box12112_19_gram784_run0 := by decide +kernel

private def box12112_19_gram784_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram784_run0.bind (run row12112Orientation.signs 18 0x21b3b263b372b142b43242b14251b321b480421051bab1a472b3b873b563b263b0638453))).map Grid.toRows)
private def box12112_19_gram784_run32 : Option (Grid 12) := box12112_19_gram784_run32Rows.map Grid.ofRows
private theorem box12112_19_gram784_run32_eq : (box12112_19_gram784_run0.bind (run row12112Orientation.signs 18 0x21b3b263b372b142b43242b14251b321b480421051bab1a472b3b873b563b263b0638453)) = box12112_19_gram784_run32 := by decide +kernel

private theorem box12112_19_gram784_run : box12112_19_gram782_right.bind (run row12112Orientation.signs 50 0x21b3b263b372b142b43242b14251b321b480421051bab1a472b3b873b563b263b0638453b582b372b172b362a152b43240314321a2b8a8b5b873b563b2637263b372b36243917285a19476837563b2637263b372b36293629162b0628062653261326032) = box12112_19_gram784_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x21b3b263b372b142b43242b14251b321b480421051bab1a472b3b873b563b263b0638453b582b372b172b362a152b43240314321a2b8a8b5b873b563b2637263b372b36243917285a19476837563b2637263b372b36293629162b0628062653261326032 box12112_19_gram784_run0_eq (box12112_19_gram784_run32_eq)

def box12112_19_gram784 : Tree 12 := .close 50 0x21b3b263b372b142b43242b14251b321b480421051bab1a472b3b873b563b263b0638453b582b372b172b362a152b43240314321a2b8a8b5b873b563b2637263b372b36243917285a19476837563b2637263b372b36293629162b0628062653261326032
private theorem box12112_19_gram784_checked : box12112_19_gram784.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram782_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram784_run (by decide +kernel)

def box12112_19_gram782 : Tree 12 := .split 50 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b372b36243917285b263b372b36293629271752172857563b2637263916265326132513292712130 3 6 (100432137046965) box12112_19_gram783 box12112_19_gram784
private theorem box12112_19_gram782_checked : box12112_19_gram782.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram780_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram782_run box12112_19_gram782_left_eq box12112_19_gram782_right_eq box12112_19_gram783_checked box12112_19_gram784_checked

def box12112_19_gram780 : Tree 12 := .split 4 0xb3877285b873b362 2 3 (72341852554399) box12112_19_gram781 box12112_19_gram782
private theorem box12112_19_gram780_checked : box12112_19_gram780.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram779_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram780_run box12112_19_gram780_left_eq box12112_19_gram780_right_eq box12112_19_gram781_checked box12112_19_gram782_checked

private def box12112_19_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram779_right.bind (run row12112Orientation.signs 3 0x218381628632))).map Grid.toRows)
private def box12112_19_gram785_run0 : Option (Grid 12) := box12112_19_gram785_run0Rows.map Grid.ofRows
private theorem box12112_19_gram785_run0_eq : (box12112_19_gram779_right.bind (run row12112Orientation.signs 3 0x218381628632)) = box12112_19_gram785_run0 := by decide +kernel

private theorem box12112_19_gram785_run : box12112_19_gram779_right.bind (run row12112Orientation.signs 3 0x218381628632) = box12112_19_gram785_run0 :=
  box12112_19_gram785_run0_eq

def box12112_19_gram785 : Tree 12 := .close 3 0x218381628632
private theorem box12112_19_gram785_checked : box12112_19_gram785.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram779_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram785_run (by decide +kernel)

def box12112_19_gram779 : Tree 12 := .split 12 0xb120512076837563b2637263b06350638652653261326032 2 8 (-92719166090921) box12112_19_gram780 box12112_19_gram785
private theorem box12112_19_gram779_checked : box12112_19_gram779.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram767_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram779_run box12112_19_gram779_left_eq box12112_19_gram779_right_eq box12112_19_gram780_checked box12112_19_gram785_checked

def box12112_19_gram767 : Tree 12 := .split 1 0x2130 3 6 (88537680917979) box12112_19_gram768 box12112_19_gram779
private theorem box12112_19_gram767_checked : box12112_19_gram767.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram763_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram767_run box12112_19_gram767_left_eq box12112_19_gram767_right_eq box12112_19_gram768_checked box12112_19_gram779_checked

def box12112_19_gram763 : Tree 12 := .split 1 0x6582 2 3 (56181675176522) box12112_19_gram764 box12112_19_gram767
private theorem box12112_19_gram763_checked : box12112_19_gram763.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram762_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram763_run box12112_19_gram763_left_eq box12112_19_gram763_right_eq box12112_19_gram764_checked box12112_19_gram767_checked

private def box12112_19_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram762_right.bind (run row12112Orientation.signs 2 0x72856582))).map Grid.toRows)
private def box12112_19_gram786_run0 : Option (Grid 12) := box12112_19_gram786_run0Rows.map Grid.ofRows
private theorem box12112_19_gram786_run0_eq : (box12112_19_gram762_right.bind (run row12112Orientation.signs 2 0x72856582)) = box12112_19_gram786_run0 := by decide +kernel

private theorem box12112_19_gram786_run : box12112_19_gram762_right.bind (run row12112Orientation.signs 2 0x72856582) = box12112_19_gram786_run0 :=
  box12112_19_gram786_run0_eq

private def box12112_19_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram786_run0 0 0 2 3 (56181675176522) false).map Grid.toRows)
private def box12112_19_gram786_left : Option (Grid 12) := box12112_19_gram786_leftRows.map Grid.ofRows
private theorem box12112_19_gram786_left_eq : splitChild? row12112Orientation.signs box12112_19_gram786_run0 0 0 2 3 (56181675176522) false = box12112_19_gram786_left := by decide +kernel

private def box12112_19_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram786_run0 0 0 2 3 (56181675176522) true).map Grid.toRows)
private def box12112_19_gram786_right : Option (Grid 12) := box12112_19_gram786_rightRows.map Grid.ofRows
private theorem box12112_19_gram786_right_eq : splitChild? row12112Orientation.signs box12112_19_gram786_run0 0 0 2 3 (56181675176522) true = box12112_19_gram786_right := by decide +kernel

private def box12112_19_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram786_left.bind (run row12112Orientation.signs 11 0x82767283726376826352862072636582635286326032))).map Grid.toRows)
private def box12112_19_gram787_run0 : Option (Grid 12) := box12112_19_gram787_run0Rows.map Grid.ofRows
private theorem box12112_19_gram787_run0_eq : (box12112_19_gram786_left.bind (run row12112Orientation.signs 11 0x82767283726376826352862072636582635286326032)) = box12112_19_gram787_run0 := by decide +kernel

private theorem box12112_19_gram787_run : box12112_19_gram786_left.bind (run row12112Orientation.signs 11 0x82767283726376826352862072636582635286326032) = box12112_19_gram787_run0 :=
  box12112_19_gram787_run0_eq

def box12112_19_gram787 : Tree 12 := .close 11 0x82767283726376826352862072636582635286326032
private theorem box12112_19_gram787_checked : box12112_19_gram787.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram786_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram787_run (by decide +kernel)

private def box12112_19_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram786_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130))).map Grid.toRows)
private def box12112_19_gram788_run0 : Option (Grid 12) := box12112_19_gram788_run0Rows.map Grid.ofRows
private theorem box12112_19_gram788_run0_eq : (box12112_19_gram786_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130)) = box12112_19_gram788_run0 := by decide +kernel

private theorem box12112_19_gram788_run : box12112_19_gram786_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130) = box12112_19_gram788_run0 :=
  box12112_19_gram788_run0_eq

def box12112_19_gram788 : Tree 12 := .close 8 0x10838163618280628132613260322130
private theorem box12112_19_gram788_checked : box12112_19_gram788.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram786_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram788_run (by decide +kernel)

def box12112_19_gram786 : Tree 12 := .split 2 0x72856582 2 3 (56181675176522) box12112_19_gram787 box12112_19_gram788
private theorem box12112_19_gram786_checked : box12112_19_gram786.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram762_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram786_run box12112_19_gram786_left_eq box12112_19_gram786_right_eq box12112_19_gram787_checked box12112_19_gram788_checked

def box12112_19_gram762 : Tree 12 := .split 2 0x61308673 2 8 (-69766550867537) box12112_19_gram763 box12112_19_gram786
theorem box12112_19_gram762_checked : box12112_19_gram762.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram714_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram762_run box12112_19_gram762_left_eq box12112_19_gram762_right_eq box12112_19_gram763_checked box12112_19_gram786_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
