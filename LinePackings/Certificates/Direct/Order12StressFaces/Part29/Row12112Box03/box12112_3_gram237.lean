module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

/-! # Gram checks for row 12112 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_3_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram177_right.bind (run row12112Orientation.signs 15 0x321021303210213042103210213032102130321021303210213032102130))).map Grid.toRows)
private def box12112_3_gram237_run0 : Option (Grid 12) := box12112_3_gram237_run0Rows.map Grid.ofRows
private theorem box12112_3_gram237_run0_eq : (box12112_3_gram177_right.bind (run row12112Orientation.signs 15 0x321021303210213042103210213032102130321021303210213032102130)) = box12112_3_gram237_run0 := by decide +kernel

private theorem box12112_3_gram237_run : box12112_3_gram177_right.bind (run row12112Orientation.signs 15 0x321021303210213042103210213032102130321021303210213032102130) = box12112_3_gram237_run0 :=
  box12112_3_gram237_run0_eq

private def box12112_3_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram237_run0 0 0 3 6 (-37762589391008) false).map Grid.toRows)
private def box12112_3_gram237_left : Option (Grid 12) := box12112_3_gram237_leftRows.map Grid.ofRows
private theorem box12112_3_gram237_left_eq : splitChild? row12112Orientation.signs box12112_3_gram237_run0 0 0 3 6 (-37762589391008) false = box12112_3_gram237_left := by decide +kernel

private def box12112_3_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram237_run0 0 0 3 6 (-37762589391008) true).map Grid.toRows)
private def box12112_3_gram237_right : Option (Grid 12) := box12112_3_gram237_rightRows.map Grid.ofRows
private theorem box12112_3_gram237_right_eq : splitChild? row12112Orientation.signs box12112_3_gram237_run0 0 0 3 6 (-37762589391008) true = box12112_3_gram237_right := by decide +kernel

private def box12112_3_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram237_left.bind (run row12112Orientation.signs 6 0x513251207263506365326032))).map Grid.toRows)
private def box12112_3_gram238_run0 : Option (Grid 12) := box12112_3_gram238_run0Rows.map Grid.ofRows
private theorem box12112_3_gram238_run0_eq : (box12112_3_gram237_left.bind (run row12112Orientation.signs 6 0x513251207263506365326032)) = box12112_3_gram238_run0 := by decide +kernel

private theorem box12112_3_gram238_run : box12112_3_gram237_left.bind (run row12112Orientation.signs 6 0x513251207263506365326032) = box12112_3_gram238_run0 :=
  box12112_3_gram238_run0_eq

private def box12112_3_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram238_run0 0 0 2 8 (-62544355963931) false).map Grid.toRows)
private def box12112_3_gram238_left : Option (Grid 12) := box12112_3_gram238_leftRows.map Grid.ofRows
private theorem box12112_3_gram238_left_eq : splitChild? row12112Orientation.signs box12112_3_gram238_run0 0 0 2 8 (-62544355963931) false = box12112_3_gram238_left := by decide +kernel

private def box12112_3_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram238_run0 0 0 2 8 (-62544355963931) true).map Grid.toRows)
private def box12112_3_gram238_right : Option (Grid 12) := box12112_3_gram238_rightRows.map Grid.ofRows
private theorem box12112_3_gram238_right_eq : splitChild? row12112Orientation.signs box12112_3_gram238_run0 0 0 2 8 (-62544355963931) true = box12112_3_gram238_right := by decide +kernel

private def box12112_3_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram238_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_3_gram239_run0 : Option (Grid 12) := box12112_3_gram239_run0Rows.map Grid.ofRows
private theorem box12112_3_gram239_run0_eq : (box12112_3_gram238_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_3_gram239_run0 := by decide +kernel

private theorem box12112_3_gram239_run : box12112_3_gram238_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_3_gram239_run0 :=
  box12112_3_gram239_run0_eq

private def box12112_3_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram239_run0 0 0 3 6 (-61972005301271) false).map Grid.toRows)
private def box12112_3_gram239_left : Option (Grid 12) := box12112_3_gram239_leftRows.map Grid.ofRows
private theorem box12112_3_gram239_left_eq : splitChild? row12112Orientation.signs box12112_3_gram239_run0 0 0 3 6 (-61972005301271) false = box12112_3_gram239_left := by decide +kernel

private def box12112_3_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram239_run0 0 0 3 6 (-61972005301271) true).map Grid.toRows)
private def box12112_3_gram239_right : Option (Grid 12) := box12112_3_gram239_rightRows.map Grid.ofRows
private theorem box12112_3_gram239_right_eq : splitChild? row12112Orientation.signs box12112_3_gram239_run0 0 0 3 6 (-61972005301271) true = box12112_3_gram239_right := by decide +kernel

private def box12112_3_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram239_left.bind (run row12112Orientation.signs 11 0x98659582658295628652659882969285956286326532))).map Grid.toRows)
private def box12112_3_gram240_run0 : Option (Grid 12) := box12112_3_gram240_run0Rows.map Grid.ofRows
private theorem box12112_3_gram240_run0_eq : (box12112_3_gram239_left.bind (run row12112Orientation.signs 11 0x98659582658295628652659882969285956286326532)) = box12112_3_gram240_run0 := by decide +kernel

private theorem box12112_3_gram240_run : box12112_3_gram239_left.bind (run row12112Orientation.signs 11 0x98659582658295628652659882969285956286326532) = box12112_3_gram240_run0 :=
  box12112_3_gram240_run0_eq

def box12112_3_gram240 : Tree 12 := .close 11 0x98659582658295628652659882969285956286326532
private theorem box12112_3_gram240_checked : box12112_3_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram239_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram240_run (by decide +kernel)

private def box12112_3_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram239_right.bind (run row12112Orientation.signs 4 0x9562613260326130))).map Grid.toRows)
private def box12112_3_gram241_run0 : Option (Grid 12) := box12112_3_gram241_run0Rows.map Grid.ofRows
private theorem box12112_3_gram241_run0_eq : (box12112_3_gram239_right.bind (run row12112Orientation.signs 4 0x9562613260326130)) = box12112_3_gram241_run0 := by decide +kernel

private theorem box12112_3_gram241_run : box12112_3_gram239_right.bind (run row12112Orientation.signs 4 0x9562613260326130) = box12112_3_gram241_run0 :=
  box12112_3_gram241_run0_eq

private def box12112_3_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram241_run0 0 0 2 8 (-86208089128673) false).map Grid.toRows)
private def box12112_3_gram241_left : Option (Grid 12) := box12112_3_gram241_leftRows.map Grid.ofRows
private theorem box12112_3_gram241_left_eq : splitChild? row12112Orientation.signs box12112_3_gram241_run0 0 0 2 8 (-86208089128673) false = box12112_3_gram241_left := by decide +kernel

private def box12112_3_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram241_run0 0 0 2 8 (-86208089128673) true).map Grid.toRows)
private def box12112_3_gram241_right : Option (Grid 12) := box12112_3_gram241_rightRows.map Grid.ofRows
private theorem box12112_3_gram241_right_eq : splitChild? row12112Orientation.signs box12112_3_gram241_run0 0 0 2 8 (-86208089128673) true = box12112_3_gram241_right := by decide +kernel

private def box12112_3_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram241_left.bind (run row12112Orientation.signs 3 0x829692858632))).map Grid.toRows)
private def box12112_3_gram242_run0 : Option (Grid 12) := box12112_3_gram242_run0Rows.map Grid.ofRows
private theorem box12112_3_gram242_run0_eq : (box12112_3_gram241_left.bind (run row12112Orientation.signs 3 0x829692858632)) = box12112_3_gram242_run0 := by decide +kernel

private theorem box12112_3_gram242_run : box12112_3_gram241_left.bind (run row12112Orientation.signs 3 0x829692858632) = box12112_3_gram242_run0 :=
  box12112_3_gram242_run0_eq

def box12112_3_gram242 : Tree 12 := .close 3 0x829692858632
private theorem box12112_3_gram242_checked : box12112_3_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram241_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram242_run (by decide +kernel)

private def box12112_3_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram241_right.bind (run row12112Orientation.signs 32 0x219692869186619481636482849192714251869061985496658291829082956290629286927186909182906290719286865265327032902142857283718353829182518281328032))).map Grid.toRows)
private def box12112_3_gram243_run0 : Option (Grid 12) := box12112_3_gram243_run0Rows.map Grid.ofRows
private theorem box12112_3_gram243_run0_eq : (box12112_3_gram241_right.bind (run row12112Orientation.signs 32 0x219692869186619481636482849192714251869061985496658291829082956290629286927186909182906290719286865265327032902142857283718353829182518281328032)) = box12112_3_gram243_run0 := by decide +kernel

private def box12112_3_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram243_run0.bind (run row12112Orientation.signs 4 0x2196928691866194))).map Grid.toRows)
private def box12112_3_gram243_run32 : Option (Grid 12) := box12112_3_gram243_run32Rows.map Grid.ofRows
private theorem box12112_3_gram243_run32_eq : (box12112_3_gram243_run0.bind (run row12112Orientation.signs 4 0x2196928691866194)) = box12112_3_gram243_run32 := by decide +kernel

private theorem box12112_3_gram243_run : box12112_3_gram241_right.bind (run row12112Orientation.signs 36 0x219692869186619481636482849192714251869061985496658291829082956290629286927186909182906290719286865265327032902142857283718353829182518281328032) = box12112_3_gram243_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x219692869186619481636482849192714251869061985496658291829082956290629286927186909182906290719286865265327032902142857283718353829182518281328032 box12112_3_gram243_run0_eq (box12112_3_gram243_run32_eq)

def box12112_3_gram243 : Tree 12 := .close 36 0x219692869186619481636482849192714251869061985496658291829082956290629286927186909182906290719286865265327032902142857283718353829182518281328032
private theorem box12112_3_gram243_checked : box12112_3_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram241_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram243_run (by decide +kernel)

def box12112_3_gram241 : Tree 12 := .split 4 0x9562613260326130 2 8 (-86208089128673) box12112_3_gram242 box12112_3_gram243
private theorem box12112_3_gram241_checked : box12112_3_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram239_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram241_run box12112_3_gram241_left_eq box12112_3_gram241_right_eq box12112_3_gram242_checked box12112_3_gram243_checked

def box12112_3_gram239 : Tree 12 := .split 3 0x927172838632 3 6 (-61972005301271) box12112_3_gram240 box12112_3_gram241
private theorem box12112_3_gram239_checked : box12112_3_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram238_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram239_run box12112_3_gram239_left_eq box12112_3_gram239_right_eq box12112_3_gram240_checked box12112_3_gram241_checked

private def box12112_3_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram238_right.bind (run row12112Orientation.signs 9 0x432043984285937575218421428572838132))).map Grid.toRows)
private def box12112_3_gram244_run0 : Option (Grid 12) := box12112_3_gram244_run0Rows.map Grid.ofRows
private theorem box12112_3_gram244_run0_eq : (box12112_3_gram238_right.bind (run row12112Orientation.signs 9 0x432043984285937575218421428572838132)) = box12112_3_gram244_run0 := by decide +kernel

private theorem box12112_3_gram244_run : box12112_3_gram238_right.bind (run row12112Orientation.signs 9 0x432043984285937575218421428572838132) = box12112_3_gram244_run0 :=
  box12112_3_gram244_run0_eq

def box12112_3_gram244 : Tree 12 := .close 9 0x432043984285937575218421428572838132
private theorem box12112_3_gram244_checked : box12112_3_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram238_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram244_run (by decide +kernel)

def box12112_3_gram238 : Tree 12 := .split 6 0x513251207263506365326032 2 8 (-62544355963931) box12112_3_gram239 box12112_3_gram244
private theorem box12112_3_gram238_checked : box12112_3_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram237_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram238_run box12112_3_gram238_left_eq box12112_3_gram238_right_eq box12112_3_gram239_checked box12112_3_gram244_checked

private def box12112_3_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram237_right.bind (run row12112Orientation.signs 4 0x5132512050636032))).map Grid.toRows)
private def box12112_3_gram245_run0 : Option (Grid 12) := box12112_3_gram245_run0Rows.map Grid.ofRows
private theorem box12112_3_gram245_run0_eq : (box12112_3_gram237_right.bind (run row12112Orientation.signs 4 0x5132512050636032)) = box12112_3_gram245_run0 := by decide +kernel

private theorem box12112_3_gram245_run : box12112_3_gram237_right.bind (run row12112Orientation.signs 4 0x5132512050636032) = box12112_3_gram245_run0 :=
  box12112_3_gram245_run0_eq

private def box12112_3_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram245_run0 0 0 2 8 (-62544355963931) false).map Grid.toRows)
private def box12112_3_gram245_left : Option (Grid 12) := box12112_3_gram245_leftRows.map Grid.ofRows
private theorem box12112_3_gram245_left_eq : splitChild? row12112Orientation.signs box12112_3_gram245_run0 0 0 2 8 (-62544355963931) false = box12112_3_gram245_left := by decide +kernel

private def box12112_3_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram245_run0 0 0 2 8 (-62544355963931) true).map Grid.toRows)
private def box12112_3_gram245_right : Option (Grid 12) := box12112_3_gram245_rightRows.map Grid.ofRows
private theorem box12112_3_gram245_right_eq : splitChild? row12112Orientation.signs box12112_3_gram245_run0 0 0 2 8 (-62544355963931) true = box12112_3_gram245_right := by decide +kernel

private def box12112_3_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram245_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_3_gram246_run0 : Option (Grid 12) := box12112_3_gram246_run0Rows.map Grid.ofRows
private theorem box12112_3_gram246_run0_eq : (box12112_3_gram245_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_3_gram246_run0 := by decide +kernel

private theorem box12112_3_gram246_run : box12112_3_gram245_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_3_gram246_run0 :=
  box12112_3_gram246_run0_eq

private def box12112_3_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram246_run0 0 0 3 6 (-13553173480745) false).map Grid.toRows)
private def box12112_3_gram246_left : Option (Grid 12) := box12112_3_gram246_leftRows.map Grid.ofRows
private theorem box12112_3_gram246_left_eq : splitChild? row12112Orientation.signs box12112_3_gram246_run0 0 0 3 6 (-13553173480745) false = box12112_3_gram246_left := by decide +kernel

private def box12112_3_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram246_run0 0 0 3 6 (-13553173480745) true).map Grid.toRows)
private def box12112_3_gram246_right : Option (Grid 12) := box12112_3_gram246_rightRows.map Grid.ofRows
private theorem box12112_3_gram246_right_eq : splitChild? row12112Orientation.signs box12112_3_gram246_run0 0 0 3 6 (-13553173480745) true = box12112_3_gram246_right := by decide +kernel

private def box12112_3_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram246_left.bind (run row12112Orientation.signs 4 0x7263936260326130))).map Grid.toRows)
private def box12112_3_gram247_run0 : Option (Grid 12) := box12112_3_gram247_run0Rows.map Grid.ofRows
private theorem box12112_3_gram247_run0_eq : (box12112_3_gram246_left.bind (run row12112Orientation.signs 4 0x7263936260326130)) = box12112_3_gram247_run0 := by decide +kernel

private theorem box12112_3_gram247_run : box12112_3_gram246_left.bind (run row12112Orientation.signs 4 0x7263936260326130) = box12112_3_gram247_run0 :=
  box12112_3_gram247_run0_eq

private def box12112_3_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram247_run0 0 0 2 8 (-86208089128673) false).map Grid.toRows)
private def box12112_3_gram247_left : Option (Grid 12) := box12112_3_gram247_leftRows.map Grid.ofRows
private theorem box12112_3_gram247_left_eq : splitChild? row12112Orientation.signs box12112_3_gram247_run0 0 0 2 8 (-86208089128673) false = box12112_3_gram247_left := by decide +kernel

private def box12112_3_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram247_run0 0 0 2 8 (-86208089128673) true).map Grid.toRows)
private def box12112_3_gram247_right : Option (Grid 12) := box12112_3_gram247_rightRows.map Grid.ofRows
private theorem box12112_3_gram247_right_eq : splitChild? row12112Orientation.signs box12112_3_gram247_run0 0 0 2 8 (-86208089128673) true = box12112_3_gram247_right := by decide +kernel

private def box12112_3_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram247_left.bind (run row12112Orientation.signs 10 0x9071902186929582703292717283918386328132))).map Grid.toRows)
private def box12112_3_gram248_run0 : Option (Grid 12) := box12112_3_gram248_run0Rows.map Grid.ofRows
private theorem box12112_3_gram248_run0_eq : (box12112_3_gram247_left.bind (run row12112Orientation.signs 10 0x9071902186929582703292717283918386328132)) = box12112_3_gram248_run0 := by decide +kernel

private theorem box12112_3_gram248_run : box12112_3_gram247_left.bind (run row12112Orientation.signs 10 0x9071902186929582703292717283918386328132) = box12112_3_gram248_run0 :=
  box12112_3_gram248_run0_eq

private def box12112_3_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram248_run0 0 0 3 6 (-25657881435877) false).map Grid.toRows)
private def box12112_3_gram248_left : Option (Grid 12) := box12112_3_gram248_leftRows.map Grid.ofRows
private theorem box12112_3_gram248_left_eq : splitChild? row12112Orientation.signs box12112_3_gram248_run0 0 0 3 6 (-25657881435877) false = box12112_3_gram248_left := by decide +kernel

private def box12112_3_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram248_run0 0 0 3 6 (-25657881435877) true).map Grid.toRows)
private def box12112_3_gram248_right : Option (Grid 12) := box12112_3_gram248_rightRows.map Grid.ofRows
private theorem box12112_3_gram248_right_eq : splitChild? row12112Orientation.signs box12112_3_gram248_run0 0 0 3 6 (-25657881435877) true = box12112_3_gram248_right := by decide +kernel

private def box12112_3_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram248_left.bind (run row12112Orientation.signs 10 0x8652869065988296906395629362863265326032))).map Grid.toRows)
private def box12112_3_gram249_run0 : Option (Grid 12) := box12112_3_gram249_run0Rows.map Grid.ofRows
private theorem box12112_3_gram249_run0_eq : (box12112_3_gram248_left.bind (run row12112Orientation.signs 10 0x8652869065988296906395629362863265326032)) = box12112_3_gram249_run0 := by decide +kernel

private theorem box12112_3_gram249_run : box12112_3_gram248_left.bind (run row12112Orientation.signs 10 0x8652869065988296906395629362863265326032) = box12112_3_gram249_run0 :=
  box12112_3_gram249_run0_eq

def box12112_3_gram249 : Tree 12 := .close 10 0x8652869065988296906395629362863265326032
private theorem box12112_3_gram249_checked : box12112_3_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram248_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram249_run (by decide +kernel)

private def box12112_3_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram248_right.bind (run row12112Orientation.signs 15 0x809690829052863250329071829692868063706386907683906393626032))).map Grid.toRows)
private def box12112_3_gram250_run0 : Option (Grid 12) := box12112_3_gram250_run0Rows.map Grid.ofRows
private theorem box12112_3_gram250_run0_eq : (box12112_3_gram248_right.bind (run row12112Orientation.signs 15 0x809690829052863250329071829692868063706386907683906393626032)) = box12112_3_gram250_run0 := by decide +kernel

private theorem box12112_3_gram250_run : box12112_3_gram248_right.bind (run row12112Orientation.signs 15 0x809690829052863250329071829692868063706386907683906393626032) = box12112_3_gram250_run0 :=
  box12112_3_gram250_run0_eq

def box12112_3_gram250 : Tree 12 := .close 15 0x809690829052863250329071829692868063706386907683906393626032
private theorem box12112_3_gram250_checked : box12112_3_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram248_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram250_run (by decide +kernel)

def box12112_3_gram248 : Tree 12 := .split 10 0x9071902186929582703292717283918386328132 3 6 (-25657881435877) box12112_3_gram249 box12112_3_gram250
private theorem box12112_3_gram248_checked : box12112_3_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram247_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram248_run box12112_3_gram248_left_eq box12112_3_gram248_right_eq box12112_3_gram249_checked box12112_3_gram250_checked

private def box12112_3_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram247_right.bind (run row12112Orientation.signs 10 0x3261619464808063863286526532538291828132))).map Grid.toRows)
private def box12112_3_gram251_run0 : Option (Grid 12) := box12112_3_gram251_run0Rows.map Grid.ofRows
private theorem box12112_3_gram251_run0_eq : (box12112_3_gram247_right.bind (run row12112Orientation.signs 10 0x3261619464808063863286526532538291828132)) = box12112_3_gram251_run0 := by decide +kernel

private theorem box12112_3_gram251_run : box12112_3_gram247_right.bind (run row12112Orientation.signs 10 0x3261619464808063863286526532538291828132) = box12112_3_gram251_run0 :=
  box12112_3_gram251_run0_eq

def box12112_3_gram251 : Tree 12 := .close 10 0x3261619464808063863286526532538291828132
private theorem box12112_3_gram251_checked : box12112_3_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram247_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram251_run (by decide +kernel)

def box12112_3_gram247 : Tree 12 := .split 4 0x7263936260326130 2 8 (-86208089128673) box12112_3_gram248 box12112_3_gram251
private theorem box12112_3_gram247_checked : box12112_3_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram246_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram247_run box12112_3_gram247_left_eq box12112_3_gram247_right_eq box12112_3_gram248_checked box12112_3_gram251_checked

private def box12112_3_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram246_right.bind (run row12112Orientation.signs 5 0x93628652653260326130))).map Grid.toRows)
private def box12112_3_gram252_run0 : Option (Grid 12) := box12112_3_gram252_run0Rows.map Grid.ofRows
private theorem box12112_3_gram252_run0_eq : (box12112_3_gram246_right.bind (run row12112Orientation.signs 5 0x93628652653260326130)) = box12112_3_gram252_run0 := by decide +kernel

private theorem box12112_3_gram252_run : box12112_3_gram246_right.bind (run row12112Orientation.signs 5 0x93628652653260326130) = box12112_3_gram252_run0 :=
  box12112_3_gram252_run0_eq

private def box12112_3_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram252_run0 0 0 2 8 (-86208089128673) false).map Grid.toRows)
private def box12112_3_gram252_left : Option (Grid 12) := box12112_3_gram252_leftRows.map Grid.ofRows
private theorem box12112_3_gram252_left_eq : splitChild? row12112Orientation.signs box12112_3_gram252_run0 0 0 2 8 (-86208089128673) false = box12112_3_gram252_left := by decide +kernel

private def box12112_3_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram252_run0 0 0 2 8 (-86208089128673) true).map Grid.toRows)
private def box12112_3_gram252_right : Option (Grid 12) := box12112_3_gram252_rightRows.map Grid.ofRows
private theorem box12112_3_gram252_right_eq : splitChild? row12112Orientation.signs box12112_3_gram252_run0 0 0 2 8 (-86208089128673) true = box12112_3_gram252_right := by decide +kernel

private def box12112_3_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram252_left.bind (run row12112Orientation.signs 10 0x9071703290217285752176837283918386328132))).map Grid.toRows)
private def box12112_3_gram253_run0 : Option (Grid 12) := box12112_3_gram253_run0Rows.map Grid.ofRows
private theorem box12112_3_gram253_run0_eq : (box12112_3_gram252_left.bind (run row12112Orientation.signs 10 0x9071703290217285752176837283918386328132)) = box12112_3_gram253_run0 := by decide +kernel

private theorem box12112_3_gram253_run : box12112_3_gram252_left.bind (run row12112Orientation.signs 10 0x9071703290217285752176837283918386328132) = box12112_3_gram253_run0 :=
  box12112_3_gram253_run0_eq

private def box12112_3_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram253_run0 0 0 3 6 (-1448465525614) false).map Grid.toRows)
private def box12112_3_gram253_left : Option (Grid 12) := box12112_3_gram253_leftRows.map Grid.ofRows
private theorem box12112_3_gram253_left_eq : splitChild? row12112Orientation.signs box12112_3_gram253_run0 0 0 3 6 (-1448465525614) false = box12112_3_gram253_left := by decide +kernel

private def box12112_3_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram253_run0 0 0 3 6 (-1448465525614) true).map Grid.toRows)
private def box12112_3_gram253_right : Option (Grid 12) := box12112_3_gram253_rightRows.map Grid.ofRows
private theorem box12112_3_gram253_right_eq : splitChild? row12112Orientation.signs box12112_3_gram253_run0 0 0 3 6 (-1448465525614) true = box12112_3_gram253_right := by decide +kernel

private def box12112_3_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram253_left.bind (run row12112Orientation.signs 14 0x63216194648080638690806390718690906370639362863276326032))).map Grid.toRows)
private def box12112_3_gram254_run0 : Option (Grid 12) := box12112_3_gram254_run0Rows.map Grid.ofRows
private theorem box12112_3_gram254_run0_eq : (box12112_3_gram253_left.bind (run row12112Orientation.signs 14 0x63216194648080638690806390718690906370639362863276326032)) = box12112_3_gram254_run0 := by decide +kernel

private theorem box12112_3_gram254_run : box12112_3_gram253_left.bind (run row12112Orientation.signs 14 0x63216194648080638690806390718690906370639362863276326032) = box12112_3_gram254_run0 :=
  box12112_3_gram254_run0_eq

def box12112_3_gram254 : Tree 12 := .close 14 0x63216194648080638690806390718690906370639362863276326032
private theorem box12112_3_gram254_checked : box12112_3_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram253_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram254_run (by decide +kernel)

private def box12112_3_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram253_right.bind (run row12112Orientation.signs 32 0x8164865464838132613284915481438184615461326186906194816351638063658291628690648053866194806386906480806390718690806370639071869076839183906370639362653261326032))).map Grid.toRows)
private def box12112_3_gram255_run0 : Option (Grid 12) := box12112_3_gram255_run0Rows.map Grid.ofRows
private theorem box12112_3_gram255_run0_eq : (box12112_3_gram253_right.bind (run row12112Orientation.signs 32 0x8164865464838132613284915481438184615461326186906194816351638063658291628690648053866194806386906480806390718690806370639071869076839183906370639362653261326032)) = box12112_3_gram255_run0 := by decide +kernel

private def box12112_3_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram255_run0.bind (run row12112Orientation.signs 8 0x81648654648381326132849154814381))).map Grid.toRows)
private def box12112_3_gram255_run32 : Option (Grid 12) := box12112_3_gram255_run32Rows.map Grid.ofRows
private theorem box12112_3_gram255_run32_eq : (box12112_3_gram255_run0.bind (run row12112Orientation.signs 8 0x81648654648381326132849154814381)) = box12112_3_gram255_run32 := by decide +kernel

private theorem box12112_3_gram255_run : box12112_3_gram253_right.bind (run row12112Orientation.signs 40 0x8164865464838132613284915481438184615461326186906194816351638063658291628690648053866194806386906480806390718690806370639071869076839183906370639362653261326032) = box12112_3_gram255_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x8164865464838132613284915481438184615461326186906194816351638063658291628690648053866194806386906480806390718690806370639071869076839183906370639362653261326032 box12112_3_gram255_run0_eq (box12112_3_gram255_run32_eq)

def box12112_3_gram255 : Tree 12 := .close 40 0x8164865464838132613284915481438184615461326186906194816351638063658291628690648053866194806386906480806390718690806370639071869076839183906370639362653261326032
private theorem box12112_3_gram255_checked : box12112_3_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram253_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram255_run (by decide +kernel)

def box12112_3_gram253 : Tree 12 := .split 10 0x9071703290217285752176837283918386328132 3 6 (-1448465525614) box12112_3_gram254 box12112_3_gram255
private theorem box12112_3_gram253_checked : box12112_3_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram252_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram253_run box12112_3_gram253_left_eq box12112_3_gram253_right_eq box12112_3_gram254_checked box12112_3_gram255_checked

private def box12112_3_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram252_right.bind (run row12112Orientation.signs 12 0x918481639162846186216194648080638632918286528132))).map Grid.toRows)
private def box12112_3_gram256_run0 : Option (Grid 12) := box12112_3_gram256_run0Rows.map Grid.ofRows
private theorem box12112_3_gram256_run0_eq : (box12112_3_gram252_right.bind (run row12112Orientation.signs 12 0x918481639162846186216194648080638632918286528132)) = box12112_3_gram256_run0 := by decide +kernel

private theorem box12112_3_gram256_run : box12112_3_gram252_right.bind (run row12112Orientation.signs 12 0x918481639162846186216194648080638632918286528132) = box12112_3_gram256_run0 :=
  box12112_3_gram256_run0_eq

def box12112_3_gram256 : Tree 12 := .close 12 0x918481639162846186216194648080638632918286528132
private theorem box12112_3_gram256_checked : box12112_3_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram252_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram256_run (by decide +kernel)

def box12112_3_gram252 : Tree 12 := .split 5 0x93628652653260326130 2 8 (-86208089128673) box12112_3_gram253 box12112_3_gram256
private theorem box12112_3_gram252_checked : box12112_3_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram246_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram252_run box12112_3_gram252_left_eq box12112_3_gram252_right_eq box12112_3_gram253_checked box12112_3_gram256_checked

def box12112_3_gram246 : Tree 12 := .split 2 0x92717283 3 6 (-13553173480745) box12112_3_gram247 box12112_3_gram252
private theorem box12112_3_gram246_checked : box12112_3_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram245_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram246_run box12112_3_gram246_left_eq box12112_3_gram246_right_eq box12112_3_gram247_checked box12112_3_gram252_checked

private def box12112_3_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram245_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132))).map Grid.toRows)
private def box12112_3_gram257_run0 : Option (Grid 12) := box12112_3_gram257_run0Rows.map Grid.ofRows
private theorem box12112_3_gram257_run0_eq : (box12112_3_gram245_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132)) = box12112_3_gram257_run0 := by decide +kernel

private theorem box12112_3_gram257_run : box12112_3_gram245_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132) = box12112_3_gram257_run0 :=
  box12112_3_gram257_run0_eq

def box12112_3_gram257 : Tree 12 := .close 9 0x432043984285936292718421428572838132
private theorem box12112_3_gram257_checked : box12112_3_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram245_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram257_run (by decide +kernel)

def box12112_3_gram245 : Tree 12 := .split 4 0x5132512050636032 2 8 (-62544355963931) box12112_3_gram246 box12112_3_gram257
private theorem box12112_3_gram245_checked : box12112_3_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram237_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram245_run box12112_3_gram245_left_eq box12112_3_gram245_right_eq box12112_3_gram246_checked box12112_3_gram257_checked

def box12112_3_gram237 : Tree 12 := .split 15 0x321021303210213042103210213032102130321021303210213032102130 3 6 (-37762589391008) box12112_3_gram238 box12112_3_gram245
theorem box12112_3_gram237_checked : box12112_3_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram177_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram237_run box12112_3_gram237_left_eq box12112_3_gram237_right_eq box12112_3_gram238_checked box12112_3_gram245_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
