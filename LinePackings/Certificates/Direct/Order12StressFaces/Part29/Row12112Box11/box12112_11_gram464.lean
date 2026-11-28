module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

/-! # Gram checks for row 12112 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_11_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram354_right.bind (run row12112Orientation.signs 21 0x823121303210213032107283213032102130321021306120321042536582813251326032823172302130))).map Grid.toRows)
private def box12112_11_gram464_run0 : Option (Grid 12) := box12112_11_gram464_run0Rows.map Grid.ofRows
private theorem box12112_11_gram464_run0_eq : (box12112_11_gram354_right.bind (run row12112Orientation.signs 21 0x823121303210213032107283213032102130321021306120321042536582813251326032823172302130)) = box12112_11_gram464_run0 := by decide +kernel

private theorem box12112_11_gram464_run : box12112_11_gram354_right.bind (run row12112Orientation.signs 21 0x823121303210213032107283213032102130321021306120321042536582813251326032823172302130) = box12112_11_gram464_run0 :=
  box12112_11_gram464_run0_eq

private def box12112_11_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram464_run0 0 0 3 6 (61910807446432) false).map Grid.toRows)
private def box12112_11_gram464_left : Option (Grid 12) := box12112_11_gram464_leftRows.map Grid.ofRows
private theorem box12112_11_gram464_left_eq : splitChild? row12112Orientation.signs box12112_11_gram464_run0 0 0 3 6 (61910807446432) false = box12112_11_gram464_left := by decide +kernel

private def box12112_11_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram464_run0 0 0 3 6 (61910807446432) true).map Grid.toRows)
private def box12112_11_gram464_right : Option (Grid 12) := box12112_11_gram464_rightRows.map Grid.ofRows
private theorem box12112_11_gram464_right_eq : splitChild? row12112Orientation.signs box12112_11_gram464_run0 0 0 3 6 (61910807446432) true = box12112_11_gram464_right := by decide +kernel

private def box12112_11_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram464_left.bind (run row12112Orientation.signs 8 0x75217285513275215120506365326032))).map Grid.toRows)
private def box12112_11_gram465_run0 : Option (Grid 12) := box12112_11_gram465_run0Rows.map Grid.ofRows
private theorem box12112_11_gram465_run0_eq : (box12112_11_gram464_left.bind (run row12112Orientation.signs 8 0x75217285513275215120506365326032)) = box12112_11_gram465_run0 := by decide +kernel

private theorem box12112_11_gram465_run : box12112_11_gram464_left.bind (run row12112Orientation.signs 8 0x75217285513275215120506365326032) = box12112_11_gram465_run0 :=
  box12112_11_gram465_run0_eq

private def box12112_11_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram465_run0 0 0 3 6 (37895192257486) false).map Grid.toRows)
private def box12112_11_gram465_left : Option (Grid 12) := box12112_11_gram465_leftRows.map Grid.ofRows
private theorem box12112_11_gram465_left_eq : splitChild? row12112Orientation.signs box12112_11_gram465_run0 0 0 3 6 (37895192257486) false = box12112_11_gram465_left := by decide +kernel

private def box12112_11_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram465_run0 0 0 3 6 (37895192257486) true).map Grid.toRows)
private def box12112_11_gram465_right : Option (Grid 12) := box12112_11_gram465_rightRows.map Grid.ofRows
private theorem box12112_11_gram465_right_eq : splitChild? row12112Orientation.signs box12112_11_gram465_run0 0 0 3 6 (37895192257486) true = box12112_11_gram465_right := by decide +kernel

private theorem box12112_11_gram466_run : box12112_11_gram465_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram465_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram465_left

private def box12112_11_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram465_left 0 0 2 8 (-132860308170439) false).map Grid.toRows)
private def box12112_11_gram466_left : Option (Grid 12) := box12112_11_gram466_leftRows.map Grid.ofRows
private theorem box12112_11_gram466_left_eq : splitChild? row12112Orientation.signs box12112_11_gram465_left 0 0 2 8 (-132860308170439) false = box12112_11_gram466_left := by decide +kernel

private def box12112_11_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram465_left 0 0 2 8 (-132860308170439) true).map Grid.toRows)
private def box12112_11_gram466_right : Option (Grid 12) := box12112_11_gram466_rightRows.map Grid.ofRows
private theorem box12112_11_gram466_right_eq : splitChild? row12112Orientation.signs box12112_11_gram465_left 0 0 2 8 (-132860308170439) true = box12112_11_gram466_right := by decide +kernel

private def box12112_11_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram466_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_11_gram467_run0 : Option (Grid 12) := box12112_11_gram467_run0Rows.map Grid.ofRows
private theorem box12112_11_gram467_run0_eq : (box12112_11_gram466_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_11_gram467_run0 := by decide +kernel

private theorem box12112_11_gram467_run : box12112_11_gram466_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_11_gram467_run0 :=
  box12112_11_gram467_run0_eq

def box12112_11_gram467 : Tree 12 := .close 1 0x8032
private theorem box12112_11_gram467_checked : box12112_11_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram466_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram467_run (by decide +kernel)

private def box12112_11_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram466_right.bind (run row12112Orientation.signs 3 0x927150828132))).map Grid.toRows)
private def box12112_11_gram468_run0 : Option (Grid 12) := box12112_11_gram468_run0Rows.map Grid.ofRows
private theorem box12112_11_gram468_run0_eq : (box12112_11_gram466_right.bind (run row12112Orientation.signs 3 0x927150828132)) = box12112_11_gram468_run0 := by decide +kernel

private theorem box12112_11_gram468_run : box12112_11_gram466_right.bind (run row12112Orientation.signs 3 0x927150828132) = box12112_11_gram468_run0 :=
  box12112_11_gram468_run0_eq

private def box12112_11_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram468_run0 0 0 3 6 (25887384663013) false).map Grid.toRows)
private def box12112_11_gram468_left : Option (Grid 12) := box12112_11_gram468_leftRows.map Grid.ofRows
private theorem box12112_11_gram468_left_eq : splitChild? row12112Orientation.signs box12112_11_gram468_run0 0 0 3 6 (25887384663013) false = box12112_11_gram468_left := by decide +kernel

private def box12112_11_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram468_run0 0 0 3 6 (25887384663013) true).map Grid.toRows)
private def box12112_11_gram468_right : Option (Grid 12) := box12112_11_gram468_rightRows.map Grid.ofRows
private theorem box12112_11_gram468_right_eq : splitChild? row12112Orientation.signs box12112_11_gram468_run0 0 0 3 6 (25887384663013) true = box12112_11_gram468_right := by decide +kernel

private def box12112_11_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram468_left.bind (run row12112Orientation.signs 32 0x63206098809690868063608290529271907186909286918393629052869092865063658290718690706395829562927190719031768391838673706393628632763265326032))).map Grid.toRows)
private def box12112_11_gram469_run0 : Option (Grid 12) := box12112_11_gram469_run0Rows.map Grid.ofRows
private theorem box12112_11_gram469_run0_eq : (box12112_11_gram468_left.bind (run row12112Orientation.signs 32 0x63206098809690868063608290529271907186909286918393629052869092865063658290718690706395829562927190719031768391838673706393628632763265326032)) = box12112_11_gram469_run0 := by decide +kernel

private def box12112_11_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram469_run0.bind (run row12112Orientation.signs 3 0x632060988096))).map Grid.toRows)
private def box12112_11_gram469_run32 : Option (Grid 12) := box12112_11_gram469_run32Rows.map Grid.ofRows
private theorem box12112_11_gram469_run32_eq : (box12112_11_gram469_run0.bind (run row12112Orientation.signs 3 0x632060988096)) = box12112_11_gram469_run32 := by decide +kernel

private theorem box12112_11_gram469_run : box12112_11_gram468_left.bind (run row12112Orientation.signs 35 0x63206098809690868063608290529271907186909286918393629052869092865063658290718690706395829562927190719031768391838673706393628632763265326032) = box12112_11_gram469_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x63206098809690868063608290529271907186909286918393629052869092865063658290718690706395829562927190719031768391838673706393628632763265326032 box12112_11_gram469_run0_eq (box12112_11_gram469_run32_eq)

def box12112_11_gram469 : Tree 12 := .close 35 0x63206098809690868063608290529271907186909286918393629052869092865063658290718690706395829562927190719031768391838673706393628632763265326032
private theorem box12112_11_gram469_checked : box12112_11_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram468_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram469_run (by decide +kernel)

private def box12112_11_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram468_right.bind (run row12112Orientation.signs 9 0x403143919071918370639362906276326032))).map Grid.toRows)
private def box12112_11_gram470_run0 : Option (Grid 12) := box12112_11_gram470_run0Rows.map Grid.ofRows
private theorem box12112_11_gram470_run0_eq : (box12112_11_gram468_right.bind (run row12112Orientation.signs 9 0x403143919071918370639362906276326032)) = box12112_11_gram470_run0 := by decide +kernel

private theorem box12112_11_gram470_run : box12112_11_gram468_right.bind (run row12112Orientation.signs 9 0x403143919071918370639362906276326032) = box12112_11_gram470_run0 :=
  box12112_11_gram470_run0_eq

private def box12112_11_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram470_run0 0 0 2 3 (89320123929528) false).map Grid.toRows)
private def box12112_11_gram470_left : Option (Grid 12) := box12112_11_gram470_leftRows.map Grid.ofRows
private theorem box12112_11_gram470_left_eq : splitChild? row12112Orientation.signs box12112_11_gram470_run0 0 0 2 3 (89320123929528) false = box12112_11_gram470_left := by decide +kernel

private def box12112_11_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram470_run0 0 0 2 3 (89320123929528) true).map Grid.toRows)
private def box12112_11_gram470_right : Option (Grid 12) := box12112_11_gram470_rightRows.map Grid.ofRows
private theorem box12112_11_gram470_right_eq : splitChild? row12112Orientation.signs box12112_11_gram470_run0 0 0 2 3 (89320123929528) true = box12112_11_gram470_right := by decide +kernel

private def box12112_11_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram470_left.bind (run row12112Orientation.signs 32 0x841081964096908661948493819391839362816290628690643092868063439192719071869072839183706393629062815286327632813261325132603292712130))).map Grid.toRows)
private def box12112_11_gram471_run0 : Option (Grid 12) := box12112_11_gram471_run0Rows.map Grid.ofRows
private theorem box12112_11_gram471_run0_eq : (box12112_11_gram470_left.bind (run row12112Orientation.signs 32 0x841081964096908661948493819391839362816290628690643092868063439192719071869072839183706393629062815286327632813261325132603292712130)) = box12112_11_gram471_run0 := by decide +kernel

private def box12112_11_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram471_run0.bind (run row12112Orientation.signs 1 0x8410))).map Grid.toRows)
private def box12112_11_gram471_run32 : Option (Grid 12) := box12112_11_gram471_run32Rows.map Grid.ofRows
private theorem box12112_11_gram471_run32_eq : (box12112_11_gram471_run0.bind (run row12112Orientation.signs 1 0x8410)) = box12112_11_gram471_run32 := by decide +kernel

private theorem box12112_11_gram471_run : box12112_11_gram470_left.bind (run row12112Orientation.signs 33 0x841081964096908661948493819391839362816290628690643092868063439192719071869072839183706393629062815286327632813261325132603292712130) = box12112_11_gram471_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x841081964096908661948493819391839362816290628690643092868063439192719071869072839183706393629062815286327632813261325132603292712130 box12112_11_gram471_run0_eq (box12112_11_gram471_run32_eq)

def box12112_11_gram471 : Tree 12 := .close 33 0x841081964096908661948493819391839362816290628690643092868063439192719071869072839183706393629062815286327632813261325132603292712130
private theorem box12112_11_gram471_checked : box12112_11_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram470_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram471_run (by decide +kernel)

private def box12112_11_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram470_right.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_11_gram472_run0 : Option (Grid 12) := box12112_11_gram472_run0Rows.map Grid.ofRows
private theorem box12112_11_gram472_run0_eq : (box12112_11_gram470_right.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_11_gram472_run0 := by decide +kernel

private theorem box12112_11_gram472_run : box12112_11_gram470_right.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_11_gram472_run0 :=
  box12112_11_gram472_run0_eq

def box12112_11_gram472 : Tree 12 := .close 3 0x829692868632
private theorem box12112_11_gram472_checked : box12112_11_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram470_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram472_run (by decide +kernel)

def box12112_11_gram470 : Tree 12 := .split 9 0x403143919071918370639362906276326032 2 3 (89320123929528) box12112_11_gram471 box12112_11_gram472
private theorem box12112_11_gram470_checked : box12112_11_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram468_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram470_run box12112_11_gram470_left_eq box12112_11_gram470_right_eq box12112_11_gram471_checked box12112_11_gram472_checked

def box12112_11_gram468 : Tree 12 := .split 3 0x927150828132 3 6 (25887384663013) box12112_11_gram469 box12112_11_gram470
private theorem box12112_11_gram468_checked : box12112_11_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram466_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram468_run box12112_11_gram468_left_eq box12112_11_gram468_right_eq box12112_11_gram469_checked box12112_11_gram470_checked

def box12112_11_gram466 : Tree 12 := .split 0 0x0 2 8 (-132860308170439) box12112_11_gram467 box12112_11_gram468
private theorem box12112_11_gram466_checked : box12112_11_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram465_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram466_run box12112_11_gram466_left_eq box12112_11_gram466_right_eq box12112_11_gram467_checked box12112_11_gram468_checked

private def box12112_11_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram465_right.bind (run row12112Orientation.signs 5 0xb160b063865365326132))).map Grid.toRows)
private def box12112_11_gram473_run0 : Option (Grid 12) := box12112_11_gram473_run0Rows.map Grid.ofRows
private theorem box12112_11_gram473_run0_eq : (box12112_11_gram465_right.bind (run row12112Orientation.signs 5 0xb160b063865365326132)) = box12112_11_gram473_run0 := by decide +kernel

private theorem box12112_11_gram473_run : box12112_11_gram465_right.bind (run row12112Orientation.signs 5 0xb160b063865365326132) = box12112_11_gram473_run0 :=
  box12112_11_gram473_run0_eq

private def box12112_11_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram473_run0 0 0 2 8 (-132860308170439) false).map Grid.toRows)
private def box12112_11_gram473_left : Option (Grid 12) := box12112_11_gram473_leftRows.map Grid.ofRows
private theorem box12112_11_gram473_left_eq : splitChild? row12112Orientation.signs box12112_11_gram473_run0 0 0 2 8 (-132860308170439) false = box12112_11_gram473_left := by decide +kernel

private def box12112_11_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram473_run0 0 0 2 8 (-132860308170439) true).map Grid.toRows)
private def box12112_11_gram473_right : Option (Grid 12) := box12112_11_gram473_rightRows.map Grid.ofRows
private theorem box12112_11_gram473_right_eq : splitChild? row12112Orientation.signs box12112_11_gram473_run0 0 0 2 8 (-132860308170439) true = box12112_11_gram473_right := by decide +kernel

private def box12112_11_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram473_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_11_gram474_run0 : Option (Grid 12) := box12112_11_gram474_run0Rows.map Grid.ofRows
private theorem box12112_11_gram474_run0_eq : (box12112_11_gram473_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_11_gram474_run0 := by decide +kernel

private theorem box12112_11_gram474_run : box12112_11_gram473_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_11_gram474_run0 :=
  box12112_11_gram474_run0_eq

def box12112_11_gram474 : Tree 12 := .close 1 0x8032
private theorem box12112_11_gram474_checked : box12112_11_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram473_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram474_run (by decide +kernel)

private def box12112_11_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram473_right.bind (run row12112Orientation.signs 3 0x927172858132))).map Grid.toRows)
private def box12112_11_gram475_run0 : Option (Grid 12) := box12112_11_gram475_run0Rows.map Grid.ofRows
private theorem box12112_11_gram475_run0_eq : (box12112_11_gram473_right.bind (run row12112Orientation.signs 3 0x927172858132)) = box12112_11_gram475_run0 := by decide +kernel

private theorem box12112_11_gram475_run : box12112_11_gram473_right.bind (run row12112Orientation.signs 3 0x927172858132) = box12112_11_gram475_run0 :=
  box12112_11_gram475_run0_eq

private def box12112_11_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram475_run0 0 0 3 6 (49902999851959) false).map Grid.toRows)
private def box12112_11_gram475_left : Option (Grid 12) := box12112_11_gram475_leftRows.map Grid.ofRows
private theorem box12112_11_gram475_left_eq : splitChild? row12112Orientation.signs box12112_11_gram475_run0 0 0 3 6 (49902999851959) false = box12112_11_gram475_left := by decide +kernel

private def box12112_11_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram475_run0 0 0 3 6 (49902999851959) true).map Grid.toRows)
private def box12112_11_gram475_right : Option (Grid 12) := box12112_11_gram475_rightRows.map Grid.ofRows
private theorem box12112_11_gram475_right_eq : splitChild? row12112Orientation.signs box12112_11_gram475_run0 0 0 3 6 (49902999851959) true = box12112_11_gram475_right := by decide +kernel

private def box12112_11_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram475_left.bind (run row12112Orientation.signs 12 0x403186904391907193629271918370639362906276326032))).map Grid.toRows)
private def box12112_11_gram476_run0 : Option (Grid 12) := box12112_11_gram476_run0Rows.map Grid.ofRows
private theorem box12112_11_gram476_run0_eq : (box12112_11_gram475_left.bind (run row12112Orientation.signs 12 0x403186904391907193629271918370639362906276326032)) = box12112_11_gram476_run0 := by decide +kernel

private theorem box12112_11_gram476_run : box12112_11_gram475_left.bind (run row12112Orientation.signs 12 0x403186904391907193629271918370639362906276326032) = box12112_11_gram476_run0 :=
  box12112_11_gram476_run0_eq

private def box12112_11_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram476_run0 0 0 2 3 (89320123929528) false).map Grid.toRows)
private def box12112_11_gram476_left : Option (Grid 12) := box12112_11_gram476_leftRows.map Grid.ofRows
private theorem box12112_11_gram476_left_eq : splitChild? row12112Orientation.signs box12112_11_gram476_run0 0 0 2 3 (89320123929528) false = box12112_11_gram476_left := by decide +kernel

private def box12112_11_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram476_run0 0 0 2 3 (89320123929528) true).map Grid.toRows)
private def box12112_11_gram476_right : Option (Grid 12) := box12112_11_gram476_rightRows.map Grid.ofRows
private theorem box12112_11_gram476_right_eq : splitChild? row12112Orientation.signs box12112_11_gram476_run0 0 0 2 3 (89320123929528) true = box12112_11_gram476_right := by decide +kernel

private def box12112_11_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram476_left.bind (run row12112Orientation.signs 12 0x306161946430439191839362815281325132603292712130))).map Grid.toRows)
private def box12112_11_gram477_run0 : Option (Grid 12) := box12112_11_gram477_run0Rows.map Grid.ofRows
private theorem box12112_11_gram477_run0_eq : (box12112_11_gram476_left.bind (run row12112Orientation.signs 12 0x306161946430439191839362815281325132603292712130)) = box12112_11_gram477_run0 := by decide +kernel

private theorem box12112_11_gram477_run : box12112_11_gram476_left.bind (run row12112Orientation.signs 12 0x306161946430439191839362815281325132603292712130) = box12112_11_gram477_run0 :=
  box12112_11_gram477_run0_eq

def box12112_11_gram477 : Tree 12 := .close 12 0x306161946430439191839362815281325132603292712130
private theorem box12112_11_gram477_checked : box12112_11_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram476_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram477_run (by decide +kernel)

private def box12112_11_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram476_right.bind (run row12112Orientation.signs 7 0x6198819691839362863281326132))).map Grid.toRows)
private def box12112_11_gram478_run0 : Option (Grid 12) := box12112_11_gram478_run0Rows.map Grid.ofRows
private theorem box12112_11_gram478_run0_eq : (box12112_11_gram476_right.bind (run row12112Orientation.signs 7 0x6198819691839362863281326132)) = box12112_11_gram478_run0 := by decide +kernel

private theorem box12112_11_gram478_run : box12112_11_gram476_right.bind (run row12112Orientation.signs 7 0x6198819691839362863281326132) = box12112_11_gram478_run0 :=
  box12112_11_gram478_run0_eq

def box12112_11_gram478 : Tree 12 := .close 7 0x6198819691839362863281326132
private theorem box12112_11_gram478_checked : box12112_11_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram476_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram478_run (by decide +kernel)

def box12112_11_gram476 : Tree 12 := .split 12 0x403186904391907193629271918370639362906276326032 2 3 (89320123929528) box12112_11_gram477 box12112_11_gram478
private theorem box12112_11_gram476_checked : box12112_11_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram475_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram476_run box12112_11_gram476_left_eq box12112_11_gram476_right_eq box12112_11_gram477_checked box12112_11_gram478_checked

private def box12112_11_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram475_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b37243918690b263b3729362927190719183b2637063b372b2639362906276326032))).map Grid.toRows)
private def box12112_11_gram479_run0 : Option (Grid 12) := box12112_11_gram479_run0Rows.map Grid.ofRows
private theorem box12112_11_gram479_run0_eq : (box12112_11_gram475_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b37243918690b263b3729362927190719183b2637063b372b2639362906276326032)) = box12112_11_gram479_run0 := by decide +kernel

private def box12112_11_gram479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram479_run0.bind (run row12112Orientation.signs 3 0xb263b372b263))).map Grid.toRows)
private def box12112_11_gram479_run32 : Option (Grid 12) := box12112_11_gram479_run32Rows.map Grid.ofRows
private theorem box12112_11_gram479_run32_eq : (box12112_11_gram479_run0.bind (run row12112Orientation.signs 3 0xb263b372b263)) = box12112_11_gram479_run32 := by decide +kernel

private theorem box12112_11_gram479_run : box12112_11_gram475_right.bind (run row12112Orientation.signs 35 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b37243918690b263b3729362927190719183b2637063b372b2639362906276326032) = box12112_11_gram479_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b37243918690b263b3729362927190719183b2637063b372b2639362906276326032 box12112_11_gram479_run0_eq (box12112_11_gram479_run32_eq)

private def box12112_11_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram479_run32 0 0 2 3 (89320123929528) false).map Grid.toRows)
private def box12112_11_gram479_left : Option (Grid 12) := box12112_11_gram479_leftRows.map Grid.ofRows
private theorem box12112_11_gram479_left_eq : splitChild? row12112Orientation.signs box12112_11_gram479_run32 0 0 2 3 (89320123929528) false = box12112_11_gram479_left := by decide +kernel

private def box12112_11_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram479_run32 0 0 2 3 (89320123929528) true).map Grid.toRows)
private def box12112_11_gram479_right : Option (Grid 12) := box12112_11_gram479_rightRows.map Grid.ofRows
private theorem box12112_11_gram479_right_eq : splitChild? row12112Orientation.signs box12112_11_gram479_run32 0 0 2 3 (89320123929528) true = box12112_11_gram479_right := by decide +kernel

private def box12112_11_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram479_left.bind (run row12112Orientation.signs 32 0x321021b7b1a4b263b372a152b432a2b14321b1a57285b563b2634253b372b17243915461752142107285a194728391837183b263b3729362815265326132513275212130))).map Grid.toRows)
private def box12112_11_gram480_run0 : Option (Grid 12) := box12112_11_gram480_run0Rows.map Grid.ofRows
private theorem box12112_11_gram480_run0_eq : (box12112_11_gram479_left.bind (run row12112Orientation.signs 32 0x321021b7b1a4b263b372a152b432a2b14321b1a57285b563b2634253b372b17243915461752142107285a194728391837183b263b3729362815265326132513275212130)) = box12112_11_gram480_run0 := by decide +kernel

private def box12112_11_gram480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram480_run0.bind (run row12112Orientation.signs 2 0x321021b7))).map Grid.toRows)
private def box12112_11_gram480_run32 : Option (Grid 12) := box12112_11_gram480_run32Rows.map Grid.ofRows
private theorem box12112_11_gram480_run32_eq : (box12112_11_gram480_run0.bind (run row12112Orientation.signs 2 0x321021b7)) = box12112_11_gram480_run32 := by decide +kernel

private theorem box12112_11_gram480_run : box12112_11_gram479_left.bind (run row12112Orientation.signs 34 0x321021b7b1a4b263b372a152b432a2b14321b1a57285b563b2634253b372b17243915461752142107285a194728391837183b263b3729362815265326132513275212130) = box12112_11_gram480_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x321021b7b1a4b263b372a152b432a2b14321b1a57285b563b2634253b372b17243915461752142107285a194728391837183b263b3729362815265326132513275212130 box12112_11_gram480_run0_eq (box12112_11_gram480_run32_eq)

def box12112_11_gram480 : Tree 12 := .close 34 0x321021b7b1a4b263b372a152b432a2b14321b1a57285b563b2634253b372b17243915461752142107285a194728391837183b263b3729362815265326132513275212130
private theorem box12112_11_gram480_checked : box12112_11_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram479_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram480_run (by decide +kernel)

private def box12112_11_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram479_right.bind (run row12112Orientation.signs 12 0x918393623210819692869183936286328132613292712130))).map Grid.toRows)
private def box12112_11_gram481_run0 : Option (Grid 12) := box12112_11_gram481_run0Rows.map Grid.ofRows
private theorem box12112_11_gram481_run0_eq : (box12112_11_gram479_right.bind (run row12112Orientation.signs 12 0x918393623210819692869183936286328132613292712130)) = box12112_11_gram481_run0 := by decide +kernel

private theorem box12112_11_gram481_run : box12112_11_gram479_right.bind (run row12112Orientation.signs 12 0x918393623210819692869183936286328132613292712130) = box12112_11_gram481_run0 :=
  box12112_11_gram481_run0_eq

def box12112_11_gram481 : Tree 12 := .close 12 0x918393623210819692869183936286328132613292712130
private theorem box12112_11_gram481_checked : box12112_11_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram479_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram481_run (by decide +kernel)

def box12112_11_gram479 : Tree 12 := .split 35 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b37243918690b263b3729362927190719183b2637063b372b2639362906276326032 2 3 (89320123929528) box12112_11_gram480 box12112_11_gram481
private theorem box12112_11_gram479_checked : box12112_11_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram475_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram479_run box12112_11_gram479_left_eq box12112_11_gram479_right_eq box12112_11_gram480_checked box12112_11_gram481_checked

def box12112_11_gram475 : Tree 12 := .split 3 0x927172858132 3 6 (49902999851959) box12112_11_gram476 box12112_11_gram479
private theorem box12112_11_gram475_checked : box12112_11_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram473_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram475_run box12112_11_gram475_left_eq box12112_11_gram475_right_eq box12112_11_gram476_checked box12112_11_gram479_checked

def box12112_11_gram473 : Tree 12 := .split 5 0xb160b063865365326132 2 8 (-132860308170439) box12112_11_gram474 box12112_11_gram475
private theorem box12112_11_gram473_checked : box12112_11_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram465_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram473_run box12112_11_gram473_left_eq box12112_11_gram473_right_eq box12112_11_gram474_checked box12112_11_gram475_checked

def box12112_11_gram465 : Tree 12 := .split 8 0x75217285513275215120506365326032 3 6 (37895192257486) box12112_11_gram466 box12112_11_gram473
private theorem box12112_11_gram465_checked : box12112_11_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram464_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram465_run box12112_11_gram465_left_eq box12112_11_gram465_right_eq box12112_11_gram466_checked box12112_11_gram473_checked

private def box12112_11_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram464_right.bind (run row12112Orientation.signs 8 0x75217285752151325120506365326032))).map Grid.toRows)
private def box12112_11_gram482_run0 : Option (Grid 12) := box12112_11_gram482_run0Rows.map Grid.ofRows
private theorem box12112_11_gram482_run0_eq : (box12112_11_gram464_right.bind (run row12112Orientation.signs 8 0x75217285752151325120506365326032)) = box12112_11_gram482_run0 := by decide +kernel

private theorem box12112_11_gram482_run : box12112_11_gram464_right.bind (run row12112Orientation.signs 8 0x75217285752151325120506365326032) = box12112_11_gram482_run0 :=
  box12112_11_gram482_run0_eq

private def box12112_11_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram482_run0 0 0 3 6 (85926422635378) false).map Grid.toRows)
private def box12112_11_gram482_left : Option (Grid 12) := box12112_11_gram482_leftRows.map Grid.ofRows
private theorem box12112_11_gram482_left_eq : splitChild? row12112Orientation.signs box12112_11_gram482_run0 0 0 3 6 (85926422635378) false = box12112_11_gram482_left := by decide +kernel

private def box12112_11_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram482_run0 0 0 3 6 (85926422635378) true).map Grid.toRows)
private def box12112_11_gram482_right : Option (Grid 12) := box12112_11_gram482_rightRows.map Grid.ofRows
private theorem box12112_11_gram482_right_eq : splitChild? row12112Orientation.signs box12112_11_gram482_run0 0 0 3 6 (85926422635378) true = box12112_11_gram482_right := by decide +kernel

private def box12112_11_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram482_left.bind (run row12112Orientation.signs 2 0xb1626132))).map Grid.toRows)
private def box12112_11_gram483_run0 : Option (Grid 12) := box12112_11_gram483_run0Rows.map Grid.ofRows
private theorem box12112_11_gram483_run0_eq : (box12112_11_gram482_left.bind (run row12112Orientation.signs 2 0xb1626132)) = box12112_11_gram483_run0 := by decide +kernel

private theorem box12112_11_gram483_run : box12112_11_gram482_left.bind (run row12112Orientation.signs 2 0xb1626132) = box12112_11_gram483_run0 :=
  box12112_11_gram483_run0_eq

private def box12112_11_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram483_run0 0 0 2 8 (-132860308170439) false).map Grid.toRows)
private def box12112_11_gram483_left : Option (Grid 12) := box12112_11_gram483_leftRows.map Grid.ofRows
private theorem box12112_11_gram483_left_eq : splitChild? row12112Orientation.signs box12112_11_gram483_run0 0 0 2 8 (-132860308170439) false = box12112_11_gram483_left := by decide +kernel

private def box12112_11_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram483_run0 0 0 2 8 (-132860308170439) true).map Grid.toRows)
private def box12112_11_gram483_right : Option (Grid 12) := box12112_11_gram483_rightRows.map Grid.ofRows
private theorem box12112_11_gram483_right_eq : splitChild? row12112Orientation.signs box12112_11_gram483_run0 0 0 2 8 (-132860308170439) true = box12112_11_gram483_right := by decide +kernel

private def box12112_11_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram483_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_11_gram484_run0 : Option (Grid 12) := box12112_11_gram484_run0Rows.map Grid.ofRows
private theorem box12112_11_gram484_run0_eq : (box12112_11_gram483_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_11_gram484_run0 := by decide +kernel

private theorem box12112_11_gram484_run : box12112_11_gram483_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_11_gram484_run0 :=
  box12112_11_gram484_run0_eq

def box12112_11_gram484 : Tree 12 := .close 1 0x8032
private theorem box12112_11_gram484_checked : box12112_11_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram483_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram484_run (by decide +kernel)

private def box12112_11_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram483_right.bind (run row12112Orientation.signs 6 0xb263b3729271b26391727285))).map Grid.toRows)
private def box12112_11_gram485_run0 : Option (Grid 12) := box12112_11_gram485_run0Rows.map Grid.ofRows
private theorem box12112_11_gram485_run0_eq : (box12112_11_gram483_right.bind (run row12112Orientation.signs 6 0xb263b3729271b26391727285)) = box12112_11_gram485_run0 := by decide +kernel

private theorem box12112_11_gram485_run : box12112_11_gram483_right.bind (run row12112Orientation.signs 6 0xb263b3729271b26391727285) = box12112_11_gram485_run0 :=
  box12112_11_gram485_run0_eq

private def box12112_11_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram485_run0 0 0 3 6 (73918615040905) false).map Grid.toRows)
private def box12112_11_gram485_left : Option (Grid 12) := box12112_11_gram485_leftRows.map Grid.ofRows
private theorem box12112_11_gram485_left_eq : splitChild? row12112Orientation.signs box12112_11_gram485_run0 0 0 3 6 (73918615040905) false = box12112_11_gram485_left := by decide +kernel

private def box12112_11_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram485_run0 0 0 3 6 (73918615040905) true).map Grid.toRows)
private def box12112_11_gram485_right : Option (Grid 12) := box12112_11_gram485_rightRows.map Grid.ofRows
private theorem box12112_11_gram485_right_eq : splitChild? row12112Orientation.signs box12112_11_gram485_run0 0 0 3 6 (73918615040905) true = box12112_11_gram485_right := by decide +kernel

private def box12112_11_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram485_left.bind (run row12112Orientation.signs 11 0x8690b263b3729071b2637063b3727683867390626032))).map Grid.toRows)
private def box12112_11_gram486_run0 : Option (Grid 12) := box12112_11_gram486_run0Rows.map Grid.ofRows
private theorem box12112_11_gram486_run0_eq : (box12112_11_gram485_left.bind (run row12112Orientation.signs 11 0x8690b263b3729071b2637063b3727683867390626032)) = box12112_11_gram486_run0 := by decide +kernel

private theorem box12112_11_gram486_run : box12112_11_gram485_left.bind (run row12112Orientation.signs 11 0x8690b263b3729071b2637063b3727683867390626032) = box12112_11_gram486_run0 :=
  box12112_11_gram486_run0_eq

private def box12112_11_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram486_run0 0 0 2 3 (89320123929528) false).map Grid.toRows)
private def box12112_11_gram486_left : Option (Grid 12) := box12112_11_gram486_leftRows.map Grid.ofRows
private theorem box12112_11_gram486_left_eq : splitChild? row12112Orientation.signs box12112_11_gram486_run0 0 0 2 3 (89320123929528) false = box12112_11_gram486_left := by decide +kernel

private def box12112_11_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram486_run0 0 0 2 3 (89320123929528) true).map Grid.toRows)
private def box12112_11_gram486_right : Option (Grid 12) := box12112_11_gram486_rightRows.map Grid.ofRows
private theorem box12112_11_gram486_right_eq : splitChild? row12112Orientation.signs box12112_11_gram486_run0 0 0 2 3 (89320123929528) true = box12112_11_gram486_right := by decide +kernel

private def box12112_11_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram486_left.bind (run row12112Orientation.signs 25 0xb1a4b172a152b432a2b14321b1a5b563b2634253b372b172439154614210a1947283b263b372936291626532613251322130))).map Grid.toRows)
private def box12112_11_gram487_run0 : Option (Grid 12) := box12112_11_gram487_run0Rows.map Grid.ofRows
private theorem box12112_11_gram487_run0_eq : (box12112_11_gram486_left.bind (run row12112Orientation.signs 25 0xb1a4b172a152b432a2b14321b1a5b563b2634253b372b172439154614210a1947283b263b372936291626532613251322130)) = box12112_11_gram487_run0 := by decide +kernel

private theorem box12112_11_gram487_run : box12112_11_gram486_left.bind (run row12112Orientation.signs 25 0xb1a4b172a152b432a2b14321b1a5b563b2634253b372b172439154614210a1947283b263b372936291626532613251322130) = box12112_11_gram487_run0 :=
  box12112_11_gram487_run0_eq

def box12112_11_gram487 : Tree 12 := .close 25 0xb1a4b172a152b432a2b14321b1a5b563b2634253b372b172439154614210a1947283b263b372936291626532613251322130
private theorem box12112_11_gram487_checked : box12112_11_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram486_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram487_run (by decide +kernel)

private def box12112_11_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram486_right.bind (run row12112Orientation.signs 25 0x8130819680969183936290628632813261326032927190717031869021303210928691837183936290628632813260322130))).map Grid.toRows)
private def box12112_11_gram488_run0 : Option (Grid 12) := box12112_11_gram488_run0Rows.map Grid.ofRows
private theorem box12112_11_gram488_run0_eq : (box12112_11_gram486_right.bind (run row12112Orientation.signs 25 0x8130819680969183936290628632813261326032927190717031869021303210928691837183936290628632813260322130)) = box12112_11_gram488_run0 := by decide +kernel

private theorem box12112_11_gram488_run : box12112_11_gram486_right.bind (run row12112Orientation.signs 25 0x8130819680969183936290628632813261326032927190717031869021303210928691837183936290628632813260322130) = box12112_11_gram488_run0 :=
  box12112_11_gram488_run0_eq

def box12112_11_gram488 : Tree 12 := .close 25 0x8130819680969183936290628632813261326032927190717031869021303210928691837183936290628632813260322130
private theorem box12112_11_gram488_checked : box12112_11_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram486_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram488_run (by decide +kernel)

def box12112_11_gram486 : Tree 12 := .split 11 0x8690b263b3729071b2637063b3727683867390626032 2 3 (89320123929528) box12112_11_gram487 box12112_11_gram488
private theorem box12112_11_gram486_checked : box12112_11_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram485_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram486_run box12112_11_gram486_left_eq box12112_11_gram486_right_eq box12112_11_gram487_checked box12112_11_gram488_checked

private def box12112_11_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram485_right.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b37293629271b263b37291626132))).map Grid.toRows)
private def box12112_11_gram489_run0 : Option (Grid 12) := box12112_11_gram489_run0Rows.map Grid.ofRows
private theorem box12112_11_gram489_run0_eq : (box12112_11_gram485_right.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b37293629271b263b37291626132)) = box12112_11_gram489_run0 := by decide +kernel

private theorem box12112_11_gram489_run : box12112_11_gram485_right.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b37293629271b263b37291626132) = box12112_11_gram489_run0 :=
  box12112_11_gram489_run0_eq

private def box12112_11_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram489_run0 0 0 2 3 (89320123929528) false).map Grid.toRows)
private def box12112_11_gram489_left : Option (Grid 12) := box12112_11_gram489_leftRows.map Grid.ofRows
private theorem box12112_11_gram489_left_eq : splitChild? row12112Orientation.signs box12112_11_gram489_run0 0 0 2 3 (89320123929528) false = box12112_11_gram489_left := by decide +kernel

private def box12112_11_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram489_run0 0 0 2 3 (89320123929528) true).map Grid.toRows)
private def box12112_11_gram489_right : Option (Grid 12) := box12112_11_gram489_rightRows.map Grid.ofRows
private theorem box12112_11_gram489_right_eq : splitChild? row12112Orientation.signs box12112_11_gram489_run0 0 0 2 3 (89320123929528) true = box12112_11_gram489_right := by decide +kernel

private def box12112_11_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram489_left.bind (run row12112Orientation.signs 26 0xb241b42142a5b1a4b263b372b172a152b432a2b1439154614210b1a5a1947283b563b263b372b172936291626532613251322130))).map Grid.toRows)
private def box12112_11_gram490_run0 : Option (Grid 12) := box12112_11_gram490_run0Rows.map Grid.ofRows
private theorem box12112_11_gram490_run0_eq : (box12112_11_gram489_left.bind (run row12112Orientation.signs 26 0xb241b42142a5b1a4b263b372b172a152b432a2b1439154614210b1a5a1947283b563b263b372b172936291626532613251322130)) = box12112_11_gram490_run0 := by decide +kernel

private theorem box12112_11_gram490_run : box12112_11_gram489_left.bind (run row12112Orientation.signs 26 0xb241b42142a5b1a4b263b372b172a152b432a2b1439154614210b1a5a1947283b563b263b372b172936291626532613251322130) = box12112_11_gram490_run0 :=
  box12112_11_gram490_run0_eq

def box12112_11_gram490 : Tree 12 := .close 26 0xb241b42142a5b1a4b263b372b172a152b432a2b1439154614210b1a5a1947283b563b263b372b172936291626532613251322130
private theorem box12112_11_gram490_checked : box12112_11_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram489_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram490_run (by decide +kernel)

private def box12112_11_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram489_right.bind (run row12112Orientation.signs 32 0xb1a4b453b372b172a1525132a2b15461b521432121304210321054ba72857283b563b263b372b1726532b43261325132439175212130421032107285a19472837183b2634253b3729362916281326132927175212130))).map Grid.toRows)
private def box12112_11_gram491_run0 : Option (Grid 12) := box12112_11_gram491_run0Rows.map Grid.ofRows
private theorem box12112_11_gram491_run0_eq : (box12112_11_gram489_right.bind (run row12112Orientation.signs 32 0xb1a4b453b372b172a1525132a2b15461b521432121304210321054ba72857283b563b263b372b1726532b43261325132439175212130421032107285a19472837183b2634253b3729362916281326132927175212130)) = box12112_11_gram491_run0 := by decide +kernel

private def box12112_11_gram491_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram491_run0.bind (run row12112Orientation.signs 11 0xb1a4b453b372b172a1525132a2b15461b52143212130))).map Grid.toRows)
private def box12112_11_gram491_run32 : Option (Grid 12) := box12112_11_gram491_run32Rows.map Grid.ofRows
private theorem box12112_11_gram491_run32_eq : (box12112_11_gram491_run0.bind (run row12112Orientation.signs 11 0xb1a4b453b372b172a1525132a2b15461b52143212130)) = box12112_11_gram491_run32 := by decide +kernel

private theorem box12112_11_gram491_run : box12112_11_gram489_right.bind (run row12112Orientation.signs 43 0xb1a4b453b372b172a1525132a2b15461b521432121304210321054ba72857283b563b263b372b1726532b43261325132439175212130421032107285a19472837183b2634253b3729362916281326132927175212130) = box12112_11_gram491_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb1a4b453b372b172a1525132a2b15461b521432121304210321054ba72857283b563b263b372b1726532b43261325132439175212130421032107285a19472837183b2634253b3729362916281326132927175212130 box12112_11_gram491_run0_eq (box12112_11_gram491_run32_eq)

def box12112_11_gram491 : Tree 12 := .close 43 0xb1a4b453b372b172a1525132a2b15461b521432121304210321054ba72857283b563b263b372b1726532b43261325132439175212130421032107285a19472837183b2634253b3729362916281326132927175212130
private theorem box12112_11_gram491_checked : box12112_11_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram489_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram491_run (by decide +kernel)

def box12112_11_gram489 : Tree 12 := .split 30 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b37293629271b263b37291626132 2 3 (89320123929528) box12112_11_gram490 box12112_11_gram491
private theorem box12112_11_gram489_checked : box12112_11_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram485_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram489_run box12112_11_gram489_left_eq box12112_11_gram489_right_eq box12112_11_gram490_checked box12112_11_gram491_checked

def box12112_11_gram485 : Tree 12 := .split 6 0xb263b3729271b26391727285 3 6 (73918615040905) box12112_11_gram486 box12112_11_gram489
private theorem box12112_11_gram485_checked : box12112_11_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram483_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram485_run box12112_11_gram485_left_eq box12112_11_gram485_right_eq box12112_11_gram486_checked box12112_11_gram489_checked

def box12112_11_gram483 : Tree 12 := .split 2 0xb1626132 2 8 (-132860308170439) box12112_11_gram484 box12112_11_gram485
private theorem box12112_11_gram483_checked : box12112_11_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram482_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram483_run box12112_11_gram483_left_eq box12112_11_gram483_right_eq box12112_11_gram484_checked box12112_11_gram485_checked

private def box12112_11_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram482_right.bind (run row12112Orientation.signs 3 0x9271b120b063))).map Grid.toRows)
private def box12112_11_gram492_run0 : Option (Grid 12) := box12112_11_gram492_run0Rows.map Grid.ofRows
private theorem box12112_11_gram492_run0_eq : (box12112_11_gram482_right.bind (run row12112Orientation.signs 3 0x9271b120b063)) = box12112_11_gram492_run0 := by decide +kernel

private theorem box12112_11_gram492_run : box12112_11_gram482_right.bind (run row12112Orientation.signs 3 0x9271b120b063) = box12112_11_gram492_run0 :=
  box12112_11_gram492_run0_eq

private def box12112_11_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram492_run0 0 0 2 8 (-132860308170439) false).map Grid.toRows)
private def box12112_11_gram492_left : Option (Grid 12) := box12112_11_gram492_leftRows.map Grid.ofRows
private theorem box12112_11_gram492_left_eq : splitChild? row12112Orientation.signs box12112_11_gram492_run0 0 0 2 8 (-132860308170439) false = box12112_11_gram492_left := by decide +kernel

private def box12112_11_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram492_run0 0 0 2 8 (-132860308170439) true).map Grid.toRows)
private def box12112_11_gram492_right : Option (Grid 12) := box12112_11_gram492_rightRows.map Grid.ofRows
private theorem box12112_11_gram492_right_eq : splitChild? row12112Orientation.signs box12112_11_gram492_run0 0 0 2 8 (-132860308170439) true = box12112_11_gram492_right := by decide +kernel

private def box12112_11_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram492_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_11_gram493_run0 : Option (Grid 12) := box12112_11_gram493_run0Rows.map Grid.ofRows
private theorem box12112_11_gram493_run0_eq : (box12112_11_gram492_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_11_gram493_run0 := by decide +kernel

private theorem box12112_11_gram493_run : box12112_11_gram492_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_11_gram493_run0 :=
  box12112_11_gram493_run0_eq

def box12112_11_gram493 : Tree 12 := .close 1 0x8032
private theorem box12112_11_gram493_checked : box12112_11_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram492_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram493_run (by decide +kernel)

private def box12112_11_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram492_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_11_gram494_run0 : Option (Grid 12) := box12112_11_gram494_run0Rows.map Grid.ofRows
private theorem box12112_11_gram494_run0_eq : (box12112_11_gram492_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_11_gram494_run0 := by decide +kernel

private theorem box12112_11_gram494_run : box12112_11_gram492_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_11_gram494_run0 :=
  box12112_11_gram494_run0_eq

private def box12112_11_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram494_run0 0 0 3 6 (97934230229851) false).map Grid.toRows)
private def box12112_11_gram494_left : Option (Grid 12) := box12112_11_gram494_leftRows.map Grid.ofRows
private theorem box12112_11_gram494_left_eq : splitChild? row12112Orientation.signs box12112_11_gram494_run0 0 0 3 6 (97934230229851) false = box12112_11_gram494_left := by decide +kernel

private def box12112_11_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram494_run0 0 0 3 6 (97934230229851) true).map Grid.toRows)
private def box12112_11_gram494_right : Option (Grid 12) := box12112_11_gram494_rightRows.map Grid.ofRows
private theorem box12112_11_gram494_right_eq : splitChild? row12112Orientation.signs box12112_11_gram494_run0 0 0 3 6 (97934230229851) true = box12112_11_gram494_right := by decide +kernel

private def box12112_11_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram494_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b3724031b263b3724391b263936291626132))).map Grid.toRows)
private def box12112_11_gram495_run0 : Option (Grid 12) := box12112_11_gram495_run0Rows.map Grid.ofRows
private theorem box12112_11_gram495_run0_eq : (box12112_11_gram494_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b3724031b263b3724391b263936291626132)) = box12112_11_gram495_run0 := by decide +kernel

private theorem box12112_11_gram495_run : box12112_11_gram494_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b3724031b263b3724391b263936291626132) = box12112_11_gram495_run0 :=
  box12112_11_gram495_run0_eq

private def box12112_11_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram495_run0 0 0 2 3 (89320123929528) false).map Grid.toRows)
private def box12112_11_gram495_left : Option (Grid 12) := box12112_11_gram495_leftRows.map Grid.ofRows
private theorem box12112_11_gram495_left_eq : splitChild? row12112Orientation.signs box12112_11_gram495_run0 0 0 2 3 (89320123929528) false = box12112_11_gram495_left := by decide +kernel

private def box12112_11_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram495_run0 0 0 2 3 (89320123929528) true).map Grid.toRows)
private def box12112_11_gram495_right : Option (Grid 12) := box12112_11_gram495_rightRows.map Grid.ofRows
private theorem box12112_11_gram495_right_eq : splitChild? row12112Orientation.signs box12112_11_gram495_run0 0 0 2 3 (89320123929528) true = box12112_11_gram495_right := by decide +kernel

private def box12112_11_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram495_left.bind (run row12112Orientation.signs 23 0x21b7b1a4b263b372a152b432a2b143914210b1a5a194b563b263b372b172b3629362916265326132513292712130))).map Grid.toRows)
private def box12112_11_gram496_run0 : Option (Grid 12) := box12112_11_gram496_run0Rows.map Grid.ofRows
private theorem box12112_11_gram496_run0_eq : (box12112_11_gram495_left.bind (run row12112Orientation.signs 23 0x21b7b1a4b263b372a152b432a2b143914210b1a5a194b563b263b372b172b3629362916265326132513292712130)) = box12112_11_gram496_run0 := by decide +kernel

private theorem box12112_11_gram496_run : box12112_11_gram495_left.bind (run row12112Orientation.signs 23 0x21b7b1a4b263b372a152b432a2b143914210b1a5a194b563b263b372b172b3629362916265326132513292712130) = box12112_11_gram496_run0 :=
  box12112_11_gram496_run0_eq

def box12112_11_gram496 : Tree 12 := .close 23 0x21b7b1a4b263b372a152b432a2b143914210b1a5a194b563b263b372b172b3629362916265326132513292712130
private theorem box12112_11_gram496_checked : box12112_11_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram495_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram496_run (by decide +kernel)

private def box12112_11_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram495_right.bind (run row12112Orientation.signs 32 0xb194b463b972b372b172b962b362b43292716451435142519780321054ba7283b563b263706376b2b372b362916290626532b4326132513260329071432121304210321072837183b26370634253b3729062813260322130))).map Grid.toRows)
private def box12112_11_gram497_run0 : Option (Grid 12) := box12112_11_gram497_run0Rows.map Grid.ofRows
private theorem box12112_11_gram497_run0_eq : (box12112_11_gram495_right.bind (run row12112Orientation.signs 32 0xb194b463b972b372b172b962b362b43292716451435142519780321054ba7283b563b263706376b2b372b362916290626532b4326132513260329071432121304210321072837183b26370634253b3729062813260322130)) = box12112_11_gram497_run0 := by decide +kernel

private def box12112_11_gram497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram497_run0.bind (run row12112Orientation.signs 12 0xb194b463b972b372b172b962b362b4329271645143514251))).map Grid.toRows)
private def box12112_11_gram497_run32 : Option (Grid 12) := box12112_11_gram497_run32Rows.map Grid.ofRows
private theorem box12112_11_gram497_run32_eq : (box12112_11_gram497_run0.bind (run row12112Orientation.signs 12 0xb194b463b972b372b172b962b362b4329271645143514251)) = box12112_11_gram497_run32 := by decide +kernel

private theorem box12112_11_gram497_run : box12112_11_gram495_right.bind (run row12112Orientation.signs 44 0xb194b463b972b372b172b962b362b43292716451435142519780321054ba7283b563b263706376b2b372b362916290626532b4326132513260329071432121304210321072837183b26370634253b3729062813260322130) = box12112_11_gram497_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb194b463b972b372b172b962b362b43292716451435142519780321054ba7283b563b263706376b2b372b362916290626532b4326132513260329071432121304210321072837183b26370634253b3729062813260322130 box12112_11_gram497_run0_eq (box12112_11_gram497_run32_eq)

def box12112_11_gram497 : Tree 12 := .close 44 0xb194b463b972b372b172b962b362b43292716451435142519780321054ba7283b563b263706376b2b372b362916290626532b4326132513260329071432121304210321072837183b26370634253b3729062813260322130
private theorem box12112_11_gram497_checked : box12112_11_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram495_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram497_run (by decide +kernel)

def box12112_11_gram495 : Tree 12 := .split 14 0xb263b372b263b372b263b3724031b263b3724391b263936291626132 2 3 (89320123929528) box12112_11_gram496 box12112_11_gram497
private theorem box12112_11_gram495_checked : box12112_11_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram494_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram495_run box12112_11_gram495_left_eq box12112_11_gram495_right_eq box12112_11_gram496_checked box12112_11_gram497_checked

private def box12112_11_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram494_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b36240314210b263b37243919071403172857563b26372637063b372b362936243919271a1947683b26393629162906265326132))).map Grid.toRows)
private def box12112_11_gram498_run0 : Option (Grid 12) := box12112_11_gram498_run0Rows.map Grid.ofRows
private theorem box12112_11_gram498_run0_eq : (box12112_11_gram494_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b36240314210b263b37243919071403172857563b26372637063b372b362936243919271a1947683b26393629162906265326132)) = box12112_11_gram498_run0 := by decide +kernel

private def box12112_11_gram498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram498_run0.bind (run row12112Orientation.signs 2 0xb263b372))).map Grid.toRows)
private def box12112_11_gram498_run32 : Option (Grid 12) := box12112_11_gram498_run32Rows.map Grid.ofRows
private theorem box12112_11_gram498_run32_eq : (box12112_11_gram498_run0.bind (run row12112Orientation.signs 2 0xb263b372)) = box12112_11_gram498_run32 := by decide +kernel

private theorem box12112_11_gram498_run : box12112_11_gram494_right.bind (run row12112Orientation.signs 34 0xb263b372b362b263b372b362b263b372b36240314210b263b37243919071403172857563b26372637063b372b362936243919271a1947683b26393629162906265326132) = box12112_11_gram498_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb263b372b362b263b372b362b263b372b36240314210b263b37243919071403172857563b26372637063b372b362936243919271a1947683b26393629162906265326132 box12112_11_gram498_run0_eq (box12112_11_gram498_run32_eq)

private def box12112_11_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram498_run32 0 0 2 3 (89320123929528) false).map Grid.toRows)
private def box12112_11_gram498_left : Option (Grid 12) := box12112_11_gram498_leftRows.map Grid.ofRows
private theorem box12112_11_gram498_left_eq : splitChild? row12112Orientation.signs box12112_11_gram498_run32 0 0 2 3 (89320123929528) false = box12112_11_gram498_left := by decide +kernel

private def box12112_11_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram498_run32 0 0 2 3 (89320123929528) true).map Grid.toRows)
private def box12112_11_gram498_right : Option (Grid 12) := box12112_11_gram498_rightRows.map Grid.ofRows
private theorem box12112_11_gram498_right_eq : splitChild? row12112Orientation.signs box12112_11_gram498_run32 0 0 2 3 (89320123929528) true = box12112_11_gram498_right := by decide +kernel

private def box12112_11_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram498_left.bind (run row12112Orientation.signs 22 0xb194b453b372b172b96292714351b98054ba72b3b873b563b263b372b362b06290626532b432603243212130))).map Grid.toRows)
private def box12112_11_gram499_run0 : Option (Grid 12) := box12112_11_gram499_run0Rows.map Grid.ofRows
private theorem box12112_11_gram499_run0_eq : (box12112_11_gram498_left.bind (run row12112Orientation.signs 22 0xb194b453b372b172b96292714351b98054ba72b3b873b563b263b372b362b06290626532b432603243212130)) = box12112_11_gram499_run0 := by decide +kernel

private theorem box12112_11_gram499_run : box12112_11_gram498_left.bind (run row12112Orientation.signs 22 0xb194b453b372b172b96292714351b98054ba72b3b873b563b263b372b362b06290626532b432603243212130) = box12112_11_gram499_run0 :=
  box12112_11_gram499_run0_eq

def box12112_11_gram499 : Tree 12 := .close 22 0xb194b453b372b172b96292714351b98054ba72b3b873b563b263b372b362b06290626532b432603243212130
private theorem box12112_11_gram499_checked : box12112_11_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram498_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram499_run (by decide +kernel)

private def box12112_11_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram498_right.bind (run row12112Orientation.signs 32 0x21434362643242b143514251b42142302130321054ba51bab194b563b263b972b372b172b962b3626532b4325132927140314321978021304210321072837183b26370634253b372b362916290628132613260322130))).map Grid.toRows)
private def box12112_11_gram500_run0 : Option (Grid 12) := box12112_11_gram500_run0Rows.map Grid.ofRows
private theorem box12112_11_gram500_run0_eq : (box12112_11_gram498_right.bind (run row12112Orientation.signs 32 0x21434362643242b143514251b42142302130321054ba51bab194b563b263b972b372b172b962b3626532b4325132927140314321978021304210321072837183b26370634253b372b362916290628132613260322130)) = box12112_11_gram500_run0 := by decide +kernel

private def box12112_11_gram500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram500_run0.bind (run row12112Orientation.signs 11 0x21434362643242b143514251b42142302130321054ba))).map Grid.toRows)
private def box12112_11_gram500_run32 : Option (Grid 12) := box12112_11_gram500_run32Rows.map Grid.ofRows
private theorem box12112_11_gram500_run32_eq : (box12112_11_gram500_run0.bind (run row12112Orientation.signs 11 0x21434362643242b143514251b42142302130321054ba)) = box12112_11_gram500_run32 := by decide +kernel

private theorem box12112_11_gram500_run : box12112_11_gram498_right.bind (run row12112Orientation.signs 43 0x21434362643242b143514251b42142302130321054ba51bab194b563b263b972b372b172b962b3626532b4325132927140314321978021304210321072837183b26370634253b372b362916290628132613260322130) = box12112_11_gram500_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x21434362643242b143514251b42142302130321054ba51bab194b563b263b972b372b172b962b3626532b4325132927140314321978021304210321072837183b26370634253b372b362916290628132613260322130 box12112_11_gram500_run0_eq (box12112_11_gram500_run32_eq)

def box12112_11_gram500 : Tree 12 := .close 43 0x21434362643242b143514251b42142302130321054ba51bab194b563b263b972b372b172b962b3626532b4325132927140314321978021304210321072837183b26370634253b372b362916290628132613260322130
private theorem box12112_11_gram500_checked : box12112_11_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram498_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram500_run (by decide +kernel)

def box12112_11_gram498 : Tree 12 := .split 34 0xb263b372b362b263b372b362b263b372b36240314210b263b37243919071403172857563b26372637063b372b362936243919271a1947683b26393629162906265326132 2 3 (89320123929528) box12112_11_gram499 box12112_11_gram500
private theorem box12112_11_gram498_checked : box12112_11_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram494_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram498_run box12112_11_gram498_left_eq box12112_11_gram498_right_eq box12112_11_gram499_checked box12112_11_gram500_checked

def box12112_11_gram494 : Tree 12 := .split 1 0x7285 3 6 (97934230229851) box12112_11_gram495 box12112_11_gram498
private theorem box12112_11_gram494_checked : box12112_11_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram492_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram494_run box12112_11_gram494_left_eq box12112_11_gram494_right_eq box12112_11_gram495_checked box12112_11_gram498_checked

def box12112_11_gram492 : Tree 12 := .split 3 0x9271b120b063 2 8 (-132860308170439) box12112_11_gram493 box12112_11_gram494
private theorem box12112_11_gram492_checked : box12112_11_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram482_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram492_run box12112_11_gram492_left_eq box12112_11_gram492_right_eq box12112_11_gram493_checked box12112_11_gram494_checked

def box12112_11_gram482 : Tree 12 := .split 8 0x75217285752151325120506365326032 3 6 (85926422635378) box12112_11_gram483 box12112_11_gram492
private theorem box12112_11_gram482_checked : box12112_11_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram464_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram482_run box12112_11_gram482_left_eq box12112_11_gram482_right_eq box12112_11_gram483_checked box12112_11_gram492_checked

def box12112_11_gram464 : Tree 12 := .split 21 0x823121303210213032107283213032102130321021306120321042536582813251326032823172302130 3 6 (61910807446432) box12112_11_gram465 box12112_11_gram482
theorem box12112_11_gram464_checked : box12112_11_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram354_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram464_run box12112_11_gram464_left_eq box12112_11_gram464_right_eq box12112_11_gram465_checked box12112_11_gram482_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
