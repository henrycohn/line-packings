module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram780_left.bind (run row12112Orientation.signs 6 0x516350635162653261326032))).map Grid.toRows)
private def box12112_29_gram781_run0 : Option (Grid 12) := box12112_29_gram781_run0Rows.map Grid.ofRows
private theorem box12112_29_gram781_run0_eq : (box12112_29_gram780_left.bind (run row12112Orientation.signs 6 0x516350635162653261326032)) = box12112_29_gram781_run0 := by decide +kernel

private theorem box12112_29_gram781_run : box12112_29_gram780_left.bind (run row12112Orientation.signs 6 0x516350635162653261326032) = box12112_29_gram781_run0 :=
  box12112_29_gram781_run0_eq

private def box12112_29_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram781_run0 0 0 2 8 (-141828560338007) false).map Grid.toRows)
private def box12112_29_gram781_left : Option (Grid 12) := box12112_29_gram781_leftRows.map Grid.ofRows
private theorem box12112_29_gram781_left_eq : splitChild? row12112Orientation.signs box12112_29_gram781_run0 0 0 2 8 (-141828560338007) false = box12112_29_gram781_left := by decide +kernel

private def box12112_29_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram781_run0 0 0 2 8 (-141828560338007) true).map Grid.toRows)
private def box12112_29_gram781_right : Option (Grid 12) := box12112_29_gram781_rightRows.map Grid.ofRows
private theorem box12112_29_gram781_right_eq : splitChild? row12112Orientation.signs box12112_29_gram781_run0 0 0 2 8 (-141828560338007) true = box12112_29_gram781_right := by decide +kernel

private def box12112_29_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram781_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_29_gram782_run0 : Option (Grid 12) := box12112_29_gram782_run0Rows.map Grid.ofRows
private theorem box12112_29_gram782_run0_eq : (box12112_29_gram781_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_29_gram782_run0 := by decide +kernel

private theorem box12112_29_gram782_run : box12112_29_gram781_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_29_gram782_run0 :=
  box12112_29_gram782_run0_eq

private def box12112_29_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram782_run0 0 0 2 3 (65621689407878) false).map Grid.toRows)
private def box12112_29_gram782_left : Option (Grid 12) := box12112_29_gram782_leftRows.map Grid.ofRows
private theorem box12112_29_gram782_left_eq : splitChild? row12112Orientation.signs box12112_29_gram782_run0 0 0 2 3 (65621689407878) false = box12112_29_gram782_left := by decide +kernel

private def box12112_29_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram782_run0 0 0 2 3 (65621689407878) true).map Grid.toRows)
private def box12112_29_gram782_right : Option (Grid 12) := box12112_29_gram782_rightRows.map Grid.ofRows
private theorem box12112_29_gram782_right_eq : splitChild? row12112Orientation.signs box12112_29_gram782_run0 0 0 2 3 (65621689407878) true = box12112_29_gram782_right := by decide +kernel

private def box12112_29_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram782_left.bind (run row12112Orientation.signs 32 0x54ba42969286b563b263b372b43264819071903140314321869064804210429692869183b263b372936284919071903140314321869064804210429692869183b263b372936284919071903140318690648092869183b263b3729362849143919271907190314031869092869183b263b37293624391927190719031869092869183b263b3729362927190719031869092869183b263b372936270329271907190318690928672859183b263b37293629062752186909286b263b37290718231903186908673b263863276328132703290718231b387728591837183b873b3729362813270329271823190317521b3877285728391837183936281528052b832753265328132613251326032503292712130))).map Grid.toRows)
private def box12112_29_gram783_run0 : Option (Grid 12) := box12112_29_gram783_run0Rows.map Grid.ofRows
private theorem box12112_29_gram783_run0_eq : (box12112_29_gram782_left.bind (run row12112Orientation.signs 32 0x54ba42969286b563b263b372b43264819071903140314321869064804210429692869183b263b372936284919071903140314321869064804210429692869183b263b372936284919071903140318690648092869183b263b3729362849143919271907190314031869092869183b263b37293624391927190719031869092869183b263b3729362927190719031869092869183b263b372936270329271907190318690928672859183b263b37293629062752186909286b263b37290718231903186908673b263863276328132703290718231b387728591837183b873b3729362813270329271823190317521b3877285728391837183936281528052b832753265328132613251326032503292712130)) = box12112_29_gram783_run0 := by decide +kernel

private def box12112_29_gram783_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram783_run0.bind (run row12112Orientation.signs 32 0x54ba42969286b563b263b372b43264819071903140314321869064804210429692869183b263b372936284919071903140314321869064804210429692869183b263b372936284919071903140318690648092869183b263b3729362849143919271907190314031869092869183b263b37293624391927190719031869092869183b263b3729362927190719031869092869183b263b372936270329271907190318690928672859183b263b37293629062752186909286b263b37290718231903186908673b26386327632813270329071))).map Grid.toRows)
private def box12112_29_gram783_run32 : Option (Grid 12) := box12112_29_gram783_run32Rows.map Grid.ofRows
private theorem box12112_29_gram783_run32_eq : (box12112_29_gram783_run0.bind (run row12112Orientation.signs 32 0x54ba42969286b563b263b372b43264819071903140314321869064804210429692869183b263b372936284919071903140314321869064804210429692869183b263b372936284919071903140318690648092869183b263b3729362849143919271907190314031869092869183b263b37293624391927190719031869092869183b263b3729362927190719031869092869183b263b372936270329271907190318690928672859183b263b37293629062752186909286b263b37290718231903186908673b26386327632813270329071)) = box12112_29_gram783_run32 := by decide +kernel

private def box12112_29_gram783_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram783_run32.bind (run row12112Orientation.signs 32 0x54ba42969286b563b263b372b43264819071903140314321869064804210429692869183b263b372936284919071903140314321869064804210429692869183b263b372936284919071903140318690648092869183b263b3729362849143919271907190314031869092869183b263b37293624391927190719031869092869183b263b372936292719071903186909286))).map Grid.toRows)
private def box12112_29_gram783_run64 : Option (Grid 12) := box12112_29_gram783_run64Rows.map Grid.ofRows
private theorem box12112_29_gram783_run64_eq : (box12112_29_gram783_run32.bind (run row12112Orientation.signs 32 0x54ba42969286b563b263b372b43264819071903140314321869064804210429692869183b263b372936284919071903140314321869064804210429692869183b263b372936284919071903140318690648092869183b263b3729362849143919271907190314031869092869183b263b37293624391927190719031869092869183b263b372936292719071903186909286)) = box12112_29_gram783_run64 := by decide +kernel

private def box12112_29_gram783_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram783_run64.bind (run row12112Orientation.signs 32 0x54ba42969286b563b263b372b43264819071903140314321869064804210429692869183b263b372936284919071903140314321869064804210429692869183b263b3729362849190719031403186906480))).map Grid.toRows)
private def box12112_29_gram783_run96 : Option (Grid 12) := box12112_29_gram783_run96Rows.map Grid.ofRows
private theorem box12112_29_gram783_run96_eq : (box12112_29_gram783_run64.bind (run row12112Orientation.signs 32 0x54ba42969286b563b263b372b43264819071903140314321869064804210429692869183b263b372936284919071903140314321869064804210429692869183b263b3729362849190719031403186906480)) = box12112_29_gram783_run96 := by decide +kernel

private def box12112_29_gram783_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram783_run96.bind (run row12112Orientation.signs 9 0x54ba42969286b563b263b372b43264819071))).map Grid.toRows)
private def box12112_29_gram783_run128 : Option (Grid 12) := box12112_29_gram783_run128Rows.map Grid.ofRows
private theorem box12112_29_gram783_run128_eq : (box12112_29_gram783_run96.bind (run row12112Orientation.signs 9 0x54ba42969286b563b263b372b43264819071)) = box12112_29_gram783_run128 := by decide +kernel

private theorem box12112_29_gram783_run : box12112_29_gram782_left.bind (run row12112Orientation.signs 137 0x54ba42969286b563b263b372b43264819071903140314321869064804210429692869183b263b372936284919071903140314321869064804210429692869183b263b372936284919071903140318690648092869183b263b3729362849143919271907190314031869092869183b263b37293624391927190719031869092869183b263b3729362927190719031869092869183b263b372936270329271907190318690928672859183b263b37293629062752186909286b263b37290718231903186908673b263863276328132703290718231b387728591837183b873b3729362813270329271823190317521b3877285728391837183936281528052b832753265328132613251326032503292712130) = box12112_29_gram783_run128 :=
  run_from_eq row12112Orientation.signs 32 105 0x54ba42969286b563b263b372b43264819071903140314321869064804210429692869183b263b372936284919071903140314321869064804210429692869183b263b372936284919071903140318690648092869183b263b3729362849143919271907190314031869092869183b263b37293624391927190719031869092869183b263b3729362927190719031869092869183b263b372936270329271907190318690928672859183b263b37293629062752186909286b263b37290718231903186908673b263863276328132703290718231b387728591837183b873b3729362813270329271823190317521b3877285728391837183936281528052b832753265328132613251326032503292712130 box12112_29_gram783_run0_eq (run_from_eq row12112Orientation.signs 32 73 0x54ba42969286b563b263b372b43264819071903140314321869064804210429692869183b263b372936284919071903140314321869064804210429692869183b263b372936284919071903140318690648092869183b263b3729362849143919271907190314031869092869183b263b37293624391927190719031869092869183b263b3729362927190719031869092869183b263b372936270329271907190318690928672859183b263b37293629062752186909286b263b37290718231903186908673b26386327632813270329071 box12112_29_gram783_run32_eq (run_from_eq row12112Orientation.signs 32 41 0x54ba42969286b563b263b372b43264819071903140314321869064804210429692869183b263b372936284919071903140314321869064804210429692869183b263b372936284919071903140318690648092869183b263b3729362849143919271907190314031869092869183b263b37293624391927190719031869092869183b263b372936292719071903186909286 box12112_29_gram783_run64_eq (run_from_eq row12112Orientation.signs 32 9 0x54ba42969286b563b263b372b43264819071903140314321869064804210429692869183b263b372936284919071903140314321869064804210429692869183b263b3729362849190719031403186906480 box12112_29_gram783_run96_eq (box12112_29_gram783_run128_eq))))

private def box12112_29_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram783_run128 0 0 3 6 (33128308897353) false).map Grid.toRows)
private def box12112_29_gram783_left : Option (Grid 12) := box12112_29_gram783_leftRows.map Grid.ofRows
private theorem box12112_29_gram783_left_eq : splitChild? row12112Orientation.signs box12112_29_gram783_run128 0 0 3 6 (33128308897353) false = box12112_29_gram783_left := by decide +kernel

private def box12112_29_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram783_run128 0 0 3 6 (33128308897353) true).map Grid.toRows)
private def box12112_29_gram783_right : Option (Grid 12) := box12112_29_gram783_rightRows.map Grid.ofRows
private theorem box12112_29_gram783_right_eq : splitChild? row12112Orientation.signs box12112_29_gram783_run128 0 0 3 6 (33128308897353) true = box12112_29_gram783_right := by decide +kernel

private def box12112_29_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram783_left.bind (run row12112Orientation.signs 26 0x214343b2b372b342b432728142818231432142968196928661949183b2636453b372936286326132849192714251432186904210))).map Grid.toRows)
private def box12112_29_gram784_run0 : Option (Grid 12) := box12112_29_gram784_run0Rows.map Grid.ofRows
private theorem box12112_29_gram784_run0_eq : (box12112_29_gram783_left.bind (run row12112Orientation.signs 26 0x214343b2b372b342b432728142818231432142968196928661949183b2636453b372936286326132849192714251432186904210)) = box12112_29_gram784_run0 := by decide +kernel

private theorem box12112_29_gram784_run : box12112_29_gram783_left.bind (run row12112Orientation.signs 26 0x214343b2b372b342b432728142818231432142968196928661949183b2636453b372936286326132849192714251432186904210) = box12112_29_gram784_run0 :=
  box12112_29_gram784_run0_eq

def box12112_29_gram784 : Tree 12 := .close 26 0x214343b2b372b342b432728142818231432142968196928661949183b2636453b372936286326132849192714251432186904210
private theorem box12112_29_gram784_checked : box12112_29_gram784.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram783_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram784_run (by decide +kernel)

private def box12112_29_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram783_right.bind (run row12112Orientation.signs 21 0x326442b3b24343b2b372b342b43264324251432154bab563b26342636453b3726532b432425143214210))).map Grid.toRows)
private def box12112_29_gram785_run0 : Option (Grid 12) := box12112_29_gram785_run0Rows.map Grid.ofRows
private theorem box12112_29_gram785_run0_eq : (box12112_29_gram783_right.bind (run row12112Orientation.signs 21 0x326442b3b24343b2b372b342b43264324251432154bab563b26342636453b3726532b432425143214210)) = box12112_29_gram785_run0 := by decide +kernel

private theorem box12112_29_gram785_run : box12112_29_gram783_right.bind (run row12112Orientation.signs 21 0x326442b3b24343b2b372b342b43264324251432154bab563b26342636453b3726532b432425143214210) = box12112_29_gram785_run0 :=
  box12112_29_gram785_run0_eq

def box12112_29_gram785 : Tree 12 := .close 21 0x326442b3b24343b2b372b342b43264324251432154bab563b26342636453b3726532b432425143214210
private theorem box12112_29_gram785_checked : box12112_29_gram785.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram783_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram785_run (by decide +kernel)

def box12112_29_gram783 : Tree 12 := .split 137 0x54ba42969286b563b263b372b43264819071903140314321869064804210429692869183b263b372936284919071903140314321869064804210429692869183b263b372936284919071903140318690648092869183b263b3729362849143919271907190314031869092869183b263b37293624391927190719031869092869183b263b3729362927190719031869092869183b263b372936270329271907190318690928672859183b263b37293629062752186909286b263b37290718231903186908673b263863276328132703290718231b387728591837183b873b3729362813270329271823190317521b3877285728391837183936281528052b832753265328132613251326032503292712130 3 6 (33128308897353) box12112_29_gram784 box12112_29_gram785
private theorem box12112_29_gram783_checked : box12112_29_gram783.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram782_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram783_run box12112_29_gram783_left_eq box12112_29_gram783_right_eq box12112_29_gram784_checked box12112_29_gram785_checked

private def box12112_29_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram782_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram786_run0 : Option (Grid 12) := box12112_29_gram786_run0Rows.map Grid.ofRows
private theorem box12112_29_gram786_run0_eq : (box12112_29_gram782_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram786_run0 := by decide +kernel

private theorem box12112_29_gram786_run : box12112_29_gram782_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram786_run0 :=
  box12112_29_gram786_run0_eq

def box12112_29_gram786 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram786_checked : box12112_29_gram786.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram782_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram786_run (by decide +kernel)

def box12112_29_gram782 : Tree 12 := .split 3 0x728575217283 2 3 (65621689407878) box12112_29_gram783 box12112_29_gram786
private theorem box12112_29_gram782_checked : box12112_29_gram782.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram781_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram782_run box12112_29_gram782_left_eq box12112_29_gram782_right_eq box12112_29_gram783_checked box12112_29_gram786_checked

private theorem box12112_29_gram787_run : box12112_29_gram781_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram781_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram781_right

private def box12112_29_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram781_right 0 0 2 3 (65621689407878) false).map Grid.toRows)
private def box12112_29_gram787_left : Option (Grid 12) := box12112_29_gram787_leftRows.map Grid.ofRows
private theorem box12112_29_gram787_left_eq : splitChild? row12112Orientation.signs box12112_29_gram781_right 0 0 2 3 (65621689407878) false = box12112_29_gram787_left := by decide +kernel

private def box12112_29_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram781_right 0 0 2 3 (65621689407878) true).map Grid.toRows)
private def box12112_29_gram787_right : Option (Grid 12) := box12112_29_gram787_rightRows.map Grid.ofRows
private theorem box12112_29_gram787_right_eq : splitChild? row12112Orientation.signs box12112_29_gram781_right 0 0 2 3 (65621689407878) true = box12112_29_gram787_right := by decide +kernel

private def box12112_29_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram787_left.bind (run row12112Orientation.signs 8 0x7521728575217283b162813251322130))).map Grid.toRows)
private def box12112_29_gram788_run0 : Option (Grid 12) := box12112_29_gram788_run0Rows.map Grid.ofRows
private theorem box12112_29_gram788_run0_eq : (box12112_29_gram787_left.bind (run row12112Orientation.signs 8 0x7521728575217283b162813251322130)) = box12112_29_gram788_run0 := by decide +kernel

private theorem box12112_29_gram788_run : box12112_29_gram787_left.bind (run row12112Orientation.signs 8 0x7521728575217283b162813251322130) = box12112_29_gram788_run0 :=
  box12112_29_gram788_run0_eq

private def box12112_29_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram788_run0 0 0 3 6 (33128308897353) false).map Grid.toRows)
private def box12112_29_gram788_left : Option (Grid 12) := box12112_29_gram788_leftRows.map Grid.ofRows
private theorem box12112_29_gram788_left_eq : splitChild? row12112Orientation.signs box12112_29_gram788_run0 0 0 3 6 (33128308897353) false = box12112_29_gram788_left := by decide +kernel

private def box12112_29_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram788_run0 0 0 3 6 (33128308897353) true).map Grid.toRows)
private def box12112_29_gram788_right : Option (Grid 12) := box12112_29_gram788_rightRows.map Grid.ofRows
private theorem box12112_29_gram788_right_eq : splitChild? row12112Orientation.signs box12112_29_gram788_run0 0 0 3 6 (33128308897353) true = box12112_29_gram788_right := by decide +kernel

private def box12112_29_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram788_left.bind (run row12112Orientation.signs 6 0x936292719183936292716132))).map Grid.toRows)
private def box12112_29_gram789_run0 : Option (Grid 12) := box12112_29_gram789_run0Rows.map Grid.ofRows
private theorem box12112_29_gram789_run0_eq : (box12112_29_gram788_left.bind (run row12112Orientation.signs 6 0x936292719183936292716132)) = box12112_29_gram789_run0 := by decide +kernel

private theorem box12112_29_gram789_run : box12112_29_gram788_left.bind (run row12112Orientation.signs 6 0x936292719183936292716132) = box12112_29_gram789_run0 :=
  box12112_29_gram789_run0_eq

private def box12112_29_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram789_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram789_left : Option (Grid 12) := box12112_29_gram789_leftRows.map Grid.ofRows
private theorem box12112_29_gram789_left_eq : splitChild? row12112Orientation.signs box12112_29_gram789_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram789_left := by decide +kernel

private def box12112_29_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram789_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram789_right : Option (Grid 12) := box12112_29_gram789_rightRows.map Grid.ofRows
private theorem box12112_29_gram789_right_eq : splitChild? row12112Orientation.signs box12112_29_gram789_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram789_right := by decide +kernel

private def box12112_29_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram789_left.bind (run row12112Orientation.signs 23 0xb372b263b372b263b372b263b372b263b372b263b372b263b3727285b2637521713272857521a194728391838132))).map Grid.toRows)
private def box12112_29_gram790_run0 : Option (Grid 12) := box12112_29_gram790_run0Rows.map Grid.ofRows
private theorem box12112_29_gram790_run0_eq : (box12112_29_gram789_left.bind (run row12112Orientation.signs 23 0xb372b263b372b263b372b263b372b263b372b263b372b263b3727285b2637521713272857521a194728391838132)) = box12112_29_gram790_run0 := by decide +kernel

private theorem box12112_29_gram790_run : box12112_29_gram789_left.bind (run row12112Orientation.signs 23 0xb372b263b372b263b372b263b372b263b372b263b372b263b3727285b2637521713272857521a194728391838132) = box12112_29_gram790_run0 :=
  box12112_29_gram790_run0_eq

private def box12112_29_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram790_run0 0 0 2 3 (59572595283871) false).map Grid.toRows)
private def box12112_29_gram790_left : Option (Grid 12) := box12112_29_gram790_leftRows.map Grid.ofRows
private theorem box12112_29_gram790_left_eq : splitChild? row12112Orientation.signs box12112_29_gram790_run0 0 0 2 3 (59572595283871) false = box12112_29_gram790_left := by decide +kernel

private def box12112_29_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram790_run0 0 0 2 3 (59572595283871) true).map Grid.toRows)
private def box12112_29_gram790_right : Option (Grid 12) := box12112_29_gram790_rightRows.map Grid.ofRows
private theorem box12112_29_gram790_right_eq : splitChild? row12112Orientation.signs box12112_29_gram790_run0 0 0 2 3 (59572595283871) true = box12112_29_gram790_right := by decide +kernel

private def box12112_29_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram790_left.bind (run row12112Orientation.signs 20 0x51bab1a5a194b563b372a152b132a2b1b321b1a572839183b563b263b37293626532b13251322130))).map Grid.toRows)
private def box12112_29_gram791_run0 : Option (Grid 12) := box12112_29_gram791_run0Rows.map Grid.ofRows
private theorem box12112_29_gram791_run0_eq : (box12112_29_gram790_left.bind (run row12112Orientation.signs 20 0x51bab1a5a194b563b372a152b132a2b1b321b1a572839183b563b263b37293626532b13251322130)) = box12112_29_gram791_run0 := by decide +kernel

private theorem box12112_29_gram791_run : box12112_29_gram790_left.bind (run row12112Orientation.signs 20 0x51bab1a5a194b563b372a152b132a2b1b321b1a572839183b563b263b37293626532b13251322130) = box12112_29_gram791_run0 :=
  box12112_29_gram791_run0_eq

def box12112_29_gram791 : Tree 12 := .close 20 0x51bab1a5a194b563b372a152b132a2b1b321b1a572839183b563b263b37293626532b13251322130
private theorem box12112_29_gram791_checked : box12112_29_gram791.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram790_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram791_run (by decide +kernel)

private def box12112_29_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram790_right.bind (run row12112Orientation.signs 18 0x61946491645154bab432439142109183b563425393628152653281326132513292712130))).map Grid.toRows)
private def box12112_29_gram792_run0 : Option (Grid 12) := box12112_29_gram792_run0Rows.map Grid.ofRows
private theorem box12112_29_gram792_run0_eq : (box12112_29_gram790_right.bind (run row12112Orientation.signs 18 0x61946491645154bab432439142109183b563425393628152653281326132513292712130)) = box12112_29_gram792_run0 := by decide +kernel

private theorem box12112_29_gram792_run : box12112_29_gram790_right.bind (run row12112Orientation.signs 18 0x61946491645154bab432439142109183b563425393628152653281326132513292712130) = box12112_29_gram792_run0 :=
  box12112_29_gram792_run0_eq

def box12112_29_gram792 : Tree 12 := .close 18 0x61946491645154bab432439142109183b563425393628152653281326132513292712130
private theorem box12112_29_gram792_checked : box12112_29_gram792.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram790_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram792_run (by decide +kernel)

def box12112_29_gram790 : Tree 12 := .split 23 0xb372b263b372b263b372b263b372b263b372b263b372b263b3727285b2637521713272857521a194728391838132 2 3 (59572595283871) box12112_29_gram791 box12112_29_gram792
private theorem box12112_29_gram790_checked : box12112_29_gram790.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram789_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram790_run box12112_29_gram790_left_eq box12112_29_gram790_right_eq box12112_29_gram791_checked box12112_29_gram792_checked

private def box12112_29_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram789_right.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b2638163b37286328673b263763272837285752172855382))).map Grid.toRows)
private def box12112_29_gram793_run0 : Option (Grid 12) := box12112_29_gram793_run0Rows.map Grid.ofRows
private theorem box12112_29_gram793_run0_eq : (box12112_29_gram789_right.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b2638163b37286328673b263763272837285752172855382)) = box12112_29_gram793_run0 := by decide +kernel

private theorem box12112_29_gram793_run : box12112_29_gram789_right.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b2638163b37286328673b263763272837285752172855382) = box12112_29_gram793_run0 :=
  box12112_29_gram793_run0_eq

private def box12112_29_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram793_run0 0 0 2 3 (59572595283871) false).map Grid.toRows)
private def box12112_29_gram793_left : Option (Grid 12) := box12112_29_gram793_leftRows.map Grid.ofRows
private theorem box12112_29_gram793_left_eq : splitChild? row12112Orientation.signs box12112_29_gram793_run0 0 0 2 3 (59572595283871) false = box12112_29_gram793_left := by decide +kernel

private def box12112_29_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram793_run0 0 0 2 3 (59572595283871) true).map Grid.toRows)
private def box12112_29_gram793_right : Option (Grid 12) := box12112_29_gram793_rightRows.map Grid.ofRows
private theorem box12112_29_gram793_right_eq : splitChild? row12112Orientation.signs box12112_29_gram793_run0 0 0 2 3 (59572595283871) true = box12112_29_gram793_right := by decide +kernel

private def box12112_29_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram793_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563518293626532b132813292712130))).map Grid.toRows)
private def box12112_29_gram794_run0 : Option (Grid 12) := box12112_29_gram794_run0Rows.map Grid.ofRows
private theorem box12112_29_gram794_run0_eq : (box12112_29_gram793_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563518293626532b132813292712130)) = box12112_29_gram794_run0 := by decide +kernel

private theorem box12112_29_gram794_run : box12112_29_gram793_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563518293626532b132813292712130) = box12112_29_gram794_run0 :=
  box12112_29_gram794_run0_eq

def box12112_29_gram794 : Tree 12 := .close 11 0xb1a5a1949183b563518293626532b132813292712130
private theorem box12112_29_gram794_checked : box12112_29_gram794.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram793_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram794_run (by decide +kernel)

private def box12112_29_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram793_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b5635382518293626532b132813251322130))).map Grid.toRows)
private def box12112_29_gram795_run0 : Option (Grid 12) := box12112_29_gram795_run0Rows.map Grid.ofRows
private theorem box12112_29_gram795_run0_eq : (box12112_29_gram793_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b5635382518293626532b132813251322130)) = box12112_29_gram795_run0 := by decide +kernel

private theorem box12112_29_gram795_run : box12112_29_gram793_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b5635382518293626532b132813251322130) = box12112_29_gram795_run0 :=
  box12112_29_gram795_run0_eq

def box12112_29_gram795 : Tree 12 := .close 12 0xb1a5a1949183b5635382518293626532b132813251322130
private theorem box12112_29_gram795_checked : box12112_29_gram795.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram793_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram795_run (by decide +kernel)

def box12112_29_gram793 : Tree 12 := .split 19 0xb372b263b372b263b372b263b372b2638163b37286328673b263763272837285752172855382 2 3 (59572595283871) box12112_29_gram794 box12112_29_gram795
private theorem box12112_29_gram793_checked : box12112_29_gram793.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram789_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram793_run box12112_29_gram793_left_eq box12112_29_gram793_right_eq box12112_29_gram794_checked box12112_29_gram795_checked

def box12112_29_gram789 : Tree 12 := .split 6 0x936292719183936292716132 2 8 (-130578416770590) box12112_29_gram790 box12112_29_gram793
private theorem box12112_29_gram789_checked : box12112_29_gram789.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram788_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram789_run box12112_29_gram789_left_eq box12112_29_gram789_right_eq box12112_29_gram790_checked box12112_29_gram793_checked

private def box12112_29_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram788_right.bind (run row12112Orientation.signs 3 0x768365326132))).map Grid.toRows)
private def box12112_29_gram796_run0 : Option (Grid 12) := box12112_29_gram796_run0Rows.map Grid.ofRows
private theorem box12112_29_gram796_run0_eq : (box12112_29_gram788_right.bind (run row12112Orientation.signs 3 0x768365326132)) = box12112_29_gram796_run0 := by decide +kernel

private theorem box12112_29_gram796_run : box12112_29_gram788_right.bind (run row12112Orientation.signs 3 0x768365326132) = box12112_29_gram796_run0 :=
  box12112_29_gram796_run0_eq

private def box12112_29_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram796_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram796_left : Option (Grid 12) := box12112_29_gram796_leftRows.map Grid.ofRows
private theorem box12112_29_gram796_left_eq : splitChild? row12112Orientation.signs box12112_29_gram796_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram796_left := by decide +kernel

private def box12112_29_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram796_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram796_right : Option (Grid 12) := box12112_29_gram796_rightRows.map Grid.ofRows
private theorem box12112_29_gram796_right_eq : splitChild? row12112Orientation.signs box12112_29_gram796_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram796_right := by decide +kernel

private def box12112_29_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram796_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b3729183b263b3729362713272857521b263b37271327285b263927175217283))).map Grid.toRows)
private def box12112_29_gram797_run0 : Option (Grid 12) := box12112_29_gram797_run0Rows.map Grid.ofRows
private theorem box12112_29_gram797_run0_eq : (box12112_29_gram796_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b3729183b263b3729362713272857521b263b37271327285b263927175217283)) = box12112_29_gram797_run0 := by decide +kernel

private theorem box12112_29_gram797_run : box12112_29_gram796_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b3729183b263b3729362713272857521b263b37271327285b263927175217283) = box12112_29_gram797_run0 :=
  box12112_29_gram797_run0_eq

private def box12112_29_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram797_run0 0 0 2 3 (59572595283871) false).map Grid.toRows)
private def box12112_29_gram797_left : Option (Grid 12) := box12112_29_gram797_leftRows.map Grid.ofRows
private theorem box12112_29_gram797_left_eq : splitChild? row12112Orientation.signs box12112_29_gram797_run0 0 0 2 3 (59572595283871) false = box12112_29_gram797_left := by decide +kernel

private def box12112_29_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram797_run0 0 0 2 3 (59572595283871) true).map Grid.toRows)
private def box12112_29_gram797_right : Option (Grid 12) := box12112_29_gram797_rightRows.map Grid.ofRows
private theorem box12112_29_gram797_right_eq : splitChild? row12112Orientation.signs box12112_29_gram797_run0 0 0 2 3 (59572595283871) true = box12112_29_gram797_right := by decide +kernel

private def box12112_29_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram797_left.bind (run row12112Orientation.signs 27 0xb196b1a591a4a194b983b873b563a982b372a152a2b1a251b321b1a5a19472839183b563b263b37293626532b1328132613251322130))).map Grid.toRows)
private def box12112_29_gram798_run0 : Option (Grid 12) := box12112_29_gram798_run0Rows.map Grid.ofRows
private theorem box12112_29_gram798_run0_eq : (box12112_29_gram797_left.bind (run row12112Orientation.signs 27 0xb196b1a591a4a194b983b873b563a982b372a152a2b1a251b321b1a5a19472839183b563b263b37293626532b1328132613251322130)) = box12112_29_gram798_run0 := by decide +kernel

private theorem box12112_29_gram798_run : box12112_29_gram797_left.bind (run row12112Orientation.signs 27 0xb196b1a591a4a194b983b873b563a982b372a152a2b1a251b321b1a5a19472839183b563b263b37293626532b1328132613251322130) = box12112_29_gram798_run0 :=
  box12112_29_gram798_run0_eq

def box12112_29_gram798 : Tree 12 := .close 27 0xb196b1a591a4a194b983b873b563a982b372a152a2b1a251b321b1a5a19472839183b563b263b37293626532b1328132613251322130
private theorem box12112_29_gram798_checked : box12112_29_gram798.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram797_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram798_run (by decide +kernel)

private def box12112_29_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram797_right.bind (run row12112Orientation.signs 32 0x51bab1a4a194b563a982b372a152b432b132a2b143919271a251b3214210b1a5a1949783728391837183b563b2634253b372936281526532b1328132513292712130))).map Grid.toRows)
private def box12112_29_gram799_run0 : Option (Grid 12) := box12112_29_gram799_run0Rows.map Grid.ofRows
private theorem box12112_29_gram799_run0_eq : (box12112_29_gram797_right.bind (run row12112Orientation.signs 32 0x51bab1a4a194b563a982b372a152b432b132a2b143919271a251b3214210b1a5a1949783728391837183b563b2634253b372936281526532b1328132513292712130)) = box12112_29_gram799_run0 := by decide +kernel

private def box12112_29_gram799_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram799_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_29_gram799_run32 : Option (Grid 12) := box12112_29_gram799_run32Rows.map Grid.ofRows
private theorem box12112_29_gram799_run32_eq : (box12112_29_gram799_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_29_gram799_run32 := by decide +kernel

private theorem box12112_29_gram799_run : box12112_29_gram797_right.bind (run row12112Orientation.signs 33 0x51bab1a4a194b563a982b372a152b432b132a2b143919271a251b3214210b1a5a1949783728391837183b563b2634253b372936281526532b1328132513292712130) = box12112_29_gram799_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51bab1a4a194b563a982b372a152b432b132a2b143919271a251b3214210b1a5a1949783728391837183b563b2634253b372936281526532b1328132513292712130 box12112_29_gram799_run0_eq (box12112_29_gram799_run32_eq)

def box12112_29_gram799 : Tree 12 := .close 33 0x51bab1a4a194b563a982b372a152b432b132a2b143919271a251b3214210b1a5a1949783728391837183b563b2634253b372936281526532b1328132513292712130
private theorem box12112_29_gram799_checked : box12112_29_gram799.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram797_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram799_run (by decide +kernel)

def box12112_29_gram797 : Tree 12 := .split 25 0xb263b372b263b372b263b372b263b372b263b3729183b263b3729362713272857521b263b37271327285b263927175217283 2 3 (59572595283871) box12112_29_gram798 box12112_29_gram799
private theorem box12112_29_gram797_checked : box12112_29_gram797.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram796_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram797_run box12112_29_gram797_left_eq box12112_29_gram797_right_eq box12112_29_gram798_checked box12112_29_gram799_checked

private def box12112_29_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram796_right.bind (run row12112Orientation.signs 17 0xb372b263b372b2638163b37286328673b263b372763271327283b263728575635382))).map Grid.toRows)
private def box12112_29_gram800_run0 : Option (Grid 12) := box12112_29_gram800_run0Rows.map Grid.ofRows
private theorem box12112_29_gram800_run0_eq : (box12112_29_gram796_right.bind (run row12112Orientation.signs 17 0xb372b263b372b2638163b37286328673b263b372763271327283b263728575635382)) = box12112_29_gram800_run0 := by decide +kernel

private theorem box12112_29_gram800_run : box12112_29_gram796_right.bind (run row12112Orientation.signs 17 0xb372b263b372b2638163b37286328673b263b372763271327283b263728575635382) = box12112_29_gram800_run0 :=
  box12112_29_gram800_run0_eq

private def box12112_29_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram800_run0 0 0 2 3 (59572595283871) false).map Grid.toRows)
private def box12112_29_gram800_left : Option (Grid 12) := box12112_29_gram800_leftRows.map Grid.ofRows
private theorem box12112_29_gram800_left_eq : splitChild? row12112Orientation.signs box12112_29_gram800_run0 0 0 2 3 (59572595283871) false = box12112_29_gram800_left := by decide +kernel

private def box12112_29_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram800_run0 0 0 2 3 (59572595283871) true).map Grid.toRows)
private def box12112_29_gram800_right : Option (Grid 12) := box12112_29_gram800_rightRows.map Grid.ofRows
private theorem box12112_29_gram800_right_eq : splitChild? row12112Orientation.signs box12112_29_gram800_run0 0 0 2 3 (59572595283871) true = box12112_29_gram800_right := by decide +kernel

private def box12112_29_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram800_left.bind (run row12112Orientation.signs 14 0xb1a5a194b56353825182b37291626532b13281326132513292712130))).map Grid.toRows)
private def box12112_29_gram801_run0 : Option (Grid 12) := box12112_29_gram801_run0Rows.map Grid.ofRows
private theorem box12112_29_gram801_run0_eq : (box12112_29_gram800_left.bind (run row12112Orientation.signs 14 0xb1a5a194b56353825182b37291626532b13281326132513292712130)) = box12112_29_gram801_run0 := by decide +kernel

private theorem box12112_29_gram801_run : box12112_29_gram800_left.bind (run row12112Orientation.signs 14 0xb1a5a194b56353825182b37291626532b13281326132513292712130) = box12112_29_gram801_run0 :=
  box12112_29_gram801_run0_eq

def box12112_29_gram801 : Tree 12 := .close 14 0xb1a5a194b56353825182b37291626532b13281326132513292712130
private theorem box12112_29_gram801_checked : box12112_29_gram801.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram800_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram801_run (by decide +kernel)

private def box12112_29_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram800_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382518293626532b1328132513292712130))).map Grid.toRows)
private def box12112_29_gram802_run0 : Option (Grid 12) := box12112_29_gram802_run0Rows.map Grid.ofRows
private theorem box12112_29_gram802_run0_eq : (box12112_29_gram800_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382518293626532b1328132513292712130)) = box12112_29_gram802_run0 := by decide +kernel

private theorem box12112_29_gram802_run : box12112_29_gram800_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382518293626532b1328132513292712130) = box12112_29_gram802_run0 :=
  box12112_29_gram802_run0_eq

def box12112_29_gram802 : Tree 12 := .close 13 0xb1a5a1949183b5635382518293626532b1328132513292712130
private theorem box12112_29_gram802_checked : box12112_29_gram802.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram800_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram802_run (by decide +kernel)

def box12112_29_gram800 : Tree 12 := .split 17 0xb372b263b372b2638163b37286328673b263b372763271327283b263728575635382 2 3 (59572595283871) box12112_29_gram801 box12112_29_gram802
private theorem box12112_29_gram800_checked : box12112_29_gram800.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram796_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram800_run box12112_29_gram800_left_eq box12112_29_gram800_right_eq box12112_29_gram801_checked box12112_29_gram802_checked

def box12112_29_gram796 : Tree 12 := .split 3 0x768365326132 2 8 (-130578416770590) box12112_29_gram797 box12112_29_gram800
private theorem box12112_29_gram796_checked : box12112_29_gram796.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram788_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram796_run box12112_29_gram796_left_eq box12112_29_gram796_right_eq box12112_29_gram797_checked box12112_29_gram800_checked

def box12112_29_gram788 : Tree 12 := .split 8 0x7521728575217283b162813251322130 3 6 (33128308897353) box12112_29_gram789 box12112_29_gram796
private theorem box12112_29_gram788_checked : box12112_29_gram788.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram787_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram788_run box12112_29_gram788_left_eq box12112_29_gram788_right_eq box12112_29_gram789_checked box12112_29_gram796_checked

private def box12112_29_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram787_right.bind (run row12112Orientation.signs 11 0x75217285927175217285752172834253b16251322130))).map Grid.toRows)
private def box12112_29_gram803_run0 : Option (Grid 12) := box12112_29_gram803_run0Rows.map Grid.ofRows
private theorem box12112_29_gram803_run0_eq : (box12112_29_gram787_right.bind (run row12112Orientation.signs 11 0x75217285927175217285752172834253b16251322130)) = box12112_29_gram803_run0 := by decide +kernel

private theorem box12112_29_gram803_run : box12112_29_gram787_right.bind (run row12112Orientation.signs 11 0x75217285927175217285752172834253b16251322130) = box12112_29_gram803_run0 :=
  box12112_29_gram803_run0_eq

private def box12112_29_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram803_run0 0 0 3 6 (33128308897353) false).map Grid.toRows)
private def box12112_29_gram803_left : Option (Grid 12) := box12112_29_gram803_leftRows.map Grid.ofRows
private theorem box12112_29_gram803_left_eq : splitChild? row12112Orientation.signs box12112_29_gram803_run0 0 0 3 6 (33128308897353) false = box12112_29_gram803_left := by decide +kernel

private def box12112_29_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram803_run0 0 0 3 6 (33128308897353) true).map Grid.toRows)
private def box12112_29_gram803_right : Option (Grid 12) := box12112_29_gram803_rightRows.map Grid.ofRows
private theorem box12112_29_gram803_right_eq : splitChild? row12112Orientation.signs box12112_29_gram803_run0 0 0 3 6 (33128308897353) true = box12112_29_gram803_right := by decide +kernel

private def box12112_29_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram803_left.bind (run row12112Orientation.signs 11 0xb387b8608673b0637063936290628632763261326032))).map Grid.toRows)
private def box12112_29_gram804_run0 : Option (Grid 12) := box12112_29_gram804_run0Rows.map Grid.ofRows
private theorem box12112_29_gram804_run0_eq : (box12112_29_gram803_left.bind (run row12112Orientation.signs 11 0xb387b8608673b0637063936290628632763261326032)) = box12112_29_gram804_run0 := by decide +kernel

private theorem box12112_29_gram804_run : box12112_29_gram803_left.bind (run row12112Orientation.signs 11 0xb387b8608673b0637063936290628632763261326032) = box12112_29_gram804_run0 :=
  box12112_29_gram804_run0_eq

private def box12112_29_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram804_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram804_left : Option (Grid 12) := box12112_29_gram804_leftRows.map Grid.ofRows
private theorem box12112_29_gram804_left_eq : splitChild? row12112Orientation.signs box12112_29_gram804_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram804_left := by decide +kernel

private def box12112_29_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram804_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram804_right : Option (Grid 12) := box12112_29_gram804_rightRows.map Grid.ofRows
private theorem box12112_29_gram804_right_eq : splitChild? row12112Orientation.signs box12112_29_gram804_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram804_right := by decide +kernel

private def box12112_29_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram804_left.bind (run row12112Orientation.signs 11 0x81968193918386929362927192867283918386328132))).map Grid.toRows)
private def box12112_29_gram805_run0 : Option (Grid 12) := box12112_29_gram805_run0Rows.map Grid.ofRows
private theorem box12112_29_gram805_run0_eq : (box12112_29_gram804_left.bind (run row12112Orientation.signs 11 0x81968193918386929362927192867283918386328132)) = box12112_29_gram805_run0 := by decide +kernel

private theorem box12112_29_gram805_run : box12112_29_gram804_left.bind (run row12112Orientation.signs 11 0x81968193918386929362927192867283918386328132) = box12112_29_gram805_run0 :=
  box12112_29_gram805_run0_eq

def box12112_29_gram805 : Tree 12 := .close 11 0x81968193918386929362927192867283918386328132
private theorem box12112_29_gram805_checked : box12112_29_gram805.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram804_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram805_run (by decide +kernel)

private def box12112_29_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram804_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b37293629271907172859183b26381528132))).map Grid.toRows)
private def box12112_29_gram806_run0 : Option (Grid 12) := box12112_29_gram806_run0Rows.map Grid.ofRows
private theorem box12112_29_gram806_run0_eq : (box12112_29_gram804_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b37293629271907172859183b26381528132)) = box12112_29_gram806_run0 := by decide +kernel

private theorem box12112_29_gram806_run : box12112_29_gram804_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b37293629271907172859183b26381528132) = box12112_29_gram806_run0 :=
  box12112_29_gram806_run0_eq

private def box12112_29_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram806_run0 0 0 2 3 (71670783531884) false).map Grid.toRows)
private def box12112_29_gram806_left : Option (Grid 12) := box12112_29_gram806_leftRows.map Grid.ofRows
private theorem box12112_29_gram806_left_eq : splitChild? row12112Orientation.signs box12112_29_gram806_run0 0 0 2 3 (71670783531884) false = box12112_29_gram806_left := by decide +kernel

private def box12112_29_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram806_run0 0 0 2 3 (71670783531884) true).map Grid.toRows)
private def box12112_29_gram806_right : Option (Grid 12) := box12112_29_gram806_rightRows.map Grid.ofRows
private theorem box12112_29_gram806_right_eq : splitChild? row12112Orientation.signs box12112_29_gram806_run0 0 0 2 3 (71670783531884) true = box12112_29_gram806_right := by decide +kernel

private def box12112_29_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram806_left.bind (run row12112Orientation.signs 32 0xb263b243b372b3424361326164514251632154ba42966194b563b463b263b372b4324361645154bab563b263b372b4324321b263b3724391421072839183b263b37293626532613251322130))).map Grid.toRows)
private def box12112_29_gram807_run0 : Option (Grid 12) := box12112_29_gram807_run0Rows.map Grid.ofRows
private theorem box12112_29_gram807_run0_eq : (box12112_29_gram806_left.bind (run row12112Orientation.signs 32 0xb263b243b372b3424361326164514251632154ba42966194b563b463b263b372b4324361645154bab563b263b372b4324321b263b3724391421072839183b263b37293626532613251322130)) = box12112_29_gram807_run0 := by decide +kernel

private def box12112_29_gram807_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram807_run0.bind (run row12112Orientation.signs 6 0xb263b243b372b34243613261))).map Grid.toRows)
private def box12112_29_gram807_run32 : Option (Grid 12) := box12112_29_gram807_run32Rows.map Grid.ofRows
private theorem box12112_29_gram807_run32_eq : (box12112_29_gram807_run0.bind (run row12112Orientation.signs 6 0xb263b243b372b34243613261)) = box12112_29_gram807_run32 := by decide +kernel

private theorem box12112_29_gram807_run : box12112_29_gram806_left.bind (run row12112Orientation.signs 38 0xb263b243b372b3424361326164514251632154ba42966194b563b463b263b372b4324361645154bab563b263b372b4324321b263b3724391421072839183b263b37293626532613251322130) = box12112_29_gram807_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb263b243b372b3424361326164514251632154ba42966194b563b463b263b372b4324361645154bab563b263b372b4324321b263b3724391421072839183b263b37293626532613251322130 box12112_29_gram807_run0_eq (box12112_29_gram807_run32_eq)

def box12112_29_gram807 : Tree 12 := .close 38 0xb263b243b372b3424361326164514251632154ba42966194b563b463b263b372b4324361645154bab563b263b372b4324321b263b3724391421072839183b263b37293626532613251322130
private theorem box12112_29_gram807_checked : box12112_29_gram807.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram806_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram807_run (by decide +kernel)

private def box12112_29_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram806_right.bind (run row12112Orientation.signs 32 0x864186906198819680969183816393629062849192719071869092869183706393629062763290718690928672839183718386737063936290628152805286327632813261325132603250322130))).map Grid.toRows)
private def box12112_29_gram808_run0 : Option (Grid 12) := box12112_29_gram808_run0Rows.map Grid.ofRows
private theorem box12112_29_gram808_run0_eq : (box12112_29_gram806_right.bind (run row12112Orientation.signs 32 0x864186906198819680969183816393629062849192719071869092869183706393629062763290718690928672839183718386737063936290628152805286327632813261325132603250322130)) = box12112_29_gram808_run0 := by decide +kernel

private def box12112_29_gram808_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram808_run0.bind (run row12112Orientation.signs 7 0x8641869061988196809691838163))).map Grid.toRows)
private def box12112_29_gram808_run32 : Option (Grid 12) := box12112_29_gram808_run32Rows.map Grid.ofRows
private theorem box12112_29_gram808_run32_eq : (box12112_29_gram808_run0.bind (run row12112Orientation.signs 7 0x8641869061988196809691838163)) = box12112_29_gram808_run32 := by decide +kernel

private theorem box12112_29_gram808_run : box12112_29_gram806_right.bind (run row12112Orientation.signs 39 0x864186906198819680969183816393629062849192719071869092869183706393629062763290718690928672839183718386737063936290628152805286327632813261325132603250322130) = box12112_29_gram808_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x864186906198819680969183816393629062849192719071869092869183706393629062763290718690928672839183718386737063936290628152805286327632813261325132603250322130 box12112_29_gram808_run0_eq (box12112_29_gram808_run32_eq)

def box12112_29_gram808 : Tree 12 := .close 39 0x864186906198819680969183816393629062849192719071869092869183706393629062763290718690928672839183718386737063936290628152805286327632813261325132603250322130
private theorem box12112_29_gram808_checked : box12112_29_gram808.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram806_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram808_run (by decide +kernel)

def box12112_29_gram806 : Tree 12 := .split 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b37293629271907172859183b26381528132 2 3 (71670783531884) box12112_29_gram807 box12112_29_gram808
private theorem box12112_29_gram806_checked : box12112_29_gram806.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram804_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram806_run box12112_29_gram806_left_eq box12112_29_gram806_right_eq box12112_29_gram807_checked box12112_29_gram808_checked

def box12112_29_gram804 : Tree 12 := .split 11 0xb387b8608673b0637063936290628632763261326032 2 8 (-130578416770590) box12112_29_gram805 box12112_29_gram806
private theorem box12112_29_gram804_checked : box12112_29_gram804.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram803_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram804_run box12112_29_gram804_left_eq box12112_29_gram804_right_eq box12112_29_gram805_checked box12112_29_gram806_checked

private def box12112_29_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram803_right.bind (run row12112Orientation.signs 4 0x8673936276326132))).map Grid.toRows)
private def box12112_29_gram809_run0 : Option (Grid 12) := box12112_29_gram809_run0Rows.map Grid.ofRows
private theorem box12112_29_gram809_run0_eq : (box12112_29_gram803_right.bind (run row12112Orientation.signs 4 0x8673936276326132)) = box12112_29_gram809_run0 := by decide +kernel

private theorem box12112_29_gram809_run : box12112_29_gram803_right.bind (run row12112Orientation.signs 4 0x8673936276326132) = box12112_29_gram809_run0 :=
  box12112_29_gram809_run0_eq

private def box12112_29_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram809_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram809_left : Option (Grid 12) := box12112_29_gram809_leftRows.map Grid.ofRows
private theorem box12112_29_gram809_left_eq : splitChild? row12112Orientation.signs box12112_29_gram809_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram809_left := by decide +kernel

private def box12112_29_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram809_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram809_right : Option (Grid 12) := box12112_29_gram809_rightRows.map Grid.ofRows
private theorem box12112_29_gram809_right_eq : splitChild? row12112Orientation.signs box12112_29_gram809_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram809_right := by decide +kernel

private def box12112_29_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram809_left.bind (run row12112Orientation.signs 19 0x6194649164818196819391838673936276328491927192867285728391837183815286328132))).map Grid.toRows)
private def box12112_29_gram810_run0 : Option (Grid 12) := box12112_29_gram810_run0Rows.map Grid.ofRows
private theorem box12112_29_gram810_run0_eq : (box12112_29_gram809_left.bind (run row12112Orientation.signs 19 0x6194649164818196819391838673936276328491927192867285728391837183815286328132)) = box12112_29_gram810_run0 := by decide +kernel

private theorem box12112_29_gram810_run : box12112_29_gram809_left.bind (run row12112Orientation.signs 19 0x6194649164818196819391838673936276328491927192867285728391837183815286328132) = box12112_29_gram810_run0 :=
  box12112_29_gram810_run0_eq

def box12112_29_gram810 : Tree 12 := .close 19 0x6194649164818196819391838673936276328491927192867285728391837183815286328132
private theorem box12112_29_gram810_checked : box12112_29_gram810.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram809_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram810_run (by decide +kernel)

private def box12112_29_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram809_right.bind (run row12112Orientation.signs 17 0xb263b372b263b3724031b263b3724391b263b3729362927172859183b26381528132))).map Grid.toRows)
private def box12112_29_gram811_run0 : Option (Grid 12) := box12112_29_gram811_run0Rows.map Grid.ofRows
private theorem box12112_29_gram811_run0_eq : (box12112_29_gram809_right.bind (run row12112Orientation.signs 17 0xb263b372b263b3724031b263b3724391b263b3729362927172859183b26381528132)) = box12112_29_gram811_run0 := by decide +kernel

private theorem box12112_29_gram811_run : box12112_29_gram809_right.bind (run row12112Orientation.signs 17 0xb263b372b263b3724031b263b3724391b263b3729362927172859183b26381528132) = box12112_29_gram811_run0 :=
  box12112_29_gram811_run0_eq

private def box12112_29_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram811_run0 0 0 2 3 (71670783531884) false).map Grid.toRows)
private def box12112_29_gram811_left : Option (Grid 12) := box12112_29_gram811_leftRows.map Grid.ofRows
private theorem box12112_29_gram811_left_eq : splitChild? row12112Orientation.signs box12112_29_gram811_run0 0 0 2 3 (71670783531884) false = box12112_29_gram811_left := by decide +kernel

private def box12112_29_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram811_run0 0 0 2 3 (71670783531884) true).map Grid.toRows)
private def box12112_29_gram811_right : Option (Grid 12) := box12112_29_gram811_rightRows.map Grid.ofRows
private theorem box12112_29_gram811_right_eq : splitChild? row12112Orientation.signs box12112_29_gram811_run0 0 0 2 3 (71670783531884) true = box12112_29_gram811_right := by decide +kernel

private def box12112_29_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram811_left.bind (run row12112Orientation.signs 32 0xb1a5a1b4b1a4a194a9649164a6b3b463a653b372a632b432b132436164514351a32154baa3b7b563b263b372b432a3414321b263b3724391a2514210a19472839183b263b37293626532613251322130))).map Grid.toRows)
private def box12112_29_gram812_run0 : Option (Grid 12) := box12112_29_gram812_run0Rows.map Grid.ofRows
private theorem box12112_29_gram812_run0_eq : (box12112_29_gram811_left.bind (run row12112Orientation.signs 32 0xb1a5a1b4b1a4a194a9649164a6b3b463a653b372a632b432b132436164514351a32154baa3b7b563b263b372b432a3414321b263b3724391a2514210a19472839183b263b37293626532613251322130)) = box12112_29_gram812_run0 := by decide +kernel

private def box12112_29_gram812_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram812_run0.bind (run row12112Orientation.signs 8 0xb1a5a1b4b1a4a194a9649164a6b3b463))).map Grid.toRows)
private def box12112_29_gram812_run32 : Option (Grid 12) := box12112_29_gram812_run32Rows.map Grid.ofRows
private theorem box12112_29_gram812_run32_eq : (box12112_29_gram812_run0.bind (run row12112Orientation.signs 8 0xb1a5a1b4b1a4a194a9649164a6b3b463)) = box12112_29_gram812_run32 := by decide +kernel

private theorem box12112_29_gram812_run : box12112_29_gram811_left.bind (run row12112Orientation.signs 40 0xb1a5a1b4b1a4a194a9649164a6b3b463a653b372a632b432b132436164514351a32154baa3b7b563b263b372b432a3414321b263b3724391a2514210a19472839183b263b37293626532613251322130) = box12112_29_gram812_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb1a5a1b4b1a4a194a9649164a6b3b463a653b372a632b432b132436164514351a32154baa3b7b563b263b372b432a3414321b263b3724391a2514210a19472839183b263b37293626532613251322130 box12112_29_gram812_run0_eq (box12112_29_gram812_run32_eq)

def box12112_29_gram812 : Tree 12 := .close 40 0xb1a5a1b4b1a4a194a9649164a6b3b463a653b372a632b432b132436164514351a32154baa3b7b563b263b372b432a3414321b263b3724391a2514210a19472839183b263b37293626532613251322130
private theorem box12112_29_gram812_checked : box12112_29_gram812.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram811_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram812_run (by decide +kernel)

private def box12112_29_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram811_right.bind (run row12112Orientation.signs 15 0x603163216194643040634031432143914210918342538132613260322130))).map Grid.toRows)
private def box12112_29_gram813_run0 : Option (Grid 12) := box12112_29_gram813_run0Rows.map Grid.ofRows
private theorem box12112_29_gram813_run0_eq : (box12112_29_gram811_right.bind (run row12112Orientation.signs 15 0x603163216194643040634031432143914210918342538132613260322130)) = box12112_29_gram813_run0 := by decide +kernel

private theorem box12112_29_gram813_run : box12112_29_gram811_right.bind (run row12112Orientation.signs 15 0x603163216194643040634031432143914210918342538132613260322130) = box12112_29_gram813_run0 :=
  box12112_29_gram813_run0_eq

def box12112_29_gram813 : Tree 12 := .close 15 0x603163216194643040634031432143914210918342538132613260322130
private theorem box12112_29_gram813_checked : box12112_29_gram813.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram811_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram813_run (by decide +kernel)

def box12112_29_gram811 : Tree 12 := .split 17 0xb263b372b263b3724031b263b3724391b263b3729362927172859183b26381528132 2 3 (71670783531884) box12112_29_gram812 box12112_29_gram813
private theorem box12112_29_gram811_checked : box12112_29_gram811.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram809_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram811_run box12112_29_gram811_left_eq box12112_29_gram811_right_eq box12112_29_gram812_checked box12112_29_gram813_checked

def box12112_29_gram809 : Tree 12 := .split 4 0x8673936276326132 2 8 (-130578416770590) box12112_29_gram810 box12112_29_gram811
private theorem box12112_29_gram809_checked : box12112_29_gram809.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram803_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram809_run box12112_29_gram809_left_eq box12112_29_gram809_right_eq box12112_29_gram810_checked box12112_29_gram811_checked

def box12112_29_gram803 : Tree 12 := .split 11 0x75217285927175217285752172834253b16251322130 3 6 (33128308897353) box12112_29_gram804 box12112_29_gram809
private theorem box12112_29_gram803_checked : box12112_29_gram803.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram787_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram803_run box12112_29_gram803_left_eq box12112_29_gram803_right_eq box12112_29_gram804_checked box12112_29_gram809_checked

def box12112_29_gram787 : Tree 12 := .split 0 0x0 2 3 (65621689407878) box12112_29_gram788 box12112_29_gram803
private theorem box12112_29_gram787_checked : box12112_29_gram787.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram781_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram787_run box12112_29_gram787_left_eq box12112_29_gram787_right_eq box12112_29_gram788_checked box12112_29_gram803_checked

def box12112_29_gram781 : Tree 12 := .split 6 0x516350635162653261326032 2 8 (-141828560338007) box12112_29_gram782 box12112_29_gram787
theorem box12112_29_gram781_checked : box12112_29_gram781.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram780_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram781_run box12112_29_gram781_left_eq box12112_29_gram781_right_eq box12112_29_gram782_checked box12112_29_gram787_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
