module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

/-! # Gram checks for row 18909 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_4_gram216_run : box18909_4_gram200_right.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram200_right :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram200_right

private def box18909_4_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram200_right 0 0 5 9 (162865947568988) false).map Grid.toRows)
private def box18909_4_gram216_left : Option (Grid 12) := box18909_4_gram216_leftRows.map Grid.ofRows
private theorem box18909_4_gram216_left_eq : splitChild? row18909Orientation.signs box18909_4_gram200_right 0 0 5 9 (162865947568988) false = box18909_4_gram216_left := by decide +kernel

private def box18909_4_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram200_right 0 0 5 9 (162865947568988) true).map Grid.toRows)
private def box18909_4_gram216_right : Option (Grid 12) := box18909_4_gram216_rightRows.map Grid.ofRows
private theorem box18909_4_gram216_right_eq : splitChild? row18909Orientation.signs box18909_4_gram200_right 0 0 5 9 (162865947568988) true = box18909_4_gram216_right := by decide +kernel

private theorem box18909_4_gram217_run : box18909_4_gram216_left.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram216_left :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram216_left

private def box18909_4_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram216_left 0 0 1 9 (110226205190196) false).map Grid.toRows)
private def box18909_4_gram217_left : Option (Grid 12) := box18909_4_gram217_leftRows.map Grid.ofRows
private theorem box18909_4_gram217_left_eq : splitChild? row18909Orientation.signs box18909_4_gram216_left 0 0 1 9 (110226205190196) false = box18909_4_gram217_left := by decide +kernel

private def box18909_4_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram216_left 0 0 1 9 (110226205190196) true).map Grid.toRows)
private def box18909_4_gram217_right : Option (Grid 12) := box18909_4_gram217_rightRows.map Grid.ofRows
private theorem box18909_4_gram217_right_eq : splitChild? row18909Orientation.signs box18909_4_gram216_left 0 0 1 9 (110226205190196) true = box18909_4_gram217_right := by decide +kernel

private def box18909_4_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram217_left.bind (run row18909Orientation.signs 2 0x92539051))).map Grid.toRows)
private def box18909_4_gram218_run0 : Option (Grid 12) := box18909_4_gram218_run0Rows.map Grid.ofRows
private theorem box18909_4_gram218_run0_eq : (box18909_4_gram217_left.bind (run row18909Orientation.signs 2 0x92539051)) = box18909_4_gram218_run0 := by decide +kernel

private theorem box18909_4_gram218_run : box18909_4_gram217_left.bind (run row18909Orientation.signs 2 0x92539051) = box18909_4_gram218_run0 :=
  box18909_4_gram218_run0_eq

private def box18909_4_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram218_run0 0 0 3 9 (-41371205271069) false).map Grid.toRows)
private def box18909_4_gram218_left : Option (Grid 12) := box18909_4_gram218_leftRows.map Grid.ofRows
private theorem box18909_4_gram218_left_eq : splitChild? row18909Orientation.signs box18909_4_gram218_run0 0 0 3 9 (-41371205271069) false = box18909_4_gram218_left := by decide +kernel

private def box18909_4_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram218_run0 0 0 3 9 (-41371205271069) true).map Grid.toRows)
private def box18909_4_gram218_right : Option (Grid 12) := box18909_4_gram218_rightRows.map Grid.ofRows
private theorem box18909_4_gram218_right_eq : splitChild? row18909Orientation.signs box18909_4_gram218_run0 0 0 3 9 (-41371205271069) true = box18909_4_gram218_right := by decide +kernel

private def box18909_4_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram218_left.bind (run row18909Orientation.signs 4 0x6593219392539031))).map Grid.toRows)
private def box18909_4_gram219_run0 : Option (Grid 12) := box18909_4_gram219_run0Rows.map Grid.ofRows
private theorem box18909_4_gram219_run0_eq : (box18909_4_gram218_left.bind (run row18909Orientation.signs 4 0x6593219392539031)) = box18909_4_gram219_run0 := by decide +kernel

private theorem box18909_4_gram219_run : box18909_4_gram218_left.bind (run row18909Orientation.signs 4 0x6593219392539031) = box18909_4_gram219_run0 :=
  box18909_4_gram219_run0_eq

private def box18909_4_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram219_run0 0 0 5 9 (145597879126586) false).map Grid.toRows)
private def box18909_4_gram219_left : Option (Grid 12) := box18909_4_gram219_leftRows.map Grid.ofRows
private theorem box18909_4_gram219_left_eq : splitChild? row18909Orientation.signs box18909_4_gram219_run0 0 0 5 9 (145597879126586) false = box18909_4_gram219_left := by decide +kernel

private def box18909_4_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram219_run0 0 0 5 9 (145597879126586) true).map Grid.toRows)
private def box18909_4_gram219_right : Option (Grid 12) := box18909_4_gram219_rightRows.map Grid.ofRows
private theorem box18909_4_gram219_right_eq : splitChild? row18909Orientation.signs box18909_4_gram219_run0 0 0 5 9 (145597879126586) true = box18909_4_gram219_right := by decide +kernel

private def box18909_4_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram219_left.bind (run row18909Orientation.signs 32 0x6194645361526532639060529051502121303210a195219392536092a97121303210a19521939253a971a95121303210a19521939253a97121303210a195219392534391a971a95121303210a49563954395a19521939253549121303210))).map Grid.toRows)
private def box18909_4_gram220_run0 : Option (Grid 12) := box18909_4_gram220_run0Rows.map Grid.ofRows
private theorem box18909_4_gram220_run0_eq : (box18909_4_gram219_left.bind (run row18909Orientation.signs 32 0x6194645361526532639060529051502121303210a195219392536092a97121303210a19521939253a971a95121303210a19521939253a97121303210a195219392534391a971a95121303210a49563954395a19521939253549121303210)) = box18909_4_gram220_run0 := by decide +kernel

private def box18909_4_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram220_run0.bind (run row18909Orientation.signs 15 0x6194645361526532639060529051502121303210a195219392536092a971))).map Grid.toRows)
private def box18909_4_gram220_run32 : Option (Grid 12) := box18909_4_gram220_run32Rows.map Grid.ofRows
private theorem box18909_4_gram220_run32_eq : (box18909_4_gram220_run0.bind (run row18909Orientation.signs 15 0x6194645361526532639060529051502121303210a195219392536092a971)) = box18909_4_gram220_run32 := by decide +kernel

private theorem box18909_4_gram220_run : box18909_4_gram219_left.bind (run row18909Orientation.signs 47 0x6194645361526532639060529051502121303210a195219392536092a97121303210a19521939253a971a95121303210a19521939253a97121303210a195219392534391a971a95121303210a49563954395a19521939253549121303210) = box18909_4_gram220_run32 :=
  run_from_eq row18909Orientation.signs 32 15 0x6194645361526532639060529051502121303210a195219392536092a97121303210a19521939253a971a95121303210a19521939253a97121303210a195219392534391a971a95121303210a49563954395a19521939253549121303210 box18909_4_gram220_run0_eq (box18909_4_gram220_run32_eq)

private def box18909_4_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram220_run32 0 0 1 9 (95428610337366) false).map Grid.toRows)
private def box18909_4_gram220_left : Option (Grid 12) := box18909_4_gram220_leftRows.map Grid.ofRows
private theorem box18909_4_gram220_left_eq : splitChild? row18909Orientation.signs box18909_4_gram220_run32 0 0 1 9 (95428610337366) false = box18909_4_gram220_left := by decide +kernel

private def box18909_4_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram220_run32 0 0 1 9 (95428610337366) true).map Grid.toRows)
private def box18909_4_gram220_right : Option (Grid 12) := box18909_4_gram220_rightRows.map Grid.ofRows
private theorem box18909_4_gram220_right_eq : splitChild? row18909Orientation.signs box18909_4_gram220_run32 0 0 1 9 (95428610337366) true = box18909_4_gram220_right := by decide +kernel

private def box18909_4_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram220_left.bind (run row18909Orientation.signs 15 0x219692a561946152653264a1a691a4915391a2913291a971a95192519231))).map Grid.toRows)
private def box18909_4_gram221_run0 : Option (Grid 12) := box18909_4_gram221_run0Rows.map Grid.ofRows
private theorem box18909_4_gram221_run0_eq : (box18909_4_gram220_left.bind (run row18909Orientation.signs 15 0x219692a561946152653264a1a691a4915391a2913291a971a95192519231)) = box18909_4_gram221_run0 := by decide +kernel

private theorem box18909_4_gram221_run : box18909_4_gram220_left.bind (run row18909Orientation.signs 15 0x219692a561946152653264a1a691a4915391a2913291a971a95192519231) = box18909_4_gram221_run0 :=
  box18909_4_gram221_run0_eq

def box18909_4_gram221 : Tree 12 := .close 15 0x219692a561946152653264a1a691a4915391a2913291a971a95192519231
private theorem box18909_4_gram221_checked : box18909_4_gram221.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram220_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram221_run (by decide +kernel)

private def box18909_4_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram220_right.bind (run row18909Orientation.signs 32 0x6052604265915021213032104296219692a561946094615265326391a291a9719261a951645142314031639021303210a195619471932193645392535491539143919051))).map Grid.toRows)
private def box18909_4_gram222_run0 : Option (Grid 12) := box18909_4_gram222_run0Rows.map Grid.ofRows
private theorem box18909_4_gram222_run0_eq : (box18909_4_gram220_right.bind (run row18909Orientation.signs 32 0x6052604265915021213032104296219692a561946094615265326391a291a9719261a951645142314031639021303210a195619471932193645392535491539143919051)) = box18909_4_gram222_run0 := by decide +kernel

private def box18909_4_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram222_run0.bind (run row18909Orientation.signs 2 0x60526042))).map Grid.toRows)
private def box18909_4_gram222_run32 : Option (Grid 12) := box18909_4_gram222_run32Rows.map Grid.ofRows
private theorem box18909_4_gram222_run32_eq : (box18909_4_gram222_run0.bind (run row18909Orientation.signs 2 0x60526042)) = box18909_4_gram222_run32 := by decide +kernel

private theorem box18909_4_gram222_run : box18909_4_gram220_right.bind (run row18909Orientation.signs 34 0x6052604265915021213032104296219692a561946094615265326391a291a9719261a951645142314031639021303210a195619471932193645392535491539143919051) = box18909_4_gram222_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x6052604265915021213032104296219692a561946094615265326391a291a9719261a951645142314031639021303210a195619471932193645392535491539143919051 box18909_4_gram222_run0_eq (box18909_4_gram222_run32_eq)

def box18909_4_gram222 : Tree 12 := .close 34 0x6052604265915021213032104296219692a561946094615265326391a291a9719261a951645142314031639021303210a195619471932193645392535491539143919051
private theorem box18909_4_gram222_checked : box18909_4_gram222.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram220_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram222_run (by decide +kernel)

def box18909_4_gram220 : Tree 12 := .split 47 0x6194645361526532639060529051502121303210a195219392536092a97121303210a19521939253a971a95121303210a19521939253a97121303210a195219392534391a971a95121303210a49563954395a19521939253549121303210 1 9 (95428610337366) box18909_4_gram221 box18909_4_gram222
private theorem box18909_4_gram220_checked : box18909_4_gram220.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram219_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram220_run box18909_4_gram220_left_eq box18909_4_gram220_right_eq box18909_4_gram221_checked box18909_4_gram222_checked

private def box18909_4_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram219_right.bind (run row18909Orientation.signs 32 0x6321213063103210619460942193925361526052653291326391645192519051605140519231502163902130321021939253649261526052653292519051923142315021639021303210429663954395619521939253549121303210))).map Grid.toRows)
private def box18909_4_gram223_run0 : Option (Grid 12) := box18909_4_gram223_run0Rows.map Grid.ofRows
private theorem box18909_4_gram223_run0_eq : (box18909_4_gram219_right.bind (run row18909Orientation.signs 32 0x6321213063103210619460942193925361526052653291326391645192519051605140519231502163902130321021939253649261526052653292519051923142315021639021303210429663954395619521939253549121303210)) = box18909_4_gram223_run0 := by decide +kernel

private def box18909_4_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram223_run0.bind (run row18909Orientation.signs 14 0x63212130631032106194609421939253615260526532913263916451))).map Grid.toRows)
private def box18909_4_gram223_run32 : Option (Grid 12) := box18909_4_gram223_run32Rows.map Grid.ofRows
private theorem box18909_4_gram223_run32_eq : (box18909_4_gram223_run0.bind (run row18909Orientation.signs 14 0x63212130631032106194609421939253615260526532913263916451)) = box18909_4_gram223_run32 := by decide +kernel

private theorem box18909_4_gram223_run : box18909_4_gram219_right.bind (run row18909Orientation.signs 46 0x6321213063103210619460942193925361526052653291326391645192519051605140519231502163902130321021939253649261526052653292519051923142315021639021303210429663954395619521939253549121303210) = box18909_4_gram223_run32 :=
  run_from_eq row18909Orientation.signs 32 14 0x6321213063103210619460942193925361526052653291326391645192519051605140519231502163902130321021939253649261526052653292519051923142315021639021303210429663954395619521939253549121303210 box18909_4_gram223_run0_eq (box18909_4_gram223_run32_eq)

def box18909_4_gram223 : Tree 12 := .close 46 0x6321213063103210619460942193925361526052653291326391645192519051605140519231502163902130321021939253649261526052653292519051923142315021639021303210429663954395619521939253549121303210
private theorem box18909_4_gram223_checked : box18909_4_gram223.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram219_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram223_run (by decide +kernel)

def box18909_4_gram219 : Tree 12 := .split 4 0x6593219392539031 5 9 (145597879126586) box18909_4_gram220 box18909_4_gram223
private theorem box18909_4_gram219_checked : box18909_4_gram219.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram218_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram219_run box18909_4_gram219_left_eq box18909_4_gram219_right_eq box18909_4_gram220_checked box18909_4_gram223_checked

private def box18909_4_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram218_right.bind (run row18909Orientation.signs 17 0x61946493639261929152615292519231639021303210659321939253329190316390))).map Grid.toRows)
private def box18909_4_gram224_run0 : Option (Grid 12) := box18909_4_gram224_run0Rows.map Grid.ofRows
private theorem box18909_4_gram224_run0_eq : (box18909_4_gram218_right.bind (run row18909Orientation.signs 17 0x61946493639261929152615292519231639021303210659321939253329190316390)) = box18909_4_gram224_run0 := by decide +kernel

private theorem box18909_4_gram224_run : box18909_4_gram218_right.bind (run row18909Orientation.signs 17 0x61946493639261929152615292519231639021303210659321939253329190316390) = box18909_4_gram224_run0 :=
  box18909_4_gram224_run0_eq

def box18909_4_gram224 : Tree 12 := .close 17 0x61946493639261929152615292519231639021303210659321939253329190316390
private theorem box18909_4_gram224_checked : box18909_4_gram224.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram218_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram224_run (by decide +kernel)

def box18909_4_gram218 : Tree 12 := .split 2 0x92539051 3 9 (-41371205271069) box18909_4_gram219 box18909_4_gram224
private theorem box18909_4_gram218_checked : box18909_4_gram218.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram217_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram218_run box18909_4_gram218_left_eq box18909_4_gram218_right_eq box18909_4_gram219_checked box18909_4_gram224_checked

private def box18909_4_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram217_right.bind (run row18909Orientation.signs 13 0x4351905191747491917474915491917474914371719491747491))).map Grid.toRows)
private def box18909_4_gram225_run0 : Option (Grid 12) := box18909_4_gram225_run0Rows.map Grid.ofRows
private theorem box18909_4_gram225_run0_eq : (box18909_4_gram217_right.bind (run row18909Orientation.signs 13 0x4351905191747491917474915491917474914371719491747491)) = box18909_4_gram225_run0 := by decide +kernel

private theorem box18909_4_gram225_run : box18909_4_gram217_right.bind (run row18909Orientation.signs 13 0x4351905191747491917474915491917474914371719491747491) = box18909_4_gram225_run0 :=
  box18909_4_gram225_run0_eq

private def box18909_4_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram225_run0 0 0 3 9 (-41371205271069) false).map Grid.toRows)
private def box18909_4_gram225_left : Option (Grid 12) := box18909_4_gram225_leftRows.map Grid.ofRows
private theorem box18909_4_gram225_left_eq : splitChild? row18909Orientation.signs box18909_4_gram225_run0 0 0 3 9 (-41371205271069) false = box18909_4_gram225_left := by decide +kernel

private def box18909_4_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram225_run0 0 0 3 9 (-41371205271069) true).map Grid.toRows)
private def box18909_4_gram225_right : Option (Grid 12) := box18909_4_gram225_rightRows.map Grid.ofRows
private theorem box18909_4_gram225_right_eq : splitChild? row18909Orientation.signs box18909_4_gram225_run0 0 0 3 9 (-41371205271069) true = box18909_4_gram225_right := by decide +kernel

private def box18909_4_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram225_left.bind (run row18909Orientation.signs 1 0x6593))).map Grid.toRows)
private def box18909_4_gram226_run0 : Option (Grid 12) := box18909_4_gram226_run0Rows.map Grid.ofRows
private theorem box18909_4_gram226_run0_eq : (box18909_4_gram225_left.bind (run row18909Orientation.signs 1 0x6593)) = box18909_4_gram226_run0 := by decide +kernel

private theorem box18909_4_gram226_run : box18909_4_gram225_left.bind (run row18909Orientation.signs 1 0x6593) = box18909_4_gram226_run0 :=
  box18909_4_gram226_run0_eq

private def box18909_4_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram226_run0 0 0 5 9 (145597879126586) false).map Grid.toRows)
private def box18909_4_gram226_left : Option (Grid 12) := box18909_4_gram226_leftRows.map Grid.ofRows
private theorem box18909_4_gram226_left_eq : splitChild? row18909Orientation.signs box18909_4_gram226_run0 0 0 5 9 (145597879126586) false = box18909_4_gram226_left := by decide +kernel

private def box18909_4_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram226_run0 0 0 5 9 (145597879126586) true).map Grid.toRows)
private def box18909_4_gram226_right : Option (Grid 12) := box18909_4_gram226_rightRows.map Grid.ofRows
private theorem box18909_4_gram226_right_eq : splitChild? row18909Orientation.signs box18909_4_gram226_run0 0 0 5 9 (145597879126586) true = box18909_4_gram226_right := by decide +kernel

private def box18909_4_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram226_left.bind (run row18909Orientation.signs 19 0xa195a971a195a971a195a971a195a971a1956532a971639072906395a1957093925354919051))).map Grid.toRows)
private def box18909_4_gram227_run0 : Option (Grid 12) := box18909_4_gram227_run0Rows.map Grid.ofRows
private theorem box18909_4_gram227_run0_eq : (box18909_4_gram226_left.bind (run row18909Orientation.signs 19 0xa195a971a195a971a195a971a195a971a1956532a971639072906395a1957093925354919051)) = box18909_4_gram227_run0 := by decide +kernel

private theorem box18909_4_gram227_run : box18909_4_gram226_left.bind (run row18909Orientation.signs 19 0xa195a971a195a971a195a971a195a971a1956532a971639072906395a1957093925354919051) = box18909_4_gram227_run0 :=
  box18909_4_gram227_run0_eq

private def box18909_4_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram227_run0 0 0 3 9 (-53104337942648) false).map Grid.toRows)
private def box18909_4_gram227_left : Option (Grid 12) := box18909_4_gram227_leftRows.map Grid.ofRows
private theorem box18909_4_gram227_left_eq : splitChild? row18909Orientation.signs box18909_4_gram227_run0 0 0 3 9 (-53104337942648) false = box18909_4_gram227_left := by decide +kernel

private def box18909_4_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram227_run0 0 0 3 9 (-53104337942648) true).map Grid.toRows)
private def box18909_4_gram227_right : Option (Grid 12) := box18909_4_gram227_rightRows.map Grid.ofRows
private theorem box18909_4_gram227_right_eq : splitChild? row18909Orientation.signs box18909_4_gram227_run0 0 0 3 9 (-53104337942648) true = box18909_4_gram227_right := by decide +kernel

private def box18909_4_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram227_left.bind (run row18909Orientation.signs 32 0x219692a5a975a265759365939263536261526532a6216321639021303210619421946094925361526532a69163916471a2714271639032902130429672a5619476937593a293729364539253615260526532639150314031639032907210a39753976194759370936453925375a143919031))).map Grid.toRows)
private def box18909_4_gram228_run0 : Option (Grid 12) := box18909_4_gram228_run0Rows.map Grid.ofRows
private theorem box18909_4_gram228_run0_eq : (box18909_4_gram227_left.bind (run row18909Orientation.signs 32 0x219692a5a975a265759365939263536261526532a6216321639021303210619421946094925361526532a69163916471a2714271639032902130429672a5619476937593a293729364539253615260526532639150314031639032907210a39753976194759370936453925375a143919031)) = box18909_4_gram228_run0 := by decide +kernel

private def box18909_4_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram228_run0.bind (run row18909Orientation.signs 25 0x219692a5a975a265759365939263536261526532a6216321639021303210619421946094925361526532a69163916471a271))).map Grid.toRows)
private def box18909_4_gram228_run32 : Option (Grid 12) := box18909_4_gram228_run32Rows.map Grid.ofRows
private theorem box18909_4_gram228_run32_eq : (box18909_4_gram228_run0.bind (run row18909Orientation.signs 25 0x219692a5a975a265759365939263536261526532a6216321639021303210619421946094925361526532a69163916471a271)) = box18909_4_gram228_run32 := by decide +kernel

private theorem box18909_4_gram228_run : box18909_4_gram227_left.bind (run row18909Orientation.signs 57 0x219692a5a975a265759365939263536261526532a6216321639021303210619421946094925361526532a69163916471a2714271639032902130429672a5619476937593a293729364539253615260526532639150314031639032907210a39753976194759370936453925375a143919031) = box18909_4_gram228_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x219692a5a975a265759365939263536261526532a6216321639021303210619421946094925361526532a69163916471a2714271639032902130429672a5619476937593a293729364539253615260526532639150314031639032907210a39753976194759370936453925375a143919031 box18909_4_gram228_run0_eq (box18909_4_gram228_run32_eq)

def box18909_4_gram228 : Tree 12 := .close 57 0x219692a5a975a265759365939263536261526532a6216321639021303210619421946094925361526532a69163916471a2714271639032902130429672a5619476937593a293729364539253615260526532639150314031639032907210a39753976194759370936453925375a143919031
private theorem box18909_4_gram228_checked : box18909_4_gram228.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram227_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram228_run (by decide +kernel)

private def box18909_4_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram227_right.bind (run row18909Orientation.signs 32 0x92412130321042962194925364714231213032104296619421947693645392536152653263914231639032902130429661946453925365324391903163903290))).map Grid.toRows)
private def box18909_4_gram229_run0 : Option (Grid 12) := box18909_4_gram229_run0Rows.map Grid.ofRows
private theorem box18909_4_gram229_run0_eq : (box18909_4_gram227_right.bind (run row18909Orientation.signs 32 0x92412130321042962194925364714231213032104296619421947693645392536152653263914231639032902130429661946453925365324391903163903290)) = box18909_4_gram229_run0 := by decide +kernel

private theorem box18909_4_gram229_run : box18909_4_gram227_right.bind (run row18909Orientation.signs 32 0x92412130321042962194925364714231213032104296619421947693645392536152653263914231639032902130429661946453925365324391903163903290) = box18909_4_gram229_run0 :=
  box18909_4_gram229_run0_eq

def box18909_4_gram229 : Tree 12 := .close 32 0x92412130321042962194925364714231213032104296619421947693645392536152653263914231639032902130429661946453925365324391903163903290
private theorem box18909_4_gram229_checked : box18909_4_gram229.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram227_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram229_run (by decide +kernel)

def box18909_4_gram227 : Tree 12 := .split 19 0xa195a971a195a971a195a971a195a971a1956532a971639072906395a1957093925354919051 3 9 (-53104337942648) box18909_4_gram228 box18909_4_gram229
private theorem box18909_4_gram227_checked : box18909_4_gram227.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram226_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram227_run box18909_4_gram227_left_eq box18909_4_gram227_right_eq box18909_4_gram228_checked box18909_4_gram229_checked

private def box18909_4_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram226_right.bind (run row18909Orientation.signs 14 0x75a1a491a971a195a971a195a971a4716395a1959253759154919051))).map Grid.toRows)
private def box18909_4_gram230_run0 : Option (Grid 12) := box18909_4_gram230_run0Rows.map Grid.ofRows
private theorem box18909_4_gram230_run0_eq : (box18909_4_gram226_right.bind (run row18909Orientation.signs 14 0x75a1a491a971a195a971a195a971a4716395a1959253759154919051)) = box18909_4_gram230_run0 := by decide +kernel

private theorem box18909_4_gram230_run : box18909_4_gram226_right.bind (run row18909Orientation.signs 14 0x75a1a491a971a195a971a195a971a4716395a1959253759154919051) = box18909_4_gram230_run0 :=
  box18909_4_gram230_run0_eq

private def box18909_4_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram230_run0 0 0 3 9 (-53104337942648) false).map Grid.toRows)
private def box18909_4_gram230_left : Option (Grid 12) := box18909_4_gram230_leftRows.map Grid.ofRows
private theorem box18909_4_gram230_left_eq : splitChild? row18909Orientation.signs box18909_4_gram230_run0 0 0 3 9 (-53104337942648) false = box18909_4_gram230_left := by decide +kernel

private def box18909_4_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram230_run0 0 0 3 9 (-53104337942648) true).map Grid.toRows)
private def box18909_4_gram230_right : Option (Grid 12) := box18909_4_gram230_rightRows.map Grid.ofRows
private theorem box18909_4_gram230_right_eq : splitChild? row18909Orientation.signs box18909_4_gram230_run0 0 0 3 9 (-53104337942648) true = box18909_4_gram230_right := by decide +kernel

private def box18909_4_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram230_left.bind (run row18909Orientation.signs 22 0x6321329021306310619460946453615260526532639063956052905150314031329053977593925343919031))).map Grid.toRows)
private def box18909_4_gram231_run0 : Option (Grid 12) := box18909_4_gram231_run0Rows.map Grid.ofRows
private theorem box18909_4_gram231_run0_eq : (box18909_4_gram230_left.bind (run row18909Orientation.signs 22 0x6321329021306310619460946453615260526532639063956052905150314031329053977593925343919031)) = box18909_4_gram231_run0 := by decide +kernel

private theorem box18909_4_gram231_run : box18909_4_gram230_left.bind (run row18909Orientation.signs 22 0x6321329021306310619460946453615260526532639063956052905150314031329053977593925343919031) = box18909_4_gram231_run0 :=
  box18909_4_gram231_run0_eq

def box18909_4_gram231 : Tree 12 := .close 22 0x6321329021306310619460946453615260526532639063956052905150314031329053977593925343919031
private theorem box18909_4_gram231_checked : box18909_4_gram231.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram230_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram231_run (by decide +kernel)

private def box18909_4_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram230_right.bind (run row18909Orientation.signs 32 0x82baa2b8b29882b6b2a6b986a26586938293926365326391a62163213290a84098402130619492536152a0526532a6916391a27164519051502163903290213072a56194a293729364539253725321536092615260526532403150216390329021305397759392532153439190313290))).map Grid.toRows)
private def box18909_4_gram232_run0 : Option (Grid 12) := box18909_4_gram232_run0Rows.map Grid.ofRows
private theorem box18909_4_gram232_run0_eq : (box18909_4_gram230_right.bind (run row18909Orientation.signs 32 0x82baa2b8b29882b6b2a6b986a26586938293926365326391a62163213290a84098402130619492536152a0526532a6916391a27164519051502163903290213072a56194a293729364539253725321536092615260526532403150216390329021305397759392532153439190313290)) = box18909_4_gram232_run0 := by decide +kernel

private def box18909_4_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram232_run0.bind (run row18909Orientation.signs 24 0x82baa2b8b29882b6b2a6b986a26586938293926365326391a62163213290a84098402130619492536152a0526532a691))).map Grid.toRows)
private def box18909_4_gram232_run32 : Option (Grid 12) := box18909_4_gram232_run32Rows.map Grid.ofRows
private theorem box18909_4_gram232_run32_eq : (box18909_4_gram232_run0.bind (run row18909Orientation.signs 24 0x82baa2b8b29882b6b2a6b986a26586938293926365326391a62163213290a84098402130619492536152a0526532a691)) = box18909_4_gram232_run32 := by decide +kernel

private theorem box18909_4_gram232_run : box18909_4_gram230_right.bind (run row18909Orientation.signs 56 0x82baa2b8b29882b6b2a6b986a26586938293926365326391a62163213290a84098402130619492536152a0526532a6916391a27164519051502163903290213072a56194a293729364539253725321536092615260526532403150216390329021305397759392532153439190313290) = box18909_4_gram232_run32 :=
  run_from_eq row18909Orientation.signs 32 24 0x82baa2b8b29882b6b2a6b986a26586938293926365326391a62163213290a84098402130619492536152a0526532a6916391a27164519051502163903290213072a56194a293729364539253725321536092615260526532403150216390329021305397759392532153439190313290 box18909_4_gram232_run0_eq (box18909_4_gram232_run32_eq)

def box18909_4_gram232 : Tree 12 := .close 56 0x82baa2b8b29882b6b2a6b986a26586938293926365326391a62163213290a84098402130619492536152a0526532a6916391a27164519051502163903290213072a56194a293729364539253725321536092615260526532403150216390329021305397759392532153439190313290
private theorem box18909_4_gram232_checked : box18909_4_gram232.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram230_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram232_run (by decide +kernel)

def box18909_4_gram230 : Tree 12 := .split 14 0x75a1a491a971a195a971a195a971a4716395a1959253759154919051 3 9 (-53104337942648) box18909_4_gram231 box18909_4_gram232
private theorem box18909_4_gram230_checked : box18909_4_gram230.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram226_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram230_run box18909_4_gram230_left_eq box18909_4_gram230_right_eq box18909_4_gram231_checked box18909_4_gram232_checked

def box18909_4_gram226 : Tree 12 := .split 1 0x6593 5 9 (145597879126586) box18909_4_gram227 box18909_4_gram230
private theorem box18909_4_gram226_checked : box18909_4_gram226.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram225_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram226_run box18909_4_gram226_left_eq box18909_4_gram226_right_eq box18909_4_gram227_checked box18909_4_gram230_checked

private def box18909_4_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram225_right.bind (run row18909Orientation.signs 29 0x42962193925321303210219392532130321021939253213032102193925321303210219392532130321021939253213032102193925343919031))).map Grid.toRows)
private def box18909_4_gram233_run0 : Option (Grid 12) := box18909_4_gram233_run0Rows.map Grid.ofRows
private theorem box18909_4_gram233_run0_eq : (box18909_4_gram225_right.bind (run row18909Orientation.signs 29 0x42962193925321303210219392532130321021939253213032102193925321303210219392532130321021939253213032102193925343919031)) = box18909_4_gram233_run0 := by decide +kernel

private theorem box18909_4_gram233_run : box18909_4_gram225_right.bind (run row18909Orientation.signs 29 0x42962193925321303210219392532130321021939253213032102193925321303210219392532130321021939253213032102193925343919031) = box18909_4_gram233_run0 :=
  box18909_4_gram233_run0_eq

private def box18909_4_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram233_run0 0 0 5 9 (145597879126586) false).map Grid.toRows)
private def box18909_4_gram233_left : Option (Grid 12) := box18909_4_gram233_leftRows.map Grid.ofRows
private theorem box18909_4_gram233_left_eq : splitChild? row18909Orientation.signs box18909_4_gram233_run0 0 0 5 9 (145597879126586) false = box18909_4_gram233_left := by decide +kernel

private def box18909_4_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram233_run0 0 0 5 9 (145597879126586) true).map Grid.toRows)
private def box18909_4_gram233_right : Option (Grid 12) := box18909_4_gram233_rightRows.map Grid.ofRows
private theorem box18909_4_gram233_right_eq : splitChild? row18909Orientation.signs box18909_4_gram233_run0 0 0 5 9 (145597879126586) true = box18909_4_gram233_right := by decide +kernel

private def box18909_4_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram233_left.bind (run row18909Orientation.signs 32 0x94329341924142314321213032104296219464539253653263914231639021303210429661942194925364926052905142315021213032104296219492536492423132902130321042966593219392536492549190514231502121303210))).map Grid.toRows)
private def box18909_4_gram234_run0 : Option (Grid 12) := box18909_4_gram234_run0Rows.map Grid.ofRows
private theorem box18909_4_gram234_run0_eq : (box18909_4_gram233_left.bind (run row18909Orientation.signs 32 0x94329341924142314321213032104296219464539253653263914231639021303210429661942194925364926052905142315021213032104296219492536492423132902130321042966593219392536492549190514231502121303210)) = box18909_4_gram234_run0 := by decide +kernel

private def box18909_4_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram234_run0.bind (run row18909Orientation.signs 15 0x943293419241423143212130321042962194645392536532639142316390))).map Grid.toRows)
private def box18909_4_gram234_run32 : Option (Grid 12) := box18909_4_gram234_run32Rows.map Grid.ofRows
private theorem box18909_4_gram234_run32_eq : (box18909_4_gram234_run0.bind (run row18909Orientation.signs 15 0x943293419241423143212130321042962194645392536532639142316390)) = box18909_4_gram234_run32 := by decide +kernel

private theorem box18909_4_gram234_run : box18909_4_gram233_left.bind (run row18909Orientation.signs 47 0x94329341924142314321213032104296219464539253653263914231639021303210429661942194925364926052905142315021213032104296219492536492423132902130321042966593219392536492549190514231502121303210) = box18909_4_gram234_run32 :=
  run_from_eq row18909Orientation.signs 32 15 0x94329341924142314321213032104296219464539253653263914231639021303210429661942194925364926052905142315021213032104296219492536492423132902130321042966593219392536492549190514231502121303210 box18909_4_gram234_run0_eq (box18909_4_gram234_run32_eq)

def box18909_4_gram234 : Tree 12 := .close 47 0x94329341924142314321213032104296219464539253653263914231639021303210429661942194925364926052905142315021213032104296219492536492423132902130321042966593219392536492549190514231502121303210
private theorem box18909_4_gram234_checked : box18909_4_gram234.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram233_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram234_run (by decide +kernel)

private def box18909_4_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram233_right.bind (run row18909Orientation.signs 32 0x61949163615265326491632163902130321061942193925361526052653263916451905160515021213032106194219392536492615265324231639021303210429663956593219392535491))).map Grid.toRows)
private def box18909_4_gram235_run0 : Option (Grid 12) := box18909_4_gram235_run0Rows.map Grid.ofRows
private theorem box18909_4_gram235_run0_eq : (box18909_4_gram233_right.bind (run row18909Orientation.signs 32 0x61949163615265326491632163902130321061942193925361526052653263916451905160515021213032106194219392536492615265324231639021303210429663956593219392535491)) = box18909_4_gram235_run0 := by decide +kernel

private def box18909_4_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram235_run0.bind (run row18909Orientation.signs 6 0x619491636152653264916321))).map Grid.toRows)
private def box18909_4_gram235_run32 : Option (Grid 12) := box18909_4_gram235_run32Rows.map Grid.ofRows
private theorem box18909_4_gram235_run32_eq : (box18909_4_gram235_run0.bind (run row18909Orientation.signs 6 0x619491636152653264916321)) = box18909_4_gram235_run32 := by decide +kernel

private theorem box18909_4_gram235_run : box18909_4_gram233_right.bind (run row18909Orientation.signs 38 0x61949163615265326491632163902130321061942193925361526052653263916451905160515021213032106194219392536492615265324231639021303210429663956593219392535491) = box18909_4_gram235_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x61949163615265326491632163902130321061942193925361526052653263916451905160515021213032106194219392536492615265324231639021303210429663956593219392535491 box18909_4_gram235_run0_eq (box18909_4_gram235_run32_eq)

def box18909_4_gram235 : Tree 12 := .close 38 0x61949163615265326491632163902130321061942193925361526052653263916451905160515021213032106194219392536492615265324231639021303210429663956593219392535491
private theorem box18909_4_gram235_checked : box18909_4_gram235.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram233_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram235_run (by decide +kernel)

def box18909_4_gram233 : Tree 12 := .split 29 0x42962193925321303210219392532130321021939253213032102193925321303210219392532130321021939253213032102193925343919031 5 9 (145597879126586) box18909_4_gram234 box18909_4_gram235
private theorem box18909_4_gram233_checked : box18909_4_gram233.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram225_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram233_run box18909_4_gram233_left_eq box18909_4_gram233_right_eq box18909_4_gram234_checked box18909_4_gram235_checked

def box18909_4_gram225 : Tree 12 := .split 13 0x4351905191747491917474915491917474914371719491747491 3 9 (-41371205271069) box18909_4_gram226 box18909_4_gram233
private theorem box18909_4_gram225_checked : box18909_4_gram225.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram217_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram225_run box18909_4_gram225_left_eq box18909_4_gram225_right_eq box18909_4_gram226_checked box18909_4_gram233_checked

def box18909_4_gram217 : Tree 12 := .split 0 0x0 1 9 (110226205190196) box18909_4_gram218 box18909_4_gram225
private theorem box18909_4_gram217_checked : box18909_4_gram217.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram216_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram217_run box18909_4_gram217_left_eq box18909_4_gram217_right_eq box18909_4_gram218_checked box18909_4_gram225_checked

private def box18909_4_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram216_right.bind (run row18909Orientation.signs 5 0x61526592953242969253))).map Grid.toRows)
private def box18909_4_gram236_run0 : Option (Grid 12) := box18909_4_gram236_run0Rows.map Grid.ofRows
private theorem box18909_4_gram236_run0_eq : (box18909_4_gram216_right.bind (run row18909Orientation.signs 5 0x61526592953242969253)) = box18909_4_gram236_run0 := by decide +kernel

private theorem box18909_4_gram236_run : box18909_4_gram216_right.bind (run row18909Orientation.signs 5 0x61526592953242969253) = box18909_4_gram236_run0 :=
  box18909_4_gram236_run0_eq

private def box18909_4_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram236_run0 0 0 1 9 (110226205190196) false).map Grid.toRows)
private def box18909_4_gram236_left : Option (Grid 12) := box18909_4_gram236_leftRows.map Grid.ofRows
private theorem box18909_4_gram236_left_eq : splitChild? row18909Orientation.signs box18909_4_gram236_run0 0 0 1 9 (110226205190196) false = box18909_4_gram236_left := by decide +kernel

private def box18909_4_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram236_run0 0 0 1 9 (110226205190196) true).map Grid.toRows)
private def box18909_4_gram236_right : Option (Grid 12) := box18909_4_gram236_rightRows.map Grid.ofRows
private theorem box18909_4_gram236_right_eq : splitChild? row18909Orientation.signs box18909_4_gram236_run0 0 0 1 9 (110226205190196) true = box18909_4_gram236_right := by decide +kernel

private def box18909_4_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram236_left.bind (run row18909Orientation.signs 12 0x312021959532329192519231932121303210219595323291))).map Grid.toRows)
private def box18909_4_gram237_run0 : Option (Grid 12) := box18909_4_gram237_run0Rows.map Grid.ofRows
private theorem box18909_4_gram237_run0_eq : (box18909_4_gram236_left.bind (run row18909Orientation.signs 12 0x312021959532329192519231932121303210219595323291)) = box18909_4_gram237_run0 := by decide +kernel

private theorem box18909_4_gram237_run : box18909_4_gram236_left.bind (run row18909Orientation.signs 12 0x312021959532329192519231932121303210219595323291) = box18909_4_gram237_run0 :=
  box18909_4_gram237_run0_eq

def box18909_4_gram237 : Tree 12 := .close 12 0x312021959532329192519231932121303210219595323291
private theorem box18909_4_gram237_checked : box18909_4_gram237.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram236_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram237_run (by decide +kernel)

private def box18909_4_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram236_right.bind (run row18909Orientation.signs 32 0xb4a0b480a48080baa0b8b062a0526052a491a971a261605140515021a84021303210a497b2a6a19521945062a052a491a971a261a95160514051a6214296a195219492536592506261529532a691a471a261a95160515021213032104296a1956194219491749253659261529532a69174915491a291a9516451213032104296a1956194925361529532a971a951645121303210a1956194219491746492749154914291a971a9514251a1957194917474915491a951))).map Grid.toRows)
private def box18909_4_gram238_run0 : Option (Grid 12) := box18909_4_gram238_run0Rows.map Grid.ofRows
private theorem box18909_4_gram238_run0_eq : (box18909_4_gram236_right.bind (run row18909Orientation.signs 32 0xb4a0b480a48080baa0b8b062a0526052a491a971a261605140515021a84021303210a497b2a6a19521945062a052a491a971a261a95160514051a6214296a195219492536592506261529532a691a471a261a95160515021213032104296a1956194219491749253659261529532a69174915491a291a9516451213032104296a1956194925361529532a971a951645121303210a1956194219491746492749154914291a971a9514251a1957194917474915491a951)) = box18909_4_gram238_run0 := by decide +kernel

private def box18909_4_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram238_run0.bind (run row18909Orientation.signs 32 0xb4a0b480a48080baa0b8b062a0526052a491a971a261605140515021a84021303210a497b2a6a19521945062a052a491a971a261a95160514051a6214296a195219492536592506261529532a691a471a261a95160515021213032104296a1956194219491749253659261529532a69174915491a291))).map Grid.toRows)
private def box18909_4_gram238_run32 : Option (Grid 12) := box18909_4_gram238_run32Rows.map Grid.ofRows
private theorem box18909_4_gram238_run32_eq : (box18909_4_gram238_run0.bind (run row18909Orientation.signs 32 0xb4a0b480a48080baa0b8b062a0526052a491a971a261605140515021a84021303210a497b2a6a19521945062a052a491a971a261a95160514051a6214296a195219492536592506261529532a691a471a261a95160515021213032104296a1956194219491749253659261529532a69174915491a291)) = box18909_4_gram238_run32 := by decide +kernel

private def box18909_4_gram238_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram238_run32.bind (run row18909Orientation.signs 27 0xb4a0b480a48080baa0b8b062a0526052a491a971a261605140515021a84021303210a497b2a6a19521945062a052a491a971a261a951))).map Grid.toRows)
private def box18909_4_gram238_run64 : Option (Grid 12) := box18909_4_gram238_run64Rows.map Grid.ofRows
private theorem box18909_4_gram238_run64_eq : (box18909_4_gram238_run32.bind (run row18909Orientation.signs 27 0xb4a0b480a48080baa0b8b062a0526052a491a971a261605140515021a84021303210a497b2a6a19521945062a052a491a971a261a951)) = box18909_4_gram238_run64 := by decide +kernel

private theorem box18909_4_gram238_run : box18909_4_gram236_right.bind (run row18909Orientation.signs 91 0xb4a0b480a48080baa0b8b062a0526052a491a971a261605140515021a84021303210a497b2a6a19521945062a052a491a971a261a95160514051a6214296a195219492536592506261529532a691a471a261a95160515021213032104296a1956194219491749253659261529532a69174915491a291a9516451213032104296a1956194925361529532a971a951645121303210a1956194219491746492749154914291a971a9514251a1957194917474915491a951) = box18909_4_gram238_run64 :=
  run_from_eq row18909Orientation.signs 32 59 0xb4a0b480a48080baa0b8b062a0526052a491a971a261605140515021a84021303210a497b2a6a19521945062a052a491a971a261a95160514051a6214296a195219492536592506261529532a691a471a261a95160515021213032104296a1956194219491749253659261529532a69174915491a291a9516451213032104296a1956194925361529532a971a951645121303210a1956194219491746492749154914291a971a9514251a1957194917474915491a951 box18909_4_gram238_run0_eq (run_from_eq row18909Orientation.signs 32 27 0xb4a0b480a48080baa0b8b062a0526052a491a971a261605140515021a84021303210a497b2a6a19521945062a052a491a971a261a95160514051a6214296a195219492536592506261529532a691a471a261a95160515021213032104296a1956194219491749253659261529532a69174915491a291 box18909_4_gram238_run32_eq (box18909_4_gram238_run64_eq))

def box18909_4_gram238 : Tree 12 := .close 91 0xb4a0b480a48080baa0b8b062a0526052a491a971a261605140515021a84021303210a497b2a6a19521945062a052a491a971a261a95160514051a6214296a195219492536592506261529532a691a471a261a95160515021213032104296a1956194219491749253659261529532a69174915491a291a9516451213032104296a1956194925361529532a971a951645121303210a1956194219491746492749154914291a971a9514251a1957194917474915491a951
private theorem box18909_4_gram238_checked : box18909_4_gram238.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram236_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram238_run (by decide +kernel)

def box18909_4_gram236 : Tree 12 := .split 5 0x61526592953242969253 1 9 (110226205190196) box18909_4_gram237 box18909_4_gram238
private theorem box18909_4_gram236_checked : box18909_4_gram236.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram216_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram236_run box18909_4_gram236_left_eq box18909_4_gram236_right_eq box18909_4_gram237_checked box18909_4_gram238_checked

def box18909_4_gram216 : Tree 12 := .split 0 0x0 5 9 (162865947568988) box18909_4_gram217 box18909_4_gram236
theorem box18909_4_gram216_checked : box18909_4_gram216.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram200_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram216_run box18909_4_gram216_left_eq box18909_4_gram216_right_eq box18909_4_gram217_checked box18909_4_gram236_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
