module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

/-! # Gram checks for row 18909 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_6_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram246_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_6_gram247_run0 : Option (Grid 12) := box18909_6_gram247_run0Rows.map Grid.ofRows
private theorem box18909_6_gram247_run0_eq : (box18909_6_gram246_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_6_gram247_run0 := by decide +kernel

private theorem box18909_6_gram247_run : box18909_6_gram246_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_6_gram247_run0 :=
  box18909_6_gram247_run0_eq

private def box18909_6_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram247_run0 0 0 1 9 (110619794915045) false).map Grid.toRows)
private def box18909_6_gram247_left : Option (Grid 12) := box18909_6_gram247_leftRows.map Grid.ofRows
private theorem box18909_6_gram247_left_eq : splitChild? row18909Orientation.signs box18909_6_gram247_run0 0 0 1 9 (110619794915045) false = box18909_6_gram247_left := by decide +kernel

private def box18909_6_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram247_run0 0 0 1 9 (110619794915045) true).map Grid.toRows)
private def box18909_6_gram247_right : Option (Grid 12) := box18909_6_gram247_rightRows.map Grid.ofRows
private theorem box18909_6_gram247_right_eq : splitChild? row18909Orientation.signs box18909_6_gram247_run0 0 0 1 9 (110619794915045) true = box18909_6_gram247_right := by decide +kernel

private def box18909_6_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram247_left.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_6_gram248_run0 : Option (Grid 12) := box18909_6_gram248_run0Rows.map Grid.ofRows
private theorem box18909_6_gram248_run0_eq : (box18909_6_gram247_left.bind (run row18909Orientation.signs 1 0x9031)) = box18909_6_gram248_run0 := by decide +kernel

private theorem box18909_6_gram248_run : box18909_6_gram247_left.bind (run row18909Orientation.signs 1 0x9031) = box18909_6_gram248_run0 :=
  box18909_6_gram248_run0_eq

private def box18909_6_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram248_run0 0 0 3 9 (-43352836386112) false).map Grid.toRows)
private def box18909_6_gram248_left : Option (Grid 12) := box18909_6_gram248_leftRows.map Grid.ofRows
private theorem box18909_6_gram248_left_eq : splitChild? row18909Orientation.signs box18909_6_gram248_run0 0 0 3 9 (-43352836386112) false = box18909_6_gram248_left := by decide +kernel

private def box18909_6_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram248_run0 0 0 3 9 (-43352836386112) true).map Grid.toRows)
private def box18909_6_gram248_right : Option (Grid 12) := box18909_6_gram248_rightRows.map Grid.ofRows
private theorem box18909_6_gram248_right_eq : splitChild? row18909Orientation.signs box18909_6_gram248_run0 0 0 3 9 (-43352836386112) true = box18909_6_gram248_right := by decide +kernel

private def box18909_6_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram248_left.bind (run row18909Orientation.signs 12 0xa195a971a195a971a951a195a9716395a195659371939031))).map Grid.toRows)
private def box18909_6_gram249_run0 : Option (Grid 12) := box18909_6_gram249_run0Rows.map Grid.ofRows
private theorem box18909_6_gram249_run0_eq : (box18909_6_gram248_left.bind (run row18909Orientation.signs 12 0xa195a971a195a971a951a195a9716395a195659371939031)) = box18909_6_gram249_run0 := by decide +kernel

private theorem box18909_6_gram249_run : box18909_6_gram248_left.bind (run row18909Orientation.signs 12 0xa195a971a195a971a951a195a9716395a195659371939031) = box18909_6_gram249_run0 :=
  box18909_6_gram249_run0_eq

private def box18909_6_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram249_run0 0 0 5 9 (145930043144316) false).map Grid.toRows)
private def box18909_6_gram249_left : Option (Grid 12) := box18909_6_gram249_leftRows.map Grid.ofRows
private theorem box18909_6_gram249_left_eq : splitChild? row18909Orientation.signs box18909_6_gram249_run0 0 0 5 9 (145930043144316) false = box18909_6_gram249_left := by decide +kernel

private def box18909_6_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram249_run0 0 0 5 9 (145930043144316) true).map Grid.toRows)
private def box18909_6_gram249_right : Option (Grid 12) := box18909_6_gram249_rightRows.map Grid.ofRows
private theorem box18909_6_gram249_right_eq : splitChild? row18909Orientation.signs box18909_6_gram249_run0 0 0 5 9 (145930043144316) true = box18909_6_gram249_right := by decide +kernel

private def box18909_6_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram249_left.bind (run row18909Orientation.signs 24 0x21303210219392536052a9719051502121303210a1952193925321303210219392532130321063954395219392535491))).map Grid.toRows)
private def box18909_6_gram250_run0 : Option (Grid 12) := box18909_6_gram250_run0Rows.map Grid.ofRows
private theorem box18909_6_gram250_run0_eq : (box18909_6_gram249_left.bind (run row18909Orientation.signs 24 0x21303210219392536052a9719051502121303210a1952193925321303210219392532130321063954395219392535491)) = box18909_6_gram250_run0 := by decide +kernel

private theorem box18909_6_gram250_run : box18909_6_gram249_left.bind (run row18909Orientation.signs 24 0x21303210219392536052a9719051502121303210a1952193925321303210219392532130321063954395219392535491) = box18909_6_gram250_run0 :=
  box18909_6_gram250_run0_eq

private def box18909_6_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram250_run0 0 0 1 9 (96192093454421) false).map Grid.toRows)
private def box18909_6_gram250_left : Option (Grid 12) := box18909_6_gram250_leftRows.map Grid.ofRows
private theorem box18909_6_gram250_left_eq : splitChild? row18909Orientation.signs box18909_6_gram250_run0 0 0 1 9 (96192093454421) false = box18909_6_gram250_left := by decide +kernel

private def box18909_6_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram250_run0 0 0 1 9 (96192093454421) true).map Grid.toRows)
private def box18909_6_gram250_right : Option (Grid 12) := box18909_6_gram250_rightRows.map Grid.ofRows
private theorem box18909_6_gram250_right_eq : splitChild? row18909Orientation.signs box18909_6_gram250_run0 0 0 1 9 (96192093454421) true = box18909_6_gram250_right := by decide +kernel

private def box18909_6_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram250_left.bind (run row18909Orientation.signs 23 0x61946192643292516431923142316390213032104296619421936453925361526532539143919231903163903210))).map Grid.toRows)
private def box18909_6_gram251_run0 : Option (Grid 12) := box18909_6_gram251_run0Rows.map Grid.ofRows
private theorem box18909_6_gram251_run0_eq : (box18909_6_gram250_left.bind (run row18909Orientation.signs 23 0x61946192643292516431923142316390213032104296619421936453925361526532539143919231903163903210)) = box18909_6_gram251_run0 := by decide +kernel

private theorem box18909_6_gram251_run : box18909_6_gram250_left.bind (run row18909Orientation.signs 23 0x61946192643292516431923142316390213032104296619421936453925361526532539143919231903163903210) = box18909_6_gram251_run0 :=
  box18909_6_gram251_run0_eq

def box18909_6_gram251 : Tree 12 := .close 23 0x61946192643292516431923142316390213032104296619421936453925361526532539143919231903163903210
private theorem box18909_6_gram251_checked : box18909_6_gram251.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram250_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram251_run (by decide +kernel)

private def box18909_6_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram250_right.bind (run row18909Orientation.signs 32 0x219692a5a26565939263536261526532a6916391a971a9615361a621632121303210a1956194219361526532a6916491639192613290213092a56194219392536152653264a1a691a4916391a291a971a951a45163903290a195619471936453609261526532549143919051903150216390))).map Grid.toRows)
private def box18909_6_gram252_run0 : Option (Grid 12) := box18909_6_gram252_run0Rows.map Grid.ofRows
private theorem box18909_6_gram252_run0_eq : (box18909_6_gram250_right.bind (run row18909Orientation.signs 32 0x219692a5a26565939263536261526532a6916391a971a9615361a621632121303210a1956194219361526532a6916491639192613290213092a56194219392536152653264a1a691a4916391a291a971a951a45163903290a195619471936453609261526532549143919051903150216390)) = box18909_6_gram252_run0 := by decide +kernel

private def box18909_6_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram252_run0.bind (run row18909Orientation.signs 25 0x219692a5a26565939263536261526532a6916391a971a9615361a621632121303210a1956194219361526532a69164916391))).map Grid.toRows)
private def box18909_6_gram252_run32 : Option (Grid 12) := box18909_6_gram252_run32Rows.map Grid.ofRows
private theorem box18909_6_gram252_run32_eq : (box18909_6_gram252_run0.bind (run row18909Orientation.signs 25 0x219692a5a26565939263536261526532a6916391a971a9615361a621632121303210a1956194219361526532a69164916391)) = box18909_6_gram252_run32 := by decide +kernel

private theorem box18909_6_gram252_run : box18909_6_gram250_right.bind (run row18909Orientation.signs 57 0x219692a5a26565939263536261526532a6916391a971a9615361a621632121303210a1956194219361526532a6916491639192613290213092a56194219392536152653264a1a691a4916391a291a971a951a45163903290a195619471936453609261526532549143919051903150216390) = box18909_6_gram252_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x219692a5a26565939263536261526532a6916391a971a9615361a621632121303210a1956194219361526532a6916491639192613290213092a56194219392536152653264a1a691a4916391a291a971a951a45163903290a195619471936453609261526532549143919051903150216390 box18909_6_gram252_run0_eq (box18909_6_gram252_run32_eq)

def box18909_6_gram252 : Tree 12 := .close 57 0x219692a5a26565939263536261526532a6916391a971a9615361a621632121303210a1956194219361526532a6916491639192613290213092a56194219392536152653264a1a691a4916391a291a971a951a45163903290a195619471936453609261526532549143919051903150216390
private theorem box18909_6_gram252_checked : box18909_6_gram252.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram250_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram252_run (by decide +kernel)

def box18909_6_gram250 : Tree 12 := .split 24 0x21303210219392536052a9719051502121303210a1952193925321303210219392532130321063954395219392535491 1 9 (96192093454421) box18909_6_gram251 box18909_6_gram252
private theorem box18909_6_gram250_checked : box18909_6_gram250.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram249_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram250_run box18909_6_gram250_left_eq box18909_6_gram250_right_eq box18909_6_gram251_checked box18909_6_gram252_checked

private def box18909_6_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram249_right.bind (run row18909Orientation.signs 32 0x6152653263916321213032106194219392636152653263916451632163902130321061942193925361526052653264a1a691a491a971a951a4515021213032106395a1956195659321939253615265325491a971a9516390))).map Grid.toRows)
private def box18909_6_gram253_run0 : Option (Grid 12) := box18909_6_gram253_run0Rows.map Grid.ofRows
private theorem box18909_6_gram253_run0_eq : (box18909_6_gram249_right.bind (run row18909Orientation.signs 32 0x6152653263916321213032106194219392636152653263916451632163902130321061942193925361526052653264a1a691a491a971a951a4515021213032106395a1956195659321939253615265325491a971a9516390)) = box18909_6_gram253_run0 := by decide +kernel

private def box18909_6_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram253_run0.bind (run row18909Orientation.signs 12 0x615265326391632121303210619421939263615265326391))).map Grid.toRows)
private def box18909_6_gram253_run32 : Option (Grid 12) := box18909_6_gram253_run32Rows.map Grid.ofRows
private theorem box18909_6_gram253_run32_eq : (box18909_6_gram253_run0.bind (run row18909Orientation.signs 12 0x615265326391632121303210619421939263615265326391)) = box18909_6_gram253_run32 := by decide +kernel

private theorem box18909_6_gram253_run : box18909_6_gram249_right.bind (run row18909Orientation.signs 44 0x6152653263916321213032106194219392636152653263916451632163902130321061942193925361526052653264a1a691a491a971a951a4515021213032106395a1956195659321939253615265325491a971a9516390) = box18909_6_gram253_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0x6152653263916321213032106194219392636152653263916451632163902130321061942193925361526052653264a1a691a491a971a951a4515021213032106395a1956195659321939253615265325491a971a9516390 box18909_6_gram253_run0_eq (box18909_6_gram253_run32_eq)

def box18909_6_gram253 : Tree 12 := .close 44 0x6152653263916321213032106194219392636152653263916451632163902130321061942193925361526052653264a1a691a491a971a951a4515021213032106395a1956195659321939253615265325491a971a9516390
private theorem box18909_6_gram253_checked : box18909_6_gram253.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram249_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram253_run (by decide +kernel)

def box18909_6_gram249 : Tree 12 := .split 12 0xa195a971a195a971a951a195a9716395a195659371939031 5 9 (145930043144316) box18909_6_gram250 box18909_6_gram253
private theorem box18909_6_gram249_checked : box18909_6_gram249.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram248_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram249_run box18909_6_gram249_left_eq box18909_6_gram249_right_eq box18909_6_gram250_checked box18909_6_gram253_checked

private def box18909_6_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram248_right.bind (run row18909Orientation.signs 18 0x619464936392439261926152913292519231423163902130321065932193925390316390))).map Grid.toRows)
private def box18909_6_gram254_run0 : Option (Grid 12) := box18909_6_gram254_run0Rows.map Grid.ofRows
private theorem box18909_6_gram254_run0_eq : (box18909_6_gram248_right.bind (run row18909Orientation.signs 18 0x619464936392439261926152913292519231423163902130321065932193925390316390)) = box18909_6_gram254_run0 := by decide +kernel

private theorem box18909_6_gram254_run : box18909_6_gram248_right.bind (run row18909Orientation.signs 18 0x619464936392439261926152913292519231423163902130321065932193925390316390) = box18909_6_gram254_run0 :=
  box18909_6_gram254_run0_eq

def box18909_6_gram254 : Tree 12 := .close 18 0x619464936392439261926152913292519231423163902130321065932193925390316390
private theorem box18909_6_gram254_checked : box18909_6_gram254.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram248_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram254_run (by decide +kernel)

def box18909_6_gram248 : Tree 12 := .split 1 0x9031 3 9 (-43352836386112) box18909_6_gram249 box18909_6_gram254
private theorem box18909_6_gram248_checked : box18909_6_gram248.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram247_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram248_run box18909_6_gram248_left_eq box18909_6_gram248_right_eq box18909_6_gram249_checked box18909_6_gram254_checked

private def box18909_6_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram247_right.bind (run row18909Orientation.signs 11 0x91747491917474914351917474915491437198417194))).map Grid.toRows)
private def box18909_6_gram255_run0 : Option (Grid 12) := box18909_6_gram255_run0Rows.map Grid.ofRows
private theorem box18909_6_gram255_run0_eq : (box18909_6_gram247_right.bind (run row18909Orientation.signs 11 0x91747491917474914351917474915491437198417194)) = box18909_6_gram255_run0 := by decide +kernel

private theorem box18909_6_gram255_run : box18909_6_gram247_right.bind (run row18909Orientation.signs 11 0x91747491917474914351917474915491437198417194) = box18909_6_gram255_run0 :=
  box18909_6_gram255_run0_eq

private def box18909_6_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram255_run0 0 0 3 9 (-43352836386112) false).map Grid.toRows)
private def box18909_6_gram255_left : Option (Grid 12) := box18909_6_gram255_leftRows.map Grid.ofRows
private theorem box18909_6_gram255_left_eq : splitChild? row18909Orientation.signs box18909_6_gram255_run0 0 0 3 9 (-43352836386112) false = box18909_6_gram255_left := by decide +kernel

private def box18909_6_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram255_run0 0 0 3 9 (-43352836386112) true).map Grid.toRows)
private def box18909_6_gram255_right : Option (Grid 12) := box18909_6_gram255_rightRows.map Grid.ofRows
private theorem box18909_6_gram255_right_eq : splitChild? row18909Orientation.signs box18909_6_gram255_run0 0 0 3 9 (-43352836386112) true = box18909_6_gram255_right := by decide +kernel

private def box18909_6_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram255_left.bind (run row18909Orientation.signs 15 0xa093a395a971a195a971a195a971a195a397a097659370939253a9719031))).map Grid.toRows)
private def box18909_6_gram256_run0 : Option (Grid 12) := box18909_6_gram256_run0Rows.map Grid.ofRows
private theorem box18909_6_gram256_run0_eq : (box18909_6_gram255_left.bind (run row18909Orientation.signs 15 0xa093a395a971a195a971a195a971a195a397a097659370939253a9719031)) = box18909_6_gram256_run0 := by decide +kernel

private theorem box18909_6_gram256_run : box18909_6_gram255_left.bind (run row18909Orientation.signs 15 0xa093a395a971a195a971a195a971a195a397a097659370939253a9719031) = box18909_6_gram256_run0 :=
  box18909_6_gram256_run0_eq

private def box18909_6_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram256_run0 0 0 5 9 (145930043144316) false).map Grid.toRows)
private def box18909_6_gram256_left : Option (Grid 12) := box18909_6_gram256_leftRows.map Grid.ofRows
private theorem box18909_6_gram256_left_eq : splitChild? row18909Orientation.signs box18909_6_gram256_run0 0 0 5 9 (145930043144316) false = box18909_6_gram256_left := by decide +kernel

private def box18909_6_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram256_run0 0 0 5 9 (145930043144316) true).map Grid.toRows)
private def box18909_6_gram256_right : Option (Grid 12) := box18909_6_gram256_rightRows.map Grid.ofRows
private theorem box18909_6_gram256_right_eq : splitChild? row18909Orientation.signs box18909_6_gram256_run0 0 0 5 9 (145930043144316) true = box18909_6_gram256_right := by decide +kernel

private def box18909_6_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram256_left.bind (run row18909Orientation.signs 15 0xa195a971a195a971a195a971653263907290a49563954395a19554919051))).map Grid.toRows)
private def box18909_6_gram257_run0 : Option (Grid 12) := box18909_6_gram257_run0Rows.map Grid.ofRows
private theorem box18909_6_gram257_run0_eq : (box18909_6_gram256_left.bind (run row18909Orientation.signs 15 0xa195a971a195a971a195a971653263907290a49563954395a19554919051)) = box18909_6_gram257_run0 := by decide +kernel

private theorem box18909_6_gram257_run : box18909_6_gram256_left.bind (run row18909Orientation.signs 15 0xa195a971a195a971a195a971653263907290a49563954395a19554919051) = box18909_6_gram257_run0 :=
  box18909_6_gram257_run0_eq

private def box18909_6_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram257_run0 0 0 3 9 (-54997200536179) false).map Grid.toRows)
private def box18909_6_gram257_left : Option (Grid 12) := box18909_6_gram257_leftRows.map Grid.ofRows
private theorem box18909_6_gram257_left_eq : splitChild? row18909Orientation.signs box18909_6_gram257_run0 0 0 3 9 (-54997200536179) false = box18909_6_gram257_left := by decide +kernel

private def box18909_6_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram257_run0 0 0 3 9 (-54997200536179) true).map Grid.toRows)
private def box18909_6_gram257_right : Option (Grid 12) := box18909_6_gram257_rightRows.map Grid.ofRows
private theorem box18909_6_gram257_right_eq : splitChild? row18909Orientation.signs box18909_6_gram257_run0 0 0 3 9 (-54997200536179) true = box18909_6_gram257_right := by decide +kernel

private def box18909_6_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram257_left.bind (run row18909Orientation.signs 32 0xb0848093b0629051b4a0a480b2a6b0a6b0625062a05260a1a271a621b2656194729392639253215350626152a052653264916391a671a271605176216390a84021306194653260a1a6916391647163903290984072a561947693759372936093645392536152a052605265327691a4916391a971a271a07150314031639032907210539772a5a19561947593a29370936453925375a14391a9719031))).map Grid.toRows)
private def box18909_6_gram258_run0 : Option (Grid 12) := box18909_6_gram258_run0Rows.map Grid.ofRows
private theorem box18909_6_gram258_run0_eq : (box18909_6_gram257_left.bind (run row18909Orientation.signs 32 0xb0848093b0629051b4a0a480b2a6b0a6b0625062a05260a1a271a621b2656194729392639253215350626152a052653264916391a671a271605176216390a84021306194653260a1a6916391647163903290984072a561947693759372936093645392536152a052605265327691a4916391a971a271a07150314031639032907210539772a5a19561947593a29370936453925375a14391a9719031)) = box18909_6_gram258_run0 := by decide +kernel

private def box18909_6_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram258_run0.bind (run row18909Orientation.signs 32 0xb0848093b0629051b4a0a480b2a6b0a6b0625062a05260a1a271a621b2656194729392639253215350626152a052653264916391a671a271605176216390a84021306194653260a1a6916391647163903290984072a5619476937593))).map Grid.toRows)
private def box18909_6_gram258_run32 : Option (Grid 12) := box18909_6_gram258_run32Rows.map Grid.ofRows
private theorem box18909_6_gram258_run32_eq : (box18909_6_gram258_run0.bind (run row18909Orientation.signs 32 0xb0848093b0629051b4a0a480b2a6b0a6b0625062a05260a1a271a621b2656194729392639253215350626152a052653264916391a671a271605176216390a84021306194653260a1a6916391647163903290984072a5619476937593)) = box18909_6_gram258_run32 := by decide +kernel

private def box18909_6_gram258_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram258_run32.bind (run row18909Orientation.signs 14 0xb0848093b0629051b4a0a480b2a6b0a6b0625062a05260a1a271a621))).map Grid.toRows)
private def box18909_6_gram258_run64 : Option (Grid 12) := box18909_6_gram258_run64Rows.map Grid.ofRows
private theorem box18909_6_gram258_run64_eq : (box18909_6_gram258_run32.bind (run row18909Orientation.signs 14 0xb0848093b0629051b4a0a480b2a6b0a6b0625062a05260a1a271a621)) = box18909_6_gram258_run64 := by decide +kernel

private theorem box18909_6_gram258_run : box18909_6_gram257_left.bind (run row18909Orientation.signs 78 0xb0848093b0629051b4a0a480b2a6b0a6b0625062a05260a1a271a621b2656194729392639253215350626152a052653264916391a671a271605176216390a84021306194653260a1a6916391647163903290984072a561947693759372936093645392536152a052605265327691a4916391a971a271a07150314031639032907210539772a5a19561947593a29370936453925375a14391a9719031) = box18909_6_gram258_run64 :=
  run_from_eq row18909Orientation.signs 32 46 0xb0848093b0629051b4a0a480b2a6b0a6b0625062a05260a1a271a621b2656194729392639253215350626152a052653264916391a671a271605176216390a84021306194653260a1a6916391647163903290984072a561947693759372936093645392536152a052605265327691a4916391a971a271a07150314031639032907210539772a5a19561947593a29370936453925375a14391a9719031 box18909_6_gram258_run0_eq (run_from_eq row18909Orientation.signs 32 14 0xb0848093b0629051b4a0a480b2a6b0a6b0625062a05260a1a271a621b2656194729392639253215350626152a052653264916391a671a271605176216390a84021306194653260a1a6916391647163903290984072a5619476937593 box18909_6_gram258_run32_eq (box18909_6_gram258_run64_eq))

def box18909_6_gram258 : Tree 12 := .close 78 0xb0848093b0629051b4a0a480b2a6b0a6b0625062a05260a1a271a621b2656194729392639253215350626152a052653264916391a671a271605176216390a84021306194653260a1a6916391647163903290984072a561947693759372936093645392536152a052605265327691a4916391a971a271a07150314031639032907210539772a5a19561947593a29370936453925375a14391a9719031
private theorem box18909_6_gram258_checked : box18909_6_gram258.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram257_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram258_run (by decide +kernel)

private def box18909_6_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram257_right.bind (run row18909Orientation.signs 32 0x3210329621969263925353626152653263216390213032106194219460526391647142315021213042966194645392536152653276a16391639032902130619464539253615265324391903163903290))).map Grid.toRows)
private def box18909_6_gram259_run0 : Option (Grid 12) := box18909_6_gram259_run0Rows.map Grid.ofRows
private theorem box18909_6_gram259_run0_eq : (box18909_6_gram257_right.bind (run row18909Orientation.signs 32 0x3210329621969263925353626152653263216390213032106194219460526391647142315021213042966194645392536152653276a16391639032902130619464539253615265324391903163903290)) = box18909_6_gram259_run0 := by decide +kernel

private def box18909_6_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram259_run0.bind (run row18909Orientation.signs 8 0x32103296219692639253536261526532))).map Grid.toRows)
private def box18909_6_gram259_run32 : Option (Grid 12) := box18909_6_gram259_run32Rows.map Grid.ofRows
private theorem box18909_6_gram259_run32_eq : (box18909_6_gram259_run0.bind (run row18909Orientation.signs 8 0x32103296219692639253536261526532)) = box18909_6_gram259_run32 := by decide +kernel

private theorem box18909_6_gram259_run : box18909_6_gram257_right.bind (run row18909Orientation.signs 40 0x3210329621969263925353626152653263216390213032106194219460526391647142315021213042966194645392536152653276a16391639032902130619464539253615265324391903163903290) = box18909_6_gram259_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x3210329621969263925353626152653263216390213032106194219460526391647142315021213042966194645392536152653276a16391639032902130619464539253615265324391903163903290 box18909_6_gram259_run0_eq (box18909_6_gram259_run32_eq)

def box18909_6_gram259 : Tree 12 := .close 40 0x3210329621969263925353626152653263216390213032106194219460526391647142315021213042966194645392536152653276a16391639032902130619464539253615265324391903163903290
private theorem box18909_6_gram259_checked : box18909_6_gram259.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram257_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram259_run (by decide +kernel)

def box18909_6_gram257 : Tree 12 := .split 15 0xa195a971a195a971a195a971653263907290a49563954395a19554919051 3 9 (-54997200536179) box18909_6_gram258 box18909_6_gram259
private theorem box18909_6_gram257_checked : box18909_6_gram257.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram256_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram257_run box18909_6_gram257_left_eq box18909_6_gram257_right_eq box18909_6_gram258_checked box18909_6_gram259_checked

private def box18909_6_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram256_right.bind (run row18909Orientation.signs 22 0xa95175a1a4917291a971a39792a5a195a971a951a195a971a471a951a25172516395a1957593759154919051))).map Grid.toRows)
private def box18909_6_gram260_run0 : Option (Grid 12) := box18909_6_gram260_run0Rows.map Grid.ofRows
private theorem box18909_6_gram260_run0_eq : (box18909_6_gram256_right.bind (run row18909Orientation.signs 22 0xa95175a1a4917291a971a39792a5a195a971a951a195a971a471a951a25172516395a1957593759154919051)) = box18909_6_gram260_run0 := by decide +kernel

private theorem box18909_6_gram260_run : box18909_6_gram256_right.bind (run row18909Orientation.signs 22 0xa95175a1a4917291a971a39792a5a195a971a951a195a971a471a951a25172516395a1957593759154919051) = box18909_6_gram260_run0 :=
  box18909_6_gram260_run0_eq

private def box18909_6_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram260_run0 0 0 3 9 (-54997200536179) false).map Grid.toRows)
private def box18909_6_gram260_left : Option (Grid 12) := box18909_6_gram260_leftRows.map Grid.ofRows
private theorem box18909_6_gram260_left_eq : splitChild? row18909Orientation.signs box18909_6_gram260_run0 0 0 3 9 (-54997200536179) false = box18909_6_gram260_left := by decide +kernel

private def box18909_6_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram260_run0 0 0 3 9 (-54997200536179) true).map Grid.toRows)
private def box18909_6_gram260_right : Option (Grid 12) := box18909_6_gram260_rightRows.map Grid.ofRows
private theorem box18909_6_gram260_right_eq : splitChild? row18909Orientation.signs box18909_6_gram260_run0 0 0 3 9 (-54997200536179) true = box18909_6_gram260_right := by decide +kernel

private def box18909_6_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram260_left.bind (run row18909Orientation.signs 17 0x50616051619464536152605265326390639560529051503132905397759343919031))).map Grid.toRows)
private def box18909_6_gram261_run0 : Option (Grid 12) := box18909_6_gram261_run0Rows.map Grid.ofRows
private theorem box18909_6_gram261_run0_eq : (box18909_6_gram260_left.bind (run row18909Orientation.signs 17 0x50616051619464536152605265326390639560529051503132905397759343919031)) = box18909_6_gram261_run0 := by decide +kernel

private theorem box18909_6_gram261_run : box18909_6_gram260_left.bind (run row18909Orientation.signs 17 0x50616051619464536152605265326390639560529051503132905397759343919031) = box18909_6_gram261_run0 :=
  box18909_6_gram261_run0_eq

def box18909_6_gram261 : Tree 12 := .close 17 0x50616051619464536152605265326390639560529051503132905397759343919031
private theorem box18909_6_gram261_checked : box18909_6_gram261.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram260_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram261_run (by decide +kernel)

private def box18909_6_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram260_right.bind (run row18909Orientation.signs 32 0xb0848093b4838092b362b06260526391905160515021b4a03290a48098402130b3a8b29882b6b9a6b2a6b0a6869382938093926321535362b0625062a3526152a0526052653260a1a271a0719051a6216321502163903290a84098402130b26561946094729380937093925321536152a0526052653272a1a6916391a271645190515021639032909840213072a5619475937293645392532153615260526532a0714031502163903290213053977593a2937093925321536092439190313290))).map Grid.toRows)
private def box18909_6_gram262_run0 : Option (Grid 12) := box18909_6_gram262_run0Rows.map Grid.ofRows
private theorem box18909_6_gram262_run0_eq : (box18909_6_gram260_right.bind (run row18909Orientation.signs 32 0xb0848093b4838092b362b06260526391905160515021b4a03290a48098402130b3a8b29882b6b9a6b2a6b0a6869382938093926321535362b0625062a3526152a0526052653260a1a271a0719051a6216321502163903290a84098402130b26561946094729380937093925321536152a0526052653272a1a6916391a271645190515021639032909840213072a5619475937293645392532153615260526532a0714031502163903290213053977593a2937093925321536092439190313290)) = box18909_6_gram262_run0 := by decide +kernel

private def box18909_6_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram262_run0.bind (run row18909Orientation.signs 32 0xb0848093b4838092b362b06260526391905160515021b4a03290a48098402130b3a8b29882b6b9a6b2a6b0a6869382938093926321535362b0625062a3526152a0526052653260a1a271a0719051a6216321502163903290a84098402130b26561946094729380937093925321536152a0526052653272a1a6916391a2716451))).map Grid.toRows)
private def box18909_6_gram262_run32 : Option (Grid 12) := box18909_6_gram262_run32Rows.map Grid.ofRows
private theorem box18909_6_gram262_run32_eq : (box18909_6_gram262_run0.bind (run row18909Orientation.signs 32 0xb0848093b4838092b362b06260526391905160515021b4a03290a48098402130b3a8b29882b6b9a6b2a6b0a6869382938093926321535362b0625062a3526152a0526052653260a1a271a0719051a6216321502163903290a84098402130b26561946094729380937093925321536152a0526052653272a1a6916391a2716451)) = box18909_6_gram262_run32 := by decide +kernel

private def box18909_6_gram262_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram262_run32.bind (run row18909Orientation.signs 32 0xb0848093b4838092b362b06260526391905160515021b4a03290a48098402130b3a8b29882b6b9a6b2a6b0a6869382938093926321535362b0625062a3526152))).map Grid.toRows)
private def box18909_6_gram262_run64 : Option (Grid 12) := box18909_6_gram262_run64Rows.map Grid.ofRows
private theorem box18909_6_gram262_run64_eq : (box18909_6_gram262_run32.bind (run row18909Orientation.signs 32 0xb0848093b4838092b362b06260526391905160515021b4a03290a48098402130b3a8b29882b6b9a6b2a6b0a6869382938093926321535362b0625062a3526152)) = box18909_6_gram262_run64 := by decide +kernel

private theorem box18909_6_gram262_run : box18909_6_gram260_right.bind (run row18909Orientation.signs 96 0xb0848093b4838092b362b06260526391905160515021b4a03290a48098402130b3a8b29882b6b9a6b2a6b0a6869382938093926321535362b0625062a3526152a0526052653260a1a271a0719051a6216321502163903290a84098402130b26561946094729380937093925321536152a0526052653272a1a6916391a271645190515021639032909840213072a5619475937293645392532153615260526532a0714031502163903290213053977593a2937093925321536092439190313290) = box18909_6_gram262_run64 :=
  run_from_eq row18909Orientation.signs 32 64 0xb0848093b4838092b362b06260526391905160515021b4a03290a48098402130b3a8b29882b6b9a6b2a6b0a6869382938093926321535362b0625062a3526152a0526052653260a1a271a0719051a6216321502163903290a84098402130b26561946094729380937093925321536152a0526052653272a1a6916391a271645190515021639032909840213072a5619475937293645392532153615260526532a0714031502163903290213053977593a2937093925321536092439190313290 box18909_6_gram262_run0_eq (run_from_eq row18909Orientation.signs 32 32 0xb0848093b4838092b362b06260526391905160515021b4a03290a48098402130b3a8b29882b6b9a6b2a6b0a6869382938093926321535362b0625062a3526152a0526052653260a1a271a0719051a6216321502163903290a84098402130b26561946094729380937093925321536152a0526052653272a1a6916391a2716451 box18909_6_gram262_run32_eq (box18909_6_gram262_run64_eq))

def box18909_6_gram262 : Tree 12 := .close 96 0xb0848093b4838092b362b06260526391905160515021b4a03290a48098402130b3a8b29882b6b9a6b2a6b0a6869382938093926321535362b0625062a3526152a0526052653260a1a271a0719051a6216321502163903290a84098402130b26561946094729380937093925321536152a0526052653272a1a6916391a271645190515021639032909840213072a5619475937293645392532153615260526532a0714031502163903290213053977593a2937093925321536092439190313290
private theorem box18909_6_gram262_checked : box18909_6_gram262.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram260_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram262_run (by decide +kernel)

def box18909_6_gram260 : Tree 12 := .split 22 0xa95175a1a4917291a971a39792a5a195a971a951a195a971a471a951a25172516395a1957593759154919051 3 9 (-54997200536179) box18909_6_gram261 box18909_6_gram262
private theorem box18909_6_gram260_checked : box18909_6_gram260.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram256_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram260_run box18909_6_gram260_left_eq box18909_6_gram260_right_eq box18909_6_gram261_checked box18909_6_gram262_checked

def box18909_6_gram256 : Tree 12 := .split 15 0xa093a395a971a195a971a195a971a195a397a097659370939253a9719031 5 9 (145930043144316) box18909_6_gram257 box18909_6_gram260
private theorem box18909_6_gram256_checked : box18909_6_gram256.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram255_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram256_run box18909_6_gram256_left_eq box18909_6_gram256_right_eq box18909_6_gram257_checked box18909_6_gram260_checked

private def box18909_6_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram255_right.bind (run row18909Orientation.signs 24 0x92532153905150213290213042969051502132902130925332909051502121303290a97190514031a195925343919031))).map Grid.toRows)
private def box18909_6_gram263_run0 : Option (Grid 12) := box18909_6_gram263_run0Rows.map Grid.ofRows
private theorem box18909_6_gram263_run0_eq : (box18909_6_gram255_right.bind (run row18909Orientation.signs 24 0x92532153905150213290213042969051502132902130925332909051502121303290a97190514031a195925343919031)) = box18909_6_gram263_run0 := by decide +kernel

private theorem box18909_6_gram263_run : box18909_6_gram255_right.bind (run row18909Orientation.signs 24 0x92532153905150213290213042969051502132902130925332909051502121303290a97190514031a195925343919031) = box18909_6_gram263_run0 :=
  box18909_6_gram263_run0_eq

private def box18909_6_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram263_run0 0 0 5 9 (145930043144316) false).map Grid.toRows)
private def box18909_6_gram263_left : Option (Grid 12) := box18909_6_gram263_leftRows.map Grid.ofRows
private theorem box18909_6_gram263_left_eq : splitChild? row18909Orientation.signs box18909_6_gram263_run0 0 0 5 9 (145930043144316) false = box18909_6_gram263_left := by decide +kernel

private def box18909_6_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram263_run0 0 0 5 9 (145930043144316) true).map Grid.toRows)
private def box18909_6_gram263_right : Option (Grid 12) := box18909_6_gram263_rightRows.map Grid.ofRows
private theorem box18909_6_gram263_right_eq : splitChild? row18909Orientation.signs box18909_6_gram263_run0 0 0 5 9 (145930043144316) true = box18909_6_gram263_right := by decide +kernel

private def box18909_6_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram263_left.bind (run row18909Orientation.signs 32 0x9342924142314321213032104296219492536471423121303210429661942194645392536152653276a1769163916390213032104296a19561942194925364926152605265326391a9719051423150216390213032104296a195619421946593925364926052a971905142315021329021304296a19592536492a971905142315021329021304296a19592536492549190514231502132902130))).map Grid.toRows)
private def box18909_6_gram264_run0 : Option (Grid 12) := box18909_6_gram264_run0Rows.map Grid.ofRows
private theorem box18909_6_gram264_run0_eq : (box18909_6_gram263_left.bind (run row18909Orientation.signs 32 0x9342924142314321213032104296219492536471423121303210429661942194645392536152653276a1769163916390213032104296a19561942194925364926152605265326391a9719051423150216390213032104296a195619421946593925364926052a971905142315021329021304296a19592536492a971905142315021329021304296a19592536492549190514231502132902130)) = box18909_6_gram264_run0 := by decide +kernel

private def box18909_6_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram264_run0.bind (run row18909Orientation.signs 32 0x9342924142314321213032104296219492536471423121303210429661942194645392536152653276a1769163916390213032104296a19561942194925364926152605265326391a9719051423150216390213032104296a195))).map Grid.toRows)
private def box18909_6_gram264_run32 : Option (Grid 12) := box18909_6_gram264_run32Rows.map Grid.ofRows
private theorem box18909_6_gram264_run32_eq : (box18909_6_gram264_run0.bind (run row18909Orientation.signs 32 0x9342924142314321213032104296219492536471423121303210429661942194645392536152653276a1769163916390213032104296a19561942194925364926152605265326391a9719051423150216390213032104296a195)) = box18909_6_gram264_run32 := by decide +kernel

private def box18909_6_gram264_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram264_run32.bind (run row18909Orientation.signs 13 0x9342924142314321213032104296219492536471423121303210))).map Grid.toRows)
private def box18909_6_gram264_run64 : Option (Grid 12) := box18909_6_gram264_run64Rows.map Grid.ofRows
private theorem box18909_6_gram264_run64_eq : (box18909_6_gram264_run32.bind (run row18909Orientation.signs 13 0x9342924142314321213032104296219492536471423121303210)) = box18909_6_gram264_run64 := by decide +kernel

private theorem box18909_6_gram264_run : box18909_6_gram263_left.bind (run row18909Orientation.signs 77 0x9342924142314321213032104296219492536471423121303210429661942194645392536152653276a1769163916390213032104296a19561942194925364926152605265326391a9719051423150216390213032104296a195619421946593925364926052a971905142315021329021304296a19592536492a971905142315021329021304296a19592536492549190514231502132902130) = box18909_6_gram264_run64 :=
  run_from_eq row18909Orientation.signs 32 45 0x9342924142314321213032104296219492536471423121303210429661942194645392536152653276a1769163916390213032104296a19561942194925364926152605265326391a9719051423150216390213032104296a195619421946593925364926052a971905142315021329021304296a19592536492a971905142315021329021304296a19592536492549190514231502132902130 box18909_6_gram264_run0_eq (run_from_eq row18909Orientation.signs 32 13 0x9342924142314321213032104296219492536471423121303210429661942194645392536152653276a1769163916390213032104296a19561942194925364926152605265326391a9719051423150216390213032104296a195 box18909_6_gram264_run32_eq (box18909_6_gram264_run64_eq))

def box18909_6_gram264 : Tree 12 := .close 77 0x9342924142314321213032104296219492536471423121303210429661942194645392536152653276a1769163916390213032104296a19561942194925364926152605265326391a9719051423150216390213032104296a195619421946593925364926052a971905142315021329021304296a19592536492a971905142315021329021304296a19592536492549190514231502132902130
private theorem box18909_6_gram264_checked : box18909_6_gram264.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram263_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram264_run (by decide +kernel)

private def box18909_6_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram263_right.bind (run row18909Orientation.signs 32 0x82baa2b8b29882b6b986b265869382939263b562653263216390a84098403210619460942193809392536152a05260526532a4916391a291a9719051643150216390984021303210a1956194219392536492615260526532a971a4719051423150216390213032106395a19521939253))).map Grid.toRows)
private def box18909_6_gram265_run0 : Option (Grid 12) := box18909_6_gram265_run0Rows.map Grid.ofRows
private theorem box18909_6_gram265_run0_eq : (box18909_6_gram263_right.bind (run row18909Orientation.signs 32 0x82baa2b8b29882b6b986b265869382939263b562653263216390a84098403210619460942193809392536152a05260526532a4916391a291a9719051643150216390984021303210a1956194219392536492615260526532a971a4719051423150216390213032106395a19521939253)) = box18909_6_gram265_run0 := by decide +kernel

private def box18909_6_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram265_run0.bind (run row18909Orientation.signs 24 0x82baa2b8b29882b6b986b265869382939263b562653263216390a84098403210619460942193809392536152a0526052))).map Grid.toRows)
private def box18909_6_gram265_run32 : Option (Grid 12) := box18909_6_gram265_run32Rows.map Grid.ofRows
private theorem box18909_6_gram265_run32_eq : (box18909_6_gram265_run0.bind (run row18909Orientation.signs 24 0x82baa2b8b29882b6b986b265869382939263b562653263216390a84098403210619460942193809392536152a0526052)) = box18909_6_gram265_run32 := by decide +kernel

private theorem box18909_6_gram265_run : box18909_6_gram263_right.bind (run row18909Orientation.signs 56 0x82baa2b8b29882b6b986b265869382939263b562653263216390a84098403210619460942193809392536152a05260526532a4916391a291a9719051643150216390984021303210a1956194219392536492615260526532a971a4719051423150216390213032106395a19521939253) = box18909_6_gram265_run32 :=
  run_from_eq row18909Orientation.signs 32 24 0x82baa2b8b29882b6b986b265869382939263b562653263216390a84098403210619460942193809392536152a05260526532a4916391a291a9719051643150216390984021303210a1956194219392536492615260526532a971a4719051423150216390213032106395a19521939253 box18909_6_gram265_run0_eq (box18909_6_gram265_run32_eq)

def box18909_6_gram265 : Tree 12 := .close 56 0x82baa2b8b29882b6b986b265869382939263b562653263216390a84098403210619460942193809392536152a05260526532a4916391a291a9719051643150216390984021303210a1956194219392536492615260526532a971a4719051423150216390213032106395a19521939253
private theorem box18909_6_gram265_checked : box18909_6_gram265.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram263_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram265_run (by decide +kernel)

def box18909_6_gram263 : Tree 12 := .split 24 0x92532153905150213290213042969051502132902130925332909051502121303290a97190514031a195925343919031 5 9 (145930043144316) box18909_6_gram264 box18909_6_gram265
private theorem box18909_6_gram263_checked : box18909_6_gram263.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram255_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram263_run box18909_6_gram263_left_eq box18909_6_gram263_right_eq box18909_6_gram264_checked box18909_6_gram265_checked

def box18909_6_gram255 : Tree 12 := .split 11 0x91747491917474914351917474915491437198417194 3 9 (-43352836386112) box18909_6_gram256 box18909_6_gram263
private theorem box18909_6_gram255_checked : box18909_6_gram255.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram247_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram255_run box18909_6_gram255_left_eq box18909_6_gram255_right_eq box18909_6_gram256_checked box18909_6_gram263_checked

def box18909_6_gram247 : Tree 12 := .split 1 0x9051 1 9 (110619794915045) box18909_6_gram248 box18909_6_gram255
theorem box18909_6_gram247_checked : box18909_6_gram247.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram246_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram247_run box18909_6_gram247_left_eq box18909_6_gram247_right_eq box18909_6_gram248_checked box18909_6_gram255_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
