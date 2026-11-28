module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1370_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_24_gram1376_run0 : Option (Grid 12) := box27686_24_gram1376_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1376_run0_eq : (box27686_24_gram1370_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_24_gram1376_run0 := by decide +kernel

private theorem box27686_24_gram1376_run : box27686_24_gram1370_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_24_gram1376_run0 :=
  box27686_24_gram1376_run0_eq

private def box27686_24_gram1376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1376_run0 0 0 1 10 (83406183512805) false).map Grid.toRows)
private def box27686_24_gram1376_left : Option (Grid 12) := box27686_24_gram1376_leftRows.map Grid.ofRows
private theorem box27686_24_gram1376_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1376_run0 0 0 1 10 (83406183512805) false = box27686_24_gram1376_left := by decide +kernel

private def box27686_24_gram1376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1376_run0 0 0 1 10 (83406183512805) true).map Grid.toRows)
private def box27686_24_gram1376_right : Option (Grid 12) := box27686_24_gram1376_rightRows.map Grid.ofRows
private theorem box27686_24_gram1376_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1376_run0 0 0 1 10 (83406183512805) true = box27686_24_gram1376_right := by decide +kernel

private def box27686_24_gram1377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1376_left.bind (run row27686Orientation.signs 10 0x76536372765363727653637276536372537175a1))).map Grid.toRows)
private def box27686_24_gram1377_run0 : Option (Grid 12) := box27686_24_gram1377_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1377_run0_eq : (box27686_24_gram1376_left.bind (run row27686Orientation.signs 10 0x76536372765363727653637276536372537175a1)) = box27686_24_gram1377_run0 := by decide +kernel

private theorem box27686_24_gram1377_run : box27686_24_gram1376_left.bind (run row27686Orientation.signs 10 0x76536372765363727653637276536372537175a1) = box27686_24_gram1377_run0 :=
  box27686_24_gram1377_run0_eq

private def box27686_24_gram1377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1377_run0 0 0 3 7 (96102164705950) false).map Grid.toRows)
private def box27686_24_gram1377_left : Option (Grid 12) := box27686_24_gram1377_leftRows.map Grid.ofRows
private theorem box27686_24_gram1377_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1377_run0 0 0 3 7 (96102164705950) false = box27686_24_gram1377_left := by decide +kernel

private def box27686_24_gram1377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1377_run0 0 0 3 7 (96102164705950) true).map Grid.toRows)
private def box27686_24_gram1377_right : Option (Grid 12) := box27686_24_gram1377_rightRows.map Grid.ofRows
private theorem box27686_24_gram1377_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1377_run0 0 0 3 7 (96102164705950) true = box27686_24_gram1377_right := by decide +kernel

private def box27686_24_gram1378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1377_left.bind (run row27686Orientation.signs 10 0x52738173637287a1327076536372537170313270))).map Grid.toRows)
private def box27686_24_gram1378_run0 : Option (Grid 12) := box27686_24_gram1378_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1378_run0_eq : (box27686_24_gram1377_left.bind (run row27686Orientation.signs 10 0x52738173637287a1327076536372537170313270)) = box27686_24_gram1378_run0 := by decide +kernel

private theorem box27686_24_gram1378_run : box27686_24_gram1377_left.bind (run row27686Orientation.signs 10 0x52738173637287a1327076536372537170313270) = box27686_24_gram1378_run0 :=
  box27686_24_gram1378_run0_eq

private def box27686_24_gram1378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1378_run0 0 0 1 7 (-32269963687293) false).map Grid.toRows)
private def box27686_24_gram1378_left : Option (Grid 12) := box27686_24_gram1378_leftRows.map Grid.ofRows
private theorem box27686_24_gram1378_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1378_run0 0 0 1 7 (-32269963687293) false = box27686_24_gram1378_left := by decide +kernel

private def box27686_24_gram1378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1378_run0 0 0 1 7 (-32269963687293) true).map Grid.toRows)
private def box27686_24_gram1378_right : Option (Grid 12) := box27686_24_gram1378_rightRows.map Grid.ofRows
private theorem box27686_24_gram1378_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1378_run0 0 0 1 7 (-32269963687293) true = box27686_24_gram1378_right := by decide +kernel

private def box27686_24_gram1379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1378_left.bind (run row27686Orientation.signs 32 0x98b6967597839753984386719541762184a096b861758193867361732173984391436352763287a184a1547163714371403184a0849063703270983043a761758173a07380737653607287a175a1a471a3717031))).map Grid.toRows)
private def box27686_24_gram1379_run0 : Option (Grid 12) := box27686_24_gram1379_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1379_run0_eq : (box27686_24_gram1378_left.bind (run row27686Orientation.signs 32 0x98b6967597839753984386719541762184a096b861758193867361732173984391436352763287a184a1547163714371403184a0849063703270983043a761758173a07380737653607287a175a1a471a3717031)) = box27686_24_gram1379_run0 := by decide +kernel

private def box27686_24_gram1379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1379_run0.bind (run row27686Orientation.signs 10 0x98b6967597839753984386719541762184a096b8))).map Grid.toRows)
private def box27686_24_gram1379_run32 : Option (Grid 12) := box27686_24_gram1379_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1379_run32_eq : (box27686_24_gram1379_run0.bind (run row27686Orientation.signs 10 0x98b6967597839753984386719541762184a096b8)) = box27686_24_gram1379_run32 := by decide +kernel

private theorem box27686_24_gram1379_run : box27686_24_gram1378_left.bind (run row27686Orientation.signs 42 0x98b6967597839753984386719541762184a096b861758193867361732173984391436352763287a184a1547163714371403184a0849063703270983043a761758173a07380737653607287a175a1a471a3717031) = box27686_24_gram1379_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b6967597839753984386719541762184a096b861758193867361732173984391436352763287a184a1547163714371403184a0849063703270983043a761758173a07380737653607287a175a1a471a3717031 box27686_24_gram1379_run0_eq (box27686_24_gram1379_run32_eq)

def box27686_24_gram1379 : Tree 12 := .close 42 0x98b6967597839753984386719541762184a096b861758193867361732173984391436352763287a184a1547163714371403184a0849063703270983043a761758173a07380737653607287a175a1a471a3717031
private theorem box27686_24_gram1379_checked : box27686_24_gram1379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1378_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1379_run (by decide +kernel)

private def box27686_24_gram1380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1378_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675978387a1867195417621983096b861758673817361732173807391436352763287a154716371637032709830617552738173807376536072635287a175a1537143717031))).map Grid.toRows)
private def box27686_24_gram1380_run0 : Option (Grid 12) := box27686_24_gram1380_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1380_run0_eq : (box27686_24_gram1378_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675978387a1867195417621983096b861758673817361732173807391436352763287a154716371637032709830617552738173807376536072635287a175a1537143717031)) = box27686_24_gram1380_run0 := by decide +kernel

private def box27686_24_gram1380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1380_run0.bind (run row27686Orientation.signs 6 0x86b996b898b69675978387a1))).map Grid.toRows)
private def box27686_24_gram1380_run32 : Option (Grid 12) := box27686_24_gram1380_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1380_run32_eq : (box27686_24_gram1380_run0.bind (run row27686Orientation.signs 6 0x86b996b898b69675978387a1)) = box27686_24_gram1380_run32 := by decide +kernel

private theorem box27686_24_gram1380_run : box27686_24_gram1378_right.bind (run row27686Orientation.signs 38 0x86b996b898b69675978387a1867195417621983096b861758673817361732173807391436352763287a154716371637032709830617552738173807376536072635287a175a1537143717031) = box27686_24_gram1380_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b69675978387a1867195417621983096b861758673817361732173807391436352763287a154716371637032709830617552738173807376536072635287a175a1537143717031 box27686_24_gram1380_run0_eq (box27686_24_gram1380_run32_eq)

def box27686_24_gram1380 : Tree 12 := .close 38 0x86b996b898b69675978387a1867195417621983096b861758673817361732173807391436352763287a154716371637032709830617552738173807376536072635287a175a1537143717031
private theorem box27686_24_gram1380_checked : box27686_24_gram1380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1378_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1380_run (by decide +kernel)

def box27686_24_gram1378 : Tree 12 := .split 10 0x52738173637287a1327076536372537170313270 1 7 (-32269963687293) box27686_24_gram1379 box27686_24_gram1380
private theorem box27686_24_gram1378_checked : box27686_24_gram1378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1377_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1378_run box27686_24_gram1378_left_eq box27686_24_gram1378_right_eq box27686_24_gram1379_checked box27686_24_gram1380_checked

private def box27686_24_gram1381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1377_right.bind (run row27686Orientation.signs 12 0x8173765387a1637076536370765363726072537170313270))).map Grid.toRows)
private def box27686_24_gram1381_run0 : Option (Grid 12) := box27686_24_gram1381_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1381_run0_eq : (box27686_24_gram1377_right.bind (run row27686Orientation.signs 12 0x8173765387a1637076536370765363726072537170313270)) = box27686_24_gram1381_run0 := by decide +kernel

private theorem box27686_24_gram1381_run : box27686_24_gram1377_right.bind (run row27686Orientation.signs 12 0x8173765387a1637076536370765363726072537170313270) = box27686_24_gram1381_run0 :=
  box27686_24_gram1381_run0_eq

private def box27686_24_gram1381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1381_run0 0 0 1 7 (-32269963687293) false).map Grid.toRows)
private def box27686_24_gram1381_left : Option (Grid 12) := box27686_24_gram1381_leftRows.map Grid.ofRows
private theorem box27686_24_gram1381_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1381_run0 0 0 1 7 (-32269963687293) false = box27686_24_gram1381_left := by decide +kernel

private def box27686_24_gram1381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1381_run0 0 0 1 7 (-32269963687293) true).map Grid.toRows)
private def box27686_24_gram1381_right : Option (Grid 12) := box27686_24_gram1381_rightRows.map Grid.ofRows
private theorem box27686_24_gram1381_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1381_run0 0 0 1 7 (-32269963687293) true = box27686_24_gram1381_right := by decide +kernel

private def box27686_24_gram1382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1381_left.bind (run row27686Orientation.signs 32 0x98b6967597839753984387a186719541762184a096b861758193867361732173984391436372763287a15471637143714051503184a0849063703270983043a761758173a073807350737653607287a175a1a4715471a371537170316370))).map Grid.toRows)
private def box27686_24_gram1382_run0 : Option (Grid 12) := box27686_24_gram1382_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1382_run0_eq : (box27686_24_gram1381_left.bind (run row27686Orientation.signs 32 0x98b6967597839753984387a186719541762184a096b861758193867361732173984391436372763287a15471637143714051503184a0849063703270983043a761758173a073807350737653607287a175a1a4715471a371537170316370)) = box27686_24_gram1382_run0 := by decide +kernel

private def box27686_24_gram1382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1382_run0.bind (run row27686Orientation.signs 15 0x98b6967597839753984387a186719541762184a096b86175819386736173))).map Grid.toRows)
private def box27686_24_gram1382_run32 : Option (Grid 12) := box27686_24_gram1382_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1382_run32_eq : (box27686_24_gram1382_run0.bind (run row27686Orientation.signs 15 0x98b6967597839753984387a186719541762184a096b86175819386736173)) = box27686_24_gram1382_run32 := by decide +kernel

private theorem box27686_24_gram1382_run : box27686_24_gram1381_left.bind (run row27686Orientation.signs 47 0x98b6967597839753984387a186719541762184a096b861758193867361732173984391436372763287a15471637143714051503184a0849063703270983043a761758173a073807350737653607287a175a1a4715471a371537170316370) = box27686_24_gram1382_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b6967597839753984387a186719541762184a096b861758193867361732173984391436372763287a15471637143714051503184a0849063703270983043a761758173a073807350737653607287a175a1a4715471a371537170316370 box27686_24_gram1382_run0_eq (box27686_24_gram1382_run32_eq)

def box27686_24_gram1382 : Tree 12 := .close 47 0x98b6967597839753984387a186719541762184a096b861758193867361732173984391436372763287a15471637143714051503184a0849063703270983043a761758173a073807350737653607287a175a1a4715471a371537170316370
private theorem box27686_24_gram1382_checked : box27686_24_gram1382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1381_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1382_run (by decide +kernel)

private def box27686_24_gram1383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1381_right.bind (run row27686Orientation.signs 32 0x6490648086b996b8608798b664a596759783807387a1a67186714051954150317621849096b8617586738173617321736352763287a184a15471637153714051637032709830a6756175527381738073507376539143607287a175a1a47154715371437170316370))).map Grid.toRows)
private def box27686_24_gram1383_run0 : Option (Grid 12) := box27686_24_gram1383_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1383_run0_eq : (box27686_24_gram1381_right.bind (run row27686Orientation.signs 32 0x6490648086b996b8608798b664a596759783807387a1a67186714051954150317621849096b8617586738173617321736352763287a184a15471637153714051637032709830a6756175527381738073507376539143607287a175a1a47154715371437170316370)) = box27686_24_gram1383_run0 := by decide +kernel

private def box27686_24_gram1383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1383_run0.bind (run row27686Orientation.signs 20 0x6490648086b996b8608798b664a596759783807387a1a67186714051954150317621849096b86175))).map Grid.toRows)
private def box27686_24_gram1383_run32 : Option (Grid 12) := box27686_24_gram1383_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1383_run32_eq : (box27686_24_gram1383_run0.bind (run row27686Orientation.signs 20 0x6490648086b996b8608798b664a596759783807387a1a67186714051954150317621849096b86175)) = box27686_24_gram1383_run32 := by decide +kernel

private theorem box27686_24_gram1383_run : box27686_24_gram1381_right.bind (run row27686Orientation.signs 52 0x6490648086b996b8608798b664a596759783807387a1a67186714051954150317621849096b8617586738173617321736352763287a184a15471637153714051637032709830a6756175527381738073507376539143607287a175a1a47154715371437170316370) = box27686_24_gram1383_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x6490648086b996b8608798b664a596759783807387a1a67186714051954150317621849096b8617586738173617321736352763287a184a15471637153714051637032709830a6756175527381738073507376539143607287a175a1a47154715371437170316370 box27686_24_gram1383_run0_eq (box27686_24_gram1383_run32_eq)

def box27686_24_gram1383 : Tree 12 := .close 52 0x6490648086b996b8608798b664a596759783807387a1a67186714051954150317621849096b8617586738173617321736352763287a184a15471637153714051637032709830a6756175527381738073507376539143607287a175a1a47154715371437170316370
private theorem box27686_24_gram1383_checked : box27686_24_gram1383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1381_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1383_run (by decide +kernel)

def box27686_24_gram1381 : Tree 12 := .split 12 0x8173765387a1637076536370765363726072537170313270 1 7 (-32269963687293) box27686_24_gram1382 box27686_24_gram1383
private theorem box27686_24_gram1381_checked : box27686_24_gram1381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1377_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1381_run box27686_24_gram1381_left_eq box27686_24_gram1381_right_eq box27686_24_gram1382_checked box27686_24_gram1383_checked

def box27686_24_gram1377 : Tree 12 := .split 10 0x76536372765363727653637276536372537175a1 3 7 (96102164705950) box27686_24_gram1378 box27686_24_gram1381
private theorem box27686_24_gram1377_checked : box27686_24_gram1377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1376_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1377_run box27686_24_gram1377_left_eq box27686_24_gram1377_right_eq box27686_24_gram1378_checked box27686_24_gram1381_checked

private def box27686_24_gram1384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1376_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_24_gram1384_run0 : Option (Grid 12) := box27686_24_gram1384_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1384_run0_eq : (box27686_24_gram1376_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_24_gram1384_run0 := by decide +kernel

private theorem box27686_24_gram1384_run : box27686_24_gram1376_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_24_gram1384_run0 :=
  box27686_24_gram1384_run0_eq

private def box27686_24_gram1384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1384_run0 0 0 3 7 (96102164705950) false).map Grid.toRows)
private def box27686_24_gram1384_left : Option (Grid 12) := box27686_24_gram1384_leftRows.map Grid.ofRows
private theorem box27686_24_gram1384_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1384_run0 0 0 3 7 (96102164705950) false = box27686_24_gram1384_left := by decide +kernel

private def box27686_24_gram1384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1384_run0 0 0 3 7 (96102164705950) true).map Grid.toRows)
private def box27686_24_gram1384_right : Option (Grid 12) := box27686_24_gram1384_rightRows.map Grid.ofRows
private theorem box27686_24_gram1384_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1384_run0 0 0 3 7 (96102164705950) true = box27686_24_gram1384_right := by decide +kernel

private def box27686_24_gram1385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1384_left.bind (run row27686Orientation.signs 17 0x63727653637276536372765363727653637252737653327063206072537170313270))).map Grid.toRows)
private def box27686_24_gram1385_run0 : Option (Grid 12) := box27686_24_gram1385_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1385_run0_eq : (box27686_24_gram1384_left.bind (run row27686Orientation.signs 17 0x63727653637276536372765363727653637252737653327063206072537170313270)) = box27686_24_gram1385_run0 := by decide +kernel

private theorem box27686_24_gram1385_run : box27686_24_gram1384_left.bind (run row27686Orientation.signs 17 0x63727653637276536372765363727653637252737653327063206072537170313270) = box27686_24_gram1385_run0 :=
  box27686_24_gram1385_run0_eq

private def box27686_24_gram1385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1385_run0 0 0 1 7 (-32269963687293) false).map Grid.toRows)
private def box27686_24_gram1385_left : Option (Grid 12) := box27686_24_gram1385_leftRows.map Grid.ofRows
private theorem box27686_24_gram1385_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1385_run0 0 0 1 7 (-32269963687293) false = box27686_24_gram1385_left := by decide +kernel

private def box27686_24_gram1385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1385_run0 0 0 1 7 (-32269963687293) true).map Grid.toRows)
private def box27686_24_gram1385_right : Option (Grid 12) := box27686_24_gram1385_rightRows.map Grid.ofRows
private theorem box27686_24_gram1385_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1385_run0 0 0 1 7 (-32269963687293) true = box27686_24_gram1385_right := by decide +kernel

private def box27686_24_gram1386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1385_left.bind (run row27686Orientation.signs 32 0x98b6967597839753984387a186719541762184a096b8617581938673217398439143635276325471537143714051503184a084903270983043a761a5a07380735073a6537653a072635287a175a1a4715471a371637153717031))).map Grid.toRows)
private def box27686_24_gram1386_run0 : Option (Grid 12) := box27686_24_gram1386_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1386_run0_eq : (box27686_24_gram1385_left.bind (run row27686Orientation.signs 32 0x98b6967597839753984387a186719541762184a096b8617581938673217398439143635276325471537143714051503184a084903270983043a761a5a07380735073a6537653a072635287a175a1a4715471a371637153717031)) = box27686_24_gram1386_run0 := by decide +kernel

private def box27686_24_gram1386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1386_run0.bind (run row27686Orientation.signs 13 0x98b6967597839753984387a186719541762184a096b861758193))).map Grid.toRows)
private def box27686_24_gram1386_run32 : Option (Grid 12) := box27686_24_gram1386_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1386_run32_eq : (box27686_24_gram1386_run0.bind (run row27686Orientation.signs 13 0x98b6967597839753984387a186719541762184a096b861758193)) = box27686_24_gram1386_run32 := by decide +kernel

private theorem box27686_24_gram1386_run : box27686_24_gram1385_left.bind (run row27686Orientation.signs 45 0x98b6967597839753984387a186719541762184a096b8617581938673217398439143635276325471537143714051503184a084903270983043a761a5a07380735073a6537653a072635287a175a1a4715471a371637153717031) = box27686_24_gram1386_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b6967597839753984387a186719541762184a096b8617581938673217398439143635276325471537143714051503184a084903270983043a761a5a07380735073a6537653a072635287a175a1a4715471a371637153717031 box27686_24_gram1386_run0_eq (box27686_24_gram1386_run32_eq)

def box27686_24_gram1386 : Tree 12 := .close 45 0x98b6967597839753984387a186719541762184a096b8617581938673217398439143635276325471537143714051503184a084903270983043a761a5a07380735073a6537653a072635287a175a1a4715471a371637153717031
private theorem box27686_24_gram1386_checked : box27686_24_gram1386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1385_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1386_run (by decide +kernel)

private def box27686_24_gram1387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1385_right.bind (run row27686Orientation.signs 28 0x86b996b898b69675978387a1867195417621983061758173217380739143763287a1327081737653635287a175a154716371537143717031))).map Grid.toRows)
private def box27686_24_gram1387_run0 : Option (Grid 12) := box27686_24_gram1387_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1387_run0_eq : (box27686_24_gram1385_right.bind (run row27686Orientation.signs 28 0x86b996b898b69675978387a1867195417621983061758173217380739143763287a1327081737653635287a175a154716371537143717031)) = box27686_24_gram1387_run0 := by decide +kernel

private theorem box27686_24_gram1387_run : box27686_24_gram1385_right.bind (run row27686Orientation.signs 28 0x86b996b898b69675978387a1867195417621983061758173217380739143763287a1327081737653635287a175a154716371537143717031) = box27686_24_gram1387_run0 :=
  box27686_24_gram1387_run0_eq

def box27686_24_gram1387 : Tree 12 := .close 28 0x86b996b898b69675978387a1867195417621983061758173217380739143763287a1327081737653635287a175a154716371537143717031
private theorem box27686_24_gram1387_checked : box27686_24_gram1387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1385_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1387_run (by decide +kernel)

def box27686_24_gram1385 : Tree 12 := .split 17 0x63727653637276536372765363727653637252737653327063206072537170313270 1 7 (-32269963687293) box27686_24_gram1386 box27686_24_gram1387
private theorem box27686_24_gram1385_checked : box27686_24_gram1385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1384_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1385_run box27686_24_gram1385_left_eq box27686_24_gram1385_right_eq box27686_24_gram1386_checked box27686_24_gram1387_checked

private def box27686_24_gram1388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1384_right.bind (run row27686Orientation.signs 5 0x32707653637270313270))).map Grid.toRows)
private def box27686_24_gram1388_run0 : Option (Grid 12) := box27686_24_gram1388_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1388_run0_eq : (box27686_24_gram1384_right.bind (run row27686Orientation.signs 5 0x32707653637270313270)) = box27686_24_gram1388_run0 := by decide +kernel

private theorem box27686_24_gram1388_run : box27686_24_gram1384_right.bind (run row27686Orientation.signs 5 0x32707653637270313270) = box27686_24_gram1388_run0 :=
  box27686_24_gram1388_run0_eq

private def box27686_24_gram1388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1388_run0 0 0 1 7 (-32269963687293) false).map Grid.toRows)
private def box27686_24_gram1388_left : Option (Grid 12) := box27686_24_gram1388_leftRows.map Grid.ofRows
private theorem box27686_24_gram1388_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1388_run0 0 0 1 7 (-32269963687293) false = box27686_24_gram1388_left := by decide +kernel

private def box27686_24_gram1388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1388_run0 0 0 1 7 (-32269963687293) true).map Grid.toRows)
private def box27686_24_gram1388_right : Option (Grid 12) := box27686_24_gram1388_rightRows.map Grid.ofRows
private theorem box27686_24_gram1388_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1388_run0 0 0 1 7 (-32269963687293) true = box27686_24_gram1388_right := by decide +kernel

private def box27686_24_gram1389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1388_left.bind (run row27686Orientation.signs 32 0x64909680648086b996b864a596758675608497838573984387a16471954185414031a621762184a09840864064a561a521738073a6536352547153714371a27140516370327084a743a7527381732173a0737653914350436372a072607287a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_24_gram1389_run0 : Option (Grid 12) := box27686_24_gram1389_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1389_run0_eq : (box27686_24_gram1388_left.bind (run row27686Orientation.signs 32 0x64909680648086b996b864a596758675608497838573984387a16471954185414031a621762184a09840864064a561a521738073a6536352547153714371a27140516370327084a743a7527381732173a0737653914350436372a072607287a175a1a4715471a371537143717031)) = box27686_24_gram1389_run0 := by decide +kernel

private def box27686_24_gram1389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1389_run0.bind (run row27686Orientation.signs 23 0x64909680648086b996b864a596758675608497838573984387a16471954185414031a621762184a09840864064a5))).map Grid.toRows)
private def box27686_24_gram1389_run32 : Option (Grid 12) := box27686_24_gram1389_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1389_run32_eq : (box27686_24_gram1389_run0.bind (run row27686Orientation.signs 23 0x64909680648086b996b864a596758675608497838573984387a16471954185414031a621762184a09840864064a5)) = box27686_24_gram1389_run32 := by decide +kernel

private theorem box27686_24_gram1389_run : box27686_24_gram1388_left.bind (run row27686Orientation.signs 55 0x64909680648086b996b864a596758675608497838573984387a16471954185414031a621762184a09840864064a561a521738073a6536352547153714371a27140516370327084a743a7527381732173a0737653914350436372a072607287a175a1a4715471a371537143717031) = box27686_24_gram1389_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x64909680648086b996b864a596758675608497838573984387a16471954185414031a621762184a09840864064a561a521738073a6536352547153714371a27140516370327084a743a7527381732173a0737653914350436372a072607287a175a1a4715471a371537143717031 box27686_24_gram1389_run0_eq (box27686_24_gram1389_run32_eq)

def box27686_24_gram1389 : Tree 12 := .close 55 0x64909680648086b996b864a596758675608497838573984387a16471954185414031a621762184a09840864064a561a521738073a6536352547153714371a27140516370327084a743a7527381732173a0737653914350436372a072607287a175a1a4715471a371537143717031
private theorem box27686_24_gram1389_checked : box27686_24_gram1389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1388_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1389_run (by decide +kernel)

private def box27686_24_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1388_right.bind (run row27686Orientation.signs 32 0x98b696758671762186b996b896758675617597838573817387a1867195417621983061a5817321738073a6537653914363525471537132706320617587a35273607275a1a371537143717031))).map Grid.toRows)
private def box27686_24_gram1390_run0 : Option (Grid 12) := box27686_24_gram1390_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1390_run0_eq : (box27686_24_gram1388_right.bind (run row27686Orientation.signs 32 0x98b696758671762186b996b896758675617597838573817387a1867195417621983061a5817321738073a6537653914363525471537132706320617587a35273607275a1a371537143717031)) = box27686_24_gram1390_run0 := by decide +kernel

private def box27686_24_gram1390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1390_run0.bind (run row27686Orientation.signs 6 0x98b696758671762186b996b8))).map Grid.toRows)
private def box27686_24_gram1390_run32 : Option (Grid 12) := box27686_24_gram1390_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1390_run32_eq : (box27686_24_gram1390_run0.bind (run row27686Orientation.signs 6 0x98b696758671762186b996b8)) = box27686_24_gram1390_run32 := by decide +kernel

private theorem box27686_24_gram1390_run : box27686_24_gram1388_right.bind (run row27686Orientation.signs 38 0x98b696758671762186b996b896758675617597838573817387a1867195417621983061a5817321738073a6537653914363525471537132706320617587a35273607275a1a371537143717031) = box27686_24_gram1390_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b696758671762186b996b896758675617597838573817387a1867195417621983061a5817321738073a6537653914363525471537132706320617587a35273607275a1a371537143717031 box27686_24_gram1390_run0_eq (box27686_24_gram1390_run32_eq)

def box27686_24_gram1390 : Tree 12 := .close 38 0x98b696758671762186b996b896758675617597838573817387a1867195417621983061a5817321738073a6537653914363525471537132706320617587a35273607275a1a371537143717031
private theorem box27686_24_gram1390_checked : box27686_24_gram1390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1388_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1390_run (by decide +kernel)

def box27686_24_gram1388 : Tree 12 := .split 5 0x32707653637270313270 1 7 (-32269963687293) box27686_24_gram1389 box27686_24_gram1390
private theorem box27686_24_gram1388_checked : box27686_24_gram1388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1384_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1388_run box27686_24_gram1388_left_eq box27686_24_gram1388_right_eq box27686_24_gram1389_checked box27686_24_gram1390_checked

def box27686_24_gram1384 : Tree 12 := .split 1 0x75a1 3 7 (96102164705950) box27686_24_gram1385 box27686_24_gram1388
private theorem box27686_24_gram1384_checked : box27686_24_gram1384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1376_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1384_run box27686_24_gram1384_left_eq box27686_24_gram1384_right_eq box27686_24_gram1385_checked box27686_24_gram1388_checked

def box27686_24_gram1376 : Tree 12 := .split 1 0x7031 1 10 (83406183512805) box27686_24_gram1377 box27686_24_gram1384
theorem box27686_24_gram1376_checked : box27686_24_gram1376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1370_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1376_run box27686_24_gram1376_left_eq box27686_24_gram1376_right_eq box27686_24_gram1377_checked box27686_24_gram1384_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
