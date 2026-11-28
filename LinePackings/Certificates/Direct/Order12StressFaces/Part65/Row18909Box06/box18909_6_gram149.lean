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
private def box18909_6_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram131_right.bind (run row18909Orientation.signs 8 0xa195a971a951a195a971a951a195a971))).map Grid.toRows)
private def box18909_6_gram149_run0 : Option (Grid 12) := box18909_6_gram149_run0Rows.map Grid.ofRows
private theorem box18909_6_gram149_run0_eq : (box18909_6_gram131_right.bind (run row18909Orientation.signs 8 0xa195a971a951a195a971a951a195a971)) = box18909_6_gram149_run0 := by decide +kernel

private theorem box18909_6_gram149_run : box18909_6_gram131_right.bind (run row18909Orientation.signs 8 0xa195a971a951a195a971a951a195a971) = box18909_6_gram149_run0 :=
  box18909_6_gram149_run0_eq

private def box18909_6_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram149_run0 0 0 1 9 (50914250039888) false).map Grid.toRows)
private def box18909_6_gram149_left : Option (Grid 12) := box18909_6_gram149_leftRows.map Grid.ofRows
private theorem box18909_6_gram149_left_eq : splitChild? row18909Orientation.signs box18909_6_gram149_run0 0 0 1 9 (50914250039888) false = box18909_6_gram149_left := by decide +kernel

private def box18909_6_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram149_run0 0 0 1 9 (50914250039888) true).map Grid.toRows)
private def box18909_6_gram149_right : Option (Grid 12) := box18909_6_gram149_rightRows.map Grid.ofRows
private theorem box18909_6_gram149_right_eq : splitChild? row18909Orientation.signs box18909_6_gram149_run0 0 0 1 9 (50914250039888) true = box18909_6_gram149_right := by decide +kernel

private def box18909_6_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram149_left.bind (run row18909Orientation.signs 32 0x91a5a19393a1a391a951a93193a7a39791a5a195a352a291a971a95192512130321091a5a1952193a971a9519251923121303210a1952193a971a95192519231))).map Grid.toRows)
private def box18909_6_gram150_run0 : Option (Grid 12) := box18909_6_gram150_run0Rows.map Grid.ofRows
private theorem box18909_6_gram150_run0_eq : (box18909_6_gram149_left.bind (run row18909Orientation.signs 32 0x91a5a19393a1a391a951a93193a7a39791a5a195a352a291a971a95192512130321091a5a1952193a971a9519251923121303210a1952193a971a95192519231)) = box18909_6_gram150_run0 := by decide +kernel

private theorem box18909_6_gram150_run : box18909_6_gram149_left.bind (run row18909Orientation.signs 32 0x91a5a19393a1a391a951a93193a7a39791a5a195a352a291a971a95192512130321091a5a1952193a971a9519251923121303210a1952193a971a95192519231) = box18909_6_gram150_run0 :=
  box18909_6_gram150_run0_eq

def box18909_6_gram150 : Tree 12 := .close 32 0x91a5a19393a1a391a951a93193a7a39791a5a195a352a291a971a95192512130321091a5a1952193a971a9519251923121303210a1952193a971a95192519231
private theorem box18909_6_gram150_checked : box18909_6_gram150.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram149_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram150_run (by decide +kernel)

private def box18909_6_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram149_right.bind (run row18909Orientation.signs 11 0x75a1a195a971a951a195a971a195a971a951a1959051))).map Grid.toRows)
private def box18909_6_gram151_run0 : Option (Grid 12) := box18909_6_gram151_run0Rows.map Grid.ofRows
private theorem box18909_6_gram151_run0_eq : (box18909_6_gram149_right.bind (run row18909Orientation.signs 11 0x75a1a195a971a951a195a971a195a971a951a1959051)) = box18909_6_gram151_run0 := by decide +kernel

private theorem box18909_6_gram151_run : box18909_6_gram149_right.bind (run row18909Orientation.signs 11 0x75a1a195a971a951a195a971a195a971a951a1959051) = box18909_6_gram151_run0 :=
  box18909_6_gram151_run0_eq

private def box18909_6_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram151_run0 0 0 3 9 (-89930292986378) false).map Grid.toRows)
private def box18909_6_gram151_left : Option (Grid 12) := box18909_6_gram151_leftRows.map Grid.ofRows
private theorem box18909_6_gram151_left_eq : splitChild? row18909Orientation.signs box18909_6_gram151_run0 0 0 3 9 (-89930292986378) false = box18909_6_gram151_left := by decide +kernel

private def box18909_6_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram151_run0 0 0 3 9 (-89930292986378) true).map Grid.toRows)
private def box18909_6_gram151_right : Option (Grid 12) := box18909_6_gram151_rightRows.map Grid.ofRows
private theorem box18909_6_gram151_right_eq : splitChild? row18909Orientation.signs box18909_6_gram151_run0 0 0 3 9 (-89930292986378) true = box18909_6_gram151_right := by decide +kernel

private def box18909_6_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram151_left.bind (run row18909Orientation.signs 29 0x729321532130321021532130321021532130321021532130321021532130321072a521536052a29172917251503153977593659392534391a951))).map Grid.toRows)
private def box18909_6_gram152_run0 : Option (Grid 12) := box18909_6_gram152_run0Rows.map Grid.ofRows
private theorem box18909_6_gram152_run0_eq : (box18909_6_gram151_left.bind (run row18909Orientation.signs 29 0x729321532130321021532130321021532130321021532130321021532130321072a521536052a29172917251503153977593659392534391a951)) = box18909_6_gram152_run0 := by decide +kernel

private theorem box18909_6_gram152_run : box18909_6_gram151_left.bind (run row18909Orientation.signs 29 0x729321532130321021532130321021532130321021532130321021532130321072a521536052a29172917251503153977593659392534391a951) = box18909_6_gram152_run0 :=
  box18909_6_gram152_run0_eq

private def box18909_6_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram152_run0 0 0 5 9 (111333961225150) false).map Grid.toRows)
private def box18909_6_gram152_left : Option (Grid 12) := box18909_6_gram152_leftRows.map Grid.ofRows
private theorem box18909_6_gram152_left_eq : splitChild? row18909Orientation.signs box18909_6_gram152_run0 0 0 5 9 (111333961225150) false = box18909_6_gram152_left := by decide +kernel

private def box18909_6_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram152_run0 0 0 5 9 (111333961225150) true).map Grid.toRows)
private def box18909_6_gram152_right : Option (Grid 12) := box18909_6_gram152_rightRows.map Grid.ofRows
private theorem box18909_6_gram152_right_eq : splitChild? row18909Orientation.signs box18909_6_gram152_run0 0 0 5 9 (111333961225150) true = box18909_6_gram152_right := by decide +kernel

private def box18909_6_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram152_left.bind (run row18909Orientation.signs 32 0x219692a591656194a9739263645363929372a3526152653263a172a1a9619261a621639021306120a2103210a397219692a5a195619492536152a0526052653260a1a691a971a271a95164519051a0315031639021303210a397539772a56395a1956194759372936453925321536152a0526052653275a1a971a271a951435190515031639021303210539792a572a56395a19575937293925321535491a271905121303210))).map Grid.toRows)
private def box18909_6_gram153_run0 : Option (Grid 12) := box18909_6_gram153_run0Rows.map Grid.ofRows
private theorem box18909_6_gram153_run0_eq : (box18909_6_gram152_left.bind (run row18909Orientation.signs 32 0x219692a591656194a9739263645363929372a3526152653263a172a1a9619261a621639021306120a2103210a397219692a5a195619492536152a0526052653260a1a691a971a271a95164519051a0315031639021303210a397539772a56395a1956194759372936453925321536152a0526052653275a1a971a271a951435190515031639021303210539792a572a56395a19575937293925321535491a271905121303210)) = box18909_6_gram153_run0 := by decide +kernel

private def box18909_6_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram153_run0.bind (run row18909Orientation.signs 32 0x219692a591656194a9739263645363929372a3526152653263a172a1a9619261a621639021306120a2103210a397219692a5a195619492536152a0526052653260a1a691a971a271a95164519051a0315031639021303210a397539772a56395a19561947593))).map Grid.toRows)
private def box18909_6_gram153_run32 : Option (Grid 12) := box18909_6_gram153_run32Rows.map Grid.ofRows
private theorem box18909_6_gram153_run32_eq : (box18909_6_gram153_run0.bind (run row18909Orientation.signs 32 0x219692a591656194a9739263645363929372a3526152653263a172a1a9619261a621639021306120a2103210a397219692a5a195619492536152a0526052653260a1a691a971a271a95164519051a0315031639021303210a397539772a56395a19561947593)) = box18909_6_gram153_run32 := by decide +kernel

private def box18909_6_gram153_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram153_run32.bind (run row18909Orientation.signs 19 0x219692a591656194a9739263645363929372a3526152653263a172a1a9619261a62163902130))).map Grid.toRows)
private def box18909_6_gram153_run64 : Option (Grid 12) := box18909_6_gram153_run64Rows.map Grid.ofRows
private theorem box18909_6_gram153_run64_eq : (box18909_6_gram153_run32.bind (run row18909Orientation.signs 19 0x219692a591656194a9739263645363929372a3526152653263a172a1a9619261a62163902130)) = box18909_6_gram153_run64 := by decide +kernel

private theorem box18909_6_gram153_run : box18909_6_gram152_left.bind (run row18909Orientation.signs 83 0x219692a591656194a9739263645363929372a3526152653263a172a1a9619261a621639021306120a2103210a397219692a5a195619492536152a0526052653260a1a691a971a271a95164519051a0315031639021303210a397539772a56395a1956194759372936453925321536152a0526052653275a1a971a271a951435190515031639021303210539792a572a56395a19575937293925321535491a271905121303210) = box18909_6_gram153_run64 :=
  run_from_eq row18909Orientation.signs 32 51 0x219692a591656194a9739263645363929372a3526152653263a172a1a9619261a621639021306120a2103210a397219692a5a195619492536152a0526052653260a1a691a971a271a95164519051a0315031639021303210a397539772a56395a1956194759372936453925321536152a0526052653275a1a971a271a951435190515031639021303210539792a572a56395a19575937293925321535491a271905121303210 box18909_6_gram153_run0_eq (run_from_eq row18909Orientation.signs 32 19 0x219692a591656194a9739263645363929372a3526152653263a172a1a9619261a621639021306120a2103210a397219692a5a195619492536152a0526052653260a1a691a971a271a95164519051a0315031639021303210a397539772a56395a19561947593 box18909_6_gram153_run32_eq (box18909_6_gram153_run64_eq))

def box18909_6_gram153 : Tree 12 := .close 83 0x219692a591656194a9739263645363929372a3526152653263a172a1a9619261a621639021306120a2103210a397219692a5a195619492536152a0526052653260a1a691a971a271a95164519051a0315031639021303210a397539772a56395a1956194759372936453925321536152a0526052653275a1a971a271a951435190515031639021303210539792a572a56395a19575937293925321535491a271905121303210
private theorem box18909_6_gram153_checked : box18909_6_gram153.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram152_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram153_run (by decide +kernel)

private def box18909_6_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram152_right.bind (run row18909Orientation.signs 9 0x10a3a352a052a231a031a397a195a052a951))).map Grid.toRows)
private def box18909_6_gram154_run0 : Option (Grid 12) := box18909_6_gram154_run0Rows.map Grid.ofRows
private theorem box18909_6_gram154_run0_eq : (box18909_6_gram152_right.bind (run row18909Orientation.signs 9 0x10a3a352a052a231a031a397a195a052a951)) = box18909_6_gram154_run0 := by decide +kernel

private theorem box18909_6_gram154_run : box18909_6_gram152_right.bind (run row18909Orientation.signs 9 0x10a3a352a052a231a031a397a195a052a951) = box18909_6_gram154_run0 :=
  box18909_6_gram154_run0_eq

def box18909_6_gram154 : Tree 12 := .close 9 0x10a3a352a052a231a031a397a195a052a951
private theorem box18909_6_gram154_checked : box18909_6_gram154.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram152_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram154_run (by decide +kernel)

def box18909_6_gram152 : Tree 12 := .split 29 0x729321532130321021532130321021532130321021532130321021532130321072a521536052a29172917251503153977593659392534391a951 5 9 (111333961225150) box18909_6_gram153 box18909_6_gram154
private theorem box18909_6_gram152_checked : box18909_6_gram152.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram151_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram152_run box18909_6_gram152_left_eq box18909_6_gram152_right_eq box18909_6_gram153_checked box18909_6_gram154_checked

private def box18909_6_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram151_right.bind (run row18909Orientation.signs 7 0xa971a1957491a971659371939031))).map Grid.toRows)
private def box18909_6_gram155_run0 : Option (Grid 12) := box18909_6_gram155_run0Rows.map Grid.ofRows
private theorem box18909_6_gram155_run0_eq : (box18909_6_gram151_right.bind (run row18909Orientation.signs 7 0xa971a1957491a971659371939031)) = box18909_6_gram155_run0 := by decide +kernel

private theorem box18909_6_gram155_run : box18909_6_gram151_right.bind (run row18909Orientation.signs 7 0xa971a1957491a971659371939031) = box18909_6_gram155_run0 :=
  box18909_6_gram155_run0_eq

private def box18909_6_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram155_run0 0 0 5 9 (111333961225150) false).map Grid.toRows)
private def box18909_6_gram155_left : Option (Grid 12) := box18909_6_gram155_leftRows.map Grid.ofRows
private theorem box18909_6_gram155_left_eq : splitChild? row18909Orientation.signs box18909_6_gram155_run0 0 0 5 9 (111333961225150) false = box18909_6_gram155_left := by decide +kernel

private def box18909_6_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram155_run0 0 0 5 9 (111333961225150) true).map Grid.toRows)
private def box18909_6_gram155_right : Option (Grid 12) := box18909_6_gram155_rightRows.map Grid.ofRows
private theorem box18909_6_gram155_right_eq : splitChild? row18909Orientation.signs box18909_6_gram155_run0 0 0 5 9 (111333961225150) true = box18909_6_gram155_right := by decide +kernel

private def box18909_6_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram155_left.bind (run row18909Orientation.signs 32 0x61942153a9719051502121303210539792a5a19564757593215375a172a17691a9715397a19576a175a1a691619561526532a971a951a2516390a49563954395a19554919051))).map Grid.toRows)
private def box18909_6_gram156_run0 : Option (Grid 12) := box18909_6_gram156_run0Rows.map Grid.ofRows
private theorem box18909_6_gram156_run0_eq : (box18909_6_gram155_left.bind (run row18909Orientation.signs 32 0x61942153a9719051502121303210539792a5a19564757593215375a172a17691a9715397a19576a175a1a691619561526532a971a951a2516390a49563954395a19554919051)) = box18909_6_gram156_run0 := by decide +kernel

private def box18909_6_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram156_run0.bind (run row18909Orientation.signs 3 0x61942153a971))).map Grid.toRows)
private def box18909_6_gram156_run32 : Option (Grid 12) := box18909_6_gram156_run32Rows.map Grid.ofRows
private theorem box18909_6_gram156_run32_eq : (box18909_6_gram156_run0.bind (run row18909Orientation.signs 3 0x61942153a971)) = box18909_6_gram156_run32 := by decide +kernel

private theorem box18909_6_gram156_run : box18909_6_gram155_left.bind (run row18909Orientation.signs 35 0x61942153a9719051502121303210539792a5a19564757593215375a172a17691a9715397a19576a175a1a691619561526532a971a951a2516390a49563954395a19554919051) = box18909_6_gram156_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0x61942153a9719051502121303210539792a5a19564757593215375a172a17691a9715397a19576a175a1a691619561526532a971a951a2516390a49563954395a19554919051 box18909_6_gram156_run0_eq (box18909_6_gram156_run32_eq)

private def box18909_6_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram156_run32 0 0 1 9 (66339321016843) false).map Grid.toRows)
private def box18909_6_gram156_left : Option (Grid 12) := box18909_6_gram156_leftRows.map Grid.ofRows
private theorem box18909_6_gram156_left_eq : splitChild? row18909Orientation.signs box18909_6_gram156_run32 0 0 1 9 (66339321016843) false = box18909_6_gram156_left := by decide +kernel

private def box18909_6_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram156_run32 0 0 1 9 (66339321016843) true).map Grid.toRows)
private def box18909_6_gram156_right : Option (Grid 12) := box18909_6_gram156_rightRows.map Grid.ofRows
private theorem box18909_6_gram156_right_eq : splitChild? row18909Orientation.signs box18909_6_gram156_run32 0 0 1 9 (66339321016843) true = box18909_6_gram156_right := by decide +kernel

private def box18909_6_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram156_left.bind (run row18909Orientation.signs 14 0x3120219692a56194617264a172a1a6917691a491a2917291a971a951))).map Grid.toRows)
private def box18909_6_gram157_run0 : Option (Grid 12) := box18909_6_gram157_run0Rows.map Grid.ofRows
private theorem box18909_6_gram157_run0_eq : (box18909_6_gram156_left.bind (run row18909Orientation.signs 14 0x3120219692a56194617264a172a1a6917691a491a2917291a971a951)) = box18909_6_gram157_run0 := by decide +kernel

private theorem box18909_6_gram157_run : box18909_6_gram156_left.bind (run row18909Orientation.signs 14 0x3120219692a56194617264a172a1a6917691a491a2917291a971a951) = box18909_6_gram157_run0 :=
  box18909_6_gram157_run0_eq

def box18909_6_gram157 : Tree 12 := .close 14 0x3120219692a56194617264a172a1a6917691a491a2917291a971a951
private theorem box18909_6_gram157_checked : box18909_6_gram157.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram156_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram157_run (by decide +kernel)

private def box18909_6_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram156_right.bind (run row18909Orientation.signs 32 0x219692a56194615265326391a9716471a951639021303210219692a5a195619460747193709364536152605265327491549163914391a291a951905190315021639021303210))).map Grid.toRows)
private def box18909_6_gram158_run0 : Option (Grid 12) := box18909_6_gram158_run0Rows.map Grid.ofRows
private theorem box18909_6_gram158_run0_eq : (box18909_6_gram156_right.bind (run row18909Orientation.signs 32 0x219692a56194615265326391a9716471a951639021303210219692a5a195619460747193709364536152605265327491549163914391a291a951905190315021639021303210)) = box18909_6_gram158_run0 := by decide +kernel

private def box18909_6_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram158_run0.bind (run row18909Orientation.signs 3 0x219692a56194))).map Grid.toRows)
private def box18909_6_gram158_run32 : Option (Grid 12) := box18909_6_gram158_run32Rows.map Grid.ofRows
private theorem box18909_6_gram158_run32_eq : (box18909_6_gram158_run0.bind (run row18909Orientation.signs 3 0x219692a56194)) = box18909_6_gram158_run32 := by decide +kernel

private theorem box18909_6_gram158_run : box18909_6_gram156_right.bind (run row18909Orientation.signs 35 0x219692a56194615265326391a9716471a951639021303210219692a5a195619460747193709364536152605265327491549163914391a291a951905190315021639021303210) = box18909_6_gram158_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0x219692a56194615265326391a9716471a951639021303210219692a5a195619460747193709364536152605265327491549163914391a291a951905190315021639021303210 box18909_6_gram158_run0_eq (box18909_6_gram158_run32_eq)

def box18909_6_gram158 : Tree 12 := .close 35 0x219692a56194615265326391a9716471a951639021303210219692a5a195619460747193709364536152605265327491549163914391a291a951905190315021639021303210
private theorem box18909_6_gram158_checked : box18909_6_gram158.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram156_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram158_run (by decide +kernel)

def box18909_6_gram156 : Tree 12 := .split 35 0x61942153a9719051502121303210539792a5a19564757593215375a172a17691a9715397a19576a175a1a691619561526532a971a951a2516390a49563954395a19554919051 1 9 (66339321016843) box18909_6_gram157 box18909_6_gram158
private theorem box18909_6_gram156_checked : box18909_6_gram156.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram155_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram156_run box18909_6_gram156_left_eq box18909_6_gram156_right_eq box18909_6_gram157_checked box18909_6_gram158_checked

private def box18909_6_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram155_right.bind (run row18909Orientation.signs 32 0xa941a931a42121303210a3974296219692a591a5a1956194a2536152653264a142a1a691a491a951a93121303210a39791a5a1956194a293219364536152653254a143a1a491a391a971a951a4514231639021303210a39792a5a49563954395a19521935491a291a95192519051))).map Grid.toRows)
private def box18909_6_gram159_run0 : Option (Grid 12) := box18909_6_gram159_run0Rows.map Grid.ofRows
private theorem box18909_6_gram159_run0_eq : (box18909_6_gram155_right.bind (run row18909Orientation.signs 32 0xa941a931a42121303210a3974296219692a591a5a1956194a2536152653264a142a1a691a491a951a93121303210a39791a5a1956194a293219364536152653254a143a1a491a391a971a951a4514231639021303210a39792a5a49563954395a19521935491a291a95192519051)) = box18909_6_gram159_run0 := by decide +kernel

private def box18909_6_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram159_run0.bind (run row18909Orientation.signs 23 0xa941a931a42121303210a3974296219692a591a5a1956194a2536152653264a142a1a691a491a951a93121303210))).map Grid.toRows)
private def box18909_6_gram159_run32 : Option (Grid 12) := box18909_6_gram159_run32Rows.map Grid.ofRows
private theorem box18909_6_gram159_run32_eq : (box18909_6_gram159_run0.bind (run row18909Orientation.signs 23 0xa941a931a42121303210a3974296219692a591a5a1956194a2536152653264a142a1a691a491a951a93121303210)) = box18909_6_gram159_run32 := by decide +kernel

private theorem box18909_6_gram159_run : box18909_6_gram155_right.bind (run row18909Orientation.signs 55 0xa941a931a42121303210a3974296219692a591a5a1956194a2536152653264a142a1a691a491a951a93121303210a39791a5a1956194a293219364536152653254a143a1a491a391a971a951a4514231639021303210a39792a5a49563954395a19521935491a291a95192519051) = box18909_6_gram159_run32 :=
  run_from_eq row18909Orientation.signs 32 23 0xa941a931a42121303210a3974296219692a591a5a1956194a2536152653264a142a1a691a491a951a93121303210a39791a5a1956194a293219364536152653254a143a1a491a391a971a951a4514231639021303210a39792a5a49563954395a19521935491a291a95192519051 box18909_6_gram159_run0_eq (box18909_6_gram159_run32_eq)

def box18909_6_gram159 : Tree 12 := .close 55 0xa941a931a42121303210a3974296219692a591a5a1956194a2536152653264a142a1a691a491a951a93121303210a39791a5a1956194a293219364536152653254a143a1a491a391a971a951a4514231639021303210a39792a5a49563954395a19521935491a291a95192519051
private theorem box18909_6_gram159_checked : box18909_6_gram159.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram155_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram159_run (by decide +kernel)

def box18909_6_gram155 : Tree 12 := .split 7 0xa971a1957491a971659371939031 5 9 (111333961225150) box18909_6_gram156 box18909_6_gram159
private theorem box18909_6_gram155_checked : box18909_6_gram155.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram151_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram155_run box18909_6_gram155_left_eq box18909_6_gram155_right_eq box18909_6_gram156_checked box18909_6_gram159_checked

def box18909_6_gram151 : Tree 12 := .split 11 0x75a1a195a971a951a195a971a195a971a951a1959051 3 9 (-89930292986378) box18909_6_gram152 box18909_6_gram155
private theorem box18909_6_gram151_checked : box18909_6_gram151.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram149_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram151_run box18909_6_gram151_left_eq box18909_6_gram151_right_eq box18909_6_gram152_checked box18909_6_gram155_checked

def box18909_6_gram149 : Tree 12 := .split 8 0xa195a971a951a195a971a951a195a971 1 9 (50914250039888) box18909_6_gram150 box18909_6_gram151
theorem box18909_6_gram149_checked : box18909_6_gram149.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram131_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram149_run box18909_6_gram149_left_eq box18909_6_gram149_right_eq box18909_6_gram150_checked box18909_6_gram151_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
