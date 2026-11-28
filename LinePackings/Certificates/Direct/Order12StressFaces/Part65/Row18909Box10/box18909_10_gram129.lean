module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.Bounds

/-! # Gram checks for row 18909 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_10_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram51_right.bind (run row18909Orientation.signs 1 0x4251))).map Grid.toRows)
private def box18909_10_gram129_run0 : Option (Grid 12) := box18909_10_gram129_run0Rows.map Grid.ofRows
private theorem box18909_10_gram129_run0_eq : (box18909_10_gram51_right.bind (run row18909Orientation.signs 1 0x4251)) = box18909_10_gram129_run0 := by decide +kernel

private theorem box18909_10_gram129_run : box18909_10_gram51_right.bind (run row18909Orientation.signs 1 0x4251) = box18909_10_gram129_run0 :=
  box18909_10_gram129_run0_eq

private def box18909_10_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram129_run0 0 0 5 9 (30519792312927) false).map Grid.toRows)
private def box18909_10_gram129_left : Option (Grid 12) := box18909_10_gram129_leftRows.map Grid.ofRows
private theorem box18909_10_gram129_left_eq : splitChild? row18909Orientation.signs box18909_10_gram129_run0 0 0 5 9 (30519792312927) false = box18909_10_gram129_left := by decide +kernel

private def box18909_10_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram129_run0 0 0 5 9 (30519792312927) true).map Grid.toRows)
private def box18909_10_gram129_right : Option (Grid 12) := box18909_10_gram129_rightRows.map Grid.ofRows
private theorem box18909_10_gram129_right_eq : splitChild? row18909Orientation.signs box18909_10_gram129_run0 0 0 5 9 (30519792312927) true = box18909_10_gram129_right := by decide +kernel

private def box18909_10_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram129_left.bind (run row18909Orientation.signs 8 0x92535031215353919175759191539351))).map Grid.toRows)
private def box18909_10_gram130_run0 : Option (Grid 12) := box18909_10_gram130_run0Rows.map Grid.ofRows
private theorem box18909_10_gram130_run0_eq : (box18909_10_gram129_left.bind (run row18909Orientation.signs 8 0x92535031215353919175759191539351)) = box18909_10_gram130_run0 := by decide +kernel

private theorem box18909_10_gram130_run : box18909_10_gram129_left.bind (run row18909Orientation.signs 8 0x92535031215353919175759191539351) = box18909_10_gram130_run0 :=
  box18909_10_gram130_run0_eq

private def box18909_10_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram130_run0 0 0 1 9 (104424661278981) false).map Grid.toRows)
private def box18909_10_gram130_left : Option (Grid 12) := box18909_10_gram130_leftRows.map Grid.ofRows
private theorem box18909_10_gram130_left_eq : splitChild? row18909Orientation.signs box18909_10_gram130_run0 0 0 1 9 (104424661278981) false = box18909_10_gram130_left := by decide +kernel

private def box18909_10_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram130_run0 0 0 1 9 (104424661278981) true).map Grid.toRows)
private def box18909_10_gram130_right : Option (Grid 12) := box18909_10_gram130_rightRows.map Grid.ofRows
private theorem box18909_10_gram130_right_eq : splitChild? row18909Orientation.signs box18909_10_gram130_run0 0 0 1 9 (104424661278981) true = box18909_10_gram130_right := by decide +kernel

private def box18909_10_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram130_left.bind (run row18909Orientation.signs 26 0x10636352615260526532639132106594619465936493215363924351639021303210925321536092549153914391905121303210))).map Grid.toRows)
private def box18909_10_gram131_run0 : Option (Grid 12) := box18909_10_gram131_run0Rows.map Grid.ofRows
private theorem box18909_10_gram131_run0_eq : (box18909_10_gram130_left.bind (run row18909Orientation.signs 26 0x10636352615260526532639132106594619465936493215363924351639021303210925321536092549153914391905121303210)) = box18909_10_gram131_run0 := by decide +kernel

private theorem box18909_10_gram131_run : box18909_10_gram130_left.bind (run row18909Orientation.signs 26 0x10636352615260526532639132106594619465936493215363924351639021303210925321536092549153914391905121303210) = box18909_10_gram131_run0 :=
  box18909_10_gram131_run0_eq

def box18909_10_gram131 : Tree 12 := .close 26 0x10636352615260526532639132106594619465936493215363924351639021303210925321536092549153914391905121303210
private theorem box18909_10_gram131_checked : box18909_10_gram131.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram130_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram131_run (by decide +kernel)

private def box18909_10_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram130_right.bind (run row18909Orientation.signs 2 0x95739351))).map Grid.toRows)
private def box18909_10_gram132_run0 : Option (Grid 12) := box18909_10_gram132_run0Rows.map Grid.ofRows
private theorem box18909_10_gram132_run0_eq : (box18909_10_gram130_right.bind (run row18909Orientation.signs 2 0x95739351)) = box18909_10_gram132_run0 := by decide +kernel

private theorem box18909_10_gram132_run : box18909_10_gram130_right.bind (run row18909Orientation.signs 2 0x95739351) = box18909_10_gram132_run0 :=
  box18909_10_gram132_run0_eq

def box18909_10_gram132 : Tree 12 := .close 2 0x95739351
private theorem box18909_10_gram132_checked : box18909_10_gram132.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram130_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram132_run (by decide +kernel)

def box18909_10_gram130 : Tree 12 := .split 8 0x92535031215353919175759191539351 1 9 (104424661278981) box18909_10_gram131 box18909_10_gram132
private theorem box18909_10_gram130_checked : box18909_10_gram130.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram129_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram130_run box18909_10_gram130_left_eq box18909_10_gram130_right_eq box18909_10_gram131_checked box18909_10_gram132_checked

private def box18909_10_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram129_right.bind (run row18909Orientation.signs 9 0x917474957591549191747495759154919174))).map Grid.toRows)
private def box18909_10_gram133_run0 : Option (Grid 12) := box18909_10_gram133_run0Rows.map Grid.ofRows
private theorem box18909_10_gram133_run0_eq : (box18909_10_gram129_right.bind (run row18909Orientation.signs 9 0x917474957591549191747495759154919174)) = box18909_10_gram133_run0 := by decide +kernel

private theorem box18909_10_gram133_run : box18909_10_gram129_right.bind (run row18909Orientation.signs 9 0x917474957591549191747495759154919174) = box18909_10_gram133_run0 :=
  box18909_10_gram133_run0_eq

private def box18909_10_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram133_run0 0 0 3 9 (-53442527662505) false).map Grid.toRows)
private def box18909_10_gram133_left : Option (Grid 12) := box18909_10_gram133_leftRows.map Grid.ofRows
private theorem box18909_10_gram133_left_eq : splitChild? row18909Orientation.signs box18909_10_gram133_run0 0 0 3 9 (-53442527662505) false = box18909_10_gram133_left := by decide +kernel

private def box18909_10_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram133_run0 0 0 3 9 (-53442527662505) true).map Grid.toRows)
private def box18909_10_gram133_right : Option (Grid 12) := box18909_10_gram133_rightRows.map Grid.ofRows
private theorem box18909_10_gram133_right_eq : splitChild? row18909Orientation.signs box18909_10_gram133_run0 0 0 3 9 (-53442527662505) true = box18909_10_gram133_right := by decide +kernel

private def box18909_10_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram133_left.bind (run row18909Orientation.signs 8 0x21532130321021535391915353919351))).map Grid.toRows)
private def box18909_10_gram134_run0 : Option (Grid 12) := box18909_10_gram134_run0Rows.map Grid.ofRows
private theorem box18909_10_gram134_run0_eq : (box18909_10_gram133_left.bind (run row18909Orientation.signs 8 0x21532130321021535391915353919351)) = box18909_10_gram134_run0 := by decide +kernel

private theorem box18909_10_gram134_run : box18909_10_gram133_left.bind (run row18909Orientation.signs 8 0x21532130321021535391915353919351) = box18909_10_gram134_run0 :=
  box18909_10_gram134_run0_eq

private def box18909_10_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram134_run0 0 0 1 9 (108050085881483) false).map Grid.toRows)
private def box18909_10_gram134_left : Option (Grid 12) := box18909_10_gram134_leftRows.map Grid.ofRows
private theorem box18909_10_gram134_left_eq : splitChild? row18909Orientation.signs box18909_10_gram134_run0 0 0 1 9 (108050085881483) false = box18909_10_gram134_left := by decide +kernel

private def box18909_10_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram134_run0 0 0 1 9 (108050085881483) true).map Grid.toRows)
private def box18909_10_gram134_right : Option (Grid 12) := box18909_10_gram134_rightRows.map Grid.ofRows
private theorem box18909_10_gram134_right_eq : splitChild? row18909Orientation.signs box18909_10_gram134_run0 0 0 1 9 (108050085881483) true = box18909_10_gram134_right := by decide +kernel

private def box18909_10_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram134_left.bind (run row18909Orientation.signs 32 0x31202196619565946194645361526532639163902130321061946593649321536092543190316390213032109253215360929351435190515031213032109253215354915391439190313210))).map Grid.toRows)
private def box18909_10_gram135_run0 : Option (Grid 12) := box18909_10_gram135_run0Rows.map Grid.ofRows
private theorem box18909_10_gram135_run0_eq : (box18909_10_gram134_left.bind (run row18909Orientation.signs 32 0x31202196619565946194645361526532639163902130321061946593649321536092543190316390213032109253215360929351435190515031213032109253215354915391439190313210)) = box18909_10_gram135_run0 := by decide +kernel

private def box18909_10_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram135_run0.bind (run row18909Orientation.signs 6 0x312021966195659461946453))).map Grid.toRows)
private def box18909_10_gram135_run32 : Option (Grid 12) := box18909_10_gram135_run32Rows.map Grid.ofRows
private theorem box18909_10_gram135_run32_eq : (box18909_10_gram135_run0.bind (run row18909Orientation.signs 6 0x312021966195659461946453)) = box18909_10_gram135_run32 := by decide +kernel

private theorem box18909_10_gram135_run : box18909_10_gram134_left.bind (run row18909Orientation.signs 38 0x31202196619565946194645361526532639163902130321061946593649321536092543190316390213032109253215360929351435190515031213032109253215354915391439190313210) = box18909_10_gram135_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x31202196619565946194645361526532639163902130321061946593649321536092543190316390213032109253215360929351435190515031213032109253215354915391439190313210 box18909_10_gram135_run0_eq (box18909_10_gram135_run32_eq)

def box18909_10_gram135 : Tree 12 := .close 38 0x31202196619565946194645361526532639163902130321061946593649321536092543190316390213032109253215360929351435190515031213032109253215354915391439190313210
private theorem box18909_10_gram135_checked : box18909_10_gram135.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram134_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram135_run (by decide +kernel)

private def box18909_10_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram134_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_10_gram136_run0 : Option (Grid 12) := box18909_10_gram136_run0Rows.map Grid.ofRows
private theorem box18909_10_gram136_run0_eq : (box18909_10_gram134_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_10_gram136_run0 := by decide +kernel

private theorem box18909_10_gram136_run : box18909_10_gram134_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_10_gram136_run0 :=
  box18909_10_gram136_run0_eq

def box18909_10_gram136 : Tree 12 := .close 1 0x9531
private theorem box18909_10_gram136_checked : box18909_10_gram136.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram134_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram136_run (by decide +kernel)

def box18909_10_gram134 : Tree 12 := .split 8 0x21532130321021535391915353919351 1 9 (108050085881483) box18909_10_gram135 box18909_10_gram136
private theorem box18909_10_gram134_checked : box18909_10_gram134.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram133_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram134_run box18909_10_gram134_left_eq box18909_10_gram134_right_eq box18909_10_gram135_checked box18909_10_gram136_checked

private def box18909_10_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram133_right.bind (run row18909Orientation.signs 6 0x917474954395925375915491))).map Grid.toRows)
private def box18909_10_gram137_run0 : Option (Grid 12) := box18909_10_gram137_run0Rows.map Grid.ofRows
private theorem box18909_10_gram137_run0_eq : (box18909_10_gram133_right.bind (run row18909Orientation.signs 6 0x917474954395925375915491)) = box18909_10_gram137_run0 := by decide +kernel

private theorem box18909_10_gram137_run : box18909_10_gram133_right.bind (run row18909Orientation.signs 6 0x917474954395925375915491) = box18909_10_gram137_run0 :=
  box18909_10_gram137_run0_eq

private def box18909_10_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram137_run0 0 0 1 9 (108899294903738) false).map Grid.toRows)
private def box18909_10_gram137_left : Option (Grid 12) := box18909_10_gram137_leftRows.map Grid.ofRows
private theorem box18909_10_gram137_left_eq : splitChild? row18909Orientation.signs box18909_10_gram137_run0 0 0 1 9 (108899294903738) false = box18909_10_gram137_left := by decide +kernel

private def box18909_10_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram137_run0 0 0 1 9 (108899294903738) true).map Grid.toRows)
private def box18909_10_gram137_right : Option (Grid 12) := box18909_10_gram137_rightRows.map Grid.ofRows
private theorem box18909_10_gram137_right_eq : splitChild? row18909Orientation.signs box18909_10_gram137_run0 0 0 1 9 (108899294903738) true = box18909_10_gram137_right := by decide +kernel

private def box18909_10_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram137_left.bind (run row18909Orientation.signs 8 0x92532153213032102153539143919051))).map Grid.toRows)
private def box18909_10_gram138_run0 : Option (Grid 12) := box18909_10_gram138_run0Rows.map Grid.ofRows
private theorem box18909_10_gram138_run0_eq : (box18909_10_gram137_left.bind (run row18909Orientation.signs 8 0x92532153213032102153539143919051)) = box18909_10_gram138_run0 := by decide +kernel

private theorem box18909_10_gram138_run : box18909_10_gram137_left.bind (run row18909Orientation.signs 8 0x92532153213032102153539143919051) = box18909_10_gram138_run0 :=
  box18909_10_gram138_run0_eq

private def box18909_10_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram138_run0 0 0 5 9 (47763369011857) false).map Grid.toRows)
private def box18909_10_gram138_left : Option (Grid 12) := box18909_10_gram138_leftRows.map Grid.ofRows
private theorem box18909_10_gram138_left_eq : splitChild? row18909Orientation.signs box18909_10_gram138_run0 0 0 5 9 (47763369011857) false = box18909_10_gram138_left := by decide +kernel

private def box18909_10_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram138_run0 0 0 5 9 (47763369011857) true).map Grid.toRows)
private def box18909_10_gram138_right : Option (Grid 12) := box18909_10_gram138_rightRows.map Grid.ofRows
private theorem box18909_10_gram138_right_eq : splitChild? row18909Orientation.signs box18909_10_gram138_run0 0 0 5 9 (47763369011857) true = box18909_10_gram138_right := by decide +kernel

private def box18909_10_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram138_left.bind (run row18909Orientation.signs 24 0x216565946194216364536352615265326591639161946593649361932153639263902130321092532153609254915391))).map Grid.toRows)
private def box18909_10_gram139_run0 : Option (Grid 12) := box18909_10_gram139_run0Rows.map Grid.ofRows
private theorem box18909_10_gram139_run0_eq : (box18909_10_gram138_left.bind (run row18909Orientation.signs 24 0x216565946194216364536352615265326591639161946593649361932153639263902130321092532153609254915391)) = box18909_10_gram139_run0 := by decide +kernel

private theorem box18909_10_gram139_run : box18909_10_gram138_left.bind (run row18909Orientation.signs 24 0x216565946194216364536352615265326591639161946593649361932153639263902130321092532153609254915391) = box18909_10_gram139_run0 :=
  box18909_10_gram139_run0_eq

def box18909_10_gram139 : Tree 12 := .close 24 0x216565946194216364536352615265326591639161946593649361932153639263902130321092532153609254915391
private theorem box18909_10_gram139_checked : box18909_10_gram139.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram138_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram139_run (by decide +kernel)

private def box18909_10_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram138_right.bind (run row18909Orientation.signs 21 0x312021966195659461946453615265326591639161946593649361936392639092536092549190513210))).map Grid.toRows)
private def box18909_10_gram140_run0 : Option (Grid 12) := box18909_10_gram140_run0Rows.map Grid.ofRows
private theorem box18909_10_gram140_run0_eq : (box18909_10_gram138_right.bind (run row18909Orientation.signs 21 0x312021966195659461946453615265326591639161946593649361936392639092536092549190513210)) = box18909_10_gram140_run0 := by decide +kernel

private theorem box18909_10_gram140_run : box18909_10_gram138_right.bind (run row18909Orientation.signs 21 0x312021966195659461946453615265326591639161946593649361936392639092536092549190513210) = box18909_10_gram140_run0 :=
  box18909_10_gram140_run0_eq

def box18909_10_gram140 : Tree 12 := .close 21 0x312021966195659461946453615265326591639161946593649361936392639092536092549190513210
private theorem box18909_10_gram140_checked : box18909_10_gram140.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram138_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram140_run (by decide +kernel)

def box18909_10_gram138 : Tree 12 := .split 8 0x92532153213032102153539143919051 5 9 (47763369011857) box18909_10_gram139 box18909_10_gram140
private theorem box18909_10_gram138_checked : box18909_10_gram138.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram137_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram138_run box18909_10_gram138_left_eq box18909_10_gram138_right_eq box18909_10_gram139_checked box18909_10_gram140_checked

private def box18909_10_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram137_right.bind (run row18909Orientation.signs 32 0x54325491539143212130321042962196619491746493619392536392437142316390321074954395719492532153905360927591549153919351905195319031))).map Grid.toRows)
private def box18909_10_gram141_run0 : Option (Grid 12) := box18909_10_gram141_run0Rows.map Grid.ofRows
private theorem box18909_10_gram141_run0_eq : (box18909_10_gram137_right.bind (run row18909Orientation.signs 32 0x54325491539143212130321042962196619491746493619392536392437142316390321074954395719492532153905360927591549153919351905195319031)) = box18909_10_gram141_run0 := by decide +kernel

private theorem box18909_10_gram141_run : box18909_10_gram137_right.bind (run row18909Orientation.signs 32 0x54325491539143212130321042962196619491746493619392536392437142316390321074954395719492532153905360927591549153919351905195319031) = box18909_10_gram141_run0 :=
  box18909_10_gram141_run0_eq

def box18909_10_gram141 : Tree 12 := .close 32 0x54325491539143212130321042962196619491746493619392536392437142316390321074954395719492532153905360927591549153919351905195319031
private theorem box18909_10_gram141_checked : box18909_10_gram141.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram137_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram141_run (by decide +kernel)

def box18909_10_gram137 : Tree 12 := .split 6 0x917474954395925375915491 1 9 (108899294903738) box18909_10_gram138 box18909_10_gram141
private theorem box18909_10_gram137_checked : box18909_10_gram137.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram133_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram137_run box18909_10_gram137_left_eq box18909_10_gram137_right_eq box18909_10_gram138_checked box18909_10_gram141_checked

def box18909_10_gram133 : Tree 12 := .split 9 0x917474957591549191747495759154919174 3 9 (-53442527662505) box18909_10_gram134 box18909_10_gram137
private theorem box18909_10_gram133_checked : box18909_10_gram133.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram129_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram133_run box18909_10_gram133_left_eq box18909_10_gram133_right_eq box18909_10_gram134_checked box18909_10_gram137_checked

def box18909_10_gram129 : Tree 12 := .split 1 0x4251 5 9 (30519792312927) box18909_10_gram130 box18909_10_gram133
theorem box18909_10_gram129_checked : box18909_10_gram129.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram51_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram129_run box18909_10_gram129_left_eq box18909_10_gram129_right_eq box18909_10_gram130_checked box18909_10_gram133_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
