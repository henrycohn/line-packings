module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

/-! # Gram checks for row 18909 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_5_gram240_run : box18909_5_gram226_right.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram226_right :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram226_right

private def box18909_5_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram226_right 0 0 5 9 (162701018544434) false).map Grid.toRows)
private def box18909_5_gram240_left : Option (Grid 12) := box18909_5_gram240_leftRows.map Grid.ofRows
private theorem box18909_5_gram240_left_eq : splitChild? row18909Orientation.signs box18909_5_gram226_right 0 0 5 9 (162701018544434) false = box18909_5_gram240_left := by decide +kernel

private def box18909_5_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram226_right 0 0 5 9 (162701018544434) true).map Grid.toRows)
private def box18909_5_gram240_right : Option (Grid 12) := box18909_5_gram240_rightRows.map Grid.ofRows
private theorem box18909_5_gram240_right_eq : splitChild? row18909Orientation.signs box18909_5_gram226_right 0 0 5 9 (162701018544434) true = box18909_5_gram240_right := by decide +kernel

private def box18909_5_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram240_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_5_gram241_run0 : Option (Grid 12) := box18909_5_gram241_run0Rows.map Grid.ofRows
private theorem box18909_5_gram241_run0_eq : (box18909_5_gram240_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_5_gram241_run0 := by decide +kernel

private theorem box18909_5_gram241_run : box18909_5_gram240_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_5_gram241_run0 :=
  box18909_5_gram241_run0_eq

private def box18909_5_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram241_run0 0 0 1 9 (110426758263171) false).map Grid.toRows)
private def box18909_5_gram241_left : Option (Grid 12) := box18909_5_gram241_leftRows.map Grid.ofRows
private theorem box18909_5_gram241_left_eq : splitChild? row18909Orientation.signs box18909_5_gram241_run0 0 0 1 9 (110426758263171) false = box18909_5_gram241_left := by decide +kernel

private def box18909_5_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram241_run0 0 0 1 9 (110426758263171) true).map Grid.toRows)
private def box18909_5_gram241_right : Option (Grid 12) := box18909_5_gram241_rightRows.map Grid.ofRows
private theorem box18909_5_gram241_right_eq : splitChild? row18909Orientation.signs box18909_5_gram241_run0 0 0 1 9 (110426758263171) true = box18909_5_gram241_right := by decide +kernel

private def box18909_5_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram241_left.bind (run row18909Orientation.signs 2 0x54919031))).map Grid.toRows)
private def box18909_5_gram242_run0 : Option (Grid 12) := box18909_5_gram242_run0Rows.map Grid.ofRows
private theorem box18909_5_gram242_run0_eq : (box18909_5_gram241_left.bind (run row18909Orientation.signs 2 0x54919031)) = box18909_5_gram242_run0 := by decide +kernel

private theorem box18909_5_gram242_run : box18909_5_gram241_left.bind (run row18909Orientation.signs 2 0x54919031) = box18909_5_gram242_run0 :=
  box18909_5_gram242_run0_eq

private def box18909_5_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram242_run0 0 0 3 9 (-42361172280489) false).map Grid.toRows)
private def box18909_5_gram242_left : Option (Grid 12) := box18909_5_gram242_leftRows.map Grid.ofRows
private theorem box18909_5_gram242_left_eq : splitChild? row18909Orientation.signs box18909_5_gram242_run0 0 0 3 9 (-42361172280489) false = box18909_5_gram242_left := by decide +kernel

private def box18909_5_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram242_run0 0 0 3 9 (-42361172280489) true).map Grid.toRows)
private def box18909_5_gram242_right : Option (Grid 12) := box18909_5_gram242_rightRows.map Grid.ofRows
private theorem box18909_5_gram242_right_eq : splitChild? row18909Orientation.signs box18909_5_gram242_run0 0 0 3 9 (-42361172280489) true = box18909_5_gram242_right := by decide +kernel

private def box18909_5_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram242_left.bind (run row18909Orientation.signs 4 0x4251819371939031))).map Grid.toRows)
private def box18909_5_gram243_run0 : Option (Grid 12) := box18909_5_gram243_run0Rows.map Grid.ofRows
private theorem box18909_5_gram243_run0_eq : (box18909_5_gram242_left.bind (run row18909Orientation.signs 4 0x4251819371939031)) = box18909_5_gram243_run0 := by decide +kernel

private theorem box18909_5_gram243_run : box18909_5_gram242_left.bind (run row18909Orientation.signs 4 0x4251819371939031) = box18909_5_gram243_run0 :=
  box18909_5_gram243_run0_eq

private def box18909_5_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram243_run0 0 0 5 9 (145759225376878) false).map Grid.toRows)
private def box18909_5_gram243_left : Option (Grid 12) := box18909_5_gram243_leftRows.map Grid.ofRows
private theorem box18909_5_gram243_left_eq : splitChild? row18909Orientation.signs box18909_5_gram243_run0 0 0 5 9 (145759225376878) false = box18909_5_gram243_left := by decide +kernel

private def box18909_5_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram243_run0 0 0 5 9 (145759225376878) true).map Grid.toRows)
private def box18909_5_gram243_right : Option (Grid 12) := box18909_5_gram243_rightRows.map Grid.ofRows
private theorem box18909_5_gram243_right_eq : splitChild? row18909Orientation.signs box18909_5_gram243_run0 0 0 5 9 (145759225376878) true = box18909_5_gram243_right := by decide +kernel

private def box18909_5_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram243_left.bind (run row18909Orientation.signs 32 0x92a52193925360926052a251905150212130321092a521303210a1952193a971a951a2512130321092a5a1952193a971a2512130321092a5a19521939253a971a951a25121303210a19521939253a971a95121303210a19521939253a971a95121303210a19521939253a971a95163954395a195))).map Grid.toRows)
private def box18909_5_gram244_run0 : Option (Grid 12) := box18909_5_gram244_run0Rows.map Grid.ofRows
private theorem box18909_5_gram244_run0_eq : (box18909_5_gram243_left.bind (run row18909Orientation.signs 32 0x92a52193925360926052a251905150212130321092a521303210a1952193a971a951a2512130321092a5a1952193a971a2512130321092a5a19521939253a971a951a25121303210a19521939253a971a95121303210a19521939253a971a95121303210a19521939253a971a95163954395a195)) = box18909_5_gram244_run0 := by decide +kernel

private def box18909_5_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram244_run0.bind (run row18909Orientation.signs 26 0x92a52193925360926052a251905150212130321092a521303210a1952193a971a951a2512130321092a5a1952193a971a2512130))).map Grid.toRows)
private def box18909_5_gram244_run32 : Option (Grid 12) := box18909_5_gram244_run32Rows.map Grid.ofRows
private theorem box18909_5_gram244_run32_eq : (box18909_5_gram244_run0.bind (run row18909Orientation.signs 26 0x92a52193925360926052a251905150212130321092a521303210a1952193a971a951a2512130321092a5a1952193a971a2512130)) = box18909_5_gram244_run32 := by decide +kernel

private theorem box18909_5_gram244_run : box18909_5_gram243_left.bind (run row18909Orientation.signs 58 0x92a52193925360926052a251905150212130321092a521303210a1952193a971a951a2512130321092a5a1952193a971a2512130321092a5a19521939253a971a951a25121303210a19521939253a971a95121303210a19521939253a971a95121303210a19521939253a971a95163954395a195) = box18909_5_gram244_run32 :=
  run_from_eq row18909Orientation.signs 32 26 0x92a52193925360926052a251905150212130321092a521303210a1952193a971a951a2512130321092a5a1952193a971a2512130321092a5a19521939253a971a951a25121303210a19521939253a971a95121303210a19521939253a971a95121303210a19521939253a971a95163954395a195 box18909_5_gram244_run0_eq (box18909_5_gram244_run32_eq)

private def box18909_5_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram244_run32 0 0 1 9 (95813112385910) false).map Grid.toRows)
private def box18909_5_gram244_left : Option (Grid 12) := box18909_5_gram244_leftRows.map Grid.ofRows
private theorem box18909_5_gram244_left_eq : splitChild? row18909Orientation.signs box18909_5_gram244_run32 0 0 1 9 (95813112385910) false = box18909_5_gram244_left := by decide +kernel

private def box18909_5_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram244_run32 0 0 1 9 (95813112385910) true).map Grid.toRows)
private def box18909_5_gram244_right : Option (Grid 12) := box18909_5_gram244_rightRows.map Grid.ofRows
private theorem box18909_5_gram244_right_eq : splitChild? row18909Orientation.signs box18909_5_gram244_run32 0 0 1 9 (95813112385910) true = box18909_5_gram244_right := by decide +kernel

private def box18909_5_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram244_left.bind (run row18909Orientation.signs 21 0x94329241324192314231432121303210429692a52193645392536532549153914391a971a95192316390))).map Grid.toRows)
private def box18909_5_gram245_run0 : Option (Grid 12) := box18909_5_gram245_run0Rows.map Grid.ofRows
private theorem box18909_5_gram245_run0_eq : (box18909_5_gram244_left.bind (run row18909Orientation.signs 21 0x94329241324192314231432121303210429692a52193645392536532549153914391a971a95192316390)) = box18909_5_gram245_run0 := by decide +kernel

private theorem box18909_5_gram245_run : box18909_5_gram244_left.bind (run row18909Orientation.signs 21 0x94329241324192314231432121303210429692a52193645392536532549153914391a971a95192316390) = box18909_5_gram245_run0 :=
  box18909_5_gram245_run0_eq

def box18909_5_gram245 : Tree 12 := .close 21 0x94329241324192314231432121303210429692a52193645392536532549153914391a971a95192316390
private theorem box18909_5_gram245_checked : box18909_5_gram245.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram244_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram245_run (by decide +kernel)

private def box18909_5_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram244_right.bind (run row18909Orientation.signs 32 0x82baa2b8b298a8b682b6b9a6b2a6a2658693659392636532a6916391a971a9615361a2618631a62163213290a840984082402130429692a5a19561942193a0936152a0526532a691a491a3916391a291a971a951a4516451905142314031502163908290329021303210a39792a5a1956194719321936453925381436092615260526532549153914391a291a9519051984190315021639021303210))).map Grid.toRows)
private def box18909_5_gram246_run0 : Option (Grid 12) := box18909_5_gram246_run0Rows.map Grid.ofRows
private theorem box18909_5_gram246_run0_eq : (box18909_5_gram244_right.bind (run row18909Orientation.signs 32 0x82baa2b8b298a8b682b6b9a6b2a6a2658693659392636532a6916391a971a9615361a2618631a62163213290a840984082402130429692a5a19561942193a0936152a0526532a691a491a3916391a291a971a951a4516451905142314031502163908290329021303210a39792a5a1956194719321936453925381436092615260526532549153914391a291a9519051984190315021639021303210)) = box18909_5_gram246_run0 := by decide +kernel

private def box18909_5_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram246_run0.bind (run row18909Orientation.signs 32 0x82baa2b8b298a8b682b6b9a6b2a6a2658693659392636532a6916391a971a9615361a2618631a62163213290a840984082402130429692a5a19561942193a0936152a0526532a691a491a3916391a291a971a951a451645190514231))).map Grid.toRows)
private def box18909_5_gram246_run32 : Option (Grid 12) := box18909_5_gram246_run32Rows.map Grid.ofRows
private theorem box18909_5_gram246_run32_eq : (box18909_5_gram246_run0.bind (run row18909Orientation.signs 32 0x82baa2b8b298a8b682b6b9a6b2a6a2658693659392636532a6916391a971a9615361a2618631a62163213290a840984082402130429692a5a19561942193a0936152a0526532a691a491a3916391a291a971a951a451645190514231)) = box18909_5_gram246_run32 := by decide +kernel

private def box18909_5_gram246_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram246_run32.bind (run row18909Orientation.signs 14 0x82baa2b8b298a8b682b6b9a6b2a6a2658693659392636532a6916391))).map Grid.toRows)
private def box18909_5_gram246_run64 : Option (Grid 12) := box18909_5_gram246_run64Rows.map Grid.ofRows
private theorem box18909_5_gram246_run64_eq : (box18909_5_gram246_run32.bind (run row18909Orientation.signs 14 0x82baa2b8b298a8b682b6b9a6b2a6a2658693659392636532a6916391)) = box18909_5_gram246_run64 := by decide +kernel

private theorem box18909_5_gram246_run : box18909_5_gram244_right.bind (run row18909Orientation.signs 78 0x82baa2b8b298a8b682b6b9a6b2a6a2658693659392636532a6916391a971a9615361a2618631a62163213290a840984082402130429692a5a19561942193a0936152a0526532a691a491a3916391a291a971a951a4516451905142314031502163908290329021303210a39792a5a1956194719321936453925381436092615260526532549153914391a291a9519051984190315021639021303210) = box18909_5_gram246_run64 :=
  run_from_eq row18909Orientation.signs 32 46 0x82baa2b8b298a8b682b6b9a6b2a6a2658693659392636532a6916391a971a9615361a2618631a62163213290a840984082402130429692a5a19561942193a0936152a0526532a691a491a3916391a291a971a951a4516451905142314031502163908290329021303210a39792a5a1956194719321936453925381436092615260526532549153914391a291a9519051984190315021639021303210 box18909_5_gram246_run0_eq (run_from_eq row18909Orientation.signs 32 14 0x82baa2b8b298a8b682b6b9a6b2a6a2658693659392636532a6916391a971a9615361a2618631a62163213290a840984082402130429692a5a19561942193a0936152a0526532a691a491a3916391a291a971a951a451645190514231 box18909_5_gram246_run32_eq (box18909_5_gram246_run64_eq))

def box18909_5_gram246 : Tree 12 := .close 78 0x82baa2b8b298a8b682b6b9a6b2a6a2658693659392636532a6916391a971a9615361a2618631a62163213290a840984082402130429692a5a19561942193a0936152a0526532a691a491a3916391a291a971a951a4516451905142314031502163908290329021303210a39792a5a1956194719321936453925381436092615260526532549153914391a291a9519051984190315021639021303210
private theorem box18909_5_gram246_checked : box18909_5_gram246.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram244_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram246_run (by decide +kernel)

def box18909_5_gram244 : Tree 12 := .split 58 0x92a52193925360926052a251905150212130321092a521303210a1952193a971a951a2512130321092a5a1952193a971a2512130321092a5a19521939253a971a951a25121303210a19521939253a971a95121303210a19521939253a971a95121303210a19521939253a971a95163954395a195 1 9 (95813112385910) box18909_5_gram245 box18909_5_gram246
private theorem box18909_5_gram244_checked : box18909_5_gram244.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram243_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram244_run box18909_5_gram244_left_eq box18909_5_gram244_right_eq box18909_5_gram245_checked box18909_5_gram246_checked

private def box18909_5_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram243_right.bind (run row18909Orientation.signs 30 0x615265326391632121303210619421939253615265326451639021303210219392536152605265329051502163902130321063956195219392535491))).map Grid.toRows)
private def box18909_5_gram247_run0 : Option (Grid 12) := box18909_5_gram247_run0Rows.map Grid.ofRows
private theorem box18909_5_gram247_run0_eq : (box18909_5_gram243_right.bind (run row18909Orientation.signs 30 0x615265326391632121303210619421939253615265326451639021303210219392536152605265329051502163902130321063956195219392535491)) = box18909_5_gram247_run0 := by decide +kernel

private theorem box18909_5_gram247_run : box18909_5_gram243_right.bind (run row18909Orientation.signs 30 0x615265326391632121303210619421939253615265326451639021303210219392536152605265329051502163902130321063956195219392535491) = box18909_5_gram247_run0 :=
  box18909_5_gram247_run0_eq

def box18909_5_gram247 : Tree 12 := .close 30 0x615265326391632121303210619421939253615265326451639021303210219392536152605265329051502163902130321063956195219392535491
private theorem box18909_5_gram247_checked : box18909_5_gram247.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram243_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram247_run (by decide +kernel)

def box18909_5_gram243 : Tree 12 := .split 4 0x4251819371939031 5 9 (145759225376878) box18909_5_gram244 box18909_5_gram247
private theorem box18909_5_gram243_checked : box18909_5_gram243.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram242_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram243_run box18909_5_gram243_left_eq box18909_5_gram243_right_eq box18909_5_gram244_checked box18909_5_gram247_checked

private def box18909_5_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram242_right.bind (run row18909Orientation.signs 15 0x619464936392619261529132925192312130321043956593219392536390))).map Grid.toRows)
private def box18909_5_gram248_run0 : Option (Grid 12) := box18909_5_gram248_run0Rows.map Grid.ofRows
private theorem box18909_5_gram248_run0_eq : (box18909_5_gram242_right.bind (run row18909Orientation.signs 15 0x619464936392619261529132925192312130321043956593219392536390)) = box18909_5_gram248_run0 := by decide +kernel

private theorem box18909_5_gram248_run : box18909_5_gram242_right.bind (run row18909Orientation.signs 15 0x619464936392619261529132925192312130321043956593219392536390) = box18909_5_gram248_run0 :=
  box18909_5_gram248_run0_eq

def box18909_5_gram248 : Tree 12 := .close 15 0x619464936392619261529132925192312130321043956593219392536390
private theorem box18909_5_gram248_checked : box18909_5_gram248.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram242_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram248_run (by decide +kernel)

def box18909_5_gram242 : Tree 12 := .split 2 0x54919031 3 9 (-42361172280489) box18909_5_gram243 box18909_5_gram248
private theorem box18909_5_gram242_checked : box18909_5_gram242.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram241_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram242_run box18909_5_gram242_left_eq box18909_5_gram242_right_eq box18909_5_gram243_checked box18909_5_gram248_checked

private def box18909_5_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram241_right.bind (run row18909Orientation.signs 15 0x917474914351917474915491917474919174749143714251983181947194))).map Grid.toRows)
private def box18909_5_gram249_run0 : Option (Grid 12) := box18909_5_gram249_run0Rows.map Grid.ofRows
private theorem box18909_5_gram249_run0_eq : (box18909_5_gram241_right.bind (run row18909Orientation.signs 15 0x917474914351917474915491917474919174749143714251983181947194)) = box18909_5_gram249_run0 := by decide +kernel

private theorem box18909_5_gram249_run : box18909_5_gram241_right.bind (run row18909Orientation.signs 15 0x917474914351917474915491917474919174749143714251983181947194) = box18909_5_gram249_run0 :=
  box18909_5_gram249_run0_eq

private def box18909_5_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram249_run0 0 0 3 9 (-42361172280489) false).map Grid.toRows)
private def box18909_5_gram249_left : Option (Grid 12) := box18909_5_gram249_leftRows.map Grid.ofRows
private theorem box18909_5_gram249_left_eq : splitChild? row18909Orientation.signs box18909_5_gram249_run0 0 0 3 9 (-42361172280489) false = box18909_5_gram249_left := by decide +kernel

private def box18909_5_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram249_run0 0 0 3 9 (-42361172280489) true).map Grid.toRows)
private def box18909_5_gram249_right : Option (Grid 12) := box18909_5_gram249_rightRows.map Grid.ofRows
private theorem box18909_5_gram249_right_eq : splitChild? row18909Orientation.signs box18909_5_gram249_run0 0 0 3 9 (-42361172280489) true = box18909_5_gram249_right := by decide +kernel

private def box18909_5_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram249_left.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_5_gram250_run0 : Option (Grid 12) := box18909_5_gram250_run0Rows.map Grid.ofRows
private theorem box18909_5_gram250_run0_eq : (box18909_5_gram249_left.bind (run row18909Orientation.signs 1 0x9031)) = box18909_5_gram250_run0 := by decide +kernel

private theorem box18909_5_gram250_run : box18909_5_gram249_left.bind (run row18909Orientation.signs 1 0x9031) = box18909_5_gram250_run0 :=
  box18909_5_gram250_run0_eq

private def box18909_5_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram250_run0 0 0 5 9 (145759225376878) false).map Grid.toRows)
private def box18909_5_gram250_left : Option (Grid 12) := box18909_5_gram250_leftRows.map Grid.ofRows
private theorem box18909_5_gram250_left_eq : splitChild? row18909Orientation.signs box18909_5_gram250_run0 0 0 5 9 (145759225376878) false = box18909_5_gram250_left := by decide +kernel

private def box18909_5_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram250_run0 0 0 5 9 (145759225376878) true).map Grid.toRows)
private def box18909_5_gram250_right : Option (Grid 12) := box18909_5_gram250_rightRows.map Grid.ofRows
private theorem box18909_5_gram250_right_eq : splitChild? row18909Orientation.signs box18909_5_gram250_run0 0 0 5 9 (145759225376878) true = box18909_5_gram250_right := by decide +kernel

private def box18909_5_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram250_left.bind (run row18909Orientation.signs 17 0xa195a971a195a971a195a971a1956532a971639072906395a1957093925354919051))).map Grid.toRows)
private def box18909_5_gram251_run0 : Option (Grid 12) := box18909_5_gram251_run0Rows.map Grid.ofRows
private theorem box18909_5_gram251_run0_eq : (box18909_5_gram250_left.bind (run row18909Orientation.signs 17 0xa195a971a195a971a195a971a1956532a971639072906395a1957093925354919051)) = box18909_5_gram251_run0 := by decide +kernel

private theorem box18909_5_gram251_run : box18909_5_gram250_left.bind (run row18909Orientation.signs 17 0xa195a971a195a971a195a971a1956532a971639072906395a1957093925354919051) = box18909_5_gram251_run0 :=
  box18909_5_gram251_run0_eq

private def box18909_5_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram251_run0 0 0 3 9 (-54049981301891) false).map Grid.toRows)
private def box18909_5_gram251_left : Option (Grid 12) := box18909_5_gram251_leftRows.map Grid.ofRows
private theorem box18909_5_gram251_left_eq : splitChild? row18909Orientation.signs box18909_5_gram251_run0 0 0 3 9 (-54049981301891) false = box18909_5_gram251_left := by decide +kernel

private def box18909_5_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram251_run0 0 0 3 9 (-54049981301891) true).map Grid.toRows)
private def box18909_5_gram251_right : Option (Grid 12) := box18909_5_gram251_rightRows.map Grid.ofRows
private theorem box18909_5_gram251_right_eq : splitChild? row18909Orientation.signs box18909_5_gram251_run0 0 0 3 9 (-54049981301891) true = box18909_5_gram251_right := by decide +kernel

private def box18909_5_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram251_left.bind (run row18909Orientation.signs 32 0x3296925353626321639021303210219492639253603163216390213032104296619421949253639164714271605132902130429672a561947693645392536152605265326391a2715031639032907210539772a561947593a29370936453925375a14391a9719031))).map Grid.toRows)
private def box18909_5_gram252_run0 : Option (Grid 12) := box18909_5_gram252_run0Rows.map Grid.ofRows
private theorem box18909_5_gram252_run0_eq : (box18909_5_gram251_left.bind (run row18909Orientation.signs 32 0x3296925353626321639021303210219492639253603163216390213032104296619421949253639164714271605132902130429672a561947693645392536152605265326391a2715031639032907210539772a561947593a29370936453925375a14391a9719031)) = box18909_5_gram252_run0 := by decide +kernel

private def box18909_5_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram252_run0.bind (run row18909Orientation.signs 20 0x32969253536263216390213032102194926392536031632163902130321042966194219492536391))).map Grid.toRows)
private def box18909_5_gram252_run32 : Option (Grid 12) := box18909_5_gram252_run32Rows.map Grid.ofRows
private theorem box18909_5_gram252_run32_eq : (box18909_5_gram252_run0.bind (run row18909Orientation.signs 20 0x32969253536263216390213032102194926392536031632163902130321042966194219492536391)) = box18909_5_gram252_run32 := by decide +kernel

private theorem box18909_5_gram252_run : box18909_5_gram251_left.bind (run row18909Orientation.signs 52 0x3296925353626321639021303210219492639253603163216390213032104296619421949253639164714271605132902130429672a561947693645392536152605265326391a2715031639032907210539772a561947593a29370936453925375a14391a9719031) = box18909_5_gram252_run32 :=
  run_from_eq row18909Orientation.signs 32 20 0x3296925353626321639021303210219492639253603163216390213032104296619421949253639164714271605132902130429672a561947693645392536152605265326391a2715031639032907210539772a561947593a29370936453925375a14391a9719031 box18909_5_gram252_run0_eq (box18909_5_gram252_run32_eq)

def box18909_5_gram252 : Tree 12 := .close 52 0x3296925353626321639021303210219492639253603163216390213032104296619421949253639164714271605132902130429672a561947693645392536152605265326391a2715031639032907210539772a561947593a29370936453925375a14391a9719031
private theorem box18909_5_gram252_checked : box18909_5_gram252.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram251_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram252_run (by decide +kernel)

private def box18909_5_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram251_right.bind (run row18909Orientation.signs 32 0x219492539362536291626152653253419241423163214321639021303210429661942194609492536052647142315021213032104296619421946093645392536152653276a176916391423140316390329021304296a195619464539253615265324391a971903163903290))).map Grid.toRows)
private def box18909_5_gram253_run0 : Option (Grid 12) := box18909_5_gram253_run0Rows.map Grid.ofRows
private theorem box18909_5_gram253_run0_eq : (box18909_5_gram251_right.bind (run row18909Orientation.signs 32 0x219492539362536291626152653253419241423163214321639021303210429661942194609492536052647142315021213032104296619421946093645392536152653276a176916391423140316390329021304296a195619464539253615265324391a971903163903290)) = box18909_5_gram253_run0 := by decide +kernel

private def box18909_5_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram253_run0.bind (run row18909Orientation.signs 22 0x2194925393625362916261526532534192414231632143216390213032104296619421946094925360526471))).map Grid.toRows)
private def box18909_5_gram253_run32 : Option (Grid 12) := box18909_5_gram253_run32Rows.map Grid.ofRows
private theorem box18909_5_gram253_run32_eq : (box18909_5_gram253_run0.bind (run row18909Orientation.signs 22 0x2194925393625362916261526532534192414231632143216390213032104296619421946094925360526471)) = box18909_5_gram253_run32 := by decide +kernel

private theorem box18909_5_gram253_run : box18909_5_gram251_right.bind (run row18909Orientation.signs 54 0x219492539362536291626152653253419241423163214321639021303210429661942194609492536052647142315021213032104296619421946093645392536152653276a176916391423140316390329021304296a195619464539253615265324391a971903163903290) = box18909_5_gram253_run32 :=
  run_from_eq row18909Orientation.signs 32 22 0x219492539362536291626152653253419241423163214321639021303210429661942194609492536052647142315021213032104296619421946093645392536152653276a176916391423140316390329021304296a195619464539253615265324391a971903163903290 box18909_5_gram253_run0_eq (box18909_5_gram253_run32_eq)

def box18909_5_gram253 : Tree 12 := .close 54 0x219492539362536291626152653253419241423163214321639021303210429661942194609492536052647142315021213032104296619421946093645392536152653276a176916391423140316390329021304296a195619464539253615265324391a971903163903290
private theorem box18909_5_gram253_checked : box18909_5_gram253.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram251_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram253_run (by decide +kernel)

def box18909_5_gram251 : Tree 12 := .split 17 0xa195a971a195a971a195a971a1956532a971639072906395a1957093925354919051 3 9 (-54049981301891) box18909_5_gram252 box18909_5_gram253
private theorem box18909_5_gram251_checked : box18909_5_gram251.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram250_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram251_run box18909_5_gram251_left_eq box18909_5_gram251_right_eq box18909_5_gram252_checked box18909_5_gram253_checked

private def box18909_5_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram250_right.bind (run row18909Orientation.signs 23 0x92a5a195a29375a1a4917291a971a951a195a971a951a397a195a971a47172516395a19575939253759154919051))).map Grid.toRows)
private def box18909_5_gram254_run0 : Option (Grid 12) := box18909_5_gram254_run0Rows.map Grid.ofRows
private theorem box18909_5_gram254_run0_eq : (box18909_5_gram250_right.bind (run row18909Orientation.signs 23 0x92a5a195a29375a1a4917291a971a951a195a971a951a397a195a971a47172516395a19575939253759154919051)) = box18909_5_gram254_run0 := by decide +kernel

private theorem box18909_5_gram254_run : box18909_5_gram250_right.bind (run row18909Orientation.signs 23 0x92a5a195a29375a1a4917291a971a951a195a971a951a397a195a971a47172516395a19575939253759154919051) = box18909_5_gram254_run0 :=
  box18909_5_gram254_run0_eq

private def box18909_5_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram254_run0 0 0 3 9 (-54049981301891) false).map Grid.toRows)
private def box18909_5_gram254_left : Option (Grid 12) := box18909_5_gram254_leftRows.map Grid.ofRows
private theorem box18909_5_gram254_left_eq : splitChild? row18909Orientation.signs box18909_5_gram254_run0 0 0 3 9 (-54049981301891) false = box18909_5_gram254_left := by decide +kernel

private def box18909_5_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram254_run0 0 0 3 9 (-54049981301891) true).map Grid.toRows)
private def box18909_5_gram254_right : Option (Grid 12) := box18909_5_gram254_rightRows.map Grid.ofRows
private theorem box18909_5_gram254_right_eq : splitChild? row18909Orientation.signs box18909_5_gram254_run0 0 0 3 9 (-54049981301891) true = box18909_5_gram254_right := by decide +kernel

private def box18909_5_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram254_left.bind (run row18909Orientation.signs 25 0x6321213063106194609464536152605265326390329021306395605265329051503140316390329053977593925343919031))).map Grid.toRows)
private def box18909_5_gram255_run0 : Option (Grid 12) := box18909_5_gram255_run0Rows.map Grid.ofRows
private theorem box18909_5_gram255_run0_eq : (box18909_5_gram254_left.bind (run row18909Orientation.signs 25 0x6321213063106194609464536152605265326390329021306395605265329051503140316390329053977593925343919031)) = box18909_5_gram255_run0 := by decide +kernel

private theorem box18909_5_gram255_run : box18909_5_gram254_left.bind (run row18909Orientation.signs 25 0x6321213063106194609464536152605265326390329021306395605265329051503140316390329053977593925343919031) = box18909_5_gram255_run0 :=
  box18909_5_gram255_run0_eq

def box18909_5_gram255 : Tree 12 := .close 25 0x6321213063106194609464536152605265326390329021306395605265329051503140316390329053977593925343919031
private theorem box18909_5_gram255_checked : box18909_5_gram255.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram254_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram255_run (by decide +kernel)

private def box18909_5_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram254_right.bind (run row18909Orientation.signs 32 0x813232512130532082baa2b8b298329882b6b2a6b986a26586938293819392635062653260a16391a071a62163213290a8409840213061948093709392536152a0526532a6916391a271645190515021639032909840213072a56194729364539253215360926152605265324031502163903290213053977593a29392532153439190313290))).map Grid.toRows)
private def box18909_5_gram256_run0 : Option (Grid 12) := box18909_5_gram256_run0Rows.map Grid.ofRows
private theorem box18909_5_gram256_run0_eq : (box18909_5_gram254_right.bind (run row18909Orientation.signs 32 0x813232512130532082baa2b8b298329882b6b2a6b986a26586938293819392635062653260a16391a071a62163213290a8409840213061948093709392536152a0526532a6916391a271645190515021639032909840213072a56194729364539253215360926152605265324031502163903290213053977593a29392532153439190313290)) = box18909_5_gram256_run0 := by decide +kernel

private def box18909_5_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram256_run0.bind (run row18909Orientation.signs 32 0x813232512130532082baa2b8b298329882b6b2a6b986a26586938293819392635062653260a16391a071a62163213290a8409840213061948093709392536152a0526532a691))).map Grid.toRows)
private def box18909_5_gram256_run32 : Option (Grid 12) := box18909_5_gram256_run32Rows.map Grid.ofRows
private theorem box18909_5_gram256_run32_eq : (box18909_5_gram256_run0.bind (run row18909Orientation.signs 32 0x813232512130532082baa2b8b298329882b6b2a6b986a26586938293819392635062653260a16391a071a62163213290a8409840213061948093709392536152a0526532a691)) = box18909_5_gram256_run32 := by decide +kernel

private def box18909_5_gram256_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram256_run32.bind (run row18909Orientation.signs 3 0x813232512130))).map Grid.toRows)
private def box18909_5_gram256_run64 : Option (Grid 12) := box18909_5_gram256_run64Rows.map Grid.ofRows
private theorem box18909_5_gram256_run64_eq : (box18909_5_gram256_run32.bind (run row18909Orientation.signs 3 0x813232512130)) = box18909_5_gram256_run64 := by decide +kernel

private theorem box18909_5_gram256_run : box18909_5_gram254_right.bind (run row18909Orientation.signs 67 0x813232512130532082baa2b8b298329882b6b2a6b986a26586938293819392635062653260a16391a071a62163213290a8409840213061948093709392536152a0526532a6916391a271645190515021639032909840213072a56194729364539253215360926152605265324031502163903290213053977593a29392532153439190313290) = box18909_5_gram256_run64 :=
  run_from_eq row18909Orientation.signs 32 35 0x813232512130532082baa2b8b298329882b6b2a6b986a26586938293819392635062653260a16391a071a62163213290a8409840213061948093709392536152a0526532a6916391a271645190515021639032909840213072a56194729364539253215360926152605265324031502163903290213053977593a29392532153439190313290 box18909_5_gram256_run0_eq (run_from_eq row18909Orientation.signs 32 3 0x813232512130532082baa2b8b298329882b6b2a6b986a26586938293819392635062653260a16391a071a62163213290a8409840213061948093709392536152a0526532a691 box18909_5_gram256_run32_eq (box18909_5_gram256_run64_eq))

def box18909_5_gram256 : Tree 12 := .close 67 0x813232512130532082baa2b8b298329882b6b2a6b986a26586938293819392635062653260a16391a071a62163213290a8409840213061948093709392536152a0526532a6916391a271645190515021639032909840213072a56194729364539253215360926152605265324031502163903290213053977593a29392532153439190313290
private theorem box18909_5_gram256_checked : box18909_5_gram256.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram254_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram256_run (by decide +kernel)

def box18909_5_gram254 : Tree 12 := .split 23 0x92a5a195a29375a1a4917291a971a951a195a971a951a397a195a971a47172516395a19575939253759154919051 3 9 (-54049981301891) box18909_5_gram255 box18909_5_gram256
private theorem box18909_5_gram254_checked : box18909_5_gram254.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram250_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram254_run box18909_5_gram254_left_eq box18909_5_gram254_right_eq box18909_5_gram255_checked box18909_5_gram256_checked

def box18909_5_gram250 : Tree 12 := .split 1 0x9031 5 9 (145759225376878) box18909_5_gram251 box18909_5_gram254
private theorem box18909_5_gram250_checked : box18909_5_gram250.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram249_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram250_run box18909_5_gram250_left_eq box18909_5_gram250_right_eq box18909_5_gram251_checked box18909_5_gram254_checked

private def box18909_5_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram249_right.bind (run row18909Orientation.signs 31 0x4296219392532130321021939253213032102193925321303210219392532130321021939253213032102193925332104031213032102193925343919031))).map Grid.toRows)
private def box18909_5_gram257_run0 : Option (Grid 12) := box18909_5_gram257_run0Rows.map Grid.ofRows
private theorem box18909_5_gram257_run0_eq : (box18909_5_gram249_right.bind (run row18909Orientation.signs 31 0x4296219392532130321021939253213032102193925321303210219392532130321021939253213032102193925332104031213032102193925343919031)) = box18909_5_gram257_run0 := by decide +kernel

private theorem box18909_5_gram257_run : box18909_5_gram249_right.bind (run row18909Orientation.signs 31 0x4296219392532130321021939253213032102193925321303210219392532130321021939253213032102193925332104031213032102193925343919031) = box18909_5_gram257_run0 :=
  box18909_5_gram257_run0_eq

private def box18909_5_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram257_run0 0 0 5 9 (145759225376878) false).map Grid.toRows)
private def box18909_5_gram257_left : Option (Grid 12) := box18909_5_gram257_leftRows.map Grid.ofRows
private theorem box18909_5_gram257_left_eq : splitChild? row18909Orientation.signs box18909_5_gram257_run0 0 0 5 9 (145759225376878) false = box18909_5_gram257_left := by decide +kernel

private def box18909_5_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram257_run0 0 0 5 9 (145759225376878) true).map Grid.toRows)
private def box18909_5_gram257_right : Option (Grid 12) := box18909_5_gram257_rightRows.map Grid.ofRows
private theorem box18909_5_gram257_right_eq : splitChild? row18909Orientation.signs box18909_5_gram257_run0 0 0 5 9 (145759225376878) true = box18909_5_gram257_right := by decide +kernel

private def box18909_5_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram257_left.bind (run row18909Orientation.signs 32 0x936263426432639142314321639021303210429661942194645392536052653263919051423150216390213032104296619421949253649260529051423150212130321042962194925364924231329021304296925364929051423150213290213032104296219392536492549190514231502121303210))).map Grid.toRows)
private def box18909_5_gram258_run0 : Option (Grid 12) := box18909_5_gram258_run0Rows.map Grid.ofRows
private theorem box18909_5_gram258_run0_eq : (box18909_5_gram257_left.bind (run row18909Orientation.signs 32 0x936263426432639142314321639021303210429661942194645392536052653263919051423150216390213032104296619421949253649260529051423150212130321042962194925364924231329021304296925364929051423150213290213032104296219392536492549190514231502121303210)) = box18909_5_gram258_run0 := by decide +kernel

private def box18909_5_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram258_run0.bind (run row18909Orientation.signs 28 0x9362634264326391423143216390213032104296619421946453925360526532639190514231502163902130321042966194219492536492))).map Grid.toRows)
private def box18909_5_gram258_run32 : Option (Grid 12) := box18909_5_gram258_run32Rows.map Grid.ofRows
private theorem box18909_5_gram258_run32_eq : (box18909_5_gram258_run0.bind (run row18909Orientation.signs 28 0x9362634264326391423143216390213032104296619421946453925360526532639190514231502163902130321042966194219492536492)) = box18909_5_gram258_run32 := by decide +kernel

private theorem box18909_5_gram258_run : box18909_5_gram257_left.bind (run row18909Orientation.signs 60 0x936263426432639142314321639021303210429661942194645392536052653263919051423150216390213032104296619421949253649260529051423150212130321042962194925364924231329021304296925364929051423150213290213032104296219392536492549190514231502121303210) = box18909_5_gram258_run32 :=
  run_from_eq row18909Orientation.signs 32 28 0x936263426432639142314321639021303210429661942194645392536052653263919051423150216390213032104296619421949253649260529051423150212130321042962194925364924231329021304296925364929051423150213290213032104296219392536492549190514231502121303210 box18909_5_gram258_run0_eq (box18909_5_gram258_run32_eq)

def box18909_5_gram258 : Tree 12 := .close 60 0x936263426432639142314321639021303210429661942194645392536052653263919051423150216390213032104296619421949253649260529051423150212130321042962194925364924231329021304296925364929051423150213290213032104296219392536492549190514231502121303210
private theorem box18909_5_gram258_checked : box18909_5_gram258.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram257_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram258_run (by decide +kernel)

private def box18909_5_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram257_right.bind (run row18909Orientation.signs 32 0x82baa2b8b29882b6b986b265869382939263653263216390a840984021306320321061946094219392536152a0526052a491a291a9719051605164315021639021303210a1956194219392536492615260526532a971a471423150216390213032106395a19521939253))).map Grid.toRows)
private def box18909_5_gram259_run0 : Option (Grid 12) := box18909_5_gram259_run0Rows.map Grid.ofRows
private theorem box18909_5_gram259_run0_eq : (box18909_5_gram257_right.bind (run row18909Orientation.signs 32 0x82baa2b8b29882b6b986b265869382939263653263216390a840984021306320321061946094219392536152a0526052a491a291a9719051605164315021639021303210a1956194219392536492615260526532a971a471423150216390213032106395a19521939253)) = box18909_5_gram259_run0 := by decide +kernel

private def box18909_5_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram259_run0.bind (run row18909Orientation.signs 21 0x82baa2b8b29882b6b986b265869382939263653263216390a84098402130632032106194609421939253))).map Grid.toRows)
private def box18909_5_gram259_run32 : Option (Grid 12) := box18909_5_gram259_run32Rows.map Grid.ofRows
private theorem box18909_5_gram259_run32_eq : (box18909_5_gram259_run0.bind (run row18909Orientation.signs 21 0x82baa2b8b29882b6b986b265869382939263653263216390a84098402130632032106194609421939253)) = box18909_5_gram259_run32 := by decide +kernel

private theorem box18909_5_gram259_run : box18909_5_gram257_right.bind (run row18909Orientation.signs 53 0x82baa2b8b29882b6b986b265869382939263653263216390a840984021306320321061946094219392536152a0526052a491a291a9719051605164315021639021303210a1956194219392536492615260526532a971a471423150216390213032106395a19521939253) = box18909_5_gram259_run32 :=
  run_from_eq row18909Orientation.signs 32 21 0x82baa2b8b29882b6b986b265869382939263653263216390a840984021306320321061946094219392536152a0526052a491a291a9719051605164315021639021303210a1956194219392536492615260526532a971a471423150216390213032106395a19521939253 box18909_5_gram259_run0_eq (box18909_5_gram259_run32_eq)

def box18909_5_gram259 : Tree 12 := .close 53 0x82baa2b8b29882b6b986b265869382939263653263216390a840984021306320321061946094219392536152a0526052a491a291a9719051605164315021639021303210a1956194219392536492615260526532a971a471423150216390213032106395a19521939253
private theorem box18909_5_gram259_checked : box18909_5_gram259.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram257_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram259_run (by decide +kernel)

def box18909_5_gram257 : Tree 12 := .split 31 0x4296219392532130321021939253213032102193925321303210219392532130321021939253213032102193925332104031213032102193925343919031 5 9 (145759225376878) box18909_5_gram258 box18909_5_gram259
private theorem box18909_5_gram257_checked : box18909_5_gram257.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram249_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram257_run box18909_5_gram257_left_eq box18909_5_gram257_right_eq box18909_5_gram258_checked box18909_5_gram259_checked

def box18909_5_gram249 : Tree 12 := .split 15 0x917474914351917474915491917474919174749143714251983181947194 3 9 (-42361172280489) box18909_5_gram250 box18909_5_gram257
private theorem box18909_5_gram249_checked : box18909_5_gram249.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram241_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram249_run box18909_5_gram249_left_eq box18909_5_gram249_right_eq box18909_5_gram250_checked box18909_5_gram257_checked

def box18909_5_gram241 : Tree 12 := .split 1 0x9051 1 9 (110426758263171) box18909_5_gram242 box18909_5_gram249
private theorem box18909_5_gram241_checked : box18909_5_gram241.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram240_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram241_run box18909_5_gram241_left_eq box18909_5_gram241_right_eq box18909_5_gram242_checked box18909_5_gram249_checked

private def box18909_5_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram240_right.bind (run row18909Orientation.signs 5 0x61526592953242969253))).map Grid.toRows)
private def box18909_5_gram260_run0 : Option (Grid 12) := box18909_5_gram260_run0Rows.map Grid.ofRows
private theorem box18909_5_gram260_run0_eq : (box18909_5_gram240_right.bind (run row18909Orientation.signs 5 0x61526592953242969253)) = box18909_5_gram260_run0 := by decide +kernel

private theorem box18909_5_gram260_run : box18909_5_gram240_right.bind (run row18909Orientation.signs 5 0x61526592953242969253) = box18909_5_gram260_run0 :=
  box18909_5_gram260_run0_eq

private def box18909_5_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram260_run0 0 0 1 9 (110426758263171) false).map Grid.toRows)
private def box18909_5_gram260_left : Option (Grid 12) := box18909_5_gram260_leftRows.map Grid.ofRows
private theorem box18909_5_gram260_left_eq : splitChild? row18909Orientation.signs box18909_5_gram260_run0 0 0 1 9 (110426758263171) false = box18909_5_gram260_left := by decide +kernel

private def box18909_5_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram260_run0 0 0 1 9 (110426758263171) true).map Grid.toRows)
private def box18909_5_gram260_right : Option (Grid 12) := box18909_5_gram260_rightRows.map Grid.ofRows
private theorem box18909_5_gram260_right_eq : splitChild? row18909Orientation.signs box18909_5_gram260_run0 0 0 1 9 (110426758263171) true = box18909_5_gram260_right := by decide +kernel

private def box18909_5_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram260_left.bind (run row18909Orientation.signs 24 0x602121306120321021956095619460529532913264519251923190319321502121303210619521959532549132919051))).map Grid.toRows)
private def box18909_5_gram261_run0 : Option (Grid 12) := box18909_5_gram261_run0Rows.map Grid.ofRows
private theorem box18909_5_gram261_run0_eq : (box18909_5_gram260_left.bind (run row18909Orientation.signs 24 0x602121306120321021956095619460529532913264519251923190319321502121303210619521959532549132919051)) = box18909_5_gram261_run0 := by decide +kernel

private theorem box18909_5_gram261_run : box18909_5_gram260_left.bind (run row18909Orientation.signs 24 0x602121306120321021956095619460529532913264519251923190319321502121303210619521959532549132919051) = box18909_5_gram261_run0 :=
  box18909_5_gram261_run0_eq

def box18909_5_gram261 : Tree 12 := .close 24 0x602121306120321021956095619460529532913264519251923190319321502121303210619521959532549132919051
private theorem box18909_5_gram261_checked : box18909_5_gram261.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram260_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram261_run (by decide +kernel)

private def box18909_5_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram260_right.bind (run row18909Orientation.signs 32 0xb4a0b480a48080baa0b8b062a0526052a26160514051a6215021a84021303210a497b2a6659250626152a052a4915491a971a261a95160514051a621502121303210a19521956194917492536592506261529532a691749164915491a261a9516051502121303210a19521956194925365929532a691a291a971a471a951645121303210a19521956194917492536152953274915491a971a95121303210a19521949174649274914291a97142517194917474915491))).map Grid.toRows)
private def box18909_5_gram262_run0 : Option (Grid 12) := box18909_5_gram262_run0Rows.map Grid.ofRows
private theorem box18909_5_gram262_run0_eq : (box18909_5_gram260_right.bind (run row18909Orientation.signs 32 0xb4a0b480a48080baa0b8b062a0526052a26160514051a6215021a84021303210a497b2a6659250626152a052a4915491a971a261a95160514051a621502121303210a19521956194917492536592506261529532a691749164915491a261a9516051502121303210a19521956194925365929532a691a291a971a471a951645121303210a19521956194917492536152953274915491a971a95121303210a19521949174649274914291a97142517194917474915491)) = box18909_5_gram262_run0 := by decide +kernel

private def box18909_5_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram262_run0.bind (run row18909Orientation.signs 32 0xb4a0b480a48080baa0b8b062a0526052a26160514051a6215021a84021303210a497b2a6659250626152a052a4915491a971a261a95160514051a621502121303210a19521956194917492536592506261529532a691749164915491a261a9516051502121303210a19521956194925365929532a691))).map Grid.toRows)
private def box18909_5_gram262_run32 : Option (Grid 12) := box18909_5_gram262_run32Rows.map Grid.ofRows
private theorem box18909_5_gram262_run32_eq : (box18909_5_gram262_run0.bind (run row18909Orientation.signs 32 0xb4a0b480a48080baa0b8b062a0526052a26160514051a6215021a84021303210a497b2a6659250626152a052a4915491a971a261a95160514051a621502121303210a19521956194917492536592506261529532a691749164915491a261a9516051502121303210a19521956194925365929532a691)) = box18909_5_gram262_run32 := by decide +kernel

private def box18909_5_gram262_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram262_run32.bind (run row18909Orientation.signs 27 0xb4a0b480a48080baa0b8b062a0526052a26160514051a6215021a84021303210a497b2a6659250626152a052a4915491a971a261a951))).map Grid.toRows)
private def box18909_5_gram262_run64 : Option (Grid 12) := box18909_5_gram262_run64Rows.map Grid.ofRows
private theorem box18909_5_gram262_run64_eq : (box18909_5_gram262_run32.bind (run row18909Orientation.signs 27 0xb4a0b480a48080baa0b8b062a0526052a26160514051a6215021a84021303210a497b2a6659250626152a052a4915491a971a261a951)) = box18909_5_gram262_run64 := by decide +kernel

private theorem box18909_5_gram262_run : box18909_5_gram260_right.bind (run row18909Orientation.signs 91 0xb4a0b480a48080baa0b8b062a0526052a26160514051a6215021a84021303210a497b2a6659250626152a052a4915491a971a261a95160514051a621502121303210a19521956194917492536592506261529532a691749164915491a261a9516051502121303210a19521956194925365929532a691a291a971a471a951645121303210a19521956194917492536152953274915491a971a95121303210a19521949174649274914291a97142517194917474915491) = box18909_5_gram262_run64 :=
  run_from_eq row18909Orientation.signs 32 59 0xb4a0b480a48080baa0b8b062a0526052a26160514051a6215021a84021303210a497b2a6659250626152a052a4915491a971a261a95160514051a621502121303210a19521956194917492536592506261529532a691749164915491a261a9516051502121303210a19521956194925365929532a691a291a971a471a951645121303210a19521956194917492536152953274915491a971a95121303210a19521949174649274914291a97142517194917474915491 box18909_5_gram262_run0_eq (run_from_eq row18909Orientation.signs 32 27 0xb4a0b480a48080baa0b8b062a0526052a26160514051a6215021a84021303210a497b2a6659250626152a052a4915491a971a261a95160514051a621502121303210a19521956194917492536592506261529532a691749164915491a261a9516051502121303210a19521956194925365929532a691 box18909_5_gram262_run32_eq (box18909_5_gram262_run64_eq))

def box18909_5_gram262 : Tree 12 := .close 91 0xb4a0b480a48080baa0b8b062a0526052a26160514051a6215021a84021303210a497b2a6659250626152a052a4915491a971a261a95160514051a621502121303210a19521956194917492536592506261529532a691749164915491a261a9516051502121303210a19521956194925365929532a691a291a971a471a951645121303210a19521956194917492536152953274915491a971a95121303210a19521949174649274914291a97142517194917474915491
private theorem box18909_5_gram262_checked : box18909_5_gram262.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram260_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram262_run (by decide +kernel)

def box18909_5_gram260 : Tree 12 := .split 5 0x61526592953242969253 1 9 (110426758263171) box18909_5_gram261 box18909_5_gram262
private theorem box18909_5_gram260_checked : box18909_5_gram260.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram240_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram260_run box18909_5_gram260_left_eq box18909_5_gram260_right_eq box18909_5_gram261_checked box18909_5_gram262_checked

def box18909_5_gram240 : Tree 12 := .split 0 0x0 5 9 (162701018544434) box18909_5_gram241 box18909_5_gram260
theorem box18909_5_gram240_checked : box18909_5_gram240.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram226_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram240_run box18909_5_gram240_left_eq box18909_5_gram240_right_eq box18909_5_gram241_checked box18909_5_gram260_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
