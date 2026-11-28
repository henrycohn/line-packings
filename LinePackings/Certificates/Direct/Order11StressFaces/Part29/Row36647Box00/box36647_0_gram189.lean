module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

/-! # Gram checks for row 36647 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_0_gram189_run : box36647_0_gram1_right.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram1_right :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram1_right

private def box36647_0_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram1_right 0 0 5 6 (90596547554787) false).map Grid.toRows)
private def box36647_0_gram189_left : Option (Grid 11) := box36647_0_gram189_leftRows.map Grid.ofRows
private theorem box36647_0_gram189_left_eq : splitChild? row36647Orientation.signs box36647_0_gram1_right 0 0 5 6 (90596547554787) false = box36647_0_gram189_left := by decide +kernel

private def box36647_0_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram1_right 0 0 5 6 (90596547554787) true).map Grid.toRows)
private def box36647_0_gram189_right : Option (Grid 11) := box36647_0_gram189_rightRows.map Grid.ofRows
private theorem box36647_0_gram189_right_eq : splitChild? row36647Orientation.signs box36647_0_gram1_right 0 0 5 6 (90596547554787) true = box36647_0_gram189_right := by decide +kernel

private def box36647_0_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram189_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_0_gram190_run0 : Option (Grid 11) := box36647_0_gram190_run0Rows.map Grid.ofRows
private theorem box36647_0_gram190_run0_eq : (box36647_0_gram189_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_0_gram190_run0 := by decide +kernel

private theorem box36647_0_gram190_run : box36647_0_gram189_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_0_gram190_run0 :=
  box36647_0_gram190_run0_eq

private def box36647_0_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram190_run0 0 0 4 6 (-38571021834008) false).map Grid.toRows)
private def box36647_0_gram190_left : Option (Grid 11) := box36647_0_gram190_leftRows.map Grid.ofRows
private theorem box36647_0_gram190_left_eq : splitChild? row36647Orientation.signs box36647_0_gram190_run0 0 0 4 6 (-38571021834008) false = box36647_0_gram190_left := by decide +kernel

private def box36647_0_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram190_run0 0 0 4 6 (-38571021834008) true).map Grid.toRows)
private def box36647_0_gram190_right : Option (Grid 11) := box36647_0_gram190_rightRows.map Grid.ofRows
private theorem box36647_0_gram190_right_eq : splitChild? row36647Orientation.signs box36647_0_gram190_run0 0 0 4 6 (-38571021834008) true = box36647_0_gram190_right := by decide +kernel

private def box36647_0_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram190_left.bind (run row36647Orientation.signs 2 0x42a66194))).map Grid.toRows)
private def box36647_0_gram191_run0 : Option (Grid 11) := box36647_0_gram191_run0Rows.map Grid.ofRows
private theorem box36647_0_gram191_run0_eq : (box36647_0_gram190_left.bind (run row36647Orientation.signs 2 0x42a66194)) = box36647_0_gram191_run0 := by decide +kernel

private theorem box36647_0_gram191_run : box36647_0_gram190_left.bind (run row36647Orientation.signs 2 0x42a66194) = box36647_0_gram191_run0 :=
  box36647_0_gram191_run0_eq

private def box36647_0_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram191_run0 0 0 4 5 (38571021834007) false).map Grid.toRows)
private def box36647_0_gram191_left : Option (Grid 11) := box36647_0_gram191_leftRows.map Grid.ofRows
private theorem box36647_0_gram191_left_eq : splitChild? row36647Orientation.signs box36647_0_gram191_run0 0 0 4 5 (38571021834007) false = box36647_0_gram191_left := by decide +kernel

private def box36647_0_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram191_run0 0 0 4 5 (38571021834007) true).map Grid.toRows)
private def box36647_0_gram191_right : Option (Grid 11) := box36647_0_gram191_rightRows.map Grid.ofRows
private theorem box36647_0_gram191_right_eq : splitChild? row36647Orientation.signs box36647_0_gram191_run0 0 0 4 5 (38571021834007) true = box36647_0_gram191_right := by decide +kernel

private def box36647_0_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram191_left.bind (run row36647Orientation.signs 4 0x21a6619491549564))).map Grid.toRows)
private def box36647_0_gram192_run0 : Option (Grid 11) := box36647_0_gram192_run0Rows.map Grid.ofRows
private theorem box36647_0_gram192_run0_eq : (box36647_0_gram191_left.bind (run row36647Orientation.signs 4 0x21a6619491549564)) = box36647_0_gram192_run0 := by decide +kernel

private theorem box36647_0_gram192_run : box36647_0_gram191_left.bind (run row36647Orientation.signs 4 0x21a6619491549564) = box36647_0_gram192_run0 :=
  box36647_0_gram192_run0_eq

private def box36647_0_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram192_run0 0 0 5 6 (42032218421093) false).map Grid.toRows)
private def box36647_0_gram192_left : Option (Grid 11) := box36647_0_gram192_leftRows.map Grid.ofRows
private theorem box36647_0_gram192_left_eq : splitChild? row36647Orientation.signs box36647_0_gram192_run0 0 0 5 6 (42032218421093) false = box36647_0_gram192_left := by decide +kernel

private def box36647_0_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram192_run0 0 0 5 6 (42032218421093) true).map Grid.toRows)
private def box36647_0_gram192_right : Option (Grid 11) := box36647_0_gram192_rightRows.map Grid.ofRows
private theorem box36647_0_gram192_right_eq : splitChild? row36647Orientation.signs box36647_0_gram192_run0 0 0 5 6 (42032218421093) true = box36647_0_gram192_right := by decide +kernel

private def box36647_0_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram192_left.bind (run row36647Orientation.signs 8 0x8073879270928062984286a160a19041421092a682a5a165406585649164816491546054a962a062506292a686a56194a964956485649154605465a2a4615461502121a661a5a265a165))).map Grid.toRows)
private def box36647_0_gram193_run0 : Option (Grid 11) := box36647_0_gram193_run0Rows.map Grid.ofRows
private theorem box36647_0_gram193_run0_eq : (box36647_0_gram192_left.bind (run row36647Orientation.signs 8 0x8073879270928062984286a160a19041421092a682a5a165406585649164816491546054a962a062506292a686a56194a964956485649154605465a2a4615461502121a661a5a265a165)) = box36647_0_gram193_run0 := by decide +kernel

private def box36647_0_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram193_run0.bind (run row36647Orientation.signs 8 0x8073879270928062984286a160a19041421092a682a5a165406585649164816491546054a962a062506292a686a56194a9649564856491546054))).map Grid.toRows)
private def box36647_0_gram193_run8 : Option (Grid 11) := box36647_0_gram193_run8Rows.map Grid.ofRows
private theorem box36647_0_gram193_run8_eq : (box36647_0_gram193_run0.bind (run row36647Orientation.signs 8 0x8073879270928062984286a160a19041421092a682a5a165406585649164816491546054a962a062506292a686a56194a9649564856491546054)) = box36647_0_gram193_run8 := by decide +kernel

private def box36647_0_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram193_run8.bind (run row36647Orientation.signs 8 0x8073879270928062984286a160a19041421092a682a5a165406585649164816491546054a962a0625062))).map Grid.toRows)
private def box36647_0_gram193_run16 : Option (Grid 11) := box36647_0_gram193_run16Rows.map Grid.ofRows
private theorem box36647_0_gram193_run16_eq : (box36647_0_gram193_run8.bind (run row36647Orientation.signs 8 0x8073879270928062984286a160a19041421092a682a5a165406585649164816491546054a962a0625062)) = box36647_0_gram193_run16 := by decide +kernel

private def box36647_0_gram193_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram193_run16.bind (run row36647Orientation.signs 8 0x8073879270928062984286a160a19041421092a682a5a1654065))).map Grid.toRows)
private def box36647_0_gram193_run24 : Option (Grid 11) := box36647_0_gram193_run24Rows.map Grid.ofRows
private theorem box36647_0_gram193_run24_eq : (box36647_0_gram193_run16.bind (run row36647Orientation.signs 8 0x8073879270928062984286a160a19041421092a682a5a1654065)) = box36647_0_gram193_run24 := by decide +kernel

private def box36647_0_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram193_run24.bind (run row36647Orientation.signs 5 0x80738792709280629842))).map Grid.toRows)
private def box36647_0_gram193_run32 : Option (Grid 11) := box36647_0_gram193_run32Rows.map Grid.ofRows
private theorem box36647_0_gram193_run32_eq : (box36647_0_gram193_run24.bind (run row36647Orientation.signs 5 0x80738792709280629842)) = box36647_0_gram193_run32 := by decide +kernel

private theorem box36647_0_gram193_run : box36647_0_gram192_left.bind (run row36647Orientation.signs 37 0x8073879270928062984286a160a19041421092a682a5a165406585649164816491546054a962a062506292a686a56194a964956485649154605465a2a4615461502121a661a5a265a165) = box36647_0_gram193_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x8073879270928062984286a160a19041421092a682a5a165406585649164816491546054a962a062506292a686a56194a964956485649154605465a2a4615461502121a661a5a265a165 box36647_0_gram193_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x8073879270928062984286a160a19041421092a682a5a165406585649164816491546054a962a062506292a686a56194a9649564856491546054 box36647_0_gram193_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x8073879270928062984286a160a19041421092a682a5a165406585649164816491546054a962a0625062 box36647_0_gram193_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x8073879270928062984286a160a19041421092a682a5a1654065 box36647_0_gram193_run24_eq (box36647_0_gram193_run32_eq))))

def box36647_0_gram193 : Tree 11 := .close 37 0x8073879270928062984286a160a19041421092a682a5a165406585649164816491546054a962a062506292a686a56194a964956485649154605465a2a4615461502121a661a5a265a165
private theorem box36647_0_gram193_checked : box36647_0_gram193.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram192_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram193_run (by decide +kernel)

private def box36647_0_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram192_right.bind (run row36647Orientation.signs 8 0x807387927092906280626052984286a19041604182a56194986485649264916481644062645261526542546150616041421092a686a540656194856450625461604191a64265406586a46194a96491546054a4615461502121a6a2656152))).map Grid.toRows)
private def box36647_0_gram194_run0 : Option (Grid 11) := box36647_0_gram194_run0Rows.map Grid.ofRows
private theorem box36647_0_gram194_run0_eq : (box36647_0_gram192_right.bind (run row36647Orientation.signs 8 0x807387927092906280626052984286a19041604182a56194986485649264916481644062645261526542546150616041421092a686a540656194856450625461604191a64265406586a46194a96491546054a4615461502121a6a2656152)) = box36647_0_gram194_run0 := by decide +kernel

private def box36647_0_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram194_run0.bind (run row36647Orientation.signs 8 0x807387927092906280626052984286a19041604182a56194986485649264916481644062645261526542546150616041421092a686a540656194856450625461604191a64265406586a46194a964))).map Grid.toRows)
private def box36647_0_gram194_run8 : Option (Grid 11) := box36647_0_gram194_run8Rows.map Grid.ofRows
private theorem box36647_0_gram194_run8_eq : (box36647_0_gram194_run0.bind (run row36647Orientation.signs 8 0x807387927092906280626052984286a19041604182a56194986485649264916481644062645261526542546150616041421092a686a540656194856450625461604191a64265406586a46194a964)) = box36647_0_gram194_run8 := by decide +kernel

private def box36647_0_gram194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram194_run8.bind (run row36647Orientation.signs 8 0x807387927092906280626052984286a19041604182a56194986485649264916481644062645261526542546150616041421092a686a54065619485645062))).map Grid.toRows)
private def box36647_0_gram194_run16 : Option (Grid 11) := box36647_0_gram194_run16Rows.map Grid.ofRows
private theorem box36647_0_gram194_run16_eq : (box36647_0_gram194_run8.bind (run row36647Orientation.signs 8 0x807387927092906280626052984286a19041604182a56194986485649264916481644062645261526542546150616041421092a686a54065619485645062)) = box36647_0_gram194_run16 := by decide +kernel

private def box36647_0_gram194_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram194_run16.bind (run row36647Orientation.signs 8 0x807387927092906280626052984286a19041604182a5619498648564926491648164406264526152654254615061))).map Grid.toRows)
private def box36647_0_gram194_run24 : Option (Grid 11) := box36647_0_gram194_run24Rows.map Grid.ofRows
private theorem box36647_0_gram194_run24_eq : (box36647_0_gram194_run16.bind (run row36647Orientation.signs 8 0x807387927092906280626052984286a19041604182a5619498648564926491648164406264526152654254615061)) = box36647_0_gram194_run24 := by decide +kernel

private def box36647_0_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram194_run24.bind (run row36647Orientation.signs 8 0x807387927092906280626052984286a19041604182a56194986485649264))).map Grid.toRows)
private def box36647_0_gram194_run32 : Option (Grid 11) := box36647_0_gram194_run32Rows.map Grid.ofRows
private theorem box36647_0_gram194_run32_eq : (box36647_0_gram194_run24.bind (run row36647Orientation.signs 8 0x807387927092906280626052984286a19041604182a56194986485649264)) = box36647_0_gram194_run32 := by decide +kernel

private def box36647_0_gram194_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram194_run32.bind (run row36647Orientation.signs 7 0x8073879270929062806260529842))).map Grid.toRows)
private def box36647_0_gram194_run40 : Option (Grid 11) := box36647_0_gram194_run40Rows.map Grid.ofRows
private theorem box36647_0_gram194_run40_eq : (box36647_0_gram194_run32.bind (run row36647Orientation.signs 7 0x8073879270929062806260529842)) = box36647_0_gram194_run40 := by decide +kernel

private theorem box36647_0_gram194_run : box36647_0_gram192_right.bind (run row36647Orientation.signs 47 0x807387927092906280626052984286a19041604182a56194986485649264916481644062645261526542546150616041421092a686a540656194856450625461604191a64265406586a46194a96491546054a4615461502121a6a2656152) = box36647_0_gram194_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x807387927092906280626052984286a19041604182a56194986485649264916481644062645261526542546150616041421092a686a540656194856450625461604191a64265406586a46194a96491546054a4615461502121a6a2656152 box36647_0_gram194_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x807387927092906280626052984286a19041604182a56194986485649264916481644062645261526542546150616041421092a686a540656194856450625461604191a64265406586a46194a964 box36647_0_gram194_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x807387927092906280626052984286a19041604182a56194986485649264916481644062645261526542546150616041421092a686a54065619485645062 box36647_0_gram194_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x807387927092906280626052984286a19041604182a5619498648564926491648164406264526152654254615061 box36647_0_gram194_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x807387927092906280626052984286a19041604182a56194986485649264 box36647_0_gram194_run32_eq (box36647_0_gram194_run40_eq)))))

def box36647_0_gram194 : Tree 11 := .close 47 0x807387927092906280626052984286a19041604182a56194986485649264916481644062645261526542546150616041421092a686a540656194856450625461604191a64265406586a46194a96491546054a4615461502121a6a2656152
private theorem box36647_0_gram194_checked : box36647_0_gram194.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram192_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram194_run (by decide +kernel)

def box36647_0_gram192 : Tree 11 := .split 4 0x21a6619491549564 5 6 (42032218421093) box36647_0_gram193 box36647_0_gram194
private theorem box36647_0_gram192_checked : box36647_0_gram192.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram191_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram192_run box36647_0_gram192_left_eq box36647_0_gram192_right_eq box36647_0_gram193_checked box36647_0_gram194_checked

private def box36647_0_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram191_right.bind (run row36647Orientation.signs 8 0x654161a561949154956495626542425192a621a661a5a964a462a4526542425121a661a5a26565424251))).map Grid.toRows)
private def box36647_0_gram195_run0 : Option (Grid 11) := box36647_0_gram195_run0Rows.map Grid.ofRows
private theorem box36647_0_gram195_run0_eq : (box36647_0_gram191_right.bind (run row36647Orientation.signs 8 0x654161a561949154956495626542425192a621a661a5a964a462a4526542425121a661a5a26565424251)) = box36647_0_gram195_run0 := by decide +kernel

private def box36647_0_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram195_run0.bind (run row36647Orientation.signs 8 0x654161a561949154956495626542425192a621a661a5a964a462))).map Grid.toRows)
private def box36647_0_gram195_run8 : Option (Grid 11) := box36647_0_gram195_run8Rows.map Grid.ofRows
private theorem box36647_0_gram195_run8_eq : (box36647_0_gram195_run0.bind (run row36647Orientation.signs 8 0x654161a561949154956495626542425192a621a661a5a964a462)) = box36647_0_gram195_run8 := by decide +kernel

private def box36647_0_gram195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram195_run8.bind (run row36647Orientation.signs 5 0x654161a5619491549564))).map Grid.toRows)
private def box36647_0_gram195_run16 : Option (Grid 11) := box36647_0_gram195_run16Rows.map Grid.ofRows
private theorem box36647_0_gram195_run16_eq : (box36647_0_gram195_run8.bind (run row36647Orientation.signs 5 0x654161a5619491549564)) = box36647_0_gram195_run16 := by decide +kernel

private theorem box36647_0_gram195_run : box36647_0_gram191_right.bind (run row36647Orientation.signs 21 0x654161a561949154956495626542425192a621a661a5a964a462a4526542425121a661a5a26565424251) = box36647_0_gram195_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x654161a561949154956495626542425192a621a661a5a964a462a4526542425121a661a5a26565424251 box36647_0_gram195_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x654161a561949154956495626542425192a621a661a5a964a462 box36647_0_gram195_run8_eq (box36647_0_gram195_run16_eq))

def box36647_0_gram195 : Tree 11 := .close 21 0x654161a561949154956495626542425192a621a661a5a964a462a4526542425121a661a5a26565424251
private theorem box36647_0_gram195_checked : box36647_0_gram195.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram191_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram195_run (by decide +kernel)

def box36647_0_gram191 : Tree 11 := .split 2 0x42a66194 4 5 (38571021834007) box36647_0_gram192 box36647_0_gram195
private theorem box36647_0_gram191_checked : box36647_0_gram191.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram190_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram191_run box36647_0_gram191_left_eq box36647_0_gram191_right_eq box36647_0_gram192_checked box36647_0_gram195_checked

private def box36647_0_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram190_right.bind (run row36647Orientation.signs 8 0x421040655042425150212194546191a66184615221a64296819461846574749292a691a681949174a964a462714242967692749292a6a964a462429692a621a66184a9649864))).map Grid.toRows)
private def box36647_0_gram196_run0 : Option (Grid 11) := box36647_0_gram196_run0Rows.map Grid.ofRows
private theorem box36647_0_gram196_run0_eq : (box36647_0_gram190_right.bind (run row36647Orientation.signs 8 0x421040655042425150212194546191a66184615221a64296819461846574749292a691a681949174a964a462714242967692749292a6a964a462429692a621a66184a9649864)) = box36647_0_gram196_run0 := by decide +kernel

private def box36647_0_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram196_run0.bind (run row36647Orientation.signs 8 0x421040655042425150212194546191a66184615221a64296819461846574749292a691a681949174a964a462714242967692749292a6))).map Grid.toRows)
private def box36647_0_gram196_run8 : Option (Grid 11) := box36647_0_gram196_run8Rows.map Grid.ofRows
private theorem box36647_0_gram196_run8_eq : (box36647_0_gram196_run0.bind (run row36647Orientation.signs 8 0x421040655042425150212194546191a66184615221a64296819461846574749292a691a681949174a964a462714242967692749292a6)) = box36647_0_gram196_run8 := by decide +kernel

private def box36647_0_gram196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram196_run8.bind (run row36647Orientation.signs 8 0x421040655042425150212194546191a66184615221a64296819461846574749292a691a68194))).map Grid.toRows)
private def box36647_0_gram196_run16 : Option (Grid 11) := box36647_0_gram196_run16Rows.map Grid.ofRows
private theorem box36647_0_gram196_run16_eq : (box36647_0_gram196_run8.bind (run row36647Orientation.signs 8 0x421040655042425150212194546191a66184615221a64296819461846574749292a691a68194)) = box36647_0_gram196_run16 := by decide +kernel

private def box36647_0_gram196_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram196_run16.bind (run row36647Orientation.signs 8 0x421040655042425150212194546191a66184615221a6))).map Grid.toRows)
private def box36647_0_gram196_run24 : Option (Grid 11) := box36647_0_gram196_run24Rows.map Grid.ofRows
private theorem box36647_0_gram196_run24_eq : (box36647_0_gram196_run16.bind (run row36647Orientation.signs 8 0x421040655042425150212194546191a66184615221a6)) = box36647_0_gram196_run24 := by decide +kernel

private def box36647_0_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram196_run24.bind (run row36647Orientation.signs 3 0x421040655042))).map Grid.toRows)
private def box36647_0_gram196_run32 : Option (Grid 11) := box36647_0_gram196_run32Rows.map Grid.ofRows
private theorem box36647_0_gram196_run32_eq : (box36647_0_gram196_run24.bind (run row36647Orientation.signs 3 0x421040655042)) = box36647_0_gram196_run32 := by decide +kernel

private theorem box36647_0_gram196_run : box36647_0_gram190_right.bind (run row36647Orientation.signs 35 0x421040655042425150212194546191a66184615221a64296819461846574749292a691a681949174a964a462714242967692749292a6a964a462429692a621a66184a9649864) = box36647_0_gram196_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x421040655042425150212194546191a66184615221a64296819461846574749292a691a681949174a964a462714242967692749292a6a964a462429692a621a66184a9649864 box36647_0_gram196_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x421040655042425150212194546191a66184615221a64296819461846574749292a691a681949174a964a462714242967692749292a6 box36647_0_gram196_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x421040655042425150212194546191a66184615221a64296819461846574749292a691a68194 box36647_0_gram196_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x421040655042425150212194546191a66184615221a6 box36647_0_gram196_run24_eq (box36647_0_gram196_run32_eq))))

def box36647_0_gram196 : Tree 11 := .close 35 0x421040655042425150212194546191a66184615221a64296819461846574749292a691a681949174a964a462714242967692749292a6a964a462429692a621a66184a9649864
private theorem box36647_0_gram196_checked : box36647_0_gram196.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram190_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram196_run (by decide +kernel)

def box36647_0_gram190 : Tree 11 := .split 2 0x61a5a265 4 6 (-38571021834008) box36647_0_gram191 box36647_0_gram196
private theorem box36647_0_gram190_checked : box36647_0_gram190.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram189_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram190_run box36647_0_gram190_left_eq box36647_0_gram190_right_eq box36647_0_gram191_checked box36647_0_gram196_checked

private def box36647_0_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram189_right.bind (run row36647Orientation.signs 1 0x9276))).map Grid.toRows)
private def box36647_0_gram197_run0 : Option (Grid 11) := box36647_0_gram197_run0Rows.map Grid.ofRows
private theorem box36647_0_gram197_run0_eq : (box36647_0_gram189_right.bind (run row36647Orientation.signs 1 0x9276)) = box36647_0_gram197_run0 := by decide +kernel

private theorem box36647_0_gram197_run : box36647_0_gram189_right.bind (run row36647Orientation.signs 1 0x9276) = box36647_0_gram197_run0 :=
  box36647_0_gram197_run0_eq

private def box36647_0_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram197_run0 0 0 4 6 (-38571021834008) false).map Grid.toRows)
private def box36647_0_gram197_left : Option (Grid 11) := box36647_0_gram197_leftRows.map Grid.ofRows
private theorem box36647_0_gram197_left_eq : splitChild? row36647Orientation.signs box36647_0_gram197_run0 0 0 4 6 (-38571021834008) false = box36647_0_gram197_left := by decide +kernel

private def box36647_0_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram197_run0 0 0 4 6 (-38571021834008) true).map Grid.toRows)
private def box36647_0_gram197_right : Option (Grid 11) := box36647_0_gram197_rightRows.map Grid.ofRows
private theorem box36647_0_gram197_right_eq : splitChild? row36647Orientation.signs box36647_0_gram197_run0 0 0 4 6 (-38571021834008) true = box36647_0_gram197_right := by decide +kernel

private theorem box36647_0_gram198_run : box36647_0_gram197_left.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram197_left :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram197_left

private def box36647_0_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram197_left 0 0 5 6 (142622073275567) false).map Grid.toRows)
private def box36647_0_gram198_left : Option (Grid 11) := box36647_0_gram198_leftRows.map Grid.ofRows
private theorem box36647_0_gram198_left_eq : splitChild? row36647Orientation.signs box36647_0_gram197_left 0 0 5 6 (142622073275567) false = box36647_0_gram198_left := by decide +kernel

private def box36647_0_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram197_left 0 0 5 6 (142622073275567) true).map Grid.toRows)
private def box36647_0_gram198_right : Option (Grid 11) := box36647_0_gram198_rightRows.map Grid.ofRows
private theorem box36647_0_gram198_right_eq : splitChild? row36647Orientation.signs box36647_0_gram197_left 0 0 5 6 (142622073275567) true = box36647_0_gram198_right := by decide +kernel

private def box36647_0_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram198_left.bind (run row36647Orientation.signs 3 0x42a621a5a265))).map Grid.toRows)
private def box36647_0_gram199_run0 : Option (Grid 11) := box36647_0_gram199_run0Rows.map Grid.ofRows
private theorem box36647_0_gram199_run0_eq : (box36647_0_gram198_left.bind (run row36647Orientation.signs 3 0x42a621a5a265)) = box36647_0_gram199_run0 := by decide +kernel

private theorem box36647_0_gram199_run : box36647_0_gram198_left.bind (run row36647Orientation.signs 3 0x42a621a5a265) = box36647_0_gram199_run0 :=
  box36647_0_gram199_run0_eq

private def box36647_0_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram199_run0 0 0 4 5 (38571021834007) false).map Grid.toRows)
private def box36647_0_gram199_left : Option (Grid 11) := box36647_0_gram199_leftRows.map Grid.ofRows
private theorem box36647_0_gram199_left_eq : splitChild? row36647Orientation.signs box36647_0_gram199_run0 0 0 4 5 (38571021834007) false = box36647_0_gram199_left := by decide +kernel

private def box36647_0_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram199_run0 0 0 4 5 (38571021834007) true).map Grid.toRows)
private def box36647_0_gram199_right : Option (Grid 11) := box36647_0_gram199_rightRows.map Grid.ofRows
private theorem box36647_0_gram199_right_eq : splitChild? row36647Orientation.signs box36647_0_gram199_run0 0 0 4 5 (38571021834007) true = box36647_0_gram199_right := by decide +kernel

private def box36647_0_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram199_left.bind (run row36647Orientation.signs 8 0x5041502140214265216561949154215454626452615265424251))).map Grid.toRows)
private def box36647_0_gram200_run0 : Option (Grid 11) := box36647_0_gram200_run0Rows.map Grid.ofRows
private theorem box36647_0_gram200_run0_eq : (box36647_0_gram199_left.bind (run row36647Orientation.signs 8 0x5041502140214265216561949154215454626452615265424251)) = box36647_0_gram200_run0 := by decide +kernel

private def box36647_0_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram200_run0.bind (run row36647Orientation.signs 5 0x50415021402142652165))).map Grid.toRows)
private def box36647_0_gram200_run8 : Option (Grid 11) := box36647_0_gram200_run8Rows.map Grid.ofRows
private theorem box36647_0_gram200_run8_eq : (box36647_0_gram200_run0.bind (run row36647Orientation.signs 5 0x50415021402142652165)) = box36647_0_gram200_run8 := by decide +kernel

private theorem box36647_0_gram200_run : box36647_0_gram199_left.bind (run row36647Orientation.signs 13 0x5041502140214265216561949154215454626452615265424251) = box36647_0_gram200_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x5041502140214265216561949154215454626452615265424251 box36647_0_gram200_run0_eq (box36647_0_gram200_run8_eq)

def box36647_0_gram200 : Tree 11 := .close 13 0x5041502140214265216561949154215454626452615265424251
private theorem box36647_0_gram200_checked : box36647_0_gram200.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram199_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram200_run (by decide +kernel)

private def box36647_0_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram199_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_0_gram201_run0 : Option (Grid 11) := box36647_0_gram201_run0Rows.map Grid.ofRows
private theorem box36647_0_gram201_run0_eq : (box36647_0_gram199_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_0_gram201_run0 := by decide +kernel

private theorem box36647_0_gram201_run : box36647_0_gram199_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_0_gram201_run0 :=
  box36647_0_gram201_run0_eq

def box36647_0_gram201 : Tree 11 := .close 2 0x65424251
private theorem box36647_0_gram201_checked : box36647_0_gram201.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram199_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram201_run (by decide +kernel)

def box36647_0_gram199 : Tree 11 := .split 3 0x42a621a5a265 4 5 (38571021834007) box36647_0_gram200 box36647_0_gram201
private theorem box36647_0_gram199_checked : box36647_0_gram199.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram198_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram199_run box36647_0_gram199_left_eq box36647_0_gram199_right_eq box36647_0_gram200_checked box36647_0_gram201_checked

private def box36647_0_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram198_right.bind (run row36647Orientation.signs 5 0x4296927621a5a2657652))).map Grid.toRows)
private def box36647_0_gram202_run0 : Option (Grid 11) := box36647_0_gram202_run0Rows.map Grid.ofRows
private theorem box36647_0_gram202_run0_eq : (box36647_0_gram198_right.bind (run row36647Orientation.signs 5 0x4296927621a5a2657652)) = box36647_0_gram202_run0 := by decide +kernel

private theorem box36647_0_gram202_run : box36647_0_gram198_right.bind (run row36647Orientation.signs 5 0x4296927621a5a2657652) = box36647_0_gram202_run0 :=
  box36647_0_gram202_run0_eq

private def box36647_0_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram202_run0 0 0 4 5 (38571021834007) false).map Grid.toRows)
private def box36647_0_gram202_left : Option (Grid 11) := box36647_0_gram202_leftRows.map Grid.ofRows
private theorem box36647_0_gram202_left_eq : splitChild? row36647Orientation.signs box36647_0_gram202_run0 0 0 4 5 (38571021834007) false = box36647_0_gram202_left := by decide +kernel

private def box36647_0_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram202_run0 0 0 4 5 (38571021834007) true).map Grid.toRows)
private def box36647_0_gram202_right : Option (Grid 11) := box36647_0_gram202_rightRows.map Grid.ofRows
private theorem box36647_0_gram202_right_eq : splitChild? row36647Orientation.signs box36647_0_gram202_run0 0 0 4 5 (38571021834007) true = box36647_0_gram202_right := by decide +kernel

private def box36647_0_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram202_left.bind (run row36647Orientation.signs 6 0x42514265546242a6a4654251))).map Grid.toRows)
private def box36647_0_gram203_run0 : Option (Grid 11) := box36647_0_gram203_run0Rows.map Grid.ofRows
private theorem box36647_0_gram203_run0_eq : (box36647_0_gram202_left.bind (run row36647Orientation.signs 6 0x42514265546242a6a4654251)) = box36647_0_gram203_run0 := by decide +kernel

private theorem box36647_0_gram203_run : box36647_0_gram202_left.bind (run row36647Orientation.signs 6 0x42514265546242a6a4654251) = box36647_0_gram203_run0 :=
  box36647_0_gram203_run0_eq

def box36647_0_gram203 : Tree 11 := .close 6 0x42514265546242a6a4654251
private theorem box36647_0_gram203_checked : box36647_0_gram203.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram202_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram203_run (by decide +kernel)

private def box36647_0_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram202_right.bind (run row36647Orientation.signs 5 0x76424297769474624251))).map Grid.toRows)
private def box36647_0_gram204_run0 : Option (Grid 11) := box36647_0_gram204_run0Rows.map Grid.ofRows
private theorem box36647_0_gram204_run0_eq : (box36647_0_gram202_right.bind (run row36647Orientation.signs 5 0x76424297769474624251)) = box36647_0_gram204_run0 := by decide +kernel

private theorem box36647_0_gram204_run : box36647_0_gram202_right.bind (run row36647Orientation.signs 5 0x76424297769474624251) = box36647_0_gram204_run0 :=
  box36647_0_gram204_run0_eq

def box36647_0_gram204 : Tree 11 := .close 5 0x76424297769474624251
private theorem box36647_0_gram204_checked : box36647_0_gram204.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram202_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram204_run (by decide +kernel)

def box36647_0_gram202 : Tree 11 := .split 5 0x4296927621a5a2657652 4 5 (38571021834007) box36647_0_gram203 box36647_0_gram204
private theorem box36647_0_gram202_checked : box36647_0_gram202.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram198_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram202_run box36647_0_gram202_left_eq box36647_0_gram202_right_eq box36647_0_gram203_checked box36647_0_gram204_checked

def box36647_0_gram198 : Tree 11 := .split 0 0x0 5 6 (142622073275567) box36647_0_gram199 box36647_0_gram202
private theorem box36647_0_gram198_checked : box36647_0_gram198.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram197_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram198_run box36647_0_gram198_left_eq box36647_0_gram198_right_eq box36647_0_gram199_checked box36647_0_gram202_checked

private def box36647_0_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram197_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_0_gram205_run0 : Option (Grid 11) := box36647_0_gram205_run0Rows.map Grid.ofRows
private theorem box36647_0_gram205_run0_eq : (box36647_0_gram197_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_0_gram205_run0 := by decide +kernel

private theorem box36647_0_gram205_run : box36647_0_gram197_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_0_gram205_run0 :=
  box36647_0_gram205_run0_eq

private def box36647_0_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram205_run0 0 0 5 6 (142622073275567) false).map Grid.toRows)
private def box36647_0_gram205_left : Option (Grid 11) := box36647_0_gram205_leftRows.map Grid.ofRows
private theorem box36647_0_gram205_left_eq : splitChild? row36647Orientation.signs box36647_0_gram205_run0 0 0 5 6 (142622073275567) false = box36647_0_gram205_left := by decide +kernel

private def box36647_0_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram205_run0 0 0 5 6 (142622073275567) true).map Grid.toRows)
private def box36647_0_gram205_right : Option (Grid 11) := box36647_0_gram205_rightRows.map Grid.ofRows
private theorem box36647_0_gram205_right_eq : splitChild? row36647Orientation.signs box36647_0_gram205_run0 0 0 5 6 (142622073275567) true = box36647_0_gram205_right := by decide +kernel

private def box36647_0_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram205_left.bind (run row36647Orientation.signs 6 0x619491646154546264526152))).map Grid.toRows)
private def box36647_0_gram206_run0 : Option (Grid 11) := box36647_0_gram206_run0Rows.map Grid.ofRows
private theorem box36647_0_gram206_run0_eq : (box36647_0_gram205_left.bind (run row36647Orientation.signs 6 0x619491646154546264526152)) = box36647_0_gram206_run0 := by decide +kernel

private theorem box36647_0_gram206_run : box36647_0_gram205_left.bind (run row36647Orientation.signs 6 0x619491646154546264526152) = box36647_0_gram206_run0 :=
  box36647_0_gram206_run0_eq

def box36647_0_gram206 : Tree 11 := .close 6 0x619491646154546264526152
private theorem box36647_0_gram206_checked : box36647_0_gram206.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram205_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram206_run (by decide +kernel)

private def box36647_0_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram205_right.bind (run row36647Orientation.signs 6 0x6542425142a621a5a2655462))).map Grid.toRows)
private def box36647_0_gram207_run0 : Option (Grid 11) := box36647_0_gram207_run0Rows.map Grid.ofRows
private theorem box36647_0_gram207_run0_eq : (box36647_0_gram205_right.bind (run row36647Orientation.signs 6 0x6542425142a621a5a2655462)) = box36647_0_gram207_run0 := by decide +kernel

private theorem box36647_0_gram207_run : box36647_0_gram205_right.bind (run row36647Orientation.signs 6 0x6542425142a621a5a2655462) = box36647_0_gram207_run0 :=
  box36647_0_gram207_run0_eq

def box36647_0_gram207 : Tree 11 := .close 6 0x6542425142a621a5a2655462
private theorem box36647_0_gram207_checked : box36647_0_gram207.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram205_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram207_run (by decide +kernel)

def box36647_0_gram205 : Tree 11 := .split 1 0x4296 5 6 (142622073275567) box36647_0_gram206 box36647_0_gram207
private theorem box36647_0_gram205_checked : box36647_0_gram205.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram197_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram205_run box36647_0_gram205_left_eq box36647_0_gram205_right_eq box36647_0_gram206_checked box36647_0_gram207_checked

def box36647_0_gram197 : Tree 11 := .split 1 0x9276 4 6 (-38571021834008) box36647_0_gram198 box36647_0_gram205
private theorem box36647_0_gram197_checked : box36647_0_gram197.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram189_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram197_run box36647_0_gram197_left_eq box36647_0_gram197_right_eq box36647_0_gram198_checked box36647_0_gram205_checked

def box36647_0_gram189 : Tree 11 := .split 0 0x0 5 6 (90596547554787) box36647_0_gram190 box36647_0_gram197
theorem box36647_0_gram189_checked : box36647_0_gram189.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram189_run box36647_0_gram189_left_eq box36647_0_gram189_right_eq box36647_0_gram190_checked box36647_0_gram197_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
