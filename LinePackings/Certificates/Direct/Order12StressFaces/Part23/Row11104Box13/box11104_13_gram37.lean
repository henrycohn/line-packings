module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.Bounds

/-! # Gram checks for row 11104 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram27_right.bind (run row11104Orientation.signs 1 0x7263))).map Grid.toRows)
private def box11104_13_gram37_run0 : Option (Grid 12) := box11104_13_gram37_run0Rows.map Grid.ofRows
private theorem box11104_13_gram37_run0_eq : (box11104_13_gram27_right.bind (run row11104Orientation.signs 1 0x7263)) = box11104_13_gram37_run0 := by decide +kernel

private theorem box11104_13_gram37_run : box11104_13_gram27_right.bind (run row11104Orientation.signs 1 0x7263) = box11104_13_gram37_run0 :=
  box11104_13_gram37_run0_eq

private def box11104_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram37_run0 0 0 3 4 (85743634662212) false).map Grid.toRows)
private def box11104_13_gram37_left : Option (Grid 12) := box11104_13_gram37_leftRows.map Grid.ofRows
private theorem box11104_13_gram37_left_eq : splitChild? row11104Orientation.signs box11104_13_gram37_run0 0 0 3 4 (85743634662212) false = box11104_13_gram37_left := by decide +kernel

private def box11104_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram37_run0 0 0 3 4 (85743634662212) true).map Grid.toRows)
private def box11104_13_gram37_right : Option (Grid 12) := box11104_13_gram37_rightRows.map Grid.ofRows
private theorem box11104_13_gram37_right_eq : splitChild? row11104Orientation.signs box11104_13_gram37_run0 0 0 3 4 (85743634662212) true = box11104_13_gram37_right := by decide +kernel

private def box11104_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram37_left.bind (run row11104Orientation.signs 16 0xa2439043753232407430b3979364706392436043756293626532a34190414031))).map Grid.toRows)
private def box11104_13_gram38_run0 : Option (Grid 12) := box11104_13_gram38_run0Rows.map Grid.ofRows
private theorem box11104_13_gram38_run0_eq : (box11104_13_gram37_left.bind (run row11104Orientation.signs 16 0xa2439043753232407430b3979364706392436043756293626532a34190414031)) = box11104_13_gram38_run0 := by decide +kernel

private theorem box11104_13_gram38_run : box11104_13_gram37_left.bind (run row11104Orientation.signs 16 0xa2439043753232407430b3979364706392436043756293626532a34190414031) = box11104_13_gram38_run0 :=
  box11104_13_gram38_run0_eq

private def box11104_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram38_run0 0 0 3 6 (59094659621667) false).map Grid.toRows)
private def box11104_13_gram38_left : Option (Grid 12) := box11104_13_gram38_leftRows.map Grid.ofRows
private theorem box11104_13_gram38_left_eq : splitChild? row11104Orientation.signs box11104_13_gram38_run0 0 0 3 6 (59094659621667) false = box11104_13_gram38_left := by decide +kernel

private def box11104_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram38_run0 0 0 3 6 (59094659621667) true).map Grid.toRows)
private def box11104_13_gram38_right : Option (Grid 12) := box11104_13_gram38_rightRows.map Grid.ofRows
private theorem box11104_13_gram38_right_eq : splitChild? row11104Orientation.signs box11104_13_gram38_run0 0 0 3 6 (59094659621667) true = box11104_13_gram38_right := by decide +kernel

private def box11104_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram38_left.bind (run row11104Orientation.signs 32 0x54baa19775a4a674a964a764a653a341b48054baa7b9a197a964b573a653b042a341b480a7b9a19775a4a674a964a764a653b042a3418490b48054baa7b9a197b285a964b573a65382438043b042a3418490b480a197b28575a4a67454baa7b9a964a764b573a65382438043a3418490a340b297a19775a4a674b273b07375635463914390438043653284903240a7b9b497b397b097a097b58497649364b0737463726342637063))).map Grid.toRows)
private def box11104_13_gram39_run0 : Option (Grid 12) := box11104_13_gram39_run0Rows.map Grid.ofRows
private theorem box11104_13_gram39_run0_eq : (box11104_13_gram38_left.bind (run row11104Orientation.signs 32 0x54baa19775a4a674a964a764a653a341b48054baa7b9a197a964b573a653b042a341b480a7b9a19775a4a674a964a764a653b042a3418490b48054baa7b9a197b285a964b573a65382438043b042a3418490b480a197b28575a4a67454baa7b9a964a764b573a65382438043a3418490a340b297a19775a4a674b273b07375635463914390438043653284903240a7b9b497b397b097a097b58497649364b0737463726342637063)) = box11104_13_gram39_run0 := by decide +kernel

private def box11104_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram39_run0.bind (run row11104Orientation.signs 32 0x54baa19775a4a674a964a764a653a341b48054baa7b9a197a964b573a653b042a341b480a7b9a19775a4a674a964a764a653b042a3418490b48054baa7b9a197b285a964b573a65382438043b042a3418490b480a197b28575a4a67454baa7b9a964a764b573a653))).map Grid.toRows)
private def box11104_13_gram39_run32 : Option (Grid 12) := box11104_13_gram39_run32Rows.map Grid.ofRows
private theorem box11104_13_gram39_run32_eq : (box11104_13_gram39_run0.bind (run row11104Orientation.signs 32 0x54baa19775a4a674a964a764a653a341b48054baa7b9a197a964b573a653b042a341b480a7b9a19775a4a674a964a764a653b042a3418490b48054baa7b9a197b285a964b573a65382438043b042a3418490b480a197b28575a4a67454baa7b9a964a764b573a653)) = box11104_13_gram39_run32 := by decide +kernel

private def box11104_13_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram39_run32.bind (run row11104Orientation.signs 20 0x54baa19775a4a674a964a764a653a341b48054baa7b9a197a964b573a653b042a341b480a7b9a197))).map Grid.toRows)
private def box11104_13_gram39_run64 : Option (Grid 12) := box11104_13_gram39_run64Rows.map Grid.ofRows
private theorem box11104_13_gram39_run64_eq : (box11104_13_gram39_run32.bind (run row11104Orientation.signs 20 0x54baa19775a4a674a964a764a653a341b48054baa7b9a197a964b573a653b042a341b480a7b9a197)) = box11104_13_gram39_run64 := by decide +kernel

private theorem box11104_13_gram39_run : box11104_13_gram38_left.bind (run row11104Orientation.signs 84 0x54baa19775a4a674a964a764a653a341b48054baa7b9a197a964b573a653b042a341b480a7b9a19775a4a674a964a764a653b042a3418490b48054baa7b9a197b285a964b573a65382438043b042a3418490b480a197b28575a4a67454baa7b9a964a764b573a65382438043a3418490a340b297a19775a4a674b273b07375635463914390438043653284903240a7b9b497b397b097a097b58497649364b0737463726342637063) = box11104_13_gram39_run64 :=
  run_from_eq row11104Orientation.signs 32 52 0x54baa19775a4a674a964a764a653a341b48054baa7b9a197a964b573a653b042a341b480a7b9a19775a4a674a964a764a653b042a3418490b48054baa7b9a197b285a964b573a65382438043b042a3418490b480a197b28575a4a67454baa7b9a964a764b573a65382438043a3418490a340b297a19775a4a674b273b07375635463914390438043653284903240a7b9b497b397b097a097b58497649364b0737463726342637063 box11104_13_gram39_run0_eq (run_from_eq row11104Orientation.signs 32 20 0x54baa19775a4a674a964a764a653a341b48054baa7b9a197a964b573a653b042a341b480a7b9a19775a4a674a964a764a653b042a3418490b48054baa7b9a197b285a964b573a65382438043b042a3418490b480a197b28575a4a67454baa7b9a964a764b573a653 box11104_13_gram39_run32_eq (box11104_13_gram39_run64_eq))

private def box11104_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram39_run64 0 0 3 4 (76066744235564) false).map Grid.toRows)
private def box11104_13_gram39_left : Option (Grid 12) := box11104_13_gram39_leftRows.map Grid.ofRows
private theorem box11104_13_gram39_left_eq : splitChild? row11104Orientation.signs box11104_13_gram39_run64 0 0 3 4 (76066744235564) false = box11104_13_gram39_left := by decide +kernel

private def box11104_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram39_run64 0 0 3 4 (76066744235564) true).map Grid.toRows)
private def box11104_13_gram39_right : Option (Grid 12) := box11104_13_gram39_rightRows.map Grid.ofRows
private theorem box11104_13_gram39_right_eq : splitChild? row11104Orientation.signs box11104_13_gram39_run64 0 0 3 4 (76066744235564) true = box11104_13_gram39_right := by decide +kernel

private def box11104_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram39_left.bind (run row11104Orientation.signs 16 0x54bab597b497547674a575a4a76497649564756374635463a6536532a3413240))).map Grid.toRows)
private def box11104_13_gram40_run0 : Option (Grid 12) := box11104_13_gram40_run0Rows.map Grid.ofRows
private theorem box11104_13_gram40_run0_eq : (box11104_13_gram39_left.bind (run row11104Orientation.signs 16 0x54bab597b497547674a575a4a76497649564756374635463a6536532a3413240)) = box11104_13_gram40_run0 := by decide +kernel

private theorem box11104_13_gram40_run : box11104_13_gram39_left.bind (run row11104Orientation.signs 16 0x54bab597b497547674a575a4a76497649564756374635463a6536532a3413240) = box11104_13_gram40_run0 :=
  box11104_13_gram40_run0_eq

def box11104_13_gram40 : Tree 12 := .close 16 0x54bab597b497547674a575a4a76497649564756374635463a6536532a3413240
private theorem box11104_13_gram40_checked : box11104_13_gram40.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram40_run (by decide +kernel)

private def box11104_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram39_right.bind (run row11104Orientation.signs 28 0x74a5a765746575a4a674a76475635463a653a372a3426532324054baa7b9b497a9649764b573756374634263a653a2536532a34140313240))).map Grid.toRows)
private def box11104_13_gram41_run0 : Option (Grid 12) := box11104_13_gram41_run0Rows.map Grid.ofRows
private theorem box11104_13_gram41_run0_eq : (box11104_13_gram39_right.bind (run row11104Orientation.signs 28 0x74a5a765746575a4a674a76475635463a653a372a3426532324054baa7b9b497a9649764b573756374634263a653a2536532a34140313240)) = box11104_13_gram41_run0 := by decide +kernel

private theorem box11104_13_gram41_run : box11104_13_gram39_right.bind (run row11104Orientation.signs 28 0x74a5a765746575a4a674a76475635463a653a372a3426532324054baa7b9b497a9649764b573756374634263a653a2536532a34140313240) = box11104_13_gram41_run0 :=
  box11104_13_gram41_run0_eq

def box11104_13_gram41 : Tree 12 := .close 28 0x74a5a765746575a4a674a76475635463a653a372a3426532324054baa7b9b497a9649764b573756374634263a653a2536532a34140313240
private theorem box11104_13_gram41_checked : box11104_13_gram41.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram41_run (by decide +kernel)

def box11104_13_gram39 : Tree 12 := .split 84 0x54baa19775a4a674a964a764a653a341b48054baa7b9a197a964b573a653b042a341b480a7b9a19775a4a674a964a764a653b042a3418490b48054baa7b9a197b285a964b573a65382438043b042a3418490b480a197b28575a4a67454baa7b9a964a764b573a65382438043a3418490a340b297a19775a4a674b273b07375635463914390438043653284903240a7b9b497b397b097a097b58497649364b0737463726342637063 3 4 (76066744235564) box11104_13_gram40 box11104_13_gram41
private theorem box11104_13_gram39_checked : box11104_13_gram39.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram39_run box11104_13_gram39_left_eq box11104_13_gram39_right_eq box11104_13_gram40_checked box11104_13_gram41_checked

private def box11104_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram38_right.bind (run row11104Orientation.signs 32 0x75ba54baa7b9a197b285a375a274a964b573a653a253b3a2a732a34175baa7b9a197b285a964b573a653a253b3a2a732a341849075bab297a197b2a5b584a674a274a372a732b4808240a7b9b0a9a96482438043a372a04254328490756372634263a653a253804390626532a3418490a3403240a197b097a097a674a2749264426370639143904380439062603184903240a7b9976493649264b273b073746372634263716361436043))).map Grid.toRows)
private def box11104_13_gram42_run0 : Option (Grid 12) := box11104_13_gram42_run0Rows.map Grid.ofRows
private theorem box11104_13_gram42_run0_eq : (box11104_13_gram38_right.bind (run row11104Orientation.signs 32 0x75ba54baa7b9a197b285a375a274a964b573a653a253b3a2a732a34175baa7b9a197b285a964b573a653a253b3a2a732a341849075bab297a197b2a5b584a674a274a372a732b4808240a7b9b0a9a96482438043a372a04254328490756372634263a653a253804390626532a3418490a3403240a197b097a097a674a2749264426370639143904380439062603184903240a7b9976493649264b273b073746372634263716361436043)) = box11104_13_gram42_run0 := by decide +kernel

private def box11104_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram42_run0.bind (run row11104Orientation.signs 32 0x75ba54baa7b9a197b285a375a274a964b573a653a253b3a2a732a34175baa7b9a197b285a964b573a653a253b3a2a732a341849075bab297a197b2a5b584a674a274a372a732b4808240a7b9b0a9a96482438043a372a04254328490756372634263a653a25380439062))).map Grid.toRows)
private def box11104_13_gram42_run32 : Option (Grid 12) := box11104_13_gram42_run32Rows.map Grid.ofRows
private theorem box11104_13_gram42_run32_eq : (box11104_13_gram42_run0.bind (run row11104Orientation.signs 32 0x75ba54baa7b9a197b285a375a274a964b573a653a253b3a2a732a34175baa7b9a197b285a964b573a653a253b3a2a732a341849075bab297a197b2a5b584a674a274a372a732b4808240a7b9b0a9a96482438043a372a04254328490756372634263a653a25380439062)) = box11104_13_gram42_run32 := by decide +kernel

private def box11104_13_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram42_run32.bind (run row11104Orientation.signs 21 0x75ba54baa7b9a197b285a375a274a964b573a653a253b3a2a732a34175baa7b9a197b285a964b573a653))).map Grid.toRows)
private def box11104_13_gram42_run64 : Option (Grid 12) := box11104_13_gram42_run64Rows.map Grid.ofRows
private theorem box11104_13_gram42_run64_eq : (box11104_13_gram42_run32.bind (run row11104Orientation.signs 21 0x75ba54baa7b9a197b285a375a274a964b573a653a253b3a2a732a34175baa7b9a197b285a964b573a653)) = box11104_13_gram42_run64 := by decide +kernel

private theorem box11104_13_gram42_run : box11104_13_gram38_right.bind (run row11104Orientation.signs 85 0x75ba54baa7b9a197b285a375a274a964b573a653a253b3a2a732a34175baa7b9a197b285a964b573a653a253b3a2a732a341849075bab297a197b2a5b584a674a274a372a732b4808240a7b9b0a9a96482438043a372a04254328490756372634263a653a253804390626532a3418490a3403240a197b097a097a674a2749264426370639143904380439062603184903240a7b9976493649264b273b073746372634263716361436043) = box11104_13_gram42_run64 :=
  run_from_eq row11104Orientation.signs 32 53 0x75ba54baa7b9a197b285a375a274a964b573a653a253b3a2a732a34175baa7b9a197b285a964b573a653a253b3a2a732a341849075bab297a197b2a5b584a674a274a372a732b4808240a7b9b0a9a96482438043a372a04254328490756372634263a653a253804390626532a3418490a3403240a197b097a097a674a2749264426370639143904380439062603184903240a7b9976493649264b273b073746372634263716361436043 box11104_13_gram42_run0_eq (run_from_eq row11104Orientation.signs 32 21 0x75ba54baa7b9a197b285a375a274a964b573a653a253b3a2a732a34175baa7b9a197b285a964b573a653a253b3a2a732a341849075bab297a197b2a5b584a674a274a372a732b4808240a7b9b0a9a96482438043a372a04254328490756372634263a653a25380439062 box11104_13_gram42_run32_eq (box11104_13_gram42_run64_eq))

private def box11104_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram42_run64 0 0 3 4 (76066744235564) false).map Grid.toRows)
private def box11104_13_gram42_left : Option (Grid 12) := box11104_13_gram42_leftRows.map Grid.ofRows
private theorem box11104_13_gram42_left_eq : splitChild? row11104Orientation.signs box11104_13_gram42_run64 0 0 3 4 (76066744235564) false = box11104_13_gram42_left := by decide +kernel

private def box11104_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram42_run64 0 0 3 4 (76066744235564) true).map Grid.toRows)
private def box11104_13_gram42_right : Option (Grid 12) := box11104_13_gram42_rightRows.map Grid.ofRows
private theorem box11104_13_gram42_right_eq : splitChild? row11104Orientation.signs box11104_13_gram42_run64 0 0 3 4 (76066744235564) true = box11104_13_gram42_right := by decide +kernel

private def box11104_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram42_left.bind (run row11104Orientation.signs 15 0x745275ba54baa7b9b497a964a764976474637263a653a342653254323240))).map Grid.toRows)
private def box11104_13_gram43_run0 : Option (Grid 12) := box11104_13_gram43_run0Rows.map Grid.ofRows
private theorem box11104_13_gram43_run0_eq : (box11104_13_gram42_left.bind (run row11104Orientation.signs 15 0x745275ba54baa7b9b497a964a764976474637263a653a342653254323240)) = box11104_13_gram43_run0 := by decide +kernel

private theorem box11104_13_gram43_run : box11104_13_gram42_left.bind (run row11104Orientation.signs 15 0x745275ba54baa7b9b497a964a764976474637263a653a342653254323240) = box11104_13_gram43_run0 :=
  box11104_13_gram43_run0_eq

def box11104_13_gram43 : Tree 12 := .close 15 0x745275ba54baa7b9b497a964a764976474637263a653a342653254323240
private theorem box11104_13_gram43_checked : box11104_13_gram43.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram43_run (by decide +kernel)

private def box11104_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram42_right.bind (run row11104Orientation.signs 21 0x74b2b4a2b472b297b4a5b285a27497649264b5737563746372634263a2538243b3a265325432a3413240))).map Grid.toRows)
private def box11104_13_gram44_run0 : Option (Grid 12) := box11104_13_gram44_run0Rows.map Grid.ofRows
private theorem box11104_13_gram44_run0_eq : (box11104_13_gram42_right.bind (run row11104Orientation.signs 21 0x74b2b4a2b472b297b4a5b285a27497649264b5737563746372634263a2538243b3a265325432a3413240)) = box11104_13_gram44_run0 := by decide +kernel

private theorem box11104_13_gram44_run : box11104_13_gram42_right.bind (run row11104Orientation.signs 21 0x74b2b4a2b472b297b4a5b285a27497649264b5737563746372634263a2538243b3a265325432a3413240) = box11104_13_gram44_run0 :=
  box11104_13_gram44_run0_eq

def box11104_13_gram44 : Tree 12 := .close 21 0x74b2b4a2b472b297b4a5b285a27497649264b5737563746372634263a2538243b3a265325432a3413240
private theorem box11104_13_gram44_checked : box11104_13_gram44.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram44_run (by decide +kernel)

def box11104_13_gram42 : Tree 12 := .split 85 0x75ba54baa7b9a197b285a375a274a964b573a653a253b3a2a732a34175baa7b9a197b285a964b573a653a253b3a2a732a341849075bab297a197b2a5b584a674a274a372a732b4808240a7b9b0a9a96482438043a372a04254328490756372634263a653a253804390626532a3418490a3403240a197b097a097a674a2749264426370639143904380439062603184903240a7b9976493649264b273b073746372634263716361436043 3 4 (76066744235564) box11104_13_gram43 box11104_13_gram44
private theorem box11104_13_gram42_checked : box11104_13_gram42.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram42_run box11104_13_gram42_left_eq box11104_13_gram42_right_eq box11104_13_gram43_checked box11104_13_gram44_checked

def box11104_13_gram38 : Tree 12 := .split 16 0xa2439043753232407430b3979364706392436043756293626532a34190414031 3 6 (59094659621667) box11104_13_gram39 box11104_13_gram42
private theorem box11104_13_gram38_checked : box11104_13_gram38.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram38_run box11104_13_gram38_left_eq box11104_13_gram38_right_eq box11104_13_gram39_checked box11104_13_gram42_checked

private def box11104_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram37_right.bind (run row11104Orientation.signs 32 0xa04260424263a253914380439362a3418490a3403240b397a197a0979264426380438490914390438043906275326032324093649264a254546342638453924361436043756293626532603240313240))).map Grid.toRows)
private def box11104_13_gram45_run0 : Option (Grid 12) := box11104_13_gram45_run0Rows.map Grid.ofRows
private theorem box11104_13_gram45_run0_eq : (box11104_13_gram37_right.bind (run row11104Orientation.signs 32 0xa04260424263a253914380439362a3418490a3403240b397a197a0979264426380438490914390438043906275326032324093649264a254546342638453924361436043756293626532603240313240)) = box11104_13_gram45_run0 := by decide +kernel

private def box11104_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram45_run0.bind (run row11104Orientation.signs 8 0xa04260424263a253914380439362a341))).map Grid.toRows)
private def box11104_13_gram45_run32 : Option (Grid 12) := box11104_13_gram45_run32Rows.map Grid.ofRows
private theorem box11104_13_gram45_run32_eq : (box11104_13_gram45_run0.bind (run row11104Orientation.signs 8 0xa04260424263a253914380439362a341)) = box11104_13_gram45_run32 := by decide +kernel

private theorem box11104_13_gram45_run : box11104_13_gram37_right.bind (run row11104Orientation.signs 40 0xa04260424263a253914380439362a3418490a3403240b397a197a0979264426380438490914390438043906275326032324093649264a254546342638453924361436043756293626532603240313240) = box11104_13_gram45_run32 :=
  run_from_eq row11104Orientation.signs 32 8 0xa04260424263a253914380439362a3418490a3403240b397a197a0979264426380438490914390438043906275326032324093649264a254546342638453924361436043756293626532603240313240 box11104_13_gram45_run0_eq (box11104_13_gram45_run32_eq)

private def box11104_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram45_run32 0 0 3 6 (59094659621667) false).map Grid.toRows)
private def box11104_13_gram45_left : Option (Grid 12) := box11104_13_gram45_leftRows.map Grid.ofRows
private theorem box11104_13_gram45_left_eq : splitChild? row11104Orientation.signs box11104_13_gram45_run32 0 0 3 6 (59094659621667) false = box11104_13_gram45_left := by decide +kernel

private def box11104_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram45_run32 0 0 3 6 (59094659621667) true).map Grid.toRows)
private def box11104_13_gram45_right : Option (Grid 12) := box11104_13_gram45_rightRows.map Grid.ofRows
private theorem box11104_13_gram45_right_eq : splitChild? row11104Orientation.signs box11104_13_gram45_run32 0 0 3 6 (59094659621667) true = box11104_13_gram45_right := by decide +kernel

private def box11104_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram45_left.bind (run row11104Orientation.signs 32 0x54baa197b285a274a964b573b3a2a732b48075baa7b9b0a9b285a375a674a274a964b573b3a2a73275baa7b9a674a274a964a732a7b9b285a375a674a274a96475baa7b9a674a964b573b3a2a042a732824075baa7b9b297a674a274a9649264a7b9a674a964726342632163a653a25382432143a3418490a3403240a7b9a197a097b285a674a964b57375634263a6539062a73265326032a341a34082403240a7b9b397a197b097a097b584a674b27497649264b2737463426391437432b4803240b0a9b0979364b0737263426370636043))).map Grid.toRows)
private def box11104_13_gram46_run0 : Option (Grid 12) := box11104_13_gram46_run0Rows.map Grid.ofRows
private theorem box11104_13_gram46_run0_eq : (box11104_13_gram45_left.bind (run row11104Orientation.signs 32 0x54baa197b285a274a964b573b3a2a732b48075baa7b9b0a9b285a375a674a274a964b573b3a2a73275baa7b9a674a274a964a732a7b9b285a375a674a274a96475baa7b9a674a964b573b3a2a042a732824075baa7b9b297a674a274a9649264a7b9a674a964726342632163a653a25382432143a3418490a3403240a7b9a197a097b285a674a964b57375634263a6539062a73265326032a341a34082403240a7b9b397a197b097a097b584a674b27497649264b2737463426391437432b4803240b0a9b0979364b0737263426370636043)) = box11104_13_gram46_run0 := by decide +kernel

private def box11104_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram46_run0.bind (run row11104Orientation.signs 32 0x54baa197b285a274a964b573b3a2a732b48075baa7b9b0a9b285a375a674a274a964b573b3a2a73275baa7b9a674a274a964a732a7b9b285a375a674a274a96475baa7b9a674a964b573b3a2a042a732824075baa7b9b297a674a274a9649264a7b9a674a964726342632163a653a25382432143a3418490a3403240a7b9a197a097b285a674a964b57375634263a6539062))).map Grid.toRows)
private def box11104_13_gram46_run32 : Option (Grid 12) := box11104_13_gram46_run32Rows.map Grid.ofRows
private theorem box11104_13_gram46_run32_eq : (box11104_13_gram46_run0.bind (run row11104Orientation.signs 32 0x54baa197b285a274a964b573b3a2a732b48075baa7b9b0a9b285a375a674a274a964b573b3a2a73275baa7b9a674a274a964a732a7b9b285a375a674a274a96475baa7b9a674a964b573b3a2a042a732824075baa7b9b297a674a274a9649264a7b9a674a964726342632163a653a25382432143a3418490a3403240a7b9a197a097b285a674a964b57375634263a6539062)) = box11104_13_gram46_run32 := by decide +kernel

private def box11104_13_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram46_run32.bind (run row11104Orientation.signs 32 0x54baa197b285a274a964b573b3a2a732b48075baa7b9b0a9b285a375a674a274a964b573b3a2a73275baa7b9a674a274a964a732a7b9b285a375a674a274a96475baa7b9a674a964b573b3a2a042a7328240))).map Grid.toRows)
private def box11104_13_gram46_run64 : Option (Grid 12) := box11104_13_gram46_run64Rows.map Grid.ofRows
private theorem box11104_13_gram46_run64_eq : (box11104_13_gram46_run32.bind (run row11104Orientation.signs 32 0x54baa197b285a274a964b573b3a2a732b48075baa7b9b0a9b285a375a674a274a964b573b3a2a73275baa7b9a674a274a964a732a7b9b285a375a674a274a96475baa7b9a674a964b573b3a2a042a7328240)) = box11104_13_gram46_run64 := by decide +kernel

private def box11104_13_gram46_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram46_run64.bind (run row11104Orientation.signs 9 0x54baa197b285a274a964b573b3a2a732b480))).map Grid.toRows)
private def box11104_13_gram46_run96 : Option (Grid 12) := box11104_13_gram46_run96Rows.map Grid.ofRows
private theorem box11104_13_gram46_run96_eq : (box11104_13_gram46_run64.bind (run row11104Orientation.signs 9 0x54baa197b285a274a964b573b3a2a732b480)) = box11104_13_gram46_run96 := by decide +kernel

private theorem box11104_13_gram46_run : box11104_13_gram45_left.bind (run row11104Orientation.signs 105 0x54baa197b285a274a964b573b3a2a732b48075baa7b9b0a9b285a375a674a274a964b573b3a2a73275baa7b9a674a274a964a732a7b9b285a375a674a274a96475baa7b9a674a964b573b3a2a042a732824075baa7b9b297a674a274a9649264a7b9a674a964726342632163a653a25382432143a3418490a3403240a7b9a197a097b285a674a964b57375634263a6539062a73265326032a341a34082403240a7b9b397a197b097a097b584a674b27497649264b2737463426391437432b4803240b0a9b0979364b0737263426370636043) = box11104_13_gram46_run96 :=
  run_from_eq row11104Orientation.signs 32 73 0x54baa197b285a274a964b573b3a2a732b48075baa7b9b0a9b285a375a674a274a964b573b3a2a73275baa7b9a674a274a964a732a7b9b285a375a674a274a96475baa7b9a674a964b573b3a2a042a732824075baa7b9b297a674a274a9649264a7b9a674a964726342632163a653a25382432143a3418490a3403240a7b9a197a097b285a674a964b57375634263a6539062a73265326032a341a34082403240a7b9b397a197b097a097b584a674b27497649264b2737463426391437432b4803240b0a9b0979364b0737263426370636043 box11104_13_gram46_run0_eq (run_from_eq row11104Orientation.signs 32 41 0x54baa197b285a274a964b573b3a2a732b48075baa7b9b0a9b285a375a674a274a964b573b3a2a73275baa7b9a674a274a964a732a7b9b285a375a674a274a96475baa7b9a674a964b573b3a2a042a732824075baa7b9b297a674a274a9649264a7b9a674a964726342632163a653a25382432143a3418490a3403240a7b9a197a097b285a674a964b57375634263a6539062 box11104_13_gram46_run32_eq (run_from_eq row11104Orientation.signs 32 9 0x54baa197b285a274a964b573b3a2a732b48075baa7b9b0a9b285a375a674a274a964b573b3a2a73275baa7b9a674a274a964a732a7b9b285a375a674a274a96475baa7b9a674a964b573b3a2a042a7328240 box11104_13_gram46_run64_eq (box11104_13_gram46_run96_eq)))

private def box11104_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram46_run96 0 0 3 4 (95420525088859) false).map Grid.toRows)
private def box11104_13_gram46_left : Option (Grid 12) := box11104_13_gram46_leftRows.map Grid.ofRows
private theorem box11104_13_gram46_left_eq : splitChild? row11104Orientation.signs box11104_13_gram46_run96 0 0 3 4 (95420525088859) false = box11104_13_gram46_left := by decide +kernel

private def box11104_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram46_run96 0 0 3 4 (95420525088859) true).map Grid.toRows)
private def box11104_13_gram46_right : Option (Grid 12) := box11104_13_gram46_rightRows.map Grid.ofRows
private theorem box11104_13_gram46_right_eq : splitChild? row11104Orientation.signs box11104_13_gram46_run96 0 0 3 4 (95420525088859) true = box11104_13_gram46_right := by decide +kernel

private def box11104_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram46_left.bind (run row11104Orientation.signs 32 0xb0a4b074a05474b2b4a2b472a0425042542054ba50b8b297b097b4a5b285b085b0a497649264b57375637463726342637063a25382439043804360435043b3a2a342a04250426532543240313240))).map Grid.toRows)
private def box11104_13_gram47_run0 : Option (Grid 12) := box11104_13_gram47_run0Rows.map Grid.ofRows
private theorem box11104_13_gram47_run0_eq : (box11104_13_gram46_left.bind (run row11104Orientation.signs 32 0xb0a4b074a05474b2b4a2b472a0425042542054ba50b8b297b097b4a5b285b085b0a497649264b57375637463726342637063a25382439043804360435043b3a2a342a04250426532543240313240)) = box11104_13_gram47_run0 := by decide +kernel

private def box11104_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram47_run0.bind (run row11104Orientation.signs 7 0xb0a4b074a05474b2b4a2b472a042))).map Grid.toRows)
private def box11104_13_gram47_run32 : Option (Grid 12) := box11104_13_gram47_run32Rows.map Grid.ofRows
private theorem box11104_13_gram47_run32_eq : (box11104_13_gram47_run0.bind (run row11104Orientation.signs 7 0xb0a4b074a05474b2b4a2b472a042)) = box11104_13_gram47_run32 := by decide +kernel

private theorem box11104_13_gram47_run : box11104_13_gram46_left.bind (run row11104Orientation.signs 39 0xb0a4b074a05474b2b4a2b472a0425042542054ba50b8b297b097b4a5b285b085b0a497649264b57375637463726342637063a25382439043804360435043b3a2a342a04250426532543240313240) = box11104_13_gram47_run32 :=
  run_from_eq row11104Orientation.signs 32 7 0xb0a4b074a05474b2b4a2b472a0425042542054ba50b8b297b097b4a5b285b085b0a497649264b57375637463726342637063a25382439043804360435043b3a2a342a04250426532543240313240 box11104_13_gram47_run0_eq (box11104_13_gram47_run32_eq)

def box11104_13_gram47 : Tree 12 := .close 39 0xb0a4b074a05474b2b4a2b472a0425042542054ba50b8b297b097b4a5b285b085b0a497649264b57375637463726342637063a25382439043804360435043b3a2a342a04250426532543240313240
private theorem box11104_13_gram47_checked : box11104_13_gram47.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram47_run (by decide +kernel)

private def box11104_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram46_right.bind (run row11104Orientation.signs 32 0x21b7b2a5b1a4a27472634263a253214374b2b4a2b4803240a7b9b0a953b8b297b197b097b376b685b285a96497649264b673b573756374637263426371637063a653a2538643824391436143904380436043b3a2b1a29362a0426532a3414031a3403240))).map Grid.toRows)
private def box11104_13_gram48_run0 : Option (Grid 12) := box11104_13_gram48_run0Rows.map Grid.ofRows
private theorem box11104_13_gram48_run0_eq : (box11104_13_gram46_right.bind (run row11104Orientation.signs 32 0x21b7b2a5b1a4a27472634263a253214374b2b4a2b4803240a7b9b0a953b8b297b197b097b376b685b285a96497649264b673b573756374637263426371637063a653a2538643824391436143904380436043b3a2b1a29362a0426532a3414031a3403240)) = box11104_13_gram48_run0 := by decide +kernel

private def box11104_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram48_run0.bind (run row11104Orientation.signs 18 0x21b7b2a5b1a4a27472634263a253214374b2b4a2b4803240a7b9b0a953b8b297b197b097))).map Grid.toRows)
private def box11104_13_gram48_run32 : Option (Grid 12) := box11104_13_gram48_run32Rows.map Grid.ofRows
private theorem box11104_13_gram48_run32_eq : (box11104_13_gram48_run0.bind (run row11104Orientation.signs 18 0x21b7b2a5b1a4a27472634263a253214374b2b4a2b4803240a7b9b0a953b8b297b197b097)) = box11104_13_gram48_run32 := by decide +kernel

private theorem box11104_13_gram48_run : box11104_13_gram46_right.bind (run row11104Orientation.signs 50 0x21b7b2a5b1a4a27472634263a253214374b2b4a2b4803240a7b9b0a953b8b297b197b097b376b685b285a96497649264b673b573756374637263426371637063a653a2538643824391436143904380436043b3a2b1a29362a0426532a3414031a3403240) = box11104_13_gram48_run32 :=
  run_from_eq row11104Orientation.signs 32 18 0x21b7b2a5b1a4a27472634263a253214374b2b4a2b4803240a7b9b0a953b8b297b197b097b376b685b285a96497649264b673b573756374637263426371637063a653a2538643824391436143904380436043b3a2b1a29362a0426532a3414031a3403240 box11104_13_gram48_run0_eq (box11104_13_gram48_run32_eq)

def box11104_13_gram48 : Tree 12 := .close 50 0x21b7b2a5b1a4a27472634263a253214374b2b4a2b4803240a7b9b0a953b8b297b197b097b376b685b285a96497649264b673b573756374637263426371637063a653a2538643824391436143904380436043b3a2b1a29362a0426532a3414031a3403240
private theorem box11104_13_gram48_checked : box11104_13_gram48.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram48_run (by decide +kernel)

def box11104_13_gram46 : Tree 12 := .split 105 0x54baa197b285a274a964b573b3a2a732b48075baa7b9b0a9b285a375a674a274a964b573b3a2a73275baa7b9a674a274a964a732a7b9b285a375a674a274a96475baa7b9a674a964b573b3a2a042a732824075baa7b9b297a674a274a9649264a7b9a674a964726342632163a653a25382432143a3418490a3403240a7b9a197a097b285a674a964b57375634263a6539062a73265326032a341a34082403240a7b9b397a197b097a097b584a674b27497649264b2737463426391437432b4803240b0a9b0979364b0737263426370636043 3 4 (95420525088859) box11104_13_gram47 box11104_13_gram48
private theorem box11104_13_gram46_checked : box11104_13_gram46.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram46_run box11104_13_gram46_left_eq box11104_13_gram46_right_eq box11104_13_gram47_checked box11104_13_gram48_checked

private def box11104_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram45_right.bind (run row11104Orientation.signs 32 0xb2a3a253a3b2b372b376b685b285b673b5737563726386438243b3a2a3726532a34184908240324075baa7b9b297a197b285b5849764746372634263a253824391438043936290626042a73274325432a3418490b480a3403240b0a9a197b097a0979264b273b073846372634263716370636143604390626031))).map Grid.toRows)
private def box11104_13_gram49_run0 : Option (Grid 12) := box11104_13_gram49_run0Rows.map Grid.ofRows
private theorem box11104_13_gram49_run0_eq : (box11104_13_gram45_right.bind (run row11104Orientation.signs 32 0xb2a3a253a3b2b372b376b685b285b673b5737563726386438243b3a2a3726532a34184908240324075baa7b9b297a197b285b5849764746372634263a253824391438043936290626042a73274325432a3418490b480a3403240b0a9a197b097a0979264b273b073846372634263716370636143604390626031)) = box11104_13_gram49_run0 := by decide +kernel

private def box11104_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram49_run0.bind (run row11104Orientation.signs 29 0xb2a3a253a3b2b372b376b685b285b673b5737563726386438243b3a2a3726532a34184908240324075baa7b9b297a197b285b584976474637263))).map Grid.toRows)
private def box11104_13_gram49_run32 : Option (Grid 12) := box11104_13_gram49_run32Rows.map Grid.ofRows
private theorem box11104_13_gram49_run32_eq : (box11104_13_gram49_run0.bind (run row11104Orientation.signs 29 0xb2a3a253a3b2b372b376b685b285b673b5737563726386438243b3a2a3726532a34184908240324075baa7b9b297a197b285b584976474637263)) = box11104_13_gram49_run32 := by decide +kernel

private theorem box11104_13_gram49_run : box11104_13_gram45_right.bind (run row11104Orientation.signs 61 0xb2a3a253a3b2b372b376b685b285b673b5737563726386438243b3a2a3726532a34184908240324075baa7b9b297a197b285b5849764746372634263a253824391438043936290626042a73274325432a3418490b480a3403240b0a9a197b097a0979264b273b073846372634263716370636143604390626031) = box11104_13_gram49_run32 :=
  run_from_eq row11104Orientation.signs 32 29 0xb2a3a253a3b2b372b376b685b285b673b5737563726386438243b3a2a3726532a34184908240324075baa7b9b297a197b285b5849764746372634263a253824391438043936290626042a73274325432a3418490b480a3403240b0a9a197b097a0979264b273b073846372634263716370636143604390626031 box11104_13_gram49_run0_eq (box11104_13_gram49_run32_eq)

def box11104_13_gram49 : Tree 12 := .close 61 0xb2a3a253a3b2b372b376b685b285b673b5737563726386438243b3a2a3726532a34184908240324075baa7b9b297a197b285b5849764746372634263a253824391438043936290626042a73274325432a3418490b480a3403240b0a9a197b097a0979264b273b073846372634263716370636143604390626031
private theorem box11104_13_gram49_checked : box11104_13_gram49.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram49_run (by decide +kernel)

def box11104_13_gram45 : Tree 12 := .split 40 0xa04260424263a253914380439362a3418490a3403240b397a197a0979264426380438490914390438043906275326032324093649264a254546342638453924361436043756293626532603240313240 3 6 (59094659621667) box11104_13_gram46 box11104_13_gram49
private theorem box11104_13_gram45_checked : box11104_13_gram45.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram45_run box11104_13_gram45_left_eq box11104_13_gram45_right_eq box11104_13_gram46_checked box11104_13_gram49_checked

def box11104_13_gram37 : Tree 12 := .split 1 0x7263 3 4 (85743634662212) box11104_13_gram38 box11104_13_gram45
theorem box11104_13_gram37_checked : box11104_13_gram37.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram37_run box11104_13_gram37_left_eq box11104_13_gram37_right_eq box11104_13_gram38_checked box11104_13_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
