module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_30_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram507_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_30_gram519_run0 : Option (Grid 12) := box19941_30_gram519_run0Rows.map Grid.ofRows
private theorem box19941_30_gram519_run0_eq : (box19941_30_gram507_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_30_gram519_run0 := by decide +kernel

private theorem box19941_30_gram519_run : box19941_30_gram507_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_30_gram519_run0 :=
  box19941_30_gram519_run0_eq

private def box19941_30_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram519_run0 0 0 1 11 (164604697760379) false).map Grid.toRows)
private def box19941_30_gram519_left : Option (Grid 12) := box19941_30_gram519_leftRows.map Grid.ofRows
private theorem box19941_30_gram519_left_eq : splitChild? row19941Orientation.signs box19941_30_gram519_run0 0 0 1 11 (164604697760379) false = box19941_30_gram519_left := by decide +kernel

private def box19941_30_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram519_run0 0 0 1 11 (164604697760379) true).map Grid.toRows)
private def box19941_30_gram519_right : Option (Grid 12) := box19941_30_gram519_rightRows.map Grid.ofRows
private theorem box19941_30_gram519_right_eq : splitChild? row19941Orientation.signs box19941_30_gram519_run0 0 0 1 11 (164604697760379) true = box19941_30_gram519_right := by decide +kernel

private def box19941_30_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram519_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_30_gram520_run0 : Option (Grid 12) := box19941_30_gram520_run0Rows.map Grid.ofRows
private theorem box19941_30_gram520_run0_eq : (box19941_30_gram519_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_30_gram520_run0 := by decide +kernel

private theorem box19941_30_gram520_run : box19941_30_gram519_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_30_gram520_run0 :=
  box19941_30_gram520_run0_eq

private def box19941_30_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram520_run0 0 0 4 11 (74785813889194) false).map Grid.toRows)
private def box19941_30_gram520_left : Option (Grid 12) := box19941_30_gram520_leftRows.map Grid.ofRows
private theorem box19941_30_gram520_left_eq : splitChild? row19941Orientation.signs box19941_30_gram520_run0 0 0 4 11 (74785813889194) false = box19941_30_gram520_left := by decide +kernel

private def box19941_30_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram520_run0 0 0 4 11 (74785813889194) true).map Grid.toRows)
private def box19941_30_gram520_right : Option (Grid 12) := box19941_30_gram520_rightRows.map Grid.ofRows
private theorem box19941_30_gram520_right_eq : splitChild? row19941Orientation.signs box19941_30_gram520_run0 0 0 4 11 (74785813889194) true = box19941_30_gram520_right := by decide +kernel

private def box19941_30_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram520_left.bind (run row19941Orientation.signs 32 0x536253416320321054ba43ba65a763a7b4a5a5b3a653215360526532a3515341543165206320321075ba54ba43bab4a5b3a5b754a5b3b7a3745321536052a53243517541a341534143b550b4b35454b3a2b3a243a341b041a53154314231403143ba43b5a1b454b1))).map Grid.toRows)
private def box19941_30_gram521_run0 : Option (Grid 12) := box19941_30_gram521_run0Rows.map Grid.ofRows
private theorem box19941_30_gram521_run0_eq : (box19941_30_gram520_left.bind (run row19941Orientation.signs 32 0x536253416320321054ba43ba65a763a7b4a5a5b3a653215360526532a3515341543165206320321075ba54ba43bab4a5b3a5b754a5b3b7a3745321536052a53243517541a341534143b550b4b35454b3a2b3a243a341b041a53154314231403143ba43b5a1b454b1)) = box19941_30_gram521_run0 := by decide +kernel

private def box19941_30_gram521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram521_run0.bind (run row19941Orientation.signs 20 0x536253416320321054ba43ba65a763a7b4a5a5b3a653215360526532a35153415431652063203210))).map Grid.toRows)
private def box19941_30_gram521_run32 : Option (Grid 12) := box19941_30_gram521_run32Rows.map Grid.ofRows
private theorem box19941_30_gram521_run32_eq : (box19941_30_gram521_run0.bind (run row19941Orientation.signs 20 0x536253416320321054ba43ba65a763a7b4a5a5b3a653215360526532a35153415431652063203210)) = box19941_30_gram521_run32 := by decide +kernel

private theorem box19941_30_gram521_run : box19941_30_gram520_left.bind (run row19941Orientation.signs 52 0x536253416320321054ba43ba65a763a7b4a5a5b3a653215360526532a3515341543165206320321075ba54ba43bab4a5b3a5b754a5b3b7a3745321536052a53243517541a341534143b550b4b35454b3a2b3a243a341b041a53154314231403143ba43b5a1b454b1) = box19941_30_gram521_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x536253416320321054ba43ba65a763a7b4a5a5b3a653215360526532a3515341543165206320321075ba54ba43bab4a5b3a5b754a5b3b7a3745321536052a53243517541a341534143b550b4b35454b3a2b3a243a341b041a53154314231403143ba43b5a1b454b1 box19941_30_gram521_run0_eq (box19941_30_gram521_run32_eq)

def box19941_30_gram521 : Tree 12 := .close 52 0x536253416320321054ba43ba65a763a7b4a5a5b3a653215360526532a3515341543165206320321075ba54ba43bab4a5b3a5b754a5b3b7a3745321536052a53243517541a341534143b550b4b35454b3a2b3a243a341b041a53154314231403143ba43b5a1b454b1
private theorem box19941_30_gram521_checked : box19941_30_gram521.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram520_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram521_run (by decide +kernel)

private def box19941_30_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram520_right.bind (run row19941Orientation.signs 2 0xa2b554b1))).map Grid.toRows)
private def box19941_30_gram522_run0 : Option (Grid 12) := box19941_30_gram522_run0Rows.map Grid.ofRows
private theorem box19941_30_gram522_run0_eq : (box19941_30_gram520_right.bind (run row19941Orientation.signs 2 0xa2b554b1)) = box19941_30_gram522_run0 := by decide +kernel

private theorem box19941_30_gram522_run : box19941_30_gram520_right.bind (run row19941Orientation.signs 2 0xa2b554b1) = box19941_30_gram522_run0 :=
  box19941_30_gram522_run0_eq

private def box19941_30_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram522_run0 0 0 3 11 (-53954408290008) false).map Grid.toRows)
private def box19941_30_gram522_left : Option (Grid 12) := box19941_30_gram522_leftRows.map Grid.ofRows
private theorem box19941_30_gram522_left_eq : splitChild? row19941Orientation.signs box19941_30_gram522_run0 0 0 3 11 (-53954408290008) false = box19941_30_gram522_left := by decide +kernel

private def box19941_30_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram522_run0 0 0 3 11 (-53954408290008) true).map Grid.toRows)
private def box19941_30_gram522_right : Option (Grid 12) := box19941_30_gram522_rightRows.map Grid.ofRows
private theorem box19941_30_gram522_right_eq : splitChild? row19941Orientation.signs box19941_30_gram522_run0 0 0 3 11 (-53954408290008) true = box19941_30_gram522_right := by decide +kernel

private def box19941_30_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram522_left.bind (run row19941Orientation.signs 2 0x708181b3))).map Grid.toRows)
private def box19941_30_gram523_run0 : Option (Grid 12) := box19941_30_gram523_run0Rows.map Grid.ofRows
private theorem box19941_30_gram523_run0_eq : (box19941_30_gram522_left.bind (run row19941Orientation.signs 2 0x708181b3)) = box19941_30_gram523_run0 := by decide +kernel

private theorem box19941_30_gram523_run : box19941_30_gram522_left.bind (run row19941Orientation.signs 2 0x708181b3) = box19941_30_gram523_run0 :=
  box19941_30_gram523_run0_eq

private def box19941_30_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram523_run0 0 0 4 11 (97240534856990) false).map Grid.toRows)
private def box19941_30_gram523_left : Option (Grid 12) := box19941_30_gram523_leftRows.map Grid.ofRows
private theorem box19941_30_gram523_left_eq : splitChild? row19941Orientation.signs box19941_30_gram523_run0 0 0 4 11 (97240534856990) false = box19941_30_gram523_left := by decide +kernel

private def box19941_30_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram523_run0 0 0 4 11 (97240534856990) true).map Grid.toRows)
private def box19941_30_gram523_right : Option (Grid 12) := box19941_30_gram523_rightRows.map Grid.ofRows
private theorem box19941_30_gram523_right_eq : splitChild? row19941Orientation.signs box19941_30_gram523_run0 0 0 4 11 (97240534856990) true = box19941_30_gram523_right := by decide +kernel

private def box19941_30_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram523_left.bind (run row19941Orientation.signs 12 0xa351a5b3a351a5b3a34140314351a05143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_30_gram524_run0 : Option (Grid 12) := box19941_30_gram524_run0Rows.map Grid.ofRows
private theorem box19941_30_gram524_run0_eq : (box19941_30_gram523_left.bind (run row19941Orientation.signs 12 0xa351a5b3a351a5b3a34140314351a05143baa5b4a1b454b1)) = box19941_30_gram524_run0 := by decide +kernel

private theorem box19941_30_gram524_run : box19941_30_gram523_left.bind (run row19941Orientation.signs 12 0xa351a5b3a351a5b3a34140314351a05143baa5b4a1b454b1) = box19941_30_gram524_run0 :=
  box19941_30_gram524_run0_eq

private def box19941_30_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram524_run0 0 0 1 11 (142149976792583) false).map Grid.toRows)
private def box19941_30_gram524_left : Option (Grid 12) := box19941_30_gram524_leftRows.map Grid.ofRows
private theorem box19941_30_gram524_left_eq : splitChild? row19941Orientation.signs box19941_30_gram524_run0 0 0 1 11 (142149976792583) false = box19941_30_gram524_left := by decide +kernel

private def box19941_30_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram524_run0 0 0 1 11 (142149976792583) true).map Grid.toRows)
private def box19941_30_gram524_right : Option (Grid 12) := box19941_30_gram524_rightRows.map Grid.ofRows
private theorem box19941_30_gram524_right_eq : splitChild? row19941Orientation.signs box19941_30_gram524_run0 0 0 1 11 (142149976792583) true = box19941_30_gram524_right := by decide +kernel

private def box19941_30_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram524_left.bind (run row19941Orientation.signs 32 0xa6536532632032102153605265326520632074ba70b4605265715341b041504154314031b730612074ba615360524351b0415041403143b0b73075ba54b1b051b731))).map Grid.toRows)
private def box19941_30_gram525_run0 : Option (Grid 12) := box19941_30_gram525_run0Rows.map Grid.ofRows
private theorem box19941_30_gram525_run0_eq : (box19941_30_gram524_left.bind (run row19941Orientation.signs 32 0xa6536532632032102153605265326520632074ba70b4605265715341b041504154314031b730612074ba615360524351b0415041403143b0b73075ba54b1b051b731)) = box19941_30_gram525_run0 := by decide +kernel

private def box19941_30_gram525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram525_run0.bind (run row19941Orientation.signs 1 0xa653))).map Grid.toRows)
private def box19941_30_gram525_run32 : Option (Grid 12) := box19941_30_gram525_run32Rows.map Grid.ofRows
private theorem box19941_30_gram525_run32_eq : (box19941_30_gram525_run0.bind (run row19941Orientation.signs 1 0xa653)) = box19941_30_gram525_run32 := by decide +kernel

private theorem box19941_30_gram525_run : box19941_30_gram524_left.bind (run row19941Orientation.signs 33 0xa6536532632032102153605265326520632074ba70b4605265715341b041504154314031b730612074ba615360524351b0415041403143b0b73075ba54b1b051b731) = box19941_30_gram525_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0xa6536532632032102153605265326520632074ba70b4605265715341b041504154314031b730612074ba615360524351b0415041403143b0b73075ba54b1b051b731 box19941_30_gram525_run0_eq (box19941_30_gram525_run32_eq)

private def box19941_30_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram525_run32 0 0 3 11 (-65993426458211) false).map Grid.toRows)
private def box19941_30_gram525_left : Option (Grid 12) := box19941_30_gram525_leftRows.map Grid.ofRows
private theorem box19941_30_gram525_left_eq : splitChild? row19941Orientation.signs box19941_30_gram525_run32 0 0 3 11 (-65993426458211) false = box19941_30_gram525_left := by decide +kernel

private def box19941_30_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram525_run32 0 0 3 11 (-65993426458211) true).map Grid.toRows)
private def box19941_30_gram525_right : Option (Grid 12) := box19941_30_gram525_rightRows.map Grid.ofRows
private theorem box19941_30_gram525_right_eq : splitChild? row19941Orientation.signs box19941_30_gram525_run32 0 0 3 11 (-65993426458211) true = box19941_30_gram525_right := by decide +kernel

private def box19941_30_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram525_left.bind (run row19941Orientation.signs 11 0x5431618074ba43bab6a786a7a8b387b3a5b381b3b730))).map Grid.toRows)
private def box19941_30_gram526_run0 : Option (Grid 12) := box19941_30_gram526_run0Rows.map Grid.ofRows
private theorem box19941_30_gram526_run0_eq : (box19941_30_gram525_left.bind (run row19941Orientation.signs 11 0x5431618074ba43bab6a786a7a8b387b3a5b381b3b730)) = box19941_30_gram526_run0 := by decide +kernel

private theorem box19941_30_gram526_run : box19941_30_gram525_left.bind (run row19941Orientation.signs 11 0x5431618074ba43bab6a786a7a8b387b3a5b381b3b730) = box19941_30_gram526_run0 :=
  box19941_30_gram526_run0_eq

private def box19941_30_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram526_run0 0 0 1 11 (130922616308685) false).map Grid.toRows)
private def box19941_30_gram526_left : Option (Grid 12) := box19941_30_gram526_leftRows.map Grid.ofRows
private theorem box19941_30_gram526_left_eq : splitChild? row19941Orientation.signs box19941_30_gram526_run0 0 0 1 11 (130922616308685) false = box19941_30_gram526_left := by decide +kernel

private def box19941_30_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram526_run0 0 0 1 11 (130922616308685) true).map Grid.toRows)
private def box19941_30_gram526_right : Option (Grid 12) := box19941_30_gram526_rightRows.map Grid.ofRows
private theorem box19941_30_gram526_right_eq : splitChild? row19941Orientation.signs box19941_30_gram526_run0 0 0 1 11 (130922616308685) true = box19941_30_gram526_right := by decide +kernel

private def box19941_30_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram526_left.bind (run row19941Orientation.signs 26 0xa362a63263b0b630321063b8b6a760b3a653536260526532b671a35153415041b730213063206120321021b5b253a25354b1b051))).map Grid.toRows)
private def box19941_30_gram527_run0 : Option (Grid 12) := box19941_30_gram527_run0Rows.map Grid.ofRows
private theorem box19941_30_gram527_run0_eq : (box19941_30_gram526_left.bind (run row19941Orientation.signs 26 0xa362a63263b0b630321063b8b6a760b3a653536260526532b671a35153415041b730213063206120321021b5b253a25354b1b051)) = box19941_30_gram527_run0 := by decide +kernel

private theorem box19941_30_gram527_run : box19941_30_gram526_left.bind (run row19941Orientation.signs 26 0xa362a63263b0b630321063b8b6a760b3a653536260526532b671a35153415041b730213063206120321021b5b253a25354b1b051) = box19941_30_gram527_run0 :=
  box19941_30_gram527_run0_eq

def box19941_30_gram527 : Tree 12 := .close 26 0xa362a63263b0b630321063b8b6a760b3a653536260526532b671a35153415041b730213063206120321021b5b253a25354b1b051
private theorem box19941_30_gram527_checked : box19941_30_gram527.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram526_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram527_run (by decide +kernel)

private def box19941_30_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram526_right.bind (run row19941Orientation.signs 20 0x5362534163b032b0b63043ba63b865a775b4a5b360b3b7a3b25354b153b1b671b051b341b041b731))).map Grid.toRows)
private def box19941_30_gram528_run0 : Option (Grid 12) := box19941_30_gram528_run0Rows.map Grid.ofRows
private theorem box19941_30_gram528_run0_eq : (box19941_30_gram526_right.bind (run row19941Orientation.signs 20 0x5362534163b032b0b63043ba63b865a775b4a5b360b3b7a3b25354b153b1b671b051b341b041b731)) = box19941_30_gram528_run0 := by decide +kernel

private theorem box19941_30_gram528_run : box19941_30_gram526_right.bind (run row19941Orientation.signs 20 0x5362534163b032b0b63043ba63b865a775b4a5b360b3b7a3b25354b153b1b671b051b341b041b731) = box19941_30_gram528_run0 :=
  box19941_30_gram528_run0_eq

def box19941_30_gram528 : Tree 12 := .close 20 0x5362534163b032b0b63043ba63b865a775b4a5b360b3b7a3b25354b153b1b671b051b341b041b731
private theorem box19941_30_gram528_checked : box19941_30_gram528.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram526_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram528_run (by decide +kernel)

def box19941_30_gram526 : Tree 12 := .split 11 0x5431618074ba43bab6a786a7a8b387b3a5b381b3b730 1 11 (130922616308685) box19941_30_gram527 box19941_30_gram528
private theorem box19941_30_gram526_checked : box19941_30_gram526.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram525_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram526_run box19941_30_gram526_left_eq box19941_30_gram526_right_eq box19941_30_gram527_checked box19941_30_gram528_checked

private def box19941_30_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram525_right.bind (run row19941Orientation.signs 18 0x5362534154316320321054ba43ba65a721b575b4a5b3b7a3b25360525041403143b0b730))).map Grid.toRows)
private def box19941_30_gram529_run0 : Option (Grid 12) := box19941_30_gram529_run0Rows.map Grid.ofRows
private theorem box19941_30_gram529_run0_eq : (box19941_30_gram525_right.bind (run row19941Orientation.signs 18 0x5362534154316320321054ba43ba65a721b575b4a5b3b7a3b25360525041403143b0b730)) = box19941_30_gram529_run0 := by decide +kernel

private theorem box19941_30_gram529_run : box19941_30_gram525_right.bind (run row19941Orientation.signs 18 0x5362534154316320321054ba43ba65a721b575b4a5b3b7a3b25360525041403143b0b730) = box19941_30_gram529_run0 :=
  box19941_30_gram529_run0_eq

def box19941_30_gram529 : Tree 12 := .close 18 0x5362534154316320321054ba43ba65a721b575b4a5b3b7a3b25360525041403143b0b730
private theorem box19941_30_gram529_checked : box19941_30_gram529.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram525_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram529_run (by decide +kernel)

def box19941_30_gram525 : Tree 12 := .split 33 0xa6536532632032102153605265326520632074ba70b4605265715341b041504154314031b730612074ba615360524351b0415041403143b0b73075ba54b1b051b731 3 11 (-65993426458211) box19941_30_gram526 box19941_30_gram529
private theorem box19941_30_gram525_checked : box19941_30_gram525.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram524_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram525_run box19941_30_gram525_left_eq box19941_30_gram525_right_eq box19941_30_gram526_checked box19941_30_gram529_checked

private def box19941_30_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram524_right.bind (run row19941Orientation.signs 24 0xa362a632638132b06180a63063b886a7a0b4a8b387b3a2b381b361b3a0b3b683b253605250b1b671b051b341b041b731))).map Grid.toRows)
private def box19941_30_gram530_run0 : Option (Grid 12) := box19941_30_gram530_run0Rows.map Grid.ofRows
private theorem box19941_30_gram530_run0_eq : (box19941_30_gram524_right.bind (run row19941Orientation.signs 24 0xa362a632638132b06180a63063b886a7a0b4a8b387b3a2b381b361b3a0b3b683b253605250b1b671b051b341b041b731)) = box19941_30_gram530_run0 := by decide +kernel

private theorem box19941_30_gram530_run : box19941_30_gram524_right.bind (run row19941Orientation.signs 24 0xa362a632638132b06180a63063b886a7a0b4a8b387b3a2b381b361b3a0b3b683b253605250b1b671b051b341b041b731) = box19941_30_gram530_run0 :=
  box19941_30_gram530_run0_eq

def box19941_30_gram530 : Tree 12 := .close 24 0xa362a632638132b06180a63063b886a7a0b4a8b387b3a2b381b361b3a0b3b683b253605250b1b671b051b341b041b731
private theorem box19941_30_gram530_checked : box19941_30_gram530.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram524_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram530_run (by decide +kernel)

def box19941_30_gram524 : Tree 12 := .split 12 0xa351a5b3a351a5b3a34140314351a05143baa5b4a1b454b1 1 11 (142149976792583) box19941_30_gram525 box19941_30_gram530
private theorem box19941_30_gram524_checked : box19941_30_gram524.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram523_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram524_run box19941_30_gram524_left_eq box19941_30_gram524_right_eq box19941_30_gram525_checked box19941_30_gram530_checked

private def box19941_30_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram523_right.bind (run row19941Orientation.signs 7 0xa5b3a351435143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_30_gram531_run0 : Option (Grid 12) := box19941_30_gram531_run0Rows.map Grid.ofRows
private theorem box19941_30_gram531_run0_eq : (box19941_30_gram523_right.bind (run row19941Orientation.signs 7 0xa5b3a351435143baa5b4a1b454b1)) = box19941_30_gram531_run0 := by decide +kernel

private theorem box19941_30_gram531_run : box19941_30_gram523_right.bind (run row19941Orientation.signs 7 0xa5b3a351435143baa5b4a1b454b1) = box19941_30_gram531_run0 :=
  box19941_30_gram531_run0_eq

private def box19941_30_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram531_run0 0 0 1 11 (142149976792583) false).map Grid.toRows)
private def box19941_30_gram531_left : Option (Grid 12) := box19941_30_gram531_leftRows.map Grid.ofRows
private theorem box19941_30_gram531_left_eq : splitChild? row19941Orientation.signs box19941_30_gram531_run0 0 0 1 11 (142149976792583) false = box19941_30_gram531_left := by decide +kernel

private def box19941_30_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram531_run0 0 0 1 11 (142149976792583) true).map Grid.toRows)
private def box19941_30_gram531_right : Option (Grid 12) := box19941_30_gram531_rightRows.map Grid.ofRows
private theorem box19941_30_gram531_right_eq : splitChild? row19941Orientation.signs box19941_30_gram531_run0 0 0 1 11 (142149976792583) true = box19941_30_gram531_right := by decide +kernel

private def box19941_30_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram531_left.bind (run row19941Orientation.signs 14 0x91a4a97474bab73070b4403174baa35443517541b73054b1b051b731))).map Grid.toRows)
private def box19941_30_gram532_run0 : Option (Grid 12) := box19941_30_gram532_run0Rows.map Grid.ofRows
private theorem box19941_30_gram532_run0_eq : (box19941_30_gram531_left.bind (run row19941Orientation.signs 14 0x91a4a97474bab73070b4403174baa35443517541b73054b1b051b731)) = box19941_30_gram532_run0 := by decide +kernel

private theorem box19941_30_gram532_run : box19941_30_gram531_left.bind (run row19941Orientation.signs 14 0x91a4a97474bab73070b4403174baa35443517541b73054b1b051b731) = box19941_30_gram532_run0 :=
  box19941_30_gram532_run0_eq

private def box19941_30_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram532_run0 0 0 3 11 (-65993426458211) false).map Grid.toRows)
private def box19941_30_gram532_left : Option (Grid 12) := box19941_30_gram532_leftRows.map Grid.ofRows
private theorem box19941_30_gram532_left_eq : splitChild? row19941Orientation.signs box19941_30_gram532_run0 0 0 3 11 (-65993426458211) false = box19941_30_gram532_left := by decide +kernel

private def box19941_30_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram532_run0 0 0 3 11 (-65993426458211) true).map Grid.toRows)
private def box19941_30_gram532_right : Option (Grid 12) := box19941_30_gram532_rightRows.map Grid.ofRows
private theorem box19941_30_gram532_right_eq : splitChild? row19941Orientation.signs box19941_30_gram532_run0 0 0 3 11 (-65993426458211) true = box19941_30_gram532_right := by decide +kernel

private def box19941_30_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram532_left.bind (run row19941Orientation.signs 12 0x90819371904191749783615342b193b8b97487b3b253b730))).map Grid.toRows)
private def box19941_30_gram533_run0 : Option (Grid 12) := box19941_30_gram533_run0Rows.map Grid.ofRows
private theorem box19941_30_gram533_run0_eq : (box19941_30_gram532_left.bind (run row19941Orientation.signs 12 0x90819371904191749783615342b193b8b97487b3b253b730)) = box19941_30_gram533_run0 := by decide +kernel

private theorem box19941_30_gram533_run : box19941_30_gram532_left.bind (run row19941Orientation.signs 12 0x90819371904191749783615342b193b8b97487b3b253b730) = box19941_30_gram533_run0 :=
  box19941_30_gram533_run0_eq

private def box19941_30_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram533_run0 0 0 4 11 (108467895340888) false).map Grid.toRows)
private def box19941_30_gram533_left : Option (Grid 12) := box19941_30_gram533_leftRows.map Grid.ofRows
private theorem box19941_30_gram533_left_eq : splitChild? row19941Orientation.signs box19941_30_gram533_run0 0 0 4 11 (108467895340888) false = box19941_30_gram533_left := by decide +kernel

private def box19941_30_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram533_run0 0 0 4 11 (108467895340888) true).map Grid.toRows)
private def box19941_30_gram533_right : Option (Grid 12) := box19941_30_gram533_rightRows.map Grid.ofRows
private theorem box19941_30_gram533_right_eq : splitChild? row19941Orientation.signs box19941_30_gram533_run0 0 0 4 11 (108467895340888) true = box19941_30_gram533_right := by decide +kernel

private def box19941_30_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram533_left.bind (run row19941Orientation.signs 32 0x93b886a7b974a8b387b3a5b3a653b25360526532657184b0213063206120321074bab754215360526571b041504140316120321074ba92b321536052a351435153415041403143baa9b4a5b475b4a1b454b1))).map Grid.toRows)
private def box19941_30_gram534_run0 : Option (Grid 12) := box19941_30_gram534_run0Rows.map Grid.ofRows
private theorem box19941_30_gram534_run0_eq : (box19941_30_gram533_left.bind (run row19941Orientation.signs 32 0x93b886a7b974a8b387b3a5b3a653b25360526532657184b0213063206120321074bab754215360526571b041504140316120321074ba92b321536052a351435153415041403143baa9b4a5b475b4a1b454b1)) = box19941_30_gram534_run0 := by decide +kernel

private def box19941_30_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram534_run0.bind (run row19941Orientation.signs 9 0x93b886a7b974a8b387b3a5b3a653b2536052))).map Grid.toRows)
private def box19941_30_gram534_run32 : Option (Grid 12) := box19941_30_gram534_run32Rows.map Grid.ofRows
private theorem box19941_30_gram534_run32_eq : (box19941_30_gram534_run0.bind (run row19941Orientation.signs 9 0x93b886a7b974a8b387b3a5b3a653b2536052)) = box19941_30_gram534_run32 := by decide +kernel

private theorem box19941_30_gram534_run : box19941_30_gram533_left.bind (run row19941Orientation.signs 41 0x93b886a7b974a8b387b3a5b3a653b25360526532657184b0213063206120321074bab754215360526571b041504140316120321074ba92b321536052a351435153415041403143baa9b4a5b475b4a1b454b1) = box19941_30_gram534_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x93b886a7b974a8b387b3a5b3a653b25360526532657184b0213063206120321074bab754215360526571b041504140316120321074ba92b321536052a351435153415041403143baa9b4a5b475b4a1b454b1 box19941_30_gram534_run0_eq (box19941_30_gram534_run32_eq)

private def box19941_30_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram534_run32 0 0 1 11 (130922616308685) false).map Grid.toRows)
private def box19941_30_gram534_left : Option (Grid 12) := box19941_30_gram534_leftRows.map Grid.ofRows
private theorem box19941_30_gram534_left_eq : splitChild? row19941Orientation.signs box19941_30_gram534_run32 0 0 1 11 (130922616308685) false = box19941_30_gram534_left := by decide +kernel

private def box19941_30_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram534_run32 0 0 1 11 (130922616308685) true).map Grid.toRows)
private def box19941_30_gram534_right : Option (Grid 12) := box19941_30_gram534_rightRows.map Grid.ofRows
private theorem box19941_30_gram534_right_eq : splitChild? row19941Orientation.signs box19941_30_gram534_run32 0 0 1 11 (130922616308685) true = box19941_30_gram534_right := by decide +kernel

private def box19941_30_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram534_left.bind (run row19941Orientation.signs 30 0x5362321063b865a721b575b4a5b3b2535362b632a632b671a351b741534163206120321074baa29621b5a5b4a2b3a6536532603254b1b74163203210))).map Grid.toRows)
private def box19941_30_gram535_run0 : Option (Grid 12) := box19941_30_gram535_run0Rows.map Grid.ofRows
private theorem box19941_30_gram535_run0_eq : (box19941_30_gram534_left.bind (run row19941Orientation.signs 30 0x5362321063b865a721b575b4a5b3b2535362b632a632b671a351b741534163206120321074baa29621b5a5b4a2b3a6536532603254b1b74163203210)) = box19941_30_gram535_run0 := by decide +kernel

private theorem box19941_30_gram535_run : box19941_30_gram534_left.bind (run row19941Orientation.signs 30 0x5362321063b865a721b575b4a5b3b2535362b632a632b671a351b741534163206120321074baa29621b5a5b4a2b3a6536532603254b1b74163203210) = box19941_30_gram535_run0 :=
  box19941_30_gram535_run0_eq

def box19941_30_gram535 : Tree 12 := .close 30 0x5362321063b865a721b575b4a5b3b2535362b632a632b671a351b741534163206120321074baa29621b5a5b4a2b3a6536532603254b1b74163203210
private theorem box19941_30_gram535_checked : box19941_30_gram535.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram534_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram535_run (by decide +kernel)

private def box19941_30_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram534_right.bind (run row19941Orientation.signs 26 0xa362a63263b032b0b630b62063b8b6a760949074a354a2b39783b25390626052603253b143b150b1b671b341b731b03164803210))).map Grid.toRows)
private def box19941_30_gram536_run0 : Option (Grid 12) := box19941_30_gram536_run0Rows.map Grid.ofRows
private theorem box19941_30_gram536_run0_eq : (box19941_30_gram534_right.bind (run row19941Orientation.signs 26 0xa362a63263b032b0b630b62063b8b6a760949074a354a2b39783b25390626052603253b143b150b1b671b341b731b03164803210)) = box19941_30_gram536_run0 := by decide +kernel

private theorem box19941_30_gram536_run : box19941_30_gram534_right.bind (run row19941Orientation.signs 26 0xa362a63263b032b0b630b62063b8b6a760949074a354a2b39783b25390626052603253b143b150b1b671b341b731b03164803210) = box19941_30_gram536_run0 :=
  box19941_30_gram536_run0_eq

def box19941_30_gram536 : Tree 12 := .close 26 0xa362a63263b032b0b630b62063b8b6a760949074a354a2b39783b25390626052603253b143b150b1b671b341b731b03164803210
private theorem box19941_30_gram536_checked : box19941_30_gram536.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram534_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram536_run (by decide +kernel)

def box19941_30_gram534 : Tree 12 := .split 41 0x93b886a7b974a8b387b3a5b3a653b25360526532657184b0213063206120321074bab754215360526571b041504140316120321074ba92b321536052a351435153415041403143baa9b4a5b475b4a1b454b1 1 11 (130922616308685) box19941_30_gram535 box19941_30_gram536
private theorem box19941_30_gram534_checked : box19941_30_gram534.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram533_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram534_run box19941_30_gram534_left_eq box19941_30_gram534_right_eq box19941_30_gram535_checked box19941_30_gram536_checked

private def box19941_30_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram533_right.bind (run row19941Orientation.signs 32 0x42baa2964296a675a9b475b4a974a5b3a2b3b983a6326532a39163919371648074ba93b886a7a6976497a296a9b4b974a974917487b392b3b9839783a6536152653263919371b74184b0612074ba93b8b974917487b3a5b3a2b3978365b26052b671b741a3415041403174ba43ba93b8a1b4b97487b354b1b741))).map Grid.toRows)
private def box19941_30_gram537_run0 : Option (Grid 12) := box19941_30_gram537_run0Rows.map Grid.ofRows
private theorem box19941_30_gram537_run0_eq : (box19941_30_gram533_right.bind (run row19941Orientation.signs 32 0x42baa2964296a675a9b475b4a974a5b3a2b3b983a6326532a39163919371648074ba93b886a7a6976497a296a9b4b974a974917487b392b3b9839783a6536152653263919371b74184b0612074ba93b8b974917487b3a5b3a2b3978365b26052b671b741a3415041403174ba43ba93b8a1b4b97487b354b1b741)) = box19941_30_gram537_run0 := by decide +kernel

private def box19941_30_gram537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram537_run0.bind (run row19941Orientation.signs 29 0x42baa2964296a675a9b475b4a974a5b3a2b3b983a6326532a39163919371648074ba93b886a7a6976497a296a9b4b974a974917487b392b3b983))).map Grid.toRows)
private def box19941_30_gram537_run32 : Option (Grid 12) := box19941_30_gram537_run32Rows.map Grid.ofRows
private theorem box19941_30_gram537_run32_eq : (box19941_30_gram537_run0.bind (run row19941Orientation.signs 29 0x42baa2964296a675a9b475b4a974a5b3a2b3b983a6326532a39163919371648074ba93b886a7a6976497a296a9b4b974a974917487b392b3b983)) = box19941_30_gram537_run32 := by decide +kernel

private theorem box19941_30_gram537_run : box19941_30_gram533_right.bind (run row19941Orientation.signs 61 0x42baa2964296a675a9b475b4a974a5b3a2b3b983a6326532a39163919371648074ba93b886a7a6976497a296a9b4b974a974917487b392b3b9839783a6536152653263919371b74184b0612074ba93b8b974917487b3a5b3a2b3978365b26052b671b741a3415041403174ba43ba93b8a1b4b97487b354b1b741) = box19941_30_gram537_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x42baa2964296a675a9b475b4a974a5b3a2b3b983a6326532a39163919371648074ba93b886a7a6976497a296a9b4b974a974917487b392b3b9839783a6536152653263919371b74184b0612074ba93b8b974917487b3a5b3a2b3978365b26052b671b741a3415041403174ba43ba93b8a1b4b97487b354b1b741 box19941_30_gram537_run0_eq (box19941_30_gram537_run32_eq)

def box19941_30_gram537 : Tree 12 := .close 61 0x42baa2964296a675a9b475b4a974a5b3a2b3b983a6326532a39163919371648074ba93b886a7a6976497a296a9b4b974a974917487b392b3b9839783a6536152653263919371b74184b0612074ba93b8b974917487b3a5b3a2b3978365b26052b671b741a3415041403174ba43ba93b8a1b4b97487b354b1b741
private theorem box19941_30_gram537_checked : box19941_30_gram537.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram533_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram537_run (by decide +kernel)

def box19941_30_gram533 : Tree 12 := .split 12 0x90819371904191749783615342b193b8b97487b3b253b730 4 11 (108467895340888) box19941_30_gram534 box19941_30_gram537
private theorem box19941_30_gram533_checked : box19941_30_gram533.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram532_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram533_run box19941_30_gram533_left_eq box19941_30_gram533_right_eq box19941_30_gram534_checked box19941_30_gram537_checked

private def box19941_30_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram532_right.bind (run row19941Orientation.signs 32 0x312032baa27621b57294a6b3a2b392b39783b683b25372535362b63242b16391a35175312130b6206120321074ba93b821b5b974917487b3a5b39783b2535362605265326132603250b1b6716571a351b73021306120321074ba93b863b821b5b97487b3a5b3b083b253b671b730))).map Grid.toRows)
private def box19941_30_gram538_run0 : Option (Grid 12) := box19941_30_gram538_run0Rows.map Grid.ofRows
private theorem box19941_30_gram538_run0_eq : (box19941_30_gram532_right.bind (run row19941Orientation.signs 32 0x312032baa27621b57294a6b3a2b392b39783b683b25372535362b63242b16391a35175312130b6206120321074ba93b821b5b974917487b3a5b39783b2535362605265326132603250b1b6716571a351b73021306120321074ba93b863b821b5b97487b3a5b3b083b253b671b730)) = box19941_30_gram538_run0 := by decide +kernel

private def box19941_30_gram538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram538_run0.bind (run row19941Orientation.signs 23 0x312032baa27621b57294a6b3a2b392b39783b683b25372535362b63242b16391a35175312130b6206120321074ba))).map Grid.toRows)
private def box19941_30_gram538_run32 : Option (Grid 12) := box19941_30_gram538_run32Rows.map Grid.ofRows
private theorem box19941_30_gram538_run32_eq : (box19941_30_gram538_run0.bind (run row19941Orientation.signs 23 0x312032baa27621b57294a6b3a2b392b39783b683b25372535362b63242b16391a35175312130b6206120321074ba)) = box19941_30_gram538_run32 := by decide +kernel

private theorem box19941_30_gram538_run : box19941_30_gram532_right.bind (run row19941Orientation.signs 55 0x312032baa27621b57294a6b3a2b392b39783b683b25372535362b63242b16391a35175312130b6206120321074ba93b821b5b974917487b3a5b39783b2535362605265326132603250b1b6716571a351b73021306120321074ba93b863b821b5b97487b3a5b3b083b253b671b730) = box19941_30_gram538_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x312032baa27621b57294a6b3a2b392b39783b683b25372535362b63242b16391a35175312130b6206120321074ba93b821b5b974917487b3a5b39783b2535362605265326132603250b1b6716571a351b73021306120321074ba93b863b821b5b97487b3a5b3b083b253b671b730 box19941_30_gram538_run0_eq (box19941_30_gram538_run32_eq)

def box19941_30_gram538 : Tree 12 := .close 55 0x312032baa27621b57294a6b3a2b392b39783b683b25372535362b63242b16391a35175312130b6206120321074ba93b821b5b974917487b3a5b39783b2535362605265326132603250b1b6716571a351b73021306120321074ba93b863b821b5b97487b3a5b3b083b253b671b730
private theorem box19941_30_gram538_checked : box19941_30_gram538.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram532_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram538_run (by decide +kernel)

def box19941_30_gram532 : Tree 12 := .split 14 0x91a4a97474bab73070b4403174baa35443517541b73054b1b051b731 3 11 (-65993426458211) box19941_30_gram533 box19941_30_gram538
private theorem box19941_30_gram532_checked : box19941_30_gram532.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram531_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram532_run box19941_30_gram532_left_eq box19941_30_gram532_right_eq box19941_30_gram533_checked box19941_30_gram538_checked

private def box19941_30_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram531_right.bind (run row19941Orientation.signs 32 0x837663a5a36587b3a6b386b3a5b3b63265326381a351b341534132b0612043baa1b4a5b381b361b3b683b253605254b143b150b1b671a351b051b341b731b031))).map Grid.toRows)
private def box19941_30_gram539_run0 : Option (Grid 12) := box19941_30_gram539_run0Rows.map Grid.ofRows
private theorem box19941_30_gram539_run0_eq : (box19941_30_gram531_right.bind (run row19941Orientation.signs 32 0x837663a5a36587b3a6b386b3a5b3b63265326381a351b341534132b0612043baa1b4a5b381b361b3b683b253605254b143b150b1b671a351b051b341b731b031)) = box19941_30_gram539_run0 := by decide +kernel

private theorem box19941_30_gram539_run : box19941_30_gram531_right.bind (run row19941Orientation.signs 32 0x837663a5a36587b3a6b386b3a5b3b63265326381a351b341534132b0612043baa1b4a5b381b361b3b683b253605254b143b150b1b671a351b051b341b731b031) = box19941_30_gram539_run0 :=
  box19941_30_gram539_run0_eq

def box19941_30_gram539 : Tree 12 := .close 32 0x837663a5a36587b3a6b386b3a5b3b63265326381a351b341534132b0612043baa1b4a5b381b361b3b683b253605254b143b150b1b671a351b051b341b731b031
private theorem box19941_30_gram539_checked : box19941_30_gram539.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram531_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram539_run (by decide +kernel)

def box19941_30_gram531 : Tree 12 := .split 7 0xa5b3a351435143baa5b4a1b454b1 1 11 (142149976792583) box19941_30_gram532 box19941_30_gram539
private theorem box19941_30_gram531_checked : box19941_30_gram531.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram523_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram531_run box19941_30_gram531_left_eq box19941_30_gram531_right_eq box19941_30_gram532_checked box19941_30_gram539_checked

def box19941_30_gram523 : Tree 12 := .split 2 0x708181b3 4 11 (97240534856990) box19941_30_gram524 box19941_30_gram531
private theorem box19941_30_gram523_checked : box19941_30_gram523.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram522_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram523_run box19941_30_gram523_left_eq box19941_30_gram523_right_eq box19941_30_gram524_checked box19941_30_gram531_checked

private def box19941_30_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram522_right.bind (run row19941Orientation.signs 22 0xb165b683618363b2b65265326520632050b454b3b2536052603232b043ba50b481b3b683b083b253403143b0))).map Grid.toRows)
private def box19941_30_gram540_run0 : Option (Grid 12) := box19941_30_gram540_run0Rows.map Grid.ofRows
private theorem box19941_30_gram540_run0_eq : (box19941_30_gram522_right.bind (run row19941Orientation.signs 22 0xb165b683618363b2b65265326520632050b454b3b2536052603232b043ba50b481b3b683b083b253403143b0)) = box19941_30_gram540_run0 := by decide +kernel

private theorem box19941_30_gram540_run : box19941_30_gram522_right.bind (run row19941Orientation.signs 22 0xb165b683618363b2b65265326520632050b454b3b2536052603232b043ba50b481b3b683b083b253403143b0) = box19941_30_gram540_run0 :=
  box19941_30_gram540_run0_eq

def box19941_30_gram540 : Tree 12 := .close 22 0xb165b683618363b2b65265326520632050b454b3b2536052603232b043ba50b481b3b683b083b253403143b0
private theorem box19941_30_gram540_checked : box19941_30_gram540.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram522_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram540_run (by decide +kernel)

def box19941_30_gram522 : Tree 12 := .split 2 0xa2b554b1 3 11 (-53954408290008) box19941_30_gram523 box19941_30_gram540
private theorem box19941_30_gram522_checked : box19941_30_gram522.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram520_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram522_run box19941_30_gram522_left_eq box19941_30_gram522_right_eq box19941_30_gram523_checked box19941_30_gram540_checked

def box19941_30_gram520 : Tree 12 := .split 1 0xb051 4 11 (74785813889194) box19941_30_gram521 box19941_30_gram522
private theorem box19941_30_gram520_checked : box19941_30_gram520.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram519_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram520_run box19941_30_gram520_left_eq box19941_30_gram520_right_eq box19941_30_gram521_checked box19941_30_gram522_checked

private def box19941_30_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram519_right.bind (run row19941Orientation.signs 1 0xb531))).map Grid.toRows)
private def box19941_30_gram541_run0 : Option (Grid 12) := box19941_30_gram541_run0Rows.map Grid.ofRows
private theorem box19941_30_gram541_run0_eq : (box19941_30_gram519_right.bind (run row19941Orientation.signs 1 0xb531)) = box19941_30_gram541_run0 := by decide +kernel

private theorem box19941_30_gram541_run : box19941_30_gram519_right.bind (run row19941Orientation.signs 1 0xb531) = box19941_30_gram541_run0 :=
  box19941_30_gram541_run0_eq

def box19941_30_gram541 : Tree 12 := .close 1 0xb531
private theorem box19941_30_gram541_checked : box19941_30_gram541.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram519_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram541_run (by decide +kernel)

def box19941_30_gram519 : Tree 12 := .split 2 0xb083b253 1 11 (164604697760379) box19941_30_gram520 box19941_30_gram541
theorem box19941_30_gram519_checked : box19941_30_gram519.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram507_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram519_run box19941_30_gram519_left_eq box19941_30_gram519_right_eq box19941_30_gram520_checked box19941_30_gram541_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
