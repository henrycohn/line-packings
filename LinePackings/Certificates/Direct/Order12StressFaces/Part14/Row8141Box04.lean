module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8141 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8141_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8141Pattern row8141Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box8141_4_start : Option (Grid 12) := box8141_4_startRows.map Grid.ofRows
private theorem box8141_4_start_eq : (some (angleStart row8141Pattern row8141Cuts (205265626766245, 205635062673177))) = box8141_4_start := by decide +kernel

private def box8141_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_start.bind (run row8141Orientation.signs 15 0xb398839772b6b2a592a5a285402185ba87b9a9b8b49872949674a1745142))).map Grid.toRows)
private def box8141_4_gram0_run0 : Option (Grid 12) := box8141_4_gram0_run0Rows.map Grid.ofRows
private theorem box8141_4_gram0_run0_eq : (box8141_4_start.bind (run row8141Orientation.signs 15 0xb398839772b6b2a592a5a285402185ba87b9a9b8b49872949674a1745142)) = box8141_4_gram0_run0 := by decide +kernel

private theorem box8141_4_gram0_run : box8141_4_start.bind (run row8141Orientation.signs 15 0xb398839772b6b2a592a5a285402185ba87b9a9b8b49872949674a1745142) = box8141_4_gram0_run0 :=
  box8141_4_gram0_run0_eq

private def box8141_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram0_run0 0 0 1 9 (115189657114435) false).map Grid.toRows)
private def box8141_4_gram0_left : Option (Grid 12) := box8141_4_gram0_leftRows.map Grid.ofRows
private theorem box8141_4_gram0_left_eq : splitChild? row8141Orientation.signs box8141_4_gram0_run0 0 0 1 9 (115189657114435) false = box8141_4_gram0_left := by decide +kernel

private def box8141_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram0_run0 0 0 1 9 (115189657114435) true).map Grid.toRows)
private def box8141_4_gram0_right : Option (Grid 12) := box8141_4_gram0_rightRows.map Grid.ofRows
private theorem box8141_4_gram0_right_eq : splitChild? row8141Orientation.signs box8141_4_gram0_run0 0 0 1 9 (115189657114435) true = box8141_4_gram0_right := by decide +kernel

private def box8141_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram0_left.bind (run row8141Orientation.signs 4 0x76b996b776b9b194))).map Grid.toRows)
private def box8141_4_gram1_run0 : Option (Grid 12) := box8141_4_gram1_run0Rows.map Grid.ofRows
private theorem box8141_4_gram1_run0_eq : (box8141_4_gram0_left.bind (run row8141Orientation.signs 4 0x76b996b776b9b194)) = box8141_4_gram1_run0 := by decide +kernel

private theorem box8141_4_gram1_run : box8141_4_gram0_left.bind (run row8141Orientation.signs 4 0x76b996b776b9b194) = box8141_4_gram1_run0 :=
  box8141_4_gram1_run0_eq

private def box8141_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram1_run0 0 0 1 7 (78329575373334) false).map Grid.toRows)
private def box8141_4_gram1_left : Option (Grid 12) := box8141_4_gram1_leftRows.map Grid.ofRows
private theorem box8141_4_gram1_left_eq : splitChild? row8141Orientation.signs box8141_4_gram1_run0 0 0 1 7 (78329575373334) false = box8141_4_gram1_left := by decide +kernel

private def box8141_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram1_run0 0 0 1 7 (78329575373334) true).map Grid.toRows)
private def box8141_4_gram1_right : Option (Grid 12) := box8141_4_gram1_rightRows.map Grid.ofRows
private theorem box8141_4_gram1_right_eq : splitChild? row8141Orientation.signs box8141_4_gram1_run0 0 0 1 7 (78329575373334) true = box8141_4_gram1_right := by decide +kernel

private def box8141_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram1_left.bind (run row8141Orientation.signs 4 0x96b7321076b996b7))).map Grid.toRows)
private def box8141_4_gram2_run0 : Option (Grid 12) := box8141_4_gram2_run0Rows.map Grid.ofRows
private theorem box8141_4_gram2_run0_eq : (box8141_4_gram1_left.bind (run row8141Orientation.signs 4 0x96b7321076b996b7)) = box8141_4_gram2_run0 := by decide +kernel

private theorem box8141_4_gram2_run : box8141_4_gram1_left.bind (run row8141Orientation.signs 4 0x96b7321076b996b7) = box8141_4_gram2_run0 :=
  box8141_4_gram2_run0_eq

private def box8141_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram2_run0 0 0 1 9 (69966954335064) false).map Grid.toRows)
private def box8141_4_gram2_left : Option (Grid 12) := box8141_4_gram2_leftRows.map Grid.ofRows
private theorem box8141_4_gram2_left_eq : splitChild? row8141Orientation.signs box8141_4_gram2_run0 0 0 1 9 (69966954335064) false = box8141_4_gram2_left := by decide +kernel

private def box8141_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram2_run0 0 0 1 9 (69966954335064) true).map Grid.toRows)
private def box8141_4_gram2_right : Option (Grid 12) := box8141_4_gram2_rightRows.map Grid.ofRows
private theorem box8141_4_gram2_right_eq : splitChild? row8141Orientation.signs box8141_4_gram2_run0 0 0 1 9 (69966954335064) true = box8141_4_gram2_right := by decide +kernel

private def box8141_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram2_left.bind (run row8141Orientation.signs 3 0x97b676919671))).map Grid.toRows)
private def box8141_4_gram3_run0 : Option (Grid 12) := box8141_4_gram3_run0Rows.map Grid.ofRows
private theorem box8141_4_gram3_run0_eq : (box8141_4_gram2_left.bind (run row8141Orientation.signs 3 0x97b676919671)) = box8141_4_gram3_run0 := by decide +kernel

private theorem box8141_4_gram3_run : box8141_4_gram2_left.bind (run row8141Orientation.signs 3 0x97b676919671) = box8141_4_gram3_run0 :=
  box8141_4_gram3_run0_eq

def box8141_4_gram3 : Tree 12 := .close 3 0x97b676919671
private theorem box8141_4_gram3_checked : box8141_4_gram3.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box8141_4_gram3_run (by decide +kernel)

private def box8141_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram2_right.bind (run row8141Orientation.signs 7 0x96b776b996b776b9b198b1949641))).map Grid.toRows)
private def box8141_4_gram4_run0 : Option (Grid 12) := box8141_4_gram4_run0Rows.map Grid.ofRows
private theorem box8141_4_gram4_run0_eq : (box8141_4_gram2_right.bind (run row8141Orientation.signs 7 0x96b776b996b776b9b198b1949641)) = box8141_4_gram4_run0 := by decide +kernel

private theorem box8141_4_gram4_run : box8141_4_gram2_right.bind (run row8141Orientation.signs 7 0x96b776b996b776b9b198b1949641) = box8141_4_gram4_run0 :=
  box8141_4_gram4_run0_eq

private def box8141_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram4_run0 0 0 1 7 (48117257650622) false).map Grid.toRows)
private def box8141_4_gram4_left : Option (Grid 12) := box8141_4_gram4_leftRows.map Grid.ofRows
private theorem box8141_4_gram4_left_eq : splitChild? row8141Orientation.signs box8141_4_gram4_run0 0 0 1 7 (48117257650622) false = box8141_4_gram4_left := by decide +kernel

private def box8141_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram4_run0 0 0 1 7 (48117257650622) true).map Grid.toRows)
private def box8141_4_gram4_right : Option (Grid 12) := box8141_4_gram4_rightRows.map Grid.ofRows
private theorem box8141_4_gram4_right_eq : splitChild? row8141Orientation.signs box8141_4_gram4_run0 0 0 1 7 (48117257650622) true = box8141_4_gram4_right := by decide +kernel

private def box8141_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram4_left.bind (run row8141Orientation.signs 5 0x967176b996b776919671))).map Grid.toRows)
private def box8141_4_gram5_run0 : Option (Grid 12) := box8141_4_gram5_run0Rows.map Grid.ofRows
private theorem box8141_4_gram5_run0_eq : (box8141_4_gram4_left.bind (run row8141Orientation.signs 5 0x967176b996b776919671)) = box8141_4_gram5_run0 := by decide +kernel

private theorem box8141_4_gram5_run : box8141_4_gram4_left.bind (run row8141Orientation.signs 5 0x967176b996b776919671) = box8141_4_gram5_run0 :=
  box8141_4_gram5_run0_eq

def box8141_4_gram5 : Tree 12 := .close 5 0x967176b996b776919671
private theorem box8141_4_gram5_checked : box8141_4_gram5.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box8141_4_gram5_run (by decide +kernel)

private def box8141_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram4_right.bind (run row8141Orientation.signs 21 0x72a882a7a29782b6b27682a5a2957295924376b175b143917240324051b891b7b197b173437140717031))).map Grid.toRows)
private def box8141_4_gram6_run0 : Option (Grid 12) := box8141_4_gram6_run0Rows.map Grid.ofRows
private theorem box8141_4_gram6_run0_eq : (box8141_4_gram4_right.bind (run row8141Orientation.signs 21 0x72a882a7a29782b6b27682a5a2957295924376b175b143917240324051b891b7b197b173437140717031)) = box8141_4_gram6_run0 := by decide +kernel

private theorem box8141_4_gram6_run : box8141_4_gram4_right.bind (run row8141Orientation.signs 21 0x72a882a7a29782b6b27682a5a2957295924376b175b143917240324051b891b7b197b173437140717031) = box8141_4_gram6_run0 :=
  box8141_4_gram6_run0_eq

def box8141_4_gram6 : Tree 12 := .close 21 0x72a882a7a29782b6b27682a5a2957295924376b175b143917240324051b891b7b197b173437140717031
private theorem box8141_4_gram6_checked : box8141_4_gram6.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box8141_4_gram6_run (by decide +kernel)

def box8141_4_gram4 : Tree 12 := .split 7 0x96b776b996b776b9b198b1949641 1 7 (48117257650622) box8141_4_gram5 box8141_4_gram6
private theorem box8141_4_gram4_checked : box8141_4_gram4.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box8141_4_gram4_run box8141_4_gram4_left_eq box8141_4_gram4_right_eq box8141_4_gram5_checked box8141_4_gram6_checked

def box8141_4_gram2 : Tree 12 := .split 4 0x96b7321076b996b7 1 9 (69966954335064) box8141_4_gram3 box8141_4_gram4
private theorem box8141_4_gram2_checked : box8141_4_gram2.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box8141_4_gram2_run box8141_4_gram2_left_eq box8141_4_gram2_right_eq box8141_4_gram3_checked box8141_4_gram4_checked

private def box8141_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram1_right.bind (run row8141Orientation.signs 21 0x51b8b1734371713070317130703171307031713096b790737031713076b996b7703176b996b781747143))).map Grid.toRows)
private def box8141_4_gram7_run0 : Option (Grid 12) := box8141_4_gram7_run0Rows.map Grid.ofRows
private theorem box8141_4_gram7_run0_eq : (box8141_4_gram1_right.bind (run row8141Orientation.signs 21 0x51b8b1734371713070317130703171307031713096b790737031713076b996b7703176b996b781747143)) = box8141_4_gram7_run0 := by decide +kernel

private theorem box8141_4_gram7_run : box8141_4_gram1_right.bind (run row8141Orientation.signs 21 0x51b8b1734371713070317130703171307031713096b790737031713076b996b7703176b996b781747143) = box8141_4_gram7_run0 :=
  box8141_4_gram7_run0_eq

private def box8141_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram7_run0 0 0 1 9 (69966954335064) false).map Grid.toRows)
private def box8141_4_gram7_left : Option (Grid 12) := box8141_4_gram7_leftRows.map Grid.ofRows
private theorem box8141_4_gram7_left_eq : splitChild? row8141Orientation.signs box8141_4_gram7_run0 0 0 1 9 (69966954335064) false = box8141_4_gram7_left := by decide +kernel

private def box8141_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram7_run0 0 0 1 9 (69966954335064) true).map Grid.toRows)
private def box8141_4_gram7_right : Option (Grid 12) := box8141_4_gram7_rightRows.map Grid.ofRows
private theorem box8141_4_gram7_right_eq : splitChild? row8141Orientation.signs box8141_4_gram7_run0 0 0 1 9 (69966954335064) true = box8141_4_gram7_right := by decide +kernel

private def box8141_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram7_left.bind (run row8141Orientation.signs 20 0x109891b7b197b196809590858194619480945094986496b154918091409196419041804190314031))).map Grid.toRows)
private def box8141_4_gram8_run0 : Option (Grid 12) := box8141_4_gram8_run0Rows.map Grid.ofRows
private theorem box8141_4_gram8_run0_eq : (box8141_4_gram7_left.bind (run row8141Orientation.signs 20 0x109891b7b197b196809590858194619480945094986496b154918091409196419041804190314031)) = box8141_4_gram8_run0 := by decide +kernel

private theorem box8141_4_gram8_run : box8141_4_gram7_left.bind (run row8141Orientation.signs 20 0x109891b7b197b196809590858194619480945094986496b154918091409196419041804190314031) = box8141_4_gram8_run0 :=
  box8141_4_gram8_run0_eq

def box8141_4_gram8 : Tree 12 := .close 20 0x109891b7b197b196809590858194619480945094986496b154918091409196419041804190314031
private theorem box8141_4_gram8_checked : box8141_4_gram8.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box8141_4_gram8_run (by decide +kernel)

private def box8141_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram7_right.bind (run row8141Orientation.signs 8 0x76b13210b198b1944091903170312140))).map Grid.toRows)
private def box8141_4_gram9_run0 : Option (Grid 12) := box8141_4_gram9_run0Rows.map Grid.ofRows
private theorem box8141_4_gram9_run0_eq : (box8141_4_gram7_right.bind (run row8141Orientation.signs 8 0x76b13210b198b1944091903170312140)) = box8141_4_gram9_run0 := by decide +kernel

private theorem box8141_4_gram9_run : box8141_4_gram7_right.bind (run row8141Orientation.signs 8 0x76b13210b198b1944091903170312140) = box8141_4_gram9_run0 :=
  box8141_4_gram9_run0_eq

private def box8141_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram9_run0 0 0 1 9 (92578305724749) false).map Grid.toRows)
private def box8141_4_gram9_left : Option (Grid 12) := box8141_4_gram9_leftRows.map Grid.ofRows
private theorem box8141_4_gram9_left_eq : splitChild? row8141Orientation.signs box8141_4_gram9_run0 0 0 1 9 (92578305724749) false = box8141_4_gram9_left := by decide +kernel

private def box8141_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram9_run0 0 0 1 9 (92578305724749) true).map Grid.toRows)
private def box8141_4_gram9_right : Option (Grid 12) := box8141_4_gram9_rightRows.map Grid.ofRows
private theorem box8141_4_gram9_right_eq : splitChild? row8141Orientation.signs box8141_4_gram9_run0 0 0 1 9 (92578305724749) true = box8141_4_gram9_right := by decide +kernel

private def box8141_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram9_left.bind (run row8141Orientation.signs 17 0x9051903151909150519850988074986496b180915091409196419041804190314031))).map Grid.toRows)
private def box8141_4_gram10_run0 : Option (Grid 12) := box8141_4_gram10_run0Rows.map Grid.ofRows
private theorem box8141_4_gram10_run0_eq : (box8141_4_gram9_left.bind (run row8141Orientation.signs 17 0x9051903151909150519850988074986496b180915091409196419041804190314031)) = box8141_4_gram10_run0 := by decide +kernel

private theorem box8141_4_gram10_run : box8141_4_gram9_left.bind (run row8141Orientation.signs 17 0x9051903151909150519850988074986496b180915091409196419041804190314031) = box8141_4_gram10_run0 :=
  box8141_4_gram10_run0_eq

def box8141_4_gram10 : Tree 12 := .close 17 0x9051903151909150519850988074986496b180915091409196419041804190314031
private theorem box8141_4_gram10_checked : box8141_4_gram10.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box8141_4_gram10_run (by decide +kernel)

private def box8141_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram9_right.bind (run row8141Orientation.signs 32 0x721072b621b6b2a5a2b1b26121907240a1b8b198a1b581b5b1735190519890b7b276b085b3948074b4737243b062439180915091607190418041903140317230))).map Grid.toRows)
private def box8141_4_gram11_run0 : Option (Grid 12) := box8141_4_gram11_run0Rows.map Grid.ofRows
private theorem box8141_4_gram11_run0_eq : (box8141_4_gram9_right.bind (run row8141Orientation.signs 32 0x721072b621b6b2a5a2b1b26121907240a1b8b198a1b581b5b1735190519890b7b276b085b3948074b4737243b062439180915091607190418041903140317230)) = box8141_4_gram11_run0 := by decide +kernel

private theorem box8141_4_gram11_run : box8141_4_gram9_right.bind (run row8141Orientation.signs 32 0x721072b621b6b2a5a2b1b26121907240a1b8b198a1b581b5b1735190519890b7b276b085b3948074b4737243b062439180915091607190418041903140317230) = box8141_4_gram11_run0 :=
  box8141_4_gram11_run0_eq

def box8141_4_gram11 : Tree 12 := .close 32 0x721072b621b6b2a5a2b1b26121907240a1b8b198a1b581b5b1735190519890b7b276b085b3948074b4737243b062439180915091607190418041903140317230
private theorem box8141_4_gram11_checked : box8141_4_gram11.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box8141_4_gram11_run (by decide +kernel)

def box8141_4_gram9 : Tree 12 := .split 8 0x76b13210b198b1944091903170312140 1 9 (92578305724749) box8141_4_gram10 box8141_4_gram11
private theorem box8141_4_gram9_checked : box8141_4_gram9.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box8141_4_gram9_run box8141_4_gram9_left_eq box8141_4_gram9_right_eq box8141_4_gram10_checked box8141_4_gram11_checked

def box8141_4_gram7 : Tree 12 := .split 21 0x51b8b1734371713070317130703171307031713096b790737031713076b996b7703176b996b781747143 1 9 (69966954335064) box8141_4_gram8 box8141_4_gram9
private theorem box8141_4_gram7_checked : box8141_4_gram7.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box8141_4_gram7_run box8141_4_gram7_left_eq box8141_4_gram7_right_eq box8141_4_gram8_checked box8141_4_gram9_checked

def box8141_4_gram1 : Tree 12 := .split 4 0x76b996b776b9b194 1 7 (78329575373334) box8141_4_gram2 box8141_4_gram7
private theorem box8141_4_gram1_checked : box8141_4_gram1.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box8141_4_gram1_run box8141_4_gram1_left_eq box8141_4_gram1_right_eq box8141_4_gram2_checked box8141_4_gram7_checked

private theorem box8141_4_gram12_run : box8141_4_gram0_right.bind (run row8141Orientation.signs 0 0x0) = box8141_4_gram0_right :=
  run_from_zero row8141Orientation.signs 0 box8141_4_gram0_right

private def box8141_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram0_right 0 0 1 7 (76338231572760) false).map Grid.toRows)
private def box8141_4_gram12_left : Option (Grid 12) := box8141_4_gram12_leftRows.map Grid.ofRows
private theorem box8141_4_gram12_left_eq : splitChild? row8141Orientation.signs box8141_4_gram0_right 0 0 1 7 (76338231572760) false = box8141_4_gram12_left := by decide +kernel

private def box8141_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram0_right 0 0 1 7 (76338231572760) true).map Grid.toRows)
private def box8141_4_gram12_right : Option (Grid 12) := box8141_4_gram12_rightRows.map Grid.ofRows
private theorem box8141_4_gram12_right_eq : splitChild? row8141Orientation.signs box8141_4_gram0_right 0 0 1 7 (76338231572760) true = box8141_4_gram12_right := by decide +kernel

private def box8141_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram12_left.bind (run row8141Orientation.signs 1 0x76b9))).map Grid.toRows)
private def box8141_4_gram13_run0 : Option (Grid 12) := box8141_4_gram13_run0Rows.map Grid.ofRows
private theorem box8141_4_gram13_run0_eq : (box8141_4_gram12_left.bind (run row8141Orientation.signs 1 0x76b9)) = box8141_4_gram13_run0 := by decide +kernel

private theorem box8141_4_gram13_run : box8141_4_gram12_left.bind (run row8141Orientation.signs 1 0x76b9) = box8141_4_gram13_run0 :=
  box8141_4_gram13_run0_eq

private def box8141_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram13_run0 0 0 1 9 (160412359893806) false).map Grid.toRows)
private def box8141_4_gram13_left : Option (Grid 12) := box8141_4_gram13_leftRows.map Grid.ofRows
private theorem box8141_4_gram13_left_eq : splitChild? row8141Orientation.signs box8141_4_gram13_run0 0 0 1 9 (160412359893806) false = box8141_4_gram13_left := by decide +kernel

private def box8141_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram13_run0 0 0 1 9 (160412359893806) true).map Grid.toRows)
private def box8141_4_gram13_right : Option (Grid 12) := box8141_4_gram13_rightRows.map Grid.ofRows
private theorem box8141_4_gram13_right_eq : splitChild? row8141Orientation.signs box8141_4_gram13_run0 0 0 1 9 (160412359893806) true = box8141_4_gram13_right := by decide +kernel

private theorem box8141_4_gram14_run : box8141_4_gram13_left.bind (run row8141Orientation.signs 0 0x0) = box8141_4_gram13_left :=
  run_from_zero row8141Orientation.signs 0 box8141_4_gram13_left

private def box8141_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram13_left 0 0 1 7 (47121585750335) false).map Grid.toRows)
private def box8141_4_gram14_left : Option (Grid 12) := box8141_4_gram14_leftRows.map Grid.ofRows
private theorem box8141_4_gram14_left_eq : splitChild? row8141Orientation.signs box8141_4_gram13_left 0 0 1 7 (47121585750335) false = box8141_4_gram14_left := by decide +kernel

private def box8141_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram13_left 0 0 1 7 (47121585750335) true).map Grid.toRows)
private def box8141_4_gram14_right : Option (Grid 12) := box8141_4_gram14_rightRows.map Grid.ofRows
private theorem box8141_4_gram14_right_eq : splitChild? row8141Orientation.signs box8141_4_gram13_left 0 0 1 7 (47121585750335) true = box8141_4_gram14_right := by decide +kernel

private def box8141_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram14_left.bind (run row8141Orientation.signs 11 0x217472b6b2a5a28582b6b27672402140b17340717031))).map Grid.toRows)
private def box8141_4_gram15_run0 : Option (Grid 12) := box8141_4_gram15_run0Rows.map Grid.ofRows
private theorem box8141_4_gram15_run0_eq : (box8141_4_gram14_left.bind (run row8141Orientation.signs 11 0x217472b6b2a5a28582b6b27672402140b17340717031)) = box8141_4_gram15_run0 := by decide +kernel

private theorem box8141_4_gram15_run : box8141_4_gram14_left.bind (run row8141Orientation.signs 11 0x217472b6b2a5a28582b6b27672402140b17340717031) = box8141_4_gram15_run0 :=
  box8141_4_gram15_run0_eq

private def box8141_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram15_run0 0 0 1 9 (137801008504120) false).map Grid.toRows)
private def box8141_4_gram15_left : Option (Grid 12) := box8141_4_gram15_leftRows.map Grid.ofRows
private theorem box8141_4_gram15_left_eq : splitChild? row8141Orientation.signs box8141_4_gram15_run0 0 0 1 9 (137801008504120) false = box8141_4_gram15_left := by decide +kernel

private def box8141_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram15_run0 0 0 1 9 (137801008504120) true).map Grid.toRows)
private def box8141_4_gram15_right : Option (Grid 12) := box8141_4_gram15_rightRows.map Grid.ofRows
private theorem box8141_4_gram15_right_eq : splitChild? row8141Orientation.signs box8141_4_gram15_run0 0 0 1 9 (137801008504120) true = box8141_4_gram15_right := by decide +kernel

private def box8141_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram15_left.bind (run row8141Orientation.signs 32 0xb2a5a29592636372632121306320321076b9a9b8b59896b7a29772b6b276b2a592a5a285619498649671607172612130321085ba76b9a9b8b59896b7619498647691967176b996b776b996b796b176b1b197b19421303210))).map Grid.toRows)
private def box8141_4_gram16_run0 : Option (Grid 12) := box8141_4_gram16_run0Rows.map Grid.ofRows
private theorem box8141_4_gram16_run0_eq : (box8141_4_gram15_left.bind (run row8141Orientation.signs 32 0xb2a5a29592636372632121306320321076b9a9b8b59896b7a29772b6b276b2a592a5a285619498649671607172612130321085ba76b9a9b8b59896b7619498647691967176b996b776b996b796b176b1b197b19421303210)) = box8141_4_gram16_run0 := by decide +kernel

private def box8141_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram16_run0.bind (run row8141Orientation.signs 12 0xb2a5a29592636372632121306320321076b9a9b8b59896b7))).map Grid.toRows)
private def box8141_4_gram16_run32 : Option (Grid 12) := box8141_4_gram16_run32Rows.map Grid.ofRows
private theorem box8141_4_gram16_run32_eq : (box8141_4_gram16_run0.bind (run row8141Orientation.signs 12 0xb2a5a29592636372632121306320321076b9a9b8b59896b7)) = box8141_4_gram16_run32 := by decide +kernel

private theorem box8141_4_gram16_run : box8141_4_gram15_left.bind (run row8141Orientation.signs 44 0xb2a5a29592636372632121306320321076b9a9b8b59896b7a29772b6b276b2a592a5a285619498649671607172612130321085ba76b9a9b8b59896b7619498647691967176b996b776b996b796b176b1b197b19421303210) = box8141_4_gram16_run32 :=
  run_from_eq row8141Orientation.signs 32 12 0xb2a5a29592636372632121306320321076b9a9b8b59896b7a29772b6b276b2a592a5a285619498649671607172612130321085ba76b9a9b8b59896b7619498647691967176b996b776b996b796b176b1b197b19421303210 box8141_4_gram16_run0_eq (box8141_4_gram16_run32_eq)

def box8141_4_gram16 : Tree 12 := .close 44 0xb2a5a29592636372632121306320321076b9a9b8b59896b7a29772b6b276b2a592a5a285619498649671607172612130321085ba76b9a9b8b59896b7619498647691967176b996b776b996b796b176b1b197b19421303210
private theorem box8141_4_gram16_checked : box8141_4_gram16.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box8141_4_gram16_run (by decide +kernel)

private def box8141_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram15_right.bind (run row8141Orientation.signs 13 0x21303210217472b6b2a5a28582b6b27676b1b197b19421303210))).map Grid.toRows)
private def box8141_4_gram17_run0 : Option (Grid 12) := box8141_4_gram17_run0Rows.map Grid.ofRows
private theorem box8141_4_gram17_run0_eq : (box8141_4_gram15_right.bind (run row8141Orientation.signs 13 0x21303210217472b6b2a5a28582b6b27676b1b197b19421303210)) = box8141_4_gram17_run0 := by decide +kernel

private theorem box8141_4_gram17_run : box8141_4_gram15_right.bind (run row8141Orientation.signs 13 0x21303210217472b6b2a5a28582b6b27676b1b197b19421303210) = box8141_4_gram17_run0 :=
  box8141_4_gram17_run0_eq

private def box8141_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram17_run0 0 0 1 7 (32513262839122) false).map Grid.toRows)
private def box8141_4_gram17_left : Option (Grid 12) := box8141_4_gram17_leftRows.map Grid.ofRows
private theorem box8141_4_gram17_left_eq : splitChild? row8141Orientation.signs box8141_4_gram17_run0 0 0 1 7 (32513262839122) false = box8141_4_gram17_left := by decide +kernel

private def box8141_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram17_run0 0 0 1 7 (32513262839122) true).map Grid.toRows)
private def box8141_4_gram17_right : Option (Grid 12) := box8141_4_gram17_rightRows.map Grid.ofRows
private theorem box8141_4_gram17_right_eq : splitChild? row8141Orientation.signs box8141_4_gram17_run0 0 0 1 7 (32513262839122) true = box8141_4_gram17_right := by decide +kernel

private def box8141_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram17_left.bind (run row8141Orientation.signs 32 0x72a5a295a28582649263637276b175b14271726163212130321085ba75b9a9b8b59896b772b682b5b2a561742174986476b1967151b896b7a29772b6b276b2a592a5a285617476b17240213063203210b19782b6b276b194217476b1b4716071407172417031))).map Grid.toRows)
private def box8141_4_gram18_run0 : Option (Grid 12) := box8141_4_gram18_run0Rows.map Grid.ofRows
private theorem box8141_4_gram18_run0_eq : (box8141_4_gram17_left.bind (run row8141Orientation.signs 32 0x72a5a295a28582649263637276b175b14271726163212130321085ba75b9a9b8b59896b772b682b5b2a561742174986476b1967151b896b7a29772b6b276b2a592a5a285617476b17240213063203210b19782b6b276b194217476b1b4716071407172417031)) = box8141_4_gram18_run0 := by decide +kernel

private def box8141_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram18_run0.bind (run row8141Orientation.signs 19 0x72a5a295a28582649263637276b175b14271726163212130321085ba75b9a9b8b59896b772b6))).map Grid.toRows)
private def box8141_4_gram18_run32 : Option (Grid 12) := box8141_4_gram18_run32Rows.map Grid.ofRows
private theorem box8141_4_gram18_run32_eq : (box8141_4_gram18_run0.bind (run row8141Orientation.signs 19 0x72a5a295a28582649263637276b175b14271726163212130321085ba75b9a9b8b59896b772b6)) = box8141_4_gram18_run32 := by decide +kernel

private theorem box8141_4_gram18_run : box8141_4_gram17_left.bind (run row8141Orientation.signs 51 0x72a5a295a28582649263637276b175b14271726163212130321085ba75b9a9b8b59896b772b682b5b2a561742174986476b1967151b896b7a29772b6b276b2a592a5a285617476b17240213063203210b19782b6b276b194217476b1b4716071407172417031) = box8141_4_gram18_run32 :=
  run_from_eq row8141Orientation.signs 32 19 0x72a5a295a28582649263637276b175b14271726163212130321085ba75b9a9b8b59896b772b682b5b2a561742174986476b1967151b896b7a29772b6b276b2a592a5a285617476b17240213063203210b19782b6b276b194217476b1b4716071407172417031 box8141_4_gram18_run0_eq (box8141_4_gram18_run32_eq)

def box8141_4_gram18 : Tree 12 := .close 51 0x72a5a295a28582649263637276b175b14271726163212130321085ba75b9a9b8b59896b772b682b5b2a561742174986476b1967151b896b7a29772b6b276b2a592a5a285617476b17240213063203210b19782b6b276b194217476b1b4716071407172417031
private theorem box8141_4_gram18_checked : box8141_4_gram18.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box8141_4_gram18_run (by decide +kernel)

private def box8141_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram17_right.bind (run row8141Orientation.signs 12 0x219551945472924175212170724051b8b197704240717031))).map Grid.toRows)
private def box8141_4_gram19_run0 : Option (Grid 12) := box8141_4_gram19_run0Rows.map Grid.ofRows
private theorem box8141_4_gram19_run0_eq : (box8141_4_gram17_right.bind (run row8141Orientation.signs 12 0x219551945472924175212170724051b8b197704240717031)) = box8141_4_gram19_run0 := by decide +kernel

private theorem box8141_4_gram19_run : box8141_4_gram17_right.bind (run row8141Orientation.signs 12 0x219551945472924175212170724051b8b197704240717031) = box8141_4_gram19_run0 :=
  box8141_4_gram19_run0_eq

def box8141_4_gram19 : Tree 12 := .close 12 0x219551945472924175212170724051b8b197704240717031
private theorem box8141_4_gram19_checked : box8141_4_gram19.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box8141_4_gram19_run (by decide +kernel)

def box8141_4_gram17 : Tree 12 := .split 13 0x21303210217472b6b2a5a28582b6b27676b1b197b19421303210 1 7 (32513262839122) box8141_4_gram18 box8141_4_gram19
private theorem box8141_4_gram17_checked : box8141_4_gram17.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box8141_4_gram17_run box8141_4_gram17_left_eq box8141_4_gram17_right_eq box8141_4_gram18_checked box8141_4_gram19_checked

def box8141_4_gram15 : Tree 12 := .split 11 0x217472b6b2a5a28582b6b27672402140b17340717031 1 9 (137801008504120) box8141_4_gram16 box8141_4_gram17
private theorem box8141_4_gram15_checked : box8141_4_gram15.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box8141_4_gram15_run box8141_4_gram15_left_eq box8141_4_gram15_right_eq box8141_4_gram16_checked box8141_4_gram17_checked

private def box8141_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram14_right.bind (run row8141Orientation.signs 18 0xb2a5a295b26192412170a29772b6b2a592a5a285b194213082b6b2767240b17340717031))).map Grid.toRows)
private def box8141_4_gram20_run0 : Option (Grid 12) := box8141_4_gram20_run0Rows.map Grid.ofRows
private theorem box8141_4_gram20_run0_eq : (box8141_4_gram14_right.bind (run row8141Orientation.signs 18 0xb2a5a295b26192412170a29772b6b2a592a5a285b194213082b6b2767240b17340717031)) = box8141_4_gram20_run0 := by decide +kernel

private theorem box8141_4_gram20_run : box8141_4_gram14_right.bind (run row8141Orientation.signs 18 0xb2a5a295b26192412170a29772b6b2a592a5a285b194213082b6b2767240b17340717031) = box8141_4_gram20_run0 :=
  box8141_4_gram20_run0_eq

def box8141_4_gram20 : Tree 12 := .close 18 0xb2a5a295b26192412170a29772b6b2a592a5a285b194213082b6b2767240b17340717031
private theorem box8141_4_gram20_checked : box8141_4_gram20.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box8141_4_gram20_run (by decide +kernel)

def box8141_4_gram14 : Tree 12 := .split 0 0x0 1 7 (47121585750335) box8141_4_gram15 box8141_4_gram20
private theorem box8141_4_gram14_checked : box8141_4_gram14.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box8141_4_gram14_run box8141_4_gram14_left_eq box8141_4_gram14_right_eq box8141_4_gram15_checked box8141_4_gram20_checked

private theorem box8141_4_gram21_run : box8141_4_gram13_right.bind (run row8141Orientation.signs 0 0x0) = box8141_4_gram13_right :=
  run_from_zero row8141Orientation.signs 0 box8141_4_gram13_right

private def box8141_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram13_right 0 0 1 7 (47121585750335) false).map Grid.toRows)
private def box8141_4_gram21_left : Option (Grid 12) := box8141_4_gram21_leftRows.map Grid.ofRows
private theorem box8141_4_gram21_left_eq : splitChild? row8141Orientation.signs box8141_4_gram13_right 0 0 1 7 (47121585750335) false = box8141_4_gram21_left := by decide +kernel

private def box8141_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram13_right 0 0 1 7 (47121585750335) true).map Grid.toRows)
private def box8141_4_gram21_right : Option (Grid 12) := box8141_4_gram21_rightRows.map Grid.ofRows
private theorem box8141_4_gram21_right_eq : splitChild? row8141Orientation.signs box8141_4_gram13_right 0 0 1 7 (47121585750335) true = box8141_4_gram21_right := by decide +kernel

private def box8141_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram21_left.bind (run row8141Orientation.signs 12 0x21303210217472b6b2a592a5a28582b6b276724040717031))).map Grid.toRows)
private def box8141_4_gram22_run0 : Option (Grid 12) := box8141_4_gram22_run0Rows.map Grid.ofRows
private theorem box8141_4_gram22_run0_eq : (box8141_4_gram21_left.bind (run row8141Orientation.signs 12 0x21303210217472b6b2a592a5a28582b6b276724040717031)) = box8141_4_gram22_run0 := by decide +kernel

private theorem box8141_4_gram22_run : box8141_4_gram21_left.bind (run row8141Orientation.signs 12 0x21303210217472b6b2a592a5a28582b6b276724040717031) = box8141_4_gram22_run0 :=
  box8141_4_gram22_run0_eq

private def box8141_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram22_run0 0 0 1 9 (183023711283491) false).map Grid.toRows)
private def box8141_4_gram22_left : Option (Grid 12) := box8141_4_gram22_leftRows.map Grid.ofRows
private theorem box8141_4_gram22_left_eq : splitChild? row8141Orientation.signs box8141_4_gram22_run0 0 0 1 9 (183023711283491) false = box8141_4_gram22_left := by decide +kernel

private def box8141_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram22_run0 0 0 1 9 (183023711283491) true).map Grid.toRows)
private def box8141_4_gram22_right : Option (Grid 12) := box8141_4_gram22_rightRows.map Grid.ofRows
private theorem box8141_4_gram22_right_eq : splitChild? row8141Orientation.signs box8141_4_gram22_run0 0 0 1 9 (183023711283491) true = box8141_4_gram22_right := by decide +kernel

private def box8141_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram22_left.bind (run row8141Orientation.signs 5 0xa1b5b194519421303210))).map Grid.toRows)
private def box8141_4_gram23_run0 : Option (Grid 12) := box8141_4_gram23_run0Rows.map Grid.ofRows
private theorem box8141_4_gram23_run0_eq : (box8141_4_gram22_left.bind (run row8141Orientation.signs 5 0xa1b5b194519421303210)) = box8141_4_gram23_run0 := by decide +kernel

private theorem box8141_4_gram23_run : box8141_4_gram22_left.bind (run row8141Orientation.signs 5 0xa1b5b194519421303210) = box8141_4_gram23_run0 :=
  box8141_4_gram23_run0_eq

private def box8141_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram23_run0 0 0 1 7 (32513262839122) false).map Grid.toRows)
private def box8141_4_gram23_left : Option (Grid 12) := box8141_4_gram23_leftRows.map Grid.ofRows
private theorem box8141_4_gram23_left_eq : splitChild? row8141Orientation.signs box8141_4_gram23_run0 0 0 1 7 (32513262839122) false = box8141_4_gram23_left := by decide +kernel

private def box8141_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram23_run0 0 0 1 7 (32513262839122) true).map Grid.toRows)
private def box8141_4_gram23_right : Option (Grid 12) := box8141_4_gram23_rightRows.map Grid.ofRows
private theorem box8141_4_gram23_right_eq : splitChild? row8141Orientation.signs box8141_4_gram23_run0 0 0 1 7 (32513262839122) true = box8141_4_gram23_right := by decide +kernel

private def box8141_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram23_left.bind (run row8141Orientation.signs 18 0x74a8a472427121303210a297a29572959241752172402130321051b8b197217440717031))).map Grid.toRows)
private def box8141_4_gram24_run0 : Option (Grid 12) := box8141_4_gram24_run0Rows.map Grid.ofRows
private theorem box8141_4_gram24_run0_eq : (box8141_4_gram23_left.bind (run row8141Orientation.signs 18 0x74a8a472427121303210a297a29572959241752172402130321051b8b197217440717031)) = box8141_4_gram24_run0 := by decide +kernel

private theorem box8141_4_gram24_run : box8141_4_gram23_left.bind (run row8141Orientation.signs 18 0x74a8a472427121303210a297a29572959241752172402130321051b8b197217440717031) = box8141_4_gram24_run0 :=
  box8141_4_gram24_run0_eq

def box8141_4_gram24 : Tree 12 := .close 18 0x74a8a472427121303210a297a29572959241752172402130321051b8b197217440717031
private theorem box8141_4_gram24_checked : box8141_4_gram24.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box8141_4_gram24_run (by decide +kernel)

private def box8141_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram23_right.bind (run row8141Orientation.signs 18 0xba52a271b261b17021707240b19772b6b2a5a2959243b062704293714371607140717031))).map Grid.toRows)
private def box8141_4_gram25_run0 : Option (Grid 12) := box8141_4_gram25_run0Rows.map Grid.ofRows
private theorem box8141_4_gram25_run0_eq : (box8141_4_gram23_right.bind (run row8141Orientation.signs 18 0xba52a271b261b17021707240b19772b6b2a5a2959243b062704293714371607140717031)) = box8141_4_gram25_run0 := by decide +kernel

private theorem box8141_4_gram25_run : box8141_4_gram23_right.bind (run row8141Orientation.signs 18 0xba52a271b261b17021707240b19772b6b2a5a2959243b062704293714371607140717031) = box8141_4_gram25_run0 :=
  box8141_4_gram25_run0_eq

def box8141_4_gram25 : Tree 12 := .close 18 0xba52a271b261b17021707240b19772b6b2a5a2959243b062704293714371607140717031
private theorem box8141_4_gram25_checked : box8141_4_gram25.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box8141_4_gram25_run (by decide +kernel)

def box8141_4_gram23 : Tree 12 := .split 5 0xa1b5b194519421303210 1 7 (32513262839122) box8141_4_gram24 box8141_4_gram25
private theorem box8141_4_gram23_checked : box8141_4_gram23.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box8141_4_gram23_run box8141_4_gram23_left_eq box8141_4_gram23_right_eq box8141_4_gram24_checked box8141_4_gram25_checked

private def box8141_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram22_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_4_gram26_run0 : Option (Grid 12) := box8141_4_gram26_run0Rows.map Grid.ofRows
private theorem box8141_4_gram26_run0_eq : (box8141_4_gram22_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_4_gram26_run0 := by decide +kernel

private theorem box8141_4_gram26_run : box8141_4_gram22_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_4_gram26_run0 :=
  box8141_4_gram26_run0_eq

def box8141_4_gram26 : Tree 12 := .close 1 0x9031
private theorem box8141_4_gram26_checked : box8141_4_gram26.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box8141_4_gram26_run (by decide +kernel)

def box8141_4_gram22 : Tree 12 := .split 12 0x21303210217472b6b2a592a5a28582b6b276724040717031 1 9 (183023711283491) box8141_4_gram23 box8141_4_gram26
private theorem box8141_4_gram22_checked : box8141_4_gram22.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box8141_4_gram22_run box8141_4_gram22_left_eq box8141_4_gram22_right_eq box8141_4_gram23_checked box8141_4_gram26_checked

private def box8141_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram21_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_4_gram27_run0 : Option (Grid 12) := box8141_4_gram27_run0Rows.map Grid.ofRows
private theorem box8141_4_gram27_run0_eq : (box8141_4_gram21_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_4_gram27_run0 := by decide +kernel

private theorem box8141_4_gram27_run : box8141_4_gram21_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_4_gram27_run0 :=
  box8141_4_gram27_run0_eq

def box8141_4_gram27 : Tree 12 := .close 1 0x9071
private theorem box8141_4_gram27_checked : box8141_4_gram27.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box8141_4_gram27_run (by decide +kernel)

def box8141_4_gram21 : Tree 12 := .split 0 0x0 1 7 (47121585750335) box8141_4_gram22 box8141_4_gram27
private theorem box8141_4_gram21_checked : box8141_4_gram21.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box8141_4_gram21_run box8141_4_gram21_left_eq box8141_4_gram21_right_eq box8141_4_gram22_checked box8141_4_gram27_checked

def box8141_4_gram13 : Tree 12 := .split 1 0x76b9 1 9 (160412359893806) box8141_4_gram14 box8141_4_gram21
private theorem box8141_4_gram13_checked : box8141_4_gram13.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box8141_4_gram13_run box8141_4_gram13_left_eq box8141_4_gram13_right_eq box8141_4_gram14_checked box8141_4_gram21_checked

private def box8141_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram12_right.bind (run row8141Orientation.signs 1 0x8174))).map Grid.toRows)
private def box8141_4_gram28_run0 : Option (Grid 12) := box8141_4_gram28_run0Rows.map Grid.ofRows
private theorem box8141_4_gram28_run0_eq : (box8141_4_gram12_right.bind (run row8141Orientation.signs 1 0x8174)) = box8141_4_gram28_run0 := by decide +kernel

private theorem box8141_4_gram28_run : box8141_4_gram12_right.bind (run row8141Orientation.signs 1 0x8174) = box8141_4_gram28_run0 :=
  box8141_4_gram28_run0_eq

private def box8141_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram28_run0 0 0 1 9 (141651010421974) false).map Grid.toRows)
private def box8141_4_gram28_left : Option (Grid 12) := box8141_4_gram28_leftRows.map Grid.ofRows
private theorem box8141_4_gram28_left_eq : splitChild? row8141Orientation.signs box8141_4_gram28_run0 0 0 1 9 (141651010421974) false = box8141_4_gram28_left := by decide +kernel

private def box8141_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram28_run0 0 0 1 9 (141651010421974) true).map Grid.toRows)
private def box8141_4_gram28_right : Option (Grid 12) := box8141_4_gram28_rightRows.map Grid.ofRows
private theorem box8141_4_gram28_right_eq : splitChild? row8141Orientation.signs box8141_4_gram28_run0 0 0 1 9 (141651010421974) true = box8141_4_gram28_right := by decide +kernel

private def box8141_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram28_left.bind (run row8141Orientation.signs 1 0x2140))).map Grid.toRows)
private def box8141_4_gram29_run0 : Option (Grid 12) := box8141_4_gram29_run0Rows.map Grid.ofRows
private theorem box8141_4_gram29_run0_eq : (box8141_4_gram28_left.bind (run row8141Orientation.signs 1 0x2140)) = box8141_4_gram29_run0 := by decide +kernel

private theorem box8141_4_gram29_run : box8141_4_gram28_left.bind (run row8141Orientation.signs 1 0x2140) = box8141_4_gram29_run0 :=
  box8141_4_gram29_run0_eq

private def box8141_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram29_run0 0 0 1 7 (99514697468870) false).map Grid.toRows)
private def box8141_4_gram29_left : Option (Grid 12) := box8141_4_gram29_leftRows.map Grid.ofRows
private theorem box8141_4_gram29_left_eq : splitChild? row8141Orientation.signs box8141_4_gram29_run0 0 0 1 7 (99514697468870) false = box8141_4_gram29_left := by decide +kernel

private def box8141_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_4_gram29_run0 0 0 1 7 (99514697468870) true).map Grid.toRows)
private def box8141_4_gram29_right : Option (Grid 12) := box8141_4_gram29_rightRows.map Grid.ofRows
private theorem box8141_4_gram29_right_eq : splitChild? row8141Orientation.signs box8141_4_gram29_run0 0 0 1 7 (99514697468870) true = box8141_4_gram29_right := by decide +kernel

private def box8141_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram29_left.bind (run row8141Orientation.signs 21 0x219551b2b2619241217051b872b6b2a5a285b1738241217072407230b394b194b4734371407170313210))).map Grid.toRows)
private def box8141_4_gram30_run0 : Option (Grid 12) := box8141_4_gram30_run0Rows.map Grid.ofRows
private theorem box8141_4_gram30_run0_eq : (box8141_4_gram29_left.bind (run row8141Orientation.signs 21 0x219551b2b2619241217051b872b6b2a5a285b1738241217072407230b394b194b4734371407170313210)) = box8141_4_gram30_run0 := by decide +kernel

private theorem box8141_4_gram30_run : box8141_4_gram29_left.bind (run row8141Orientation.signs 21 0x219551b2b2619241217051b872b6b2a5a285b1738241217072407230b394b194b4734371407170313210) = box8141_4_gram30_run0 :=
  box8141_4_gram30_run0_eq

def box8141_4_gram30 : Tree 12 := .close 21 0x219551b2b2619241217051b872b6b2a5a285b1738241217072407230b394b194b4734371407170313210
private theorem box8141_4_gram30_checked : box8141_4_gram30.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box8141_4_gram30_run (by decide +kernel)

private def box8141_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram29_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_4_gram31_run0 : Option (Grid 12) := box8141_4_gram31_run0Rows.map Grid.ofRows
private theorem box8141_4_gram31_run0_eq : (box8141_4_gram29_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_4_gram31_run0 := by decide +kernel

private theorem box8141_4_gram31_run : box8141_4_gram29_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_4_gram31_run0 :=
  box8141_4_gram31_run0_eq

def box8141_4_gram31 : Tree 12 := .close 1 0x9071
private theorem box8141_4_gram31_checked : box8141_4_gram31.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box8141_4_gram31_run (by decide +kernel)

def box8141_4_gram29 : Tree 12 := .split 1 0x2140 1 7 (99514697468870) box8141_4_gram30 box8141_4_gram31
private theorem box8141_4_gram29_checked : box8141_4_gram29.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box8141_4_gram29_run box8141_4_gram29_left_eq box8141_4_gram29_right_eq box8141_4_gram30_checked box8141_4_gram31_checked

private def box8141_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_4_gram28_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_4_gram32_run0 : Option (Grid 12) := box8141_4_gram32_run0Rows.map Grid.ofRows
private theorem box8141_4_gram32_run0_eq : (box8141_4_gram28_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_4_gram32_run0 := by decide +kernel

private theorem box8141_4_gram32_run : box8141_4_gram28_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_4_gram32_run0 :=
  box8141_4_gram32_run0_eq

def box8141_4_gram32 : Tree 12 := .close 1 0x9071
private theorem box8141_4_gram32_checked : box8141_4_gram32.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box8141_4_gram32_run (by decide +kernel)

def box8141_4_gram28 : Tree 12 := .split 1 0x8174 1 9 (141651010421974) box8141_4_gram29 box8141_4_gram32
private theorem box8141_4_gram28_checked : box8141_4_gram28.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box8141_4_gram28_run box8141_4_gram28_left_eq box8141_4_gram28_right_eq box8141_4_gram29_checked box8141_4_gram32_checked

def box8141_4_gram12 : Tree 12 := .split 0 0x0 1 7 (76338231572760) box8141_4_gram13 box8141_4_gram28
private theorem box8141_4_gram12_checked : box8141_4_gram12.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box8141_4_gram12_run box8141_4_gram12_left_eq box8141_4_gram12_right_eq box8141_4_gram13_checked box8141_4_gram28_checked

def box8141_4_gram0 : Tree 12 := .split 15 0xb398839772b6b2a592a5a285402185ba87b9a9b8b49872949674a1745142 1 9 (115189657114435) box8141_4_gram1 box8141_4_gram12
private theorem box8141_4_gram0_checked : box8141_4_gram0.checkToFrom row8141Orientation.signs (fun _ => false) box8141_4_start = true :=
  Tree.checkToFrom_split_eq box8141_4_gram0_run box8141_4_gram0_left_eq box8141_4_gram0_right_eq box8141_4_gram1_checked box8141_4_gram12_checked

def box8141_4 : CoherenceTree 12 := .box box8141_4_gram0

theorem box8141_4_checked : box8141_4.withAngles row8141Pattern row8141Orientation.signs row8141Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8141Pattern) (s := row8141Orientation.signs) (cuts := row8141Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box8141_4_gram0)
    box8141_4_start_eq box8141_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
