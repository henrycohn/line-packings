module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26070 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26070_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26070Pattern row26070Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box26070_14_start : Option (Grid 12) := box26070_14_startRows.map Grid.ofRows
private theorem box26070_14_start_eq : (some (angleStart row26070Pattern row26070Cuts (209329421742506, 209698857649439))) = box26070_14_start := by decide +kernel

private def box26070_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_start.bind (run row26070Orientation.signs 6 0xa1949173a974819397839840))).map Grid.toRows)
private def box26070_14_gram0_run0 : Option (Grid 12) := box26070_14_gram0_run0Rows.map Grid.ofRows
private theorem box26070_14_gram0_run0_eq : (box26070_14_start.bind (run row26070Orientation.signs 6 0xa1949173a974819397839840)) = box26070_14_gram0_run0 := by decide +kernel

private theorem box26070_14_gram0_run : box26070_14_start.bind (run row26070Orientation.signs 6 0xa1949173a974819397839840) = box26070_14_gram0_run0 :=
  box26070_14_gram0_run0_eq

private def box26070_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram0_run0 0 0 1 10 (99621411458556) false).map Grid.toRows)
private def box26070_14_gram0_left : Option (Grid 12) := box26070_14_gram0_leftRows.map Grid.ofRows
private theorem box26070_14_gram0_left_eq : splitChild? row26070Orientation.signs box26070_14_gram0_run0 0 0 1 10 (99621411458556) false = box26070_14_gram0_left := by decide +kernel

private def box26070_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram0_run0 0 0 1 10 (99621411458556) true).map Grid.toRows)
private def box26070_14_gram0_right : Option (Grid 12) := box26070_14_gram0_rightRows.map Grid.ofRows
private theorem box26070_14_gram0_right_eq : splitChild? row26070Orientation.signs box26070_14_gram0_run0 0 0 1 10 (99621411458556) true = box26070_14_gram0_right := by decide +kernel

private def box26070_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram0_left.bind (run row26070Orientation.signs 2 0x954154a1))).map Grid.toRows)
private def box26070_14_gram1_run0 : Option (Grid 12) := box26070_14_gram1_run0Rows.map Grid.ofRows
private theorem box26070_14_gram1_run0_eq : (box26070_14_gram0_left.bind (run row26070Orientation.signs 2 0x954154a1)) = box26070_14_gram1_run0 := by decide +kernel

private theorem box26070_14_gram1_run : box26070_14_gram0_left.bind (run row26070Orientation.signs 2 0x954154a1) = box26070_14_gram1_run0 :=
  box26070_14_gram1_run0_eq

private def box26070_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram1_run0 0 0 3 10 (-90378134239347) false).map Grid.toRows)
private def box26070_14_gram1_left : Option (Grid 12) := box26070_14_gram1_leftRows.map Grid.ofRows
private theorem box26070_14_gram1_left_eq : splitChild? row26070Orientation.signs box26070_14_gram1_run0 0 0 3 10 (-90378134239347) false = box26070_14_gram1_left := by decide +kernel

private def box26070_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram1_run0 0 0 3 10 (-90378134239347) true).map Grid.toRows)
private def box26070_14_gram1_right : Option (Grid 12) := box26070_14_gram1_rightRows.map Grid.ofRows
private theorem box26070_14_gram1_right_eq : splitChild? row26070Orientation.signs box26070_14_gram1_run0 0 0 3 10 (-90378134239347) true = box26070_14_gram1_right := by decide +kernel

private def box26070_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram1_left.bind (run row26070Orientation.signs 2 0xa395a093))).map Grid.toRows)
private def box26070_14_gram2_run0 : Option (Grid 12) := box26070_14_gram2_run0Rows.map Grid.ofRows
private theorem box26070_14_gram2_run0_eq : (box26070_14_gram1_left.bind (run row26070Orientation.signs 2 0xa395a093)) = box26070_14_gram2_run0 := by decide +kernel

private theorem box26070_14_gram2_run : box26070_14_gram1_left.bind (run row26070Orientation.signs 2 0xa395a093) = box26070_14_gram2_run0 :=
  box26070_14_gram2_run0_eq

private def box26070_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram2_run0 0 0 3 10 (-119874778354277) false).map Grid.toRows)
private def box26070_14_gram2_left : Option (Grid 12) := box26070_14_gram2_leftRows.map Grid.ofRows
private theorem box26070_14_gram2_left_eq : splitChild? row26070Orientation.signs box26070_14_gram2_run0 0 0 3 10 (-119874778354277) false = box26070_14_gram2_left := by decide +kernel

private def box26070_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram2_run0 0 0 3 10 (-119874778354277) true).map Grid.toRows)
private def box26070_14_gram2_right : Option (Grid 12) := box26070_14_gram2_rightRows.map Grid.ofRows
private theorem box26070_14_gram2_right_eq : splitChild? row26070Orientation.signs box26070_14_gram2_run0 0 0 3 10 (-119874778354277) true = box26070_14_gram2_right := by decide +kernel

private def box26070_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram2_left.bind (run row26070Orientation.signs 2 0xa093a073))).map Grid.toRows)
private def box26070_14_gram3_run0 : Option (Grid 12) := box26070_14_gram3_run0Rows.map Grid.ofRows
private theorem box26070_14_gram3_run0_eq : (box26070_14_gram2_left.bind (run row26070Orientation.signs 2 0xa093a073)) = box26070_14_gram3_run0 := by decide +kernel

private theorem box26070_14_gram3_run : box26070_14_gram2_left.bind (run row26070Orientation.signs 2 0xa093a073) = box26070_14_gram3_run0 :=
  box26070_14_gram3_run0_eq

def box26070_14_gram3 : Tree 12 := .close 2 0xa093a073
private theorem box26070_14_gram3_checked : box26070_14_gram3.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box26070_14_gram3_run (by decide +kernel)

private def box26070_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram2_right.bind (run row26070Orientation.signs 31 0x9783917387a198a071a9a197819397839173807387a198a081939783807387a198a08193807387a198a08193807387a198a0a930a19787a390a3a983a073))).map Grid.toRows)
private def box26070_14_gram4_run0 : Option (Grid 12) := box26070_14_gram4_run0Rows.map Grid.ofRows
private theorem box26070_14_gram4_run0_eq : (box26070_14_gram2_right.bind (run row26070Orientation.signs 31 0x9783917387a198a071a9a197819397839173807387a198a081939783807387a198a08193807387a198a08193807387a198a0a930a19787a390a3a983a073)) = box26070_14_gram4_run0 := by decide +kernel

private theorem box26070_14_gram4_run : box26070_14_gram2_right.bind (run row26070Orientation.signs 31 0x9783917387a198a071a9a197819397839173807387a198a081939783807387a198a08193807387a198a08193807387a198a0a930a19787a390a3a983a073) = box26070_14_gram4_run0 :=
  box26070_14_gram4_run0_eq

private def box26070_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram4_run0 0 0 1 10 (81235920761912) false).map Grid.toRows)
private def box26070_14_gram4_left : Option (Grid 12) := box26070_14_gram4_leftRows.map Grid.ofRows
private theorem box26070_14_gram4_left_eq : splitChild? row26070Orientation.signs box26070_14_gram4_run0 0 0 1 10 (81235920761912) false = box26070_14_gram4_left := by decide +kernel

private def box26070_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram4_run0 0 0 1 10 (81235920761912) true).map Grid.toRows)
private def box26070_14_gram4_right : Option (Grid 12) := box26070_14_gram4_rightRows.map Grid.ofRows
private theorem box26070_14_gram4_right_eq : splitChild? row26070Orientation.signs box26070_14_gram4_run0 0 0 1 10 (81235920761912) true = box26070_14_gram4_right := by decide +kernel

private def box26070_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram4_left.bind (run row26070Orientation.signs 1 0xa971))).map Grid.toRows)
private def box26070_14_gram5_run0 : Option (Grid 12) := box26070_14_gram5_run0Rows.map Grid.ofRows
private theorem box26070_14_gram5_run0_eq : (box26070_14_gram4_left.bind (run row26070Orientation.signs 1 0xa971)) = box26070_14_gram5_run0 := by decide +kernel

private theorem box26070_14_gram5_run : box26070_14_gram4_left.bind (run row26070Orientation.signs 1 0xa971) = box26070_14_gram5_run0 :=
  box26070_14_gram5_run0_eq

def box26070_14_gram5 : Tree 12 := .close 1 0xa971
private theorem box26070_14_gram5_checked : box26070_14_gram5.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box26070_14_gram5_run (by decide +kernel)

private def box26070_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram4_right.bind (run row26070Orientation.signs 32 0x85b282b185a1b28182715271213075a971a9b296b9a5b1a587a38593819387a1ba81a971957192713271954198a0327021702130521075a971a950a998a7a397a197a09781937093917397a1a9719571))).map Grid.toRows)
private def box26070_14_gram6_run0 : Option (Grid 12) := box26070_14_gram6_run0Rows.map Grid.ofRows
private theorem box26070_14_gram6_run0_eq : (box26070_14_gram4_right.bind (run row26070Orientation.signs 32 0x85b282b185a1b28182715271213075a971a9b296b9a5b1a587a38593819387a1ba81a971957192713271954198a0327021702130521075a971a950a998a7a397a197a09781937093917397a1a9719571)) = box26070_14_gram6_run0 := by decide +kernel

private def box26070_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram6_run0.bind (run row26070Orientation.signs 8 0x85b282b185a1b28182715271213075a9))).map Grid.toRows)
private def box26070_14_gram6_run32 : Option (Grid 12) := box26070_14_gram6_run32Rows.map Grid.ofRows
private theorem box26070_14_gram6_run32_eq : (box26070_14_gram6_run0.bind (run row26070Orientation.signs 8 0x85b282b185a1b28182715271213075a9)) = box26070_14_gram6_run32 := by decide +kernel

private theorem box26070_14_gram6_run : box26070_14_gram4_right.bind (run row26070Orientation.signs 40 0x85b282b185a1b28182715271213075a971a9b296b9a5b1a587a38593819387a1ba81a971957192713271954198a0327021702130521075a971a950a998a7a397a197a09781937093917397a1a9719571) = box26070_14_gram6_run32 :=
  run_from_eq row26070Orientation.signs 32 8 0x85b282b185a1b28182715271213075a971a9b296b9a5b1a587a38593819387a1ba81a971957192713271954198a0327021702130521075a971a950a998a7a397a197a09781937093917397a1a9719571 box26070_14_gram6_run0_eq (box26070_14_gram6_run32_eq)

def box26070_14_gram6 : Tree 12 := .close 40 0x85b282b185a1b28182715271213075a971a9b296b9a5b1a587a38593819387a1ba81a971957192713271954198a0327021702130521075a971a950a998a7a397a197a09781937093917397a1a9719571
private theorem box26070_14_gram6_checked : box26070_14_gram6.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box26070_14_gram6_run (by decide +kernel)

def box26070_14_gram4 : Tree 12 := .split 31 0x9783917387a198a071a9a197819397839173807387a198a081939783807387a198a08193807387a198a08193807387a198a0a930a19787a390a3a983a073 1 10 (81235920761912) box26070_14_gram5 box26070_14_gram6
private theorem box26070_14_gram4_checked : box26070_14_gram4.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box26070_14_gram4_run box26070_14_gram4_left_eq box26070_14_gram4_right_eq box26070_14_gram5_checked box26070_14_gram6_checked

def box26070_14_gram2 : Tree 12 := .split 2 0xa395a093 3 10 (-119874778354277) box26070_14_gram3 box26070_14_gram4
private theorem box26070_14_gram2_checked : box26070_14_gram2.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box26070_14_gram2_run box26070_14_gram2_left_eq box26070_14_gram2_right_eq box26070_14_gram3_checked box26070_14_gram4_checked

private def box26070_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram1_right.bind (run row26070Orientation.signs 1 0xa083))).map Grid.toRows)
private def box26070_14_gram7_run0 : Option (Grid 12) := box26070_14_gram7_run0Rows.map Grid.ofRows
private theorem box26070_14_gram7_run0_eq : (box26070_14_gram1_right.bind (run row26070Orientation.signs 1 0xa083)) = box26070_14_gram7_run0 := by decide +kernel

private theorem box26070_14_gram7_run : box26070_14_gram1_right.bind (run row26070Orientation.signs 1 0xa083) = box26070_14_gram7_run0 :=
  box26070_14_gram7_run0_eq

private def box26070_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram7_run0 0 0 1 10 (64748891706079) false).map Grid.toRows)
private def box26070_14_gram7_left : Option (Grid 12) := box26070_14_gram7_leftRows.map Grid.ofRows
private theorem box26070_14_gram7_left_eq : splitChild? row26070Orientation.signs box26070_14_gram7_run0 0 0 1 10 (64748891706079) false = box26070_14_gram7_left := by decide +kernel

private def box26070_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram7_run0 0 0 1 10 (64748891706079) true).map Grid.toRows)
private def box26070_14_gram7_right : Option (Grid 12) := box26070_14_gram7_rightRows.map Grid.ofRows
private theorem box26070_14_gram7_right_eq : splitChild? row26070Orientation.signs box26070_14_gram7_run0 0 0 1 10 (64748891706079) true = box26070_14_gram7_right := by decide +kernel

private def box26070_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram7_left.bind (run row26070Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box26070_14_gram8_run0 : Option (Grid 12) := box26070_14_gram8_run0Rows.map Grid.ofRows
private theorem box26070_14_gram8_run0_eq : (box26070_14_gram7_left.bind (run row26070Orientation.signs 2 0xa041a031)) = box26070_14_gram8_run0 := by decide +kernel

private theorem box26070_14_gram8_run : box26070_14_gram7_left.bind (run row26070Orientation.signs 2 0xa041a031) = box26070_14_gram8_run0 :=
  box26070_14_gram8_run0_eq

def box26070_14_gram8 : Tree 12 := .close 2 0xa041a031
private theorem box26070_14_gram8_checked : box26070_14_gram8.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box26070_14_gram8_run (by decide +kernel)

private def box26070_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram7_right.bind (run row26070Orientation.signs 24 0x91a3917397a1a971a940a130713070a880a3978340a1a03198a0a130a310a031a38787a3a081a0515097a083807387a1))).map Grid.toRows)
private def box26070_14_gram9_run0 : Option (Grid 12) := box26070_14_gram9_run0Rows.map Grid.ofRows
private theorem box26070_14_gram9_run0_eq : (box26070_14_gram7_right.bind (run row26070Orientation.signs 24 0x91a3917397a1a971a940a130713070a880a3978340a1a03198a0a130a310a031a38787a3a081a0515097a083807387a1)) = box26070_14_gram9_run0 := by decide +kernel

private theorem box26070_14_gram9_run : box26070_14_gram7_right.bind (run row26070Orientation.signs 24 0x91a3917397a1a971a940a130713070a880a3978340a1a03198a0a130a310a031a38787a3a081a0515097a083807387a1) = box26070_14_gram9_run0 :=
  box26070_14_gram9_run0_eq

def box26070_14_gram9 : Tree 12 := .close 24 0x91a3917397a1a971a940a130713070a880a3978340a1a03198a0a130a310a031a38787a3a081a0515097a083807387a1
private theorem box26070_14_gram9_checked : box26070_14_gram9.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box26070_14_gram9_run (by decide +kernel)

def box26070_14_gram7 : Tree 12 := .split 1 0xa083 1 10 (64748891706079) box26070_14_gram8 box26070_14_gram9
private theorem box26070_14_gram7_checked : box26070_14_gram7.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box26070_14_gram7_run box26070_14_gram7_left_eq box26070_14_gram7_right_eq box26070_14_gram8_checked box26070_14_gram9_checked

def box26070_14_gram1 : Tree 12 := .split 2 0x954154a1 3 10 (-90378134239347) box26070_14_gram2 box26070_14_gram7
private theorem box26070_14_gram1_checked : box26070_14_gram1.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box26070_14_gram1_run box26070_14_gram1_left_eq box26070_14_gram1_right_eq box26070_14_gram2_checked box26070_14_gram7_checked

private def box26070_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram0_right.bind (run row26070Orientation.signs 3 0x2130b1a5ba81))).map Grid.toRows)
private def box26070_14_gram10_run0 : Option (Grid 12) := box26070_14_gram10_run0Rows.map Grid.ofRows
private theorem box26070_14_gram10_run0_eq : (box26070_14_gram0_right.bind (run row26070Orientation.signs 3 0x2130b1a5ba81)) = box26070_14_gram10_run0 := by decide +kernel

private theorem box26070_14_gram10_run : box26070_14_gram0_right.bind (run row26070Orientation.signs 3 0x2130b1a5ba81) = box26070_14_gram10_run0 :=
  box26070_14_gram10_run0_eq

private def box26070_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram10_run0 0 0 3 10 (-89646388645713) false).map Grid.toRows)
private def box26070_14_gram10_left : Option (Grid 12) := box26070_14_gram10_leftRows.map Grid.ofRows
private theorem box26070_14_gram10_left_eq : splitChild? row26070Orientation.signs box26070_14_gram10_run0 0 0 3 10 (-89646388645713) false = box26070_14_gram10_left := by decide +kernel

private def box26070_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram10_run0 0 0 3 10 (-89646388645713) true).map Grid.toRows)
private def box26070_14_gram10_right : Option (Grid 12) := box26070_14_gram10_rightRows.map Grid.ofRows
private theorem box26070_14_gram10_right_eq : splitChild? row26070Orientation.signs box26070_14_gram10_run0 0 0 3 10 (-89646388645713) true = box26070_14_gram10_right := by decide +kernel

private def box26070_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram10_left.bind (run row26070Orientation.signs 2 0x91a3a093))).map Grid.toRows)
private def box26070_14_gram11_run0 : Option (Grid 12) := box26070_14_gram11_run0Rows.map Grid.ofRows
private theorem box26070_14_gram11_run0_eq : (box26070_14_gram10_left.bind (run row26070Orientation.signs 2 0x91a3a093)) = box26070_14_gram11_run0 := by decide +kernel

private theorem box26070_14_gram11_run : box26070_14_gram10_left.bind (run row26070Orientation.signs 2 0x91a3a093) = box26070_14_gram11_run0 :=
  box26070_14_gram11_run0_eq

private def box26070_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram11_run0 0 0 3 10 (-114280967651416) false).map Grid.toRows)
private def box26070_14_gram11_left : Option (Grid 12) := box26070_14_gram11_leftRows.map Grid.ofRows
private theorem box26070_14_gram11_left_eq : splitChild? row26070Orientation.signs box26070_14_gram11_run0 0 0 3 10 (-114280967651416) false = box26070_14_gram11_left := by decide +kernel

private def box26070_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram11_run0 0 0 3 10 (-114280967651416) true).map Grid.toRows)
private def box26070_14_gram11_right : Option (Grid 12) := box26070_14_gram11_rightRows.map Grid.ofRows
private theorem box26070_14_gram11_right_eq : splitChild? row26070Orientation.signs box26070_14_gram11_run0 0 0 3 10 (-114280967651416) true = box26070_14_gram11_right := by decide +kernel

private def box26070_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram11_left.bind (run row26070Orientation.signs 1 0xa031))).map Grid.toRows)
private def box26070_14_gram12_run0 : Option (Grid 12) := box26070_14_gram12_run0Rows.map Grid.ofRows
private theorem box26070_14_gram12_run0_eq : (box26070_14_gram11_left.bind (run row26070Orientation.signs 1 0xa031)) = box26070_14_gram12_run0 := by decide +kernel

private theorem box26070_14_gram12_run : box26070_14_gram11_left.bind (run row26070Orientation.signs 1 0xa031) = box26070_14_gram12_run0 :=
  box26070_14_gram12_run0_eq

def box26070_14_gram12 : Tree 12 := .close 1 0xa031
private theorem box26070_14_gram12_checked : box26070_14_gram12.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box26070_14_gram12_run (by decide +kernel)

private def box26070_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram11_right.bind (run row26070Orientation.signs 20 0x50a93271a94021303210327121303210327195412130807354a13271713087a395a390a370a3a073))).map Grid.toRows)
private def box26070_14_gram13_run0 : Option (Grid 12) := box26070_14_gram13_run0Rows.map Grid.ofRows
private theorem box26070_14_gram13_run0_eq : (box26070_14_gram11_right.bind (run row26070Orientation.signs 20 0x50a93271a94021303210327121303210327195412130807354a13271713087a395a390a370a3a073)) = box26070_14_gram13_run0 := by decide +kernel

private theorem box26070_14_gram13_run : box26070_14_gram11_right.bind (run row26070Orientation.signs 20 0x50a93271a94021303210327121303210327195412130807354a13271713087a395a390a370a3a073) = box26070_14_gram13_run0 :=
  box26070_14_gram13_run0_eq

private def box26070_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram13_run0 0 0 1 10 (115940960782329) false).map Grid.toRows)
private def box26070_14_gram13_left : Option (Grid 12) := box26070_14_gram13_leftRows.map Grid.ofRows
private theorem box26070_14_gram13_left_eq : splitChild? row26070Orientation.signs box26070_14_gram13_run0 0 0 1 10 (115940960782329) false = box26070_14_gram13_left := by decide +kernel

private def box26070_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram13_run0 0 0 1 10 (115940960782329) true).map Grid.toRows)
private def box26070_14_gram13_right : Option (Grid 12) := box26070_14_gram13_rightRows.map Grid.ofRows
private theorem box26070_14_gram13_right_eq : splitChild? row26070Orientation.signs box26070_14_gram13_run0 0 0 1 10 (115940960782329) true = box26070_14_gram13_right := by decide +kernel

private def box26070_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram13_left.bind (run row26070Orientation.signs 13 0xba81819397839840405195412130321054a150a1327121303210))).map Grid.toRows)
private def box26070_14_gram14_run0 : Option (Grid 12) := box26070_14_gram14_run0Rows.map Grid.ofRows
private theorem box26070_14_gram14_run0_eq : (box26070_14_gram13_left.bind (run row26070Orientation.signs 13 0xba81819397839840405195412130321054a150a1327121303210)) = box26070_14_gram14_run0 := by decide +kernel

private theorem box26070_14_gram14_run : box26070_14_gram13_left.bind (run row26070Orientation.signs 13 0xba81819397839840405195412130321054a150a1327121303210) = box26070_14_gram14_run0 :=
  box26070_14_gram14_run0_eq

private def box26070_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram14_run0 0 0 3 10 (-101963678148565) false).map Grid.toRows)
private def box26070_14_gram14_left : Option (Grid 12) := box26070_14_gram14_leftRows.map Grid.ofRows
private theorem box26070_14_gram14_left_eq : splitChild? row26070Orientation.signs box26070_14_gram14_run0 0 0 3 10 (-101963678148565) false = box26070_14_gram14_left := by decide +kernel

private def box26070_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram14_run0 0 0 3 10 (-101963678148565) true).map Grid.toRows)
private def box26070_14_gram14_right : Option (Grid 12) := box26070_14_gram14_rightRows.map Grid.ofRows
private theorem box26070_14_gram14_right_eq : splitChild? row26070Orientation.signs box26070_14_gram14_run0 0 0 3 10 (-101963678148565) true = box26070_14_gram14_right := by decide +kernel

private def box26070_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram14_left.bind (run row26070Orientation.signs 1 0xa031))).map Grid.toRows)
private def box26070_14_gram15_run0 : Option (Grid 12) := box26070_14_gram15_run0Rows.map Grid.ofRows
private theorem box26070_14_gram15_run0_eq : (box26070_14_gram14_left.bind (run row26070Orientation.signs 1 0xa031)) = box26070_14_gram15_run0 := by decide +kernel

private theorem box26070_14_gram15_run : box26070_14_gram14_left.bind (run row26070Orientation.signs 1 0xa031) = box26070_14_gram15_run0 :=
  box26070_14_gram15_run0_eq

def box26070_14_gram15 : Tree 12 := .close 1 0xa031
private theorem box26070_14_gram15_checked : box26070_14_gram15.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box26070_14_gram15_run (by decide +kernel)

private def box26070_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram14_right.bind (run row26070Orientation.signs 31 0xb296b975b781b2818271b72192a0a2908290218075a9a29792b6b296b9a581938093978398738073b781b28182719270a940713098a387a390a370a3a073))).map Grid.toRows)
private def box26070_14_gram16_run0 : Option (Grid 12) := box26070_14_gram16_run0Rows.map Grid.ofRows
private theorem box26070_14_gram16_run0_eq : (box26070_14_gram14_right.bind (run row26070Orientation.signs 31 0xb296b975b781b2818271b72192a0a2908290218075a9a29792b6b296b9a581938093978398738073b781b28182719270a940713098a387a390a370a3a073)) = box26070_14_gram16_run0 := by decide +kernel

private theorem box26070_14_gram16_run : box26070_14_gram14_right.bind (run row26070Orientation.signs 31 0xb296b975b781b2818271b72192a0a2908290218075a9a29792b6b296b9a581938093978398738073b781b28182719270a940713098a387a390a370a3a073) = box26070_14_gram16_run0 :=
  box26070_14_gram16_run0_eq

def box26070_14_gram16 : Tree 12 := .close 31 0xb296b975b781b2818271b72192a0a2908290218075a9a29792b6b296b9a581938093978398738073b781b28182719270a940713098a387a390a370a3a073
private theorem box26070_14_gram16_checked : box26070_14_gram16.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box26070_14_gram16_run (by decide +kernel)

def box26070_14_gram14 : Tree 12 := .split 13 0xba81819397839840405195412130321054a150a1327121303210 3 10 (-101963678148565) box26070_14_gram15 box26070_14_gram16
private theorem box26070_14_gram14_checked : box26070_14_gram14.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box26070_14_gram14_run box26070_14_gram14_left_eq box26070_14_gram14_right_eq box26070_14_gram15_checked box26070_14_gram16_checked

private def box26070_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram13_right.bind (run row26070Orientation.signs 1 0xa031))).map Grid.toRows)
private def box26070_14_gram17_run0 : Option (Grid 12) := box26070_14_gram17_run0Rows.map Grid.ofRows
private theorem box26070_14_gram17_run0_eq : (box26070_14_gram13_right.bind (run row26070Orientation.signs 1 0xa031)) = box26070_14_gram17_run0 := by decide +kernel

private theorem box26070_14_gram17_run : box26070_14_gram13_right.bind (run row26070Orientation.signs 1 0xa031) = box26070_14_gram17_run0 :=
  box26070_14_gram17_run0_eq

def box26070_14_gram17 : Tree 12 := .close 1 0xa031
private theorem box26070_14_gram17_checked : box26070_14_gram17.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box26070_14_gram17_run (by decide +kernel)

def box26070_14_gram13 : Tree 12 := .split 20 0x50a93271a94021303210327121303210327195412130807354a13271713087a395a390a370a3a073 1 10 (115940960782329) box26070_14_gram14 box26070_14_gram17
private theorem box26070_14_gram13_checked : box26070_14_gram13.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box26070_14_gram13_run box26070_14_gram13_left_eq box26070_14_gram13_right_eq box26070_14_gram14_checked box26070_14_gram17_checked

def box26070_14_gram11 : Tree 12 := .split 2 0x91a3a093 3 10 (-114280967651416) box26070_14_gram12 box26070_14_gram13
private theorem box26070_14_gram11_checked : box26070_14_gram11.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box26070_14_gram11_run box26070_14_gram11_left_eq box26070_14_gram11_right_eq box26070_14_gram12_checked box26070_14_gram13_checked

private def box26070_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram10_right.bind (run row26070Orientation.signs 6 0x827121808271218082a787a3))).map Grid.toRows)
private def box26070_14_gram18_run0 : Option (Grid 12) := box26070_14_gram18_run0Rows.map Grid.ofRows
private theorem box26070_14_gram18_run0_eq : (box26070_14_gram10_right.bind (run row26070Orientation.signs 6 0x827121808271218082a787a3)) = box26070_14_gram18_run0 := by decide +kernel

private theorem box26070_14_gram18_run : box26070_14_gram10_right.bind (run row26070Orientation.signs 6 0x827121808271218082a787a3) = box26070_14_gram18_run0 :=
  box26070_14_gram18_run0_eq

private def box26070_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram18_run0 0 0 1 10 (134493931211033) false).map Grid.toRows)
private def box26070_14_gram18_left : Option (Grid 12) := box26070_14_gram18_leftRows.map Grid.ofRows
private theorem box26070_14_gram18_left_eq : splitChild? row26070Orientation.signs box26070_14_gram18_run0 0 0 1 10 (134493931211033) false = box26070_14_gram18_left := by decide +kernel

private def box26070_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram18_run0 0 0 1 10 (134493931211033) true).map Grid.toRows)
private def box26070_14_gram18_right : Option (Grid 12) := box26070_14_gram18_rightRows.map Grid.ofRows
private theorem box26070_14_gram18_right_eq : splitChild? row26070Orientation.signs box26070_14_gram18_run0 0 0 1 10 (134493931211033) true = box26070_14_gram18_right := by decide +kernel

private theorem box26070_14_gram19_run : box26070_14_gram18_left.bind (run row26070Orientation.signs 0 0x0) = box26070_14_gram18_left :=
  run_from_zero row26070Orientation.signs 0 box26070_14_gram18_left

private def box26070_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram18_left 0 0 3 10 (-59761380299658) false).map Grid.toRows)
private def box26070_14_gram19_left : Option (Grid 12) := box26070_14_gram19_leftRows.map Grid.ofRows
private theorem box26070_14_gram19_left_eq : splitChild? row26070Orientation.signs box26070_14_gram18_left 0 0 3 10 (-59761380299658) false = box26070_14_gram19_left := by decide +kernel

private def box26070_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram18_left 0 0 3 10 (-59761380299658) true).map Grid.toRows)
private def box26070_14_gram19_right : Option (Grid 12) := box26070_14_gram19_rightRows.map Grid.ofRows
private theorem box26070_14_gram19_right_eq : splitChild? row26070Orientation.signs box26070_14_gram18_left 0 0 3 10 (-59761380299658) true = box26070_14_gram19_right := by decide +kernel

private def box26070_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram19_left.bind (run row26070Orientation.signs 13 0x82712180321091738271218081937093978398a387a395a3a093))).map Grid.toRows)
private def box26070_14_gram20_run0 : Option (Grid 12) := box26070_14_gram20_run0Rows.map Grid.ofRows
private theorem box26070_14_gram20_run0_eq : (box26070_14_gram19_left.bind (run row26070Orientation.signs 13 0x82712180321091738271218081937093978398a387a395a3a093)) = box26070_14_gram20_run0 := by decide +kernel

private theorem box26070_14_gram20_run : box26070_14_gram19_left.bind (run row26070Orientation.signs 13 0x82712180321091738271218081937093978398a387a395a3a093) = box26070_14_gram20_run0 :=
  box26070_14_gram20_run0_eq

private def box26070_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram20_run0 0 0 1 10 (117057671334794) false).map Grid.toRows)
private def box26070_14_gram20_left : Option (Grid 12) := box26070_14_gram20_leftRows.map Grid.ofRows
private theorem box26070_14_gram20_left_eq : splitChild? row26070Orientation.signs box26070_14_gram20_run0 0 0 1 10 (117057671334794) false = box26070_14_gram20_left := by decide +kernel

private def box26070_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram20_run0 0 0 1 10 (117057671334794) true).map Grid.toRows)
private def box26070_14_gram20_right : Option (Grid 12) := box26070_14_gram20_rightRows.map Grid.ofRows
private theorem box26070_14_gram20_right_eq : splitChild? row26070Orientation.signs box26070_14_gram20_run0 0 0 1 10 (117057671334794) true = box26070_14_gram20_right := by decide +kernel

private def box26070_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram20_left.bind (run row26070Orientation.signs 3 0x5097954154a1))).map Grid.toRows)
private def box26070_14_gram21_run0 : Option (Grid 12) := box26070_14_gram21_run0Rows.map Grid.ofRows
private theorem box26070_14_gram21_run0_eq : (box26070_14_gram20_left.bind (run row26070Orientation.signs 3 0x5097954154a1)) = box26070_14_gram21_run0 := by decide +kernel

private theorem box26070_14_gram21_run : box26070_14_gram20_left.bind (run row26070Orientation.signs 3 0x5097954154a1) = box26070_14_gram21_run0 :=
  box26070_14_gram21_run0_eq

private def box26070_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram21_run0 0 0 3 10 (-74703884472686) false).map Grid.toRows)
private def box26070_14_gram21_left : Option (Grid 12) := box26070_14_gram21_leftRows.map Grid.ofRows
private theorem box26070_14_gram21_left_eq : splitChild? row26070Orientation.signs box26070_14_gram21_run0 0 0 3 10 (-74703884472686) false = box26070_14_gram21_left := by decide +kernel

private def box26070_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram21_run0 0 0 3 10 (-74703884472686) true).map Grid.toRows)
private def box26070_14_gram21_right : Option (Grid 12) := box26070_14_gram21_rightRows.map Grid.ofRows
private theorem box26070_14_gram21_right_eq : splitChild? row26070Orientation.signs box26070_14_gram21_run0 0 0 3 10 (-74703884472686) true = box26070_14_gram21_right := by decide +kernel

private def box26070_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram21_left.bind (run row26070Orientation.signs 19 0xb281a281827195412180a9409173827140518193978350a198a387a395a390a370a3a093a073))).map Grid.toRows)
private def box26070_14_gram22_run0 : Option (Grid 12) := box26070_14_gram22_run0Rows.map Grid.ofRows
private theorem box26070_14_gram22_run0_eq : (box26070_14_gram21_left.bind (run row26070Orientation.signs 19 0xb281a281827195412180a9409173827140518193978350a198a387a395a390a370a3a093a073)) = box26070_14_gram22_run0 := by decide +kernel

private theorem box26070_14_gram22_run : box26070_14_gram21_left.bind (run row26070Orientation.signs 19 0xb281a281827195412180a9409173827140518193978350a198a387a395a390a370a3a093a073) = box26070_14_gram22_run0 :=
  box26070_14_gram22_run0_eq

private def box26070_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram22_run0 0 0 1 10 (108339541396675) false).map Grid.toRows)
private def box26070_14_gram22_left : Option (Grid 12) := box26070_14_gram22_leftRows.map Grid.ofRows
private theorem box26070_14_gram22_left_eq : splitChild? row26070Orientation.signs box26070_14_gram22_run0 0 0 1 10 (108339541396675) false = box26070_14_gram22_left := by decide +kernel

private def box26070_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_14_gram22_run0 0 0 1 10 (108339541396675) true).map Grid.toRows)
private def box26070_14_gram22_right : Option (Grid 12) := box26070_14_gram22_rightRows.map Grid.ofRows
private theorem box26070_14_gram22_right_eq : splitChild? row26070Orientation.signs box26070_14_gram22_run0 0 0 1 10 (108339541396675) true = box26070_14_gram22_right := by decide +kernel

private def box26070_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram22_left.bind (run row26070Orientation.signs 25 0x21b8b296b1a5b97582719541ba21b72192a0a2902180713075a9b7a892b6b296b9a580a370a354a192a1ba81a971a271a031))).map Grid.toRows)
private def box26070_14_gram23_run0 : Option (Grid 12) := box26070_14_gram23_run0Rows.map Grid.ofRows
private theorem box26070_14_gram23_run0_eq : (box26070_14_gram22_left.bind (run row26070Orientation.signs 25 0x21b8b296b1a5b97582719541ba21b72192a0a2902180713075a9b7a892b6b296b9a580a370a354a192a1ba81a971a271a031)) = box26070_14_gram23_run0 := by decide +kernel

private theorem box26070_14_gram23_run : box26070_14_gram22_left.bind (run row26070Orientation.signs 25 0x21b8b296b1a5b97582719541ba21b72192a0a2902180713075a9b7a892b6b296b9a580a370a354a192a1ba81a971a271a031) = box26070_14_gram23_run0 :=
  box26070_14_gram23_run0_eq

def box26070_14_gram23 : Tree 12 := .close 25 0x21b8b296b1a5b97582719541ba21b72192a0a2902180713075a9b7a892b6b296b9a580a370a354a192a1ba81a971a271a031
private theorem box26070_14_gram23_checked : box26070_14_gram23.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box26070_14_gram23_run (by decide +kernel)

private def box26070_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram22_right.bind (run row26070Orientation.signs 10 0x709292b6b9a5ba81b2819541b1a591a454a1ba81))).map Grid.toRows)
private def box26070_14_gram24_run0 : Option (Grid 12) := box26070_14_gram24_run0Rows.map Grid.ofRows
private theorem box26070_14_gram24_run0_eq : (box26070_14_gram22_right.bind (run row26070Orientation.signs 10 0x709292b6b9a5ba81b2819541b1a591a454a1ba81)) = box26070_14_gram24_run0 := by decide +kernel

private theorem box26070_14_gram24_run : box26070_14_gram22_right.bind (run row26070Orientation.signs 10 0x709292b6b9a5ba81b2819541b1a591a454a1ba81) = box26070_14_gram24_run0 :=
  box26070_14_gram24_run0_eq

def box26070_14_gram24 : Tree 12 := .close 10 0x709292b6b9a5ba81b2819541b1a591a454a1ba81
private theorem box26070_14_gram24_checked : box26070_14_gram24.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box26070_14_gram24_run (by decide +kernel)

def box26070_14_gram22 : Tree 12 := .split 19 0xb281a281827195412180a9409173827140518193978350a198a387a395a390a370a3a093a073 1 10 (108339541396675) box26070_14_gram23 box26070_14_gram24
private theorem box26070_14_gram22_checked : box26070_14_gram22.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box26070_14_gram22_run box26070_14_gram22_left_eq box26070_14_gram22_right_eq box26070_14_gram23_checked box26070_14_gram24_checked

private def box26070_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram21_right.bind (run row26070Orientation.signs 30 0x21b8b296b1a5b97595a375a381a3978353a1ba81827192802180a940a13081307130b7a870a882a7a38798a387a390a380a3a083a27332714051a031))).map Grid.toRows)
private def box26070_14_gram25_run0 : Option (Grid 12) := box26070_14_gram25_run0Rows.map Grid.ofRows
private theorem box26070_14_gram25_run0_eq : (box26070_14_gram21_right.bind (run row26070Orientation.signs 30 0x21b8b296b1a5b97595a375a381a3978353a1ba81827192802180a940a13081307130b7a870a882a7a38798a387a390a380a3a083a27332714051a031)) = box26070_14_gram25_run0 := by decide +kernel

private theorem box26070_14_gram25_run : box26070_14_gram21_right.bind (run row26070Orientation.signs 30 0x21b8b296b1a5b97595a375a381a3978353a1ba81827192802180a940a13081307130b7a870a882a7a38798a387a390a380a3a083a27332714051a031) = box26070_14_gram25_run0 :=
  box26070_14_gram25_run0_eq

def box26070_14_gram25 : Tree 12 := .close 30 0x21b8b296b1a5b97595a375a381a3978353a1ba81827192802180a940a13081307130b7a870a882a7a38798a387a390a380a3a083a27332714051a031
private theorem box26070_14_gram25_checked : box26070_14_gram25.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box26070_14_gram25_run (by decide +kernel)

def box26070_14_gram21 : Tree 12 := .split 3 0x5097954154a1 3 10 (-74703884472686) box26070_14_gram22 box26070_14_gram25
private theorem box26070_14_gram21_checked : box26070_14_gram21.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box26070_14_gram21_run box26070_14_gram21_left_eq box26070_14_gram21_right_eq box26070_14_gram22_checked box26070_14_gram25_checked

private def box26070_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram20_right.bind (run row26070Orientation.signs 32 0x21b7219792b6b296b1a5b975978392837192b962ba81b781b281827198419821b72182902180984092b6b2968193b281b971927140519541b7a85097b1a595a491a454a1ba81a941))).map Grid.toRows)
private def box26070_14_gram26_run0 : Option (Grid 12) := box26070_14_gram26_run0Rows.map Grid.ofRows
private theorem box26070_14_gram26_run0_eq : (box26070_14_gram20_right.bind (run row26070Orientation.signs 32 0x21b7219792b6b296b1a5b975978392837192b962ba81b781b281827198419821b72182902180984092b6b2968193b281b971927140519541b7a85097b1a595a491a454a1ba81a941)) = box26070_14_gram26_run0 := by decide +kernel

private def box26070_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram26_run0.bind (run row26070Orientation.signs 4 0x21b7219792b6b296))).map Grid.toRows)
private def box26070_14_gram26_run32 : Option (Grid 12) := box26070_14_gram26_run32Rows.map Grid.ofRows
private theorem box26070_14_gram26_run32_eq : (box26070_14_gram26_run0.bind (run row26070Orientation.signs 4 0x21b7219792b6b296)) = box26070_14_gram26_run32 := by decide +kernel

private theorem box26070_14_gram26_run : box26070_14_gram20_right.bind (run row26070Orientation.signs 36 0x21b7219792b6b296b1a5b975978392837192b962ba81b781b281827198419821b72182902180984092b6b2968193b281b971927140519541b7a85097b1a595a491a454a1ba81a941) = box26070_14_gram26_run32 :=
  run_from_eq row26070Orientation.signs 32 4 0x21b7219792b6b296b1a5b975978392837192b962ba81b781b281827198419821b72182902180984092b6b2968193b281b971927140519541b7a85097b1a595a491a454a1ba81a941 box26070_14_gram26_run0_eq (box26070_14_gram26_run32_eq)

def box26070_14_gram26 : Tree 12 := .close 36 0x21b7219792b6b296b1a5b975978392837192b962ba81b781b281827198419821b72182902180984092b6b2968193b281b971927140519541b7a85097b1a595a491a454a1ba81a941
private theorem box26070_14_gram26_checked : box26070_14_gram26.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box26070_14_gram26_run (by decide +kernel)

def box26070_14_gram20 : Tree 12 := .split 13 0x82712180321091738271218081937093978398a387a395a3a093 1 10 (117057671334794) box26070_14_gram21 box26070_14_gram26
private theorem box26070_14_gram20_checked : box26070_14_gram20.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box26070_14_gram20_run box26070_14_gram20_left_eq box26070_14_gram20_right_eq box26070_14_gram21_checked box26070_14_gram26_checked

private def box26070_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram19_right.bind (run row26070Orientation.signs 1 0xa873))).map Grid.toRows)
private def box26070_14_gram27_run0 : Option (Grid 12) := box26070_14_gram27_run0Rows.map Grid.ofRows
private theorem box26070_14_gram27_run0_eq : (box26070_14_gram19_right.bind (run row26070Orientation.signs 1 0xa873)) = box26070_14_gram27_run0 := by decide +kernel

private theorem box26070_14_gram27_run : box26070_14_gram19_right.bind (run row26070Orientation.signs 1 0xa873) = box26070_14_gram27_run0 :=
  box26070_14_gram27_run0_eq

def box26070_14_gram27 : Tree 12 := .close 1 0xa873
private theorem box26070_14_gram27_checked : box26070_14_gram27.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box26070_14_gram27_run (by decide +kernel)

def box26070_14_gram19 : Tree 12 := .split 0 0x0 3 10 (-59761380299658) box26070_14_gram20 box26070_14_gram27
private theorem box26070_14_gram19_checked : box26070_14_gram19.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box26070_14_gram19_run box26070_14_gram19_left_eq box26070_14_gram19_right_eq box26070_14_gram20_checked box26070_14_gram27_checked

private def box26070_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_14_gram18_right.bind (run row26070Orientation.signs 14 0xb296b281b971927182712180b7a871a882a7b1a591a487a1ba81a271))).map Grid.toRows)
private def box26070_14_gram28_run0 : Option (Grid 12) := box26070_14_gram28_run0Rows.map Grid.ofRows
private theorem box26070_14_gram28_run0_eq : (box26070_14_gram18_right.bind (run row26070Orientation.signs 14 0xb296b281b971927182712180b7a871a882a7b1a591a487a1ba81a271)) = box26070_14_gram28_run0 := by decide +kernel

private theorem box26070_14_gram28_run : box26070_14_gram18_right.bind (run row26070Orientation.signs 14 0xb296b281b971927182712180b7a871a882a7b1a591a487a1ba81a271) = box26070_14_gram28_run0 :=
  box26070_14_gram28_run0_eq

def box26070_14_gram28 : Tree 12 := .close 14 0xb296b281b971927182712180b7a871a882a7b1a591a487a1ba81a271
private theorem box26070_14_gram28_checked : box26070_14_gram28.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box26070_14_gram28_run (by decide +kernel)

def box26070_14_gram18 : Tree 12 := .split 6 0x827121808271218082a787a3 1 10 (134493931211033) box26070_14_gram19 box26070_14_gram28
private theorem box26070_14_gram18_checked : box26070_14_gram18.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box26070_14_gram18_run box26070_14_gram18_left_eq box26070_14_gram18_right_eq box26070_14_gram19_checked box26070_14_gram28_checked

def box26070_14_gram10 : Tree 12 := .split 3 0x2130b1a5ba81 3 10 (-89646388645713) box26070_14_gram11 box26070_14_gram18
private theorem box26070_14_gram10_checked : box26070_14_gram10.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box26070_14_gram10_run box26070_14_gram10_left_eq box26070_14_gram10_right_eq box26070_14_gram11_checked box26070_14_gram18_checked

def box26070_14_gram0 : Tree 12 := .split 6 0xa1949173a974819397839840 1 10 (99621411458556) box26070_14_gram1 box26070_14_gram10
private theorem box26070_14_gram0_checked : box26070_14_gram0.checkToFrom row26070Orientation.signs (fun _ => false) box26070_14_start = true :=
  Tree.checkToFrom_split_eq box26070_14_gram0_run box26070_14_gram0_left_eq box26070_14_gram0_right_eq box26070_14_gram1_checked box26070_14_gram10_checked

def box26070_14 : CoherenceTree 12 := .box box26070_14_gram0

theorem box26070_14_checked : box26070_14.withAngles row26070Pattern row26070Orientation.signs row26070Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26070Pattern) (s := row26070Orientation.signs) (cuts := row26070Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box26070_14_gram0)
    box26070_14_start_eq box26070_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
