module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_20_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram152_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_20_gram192_run0 : Option (Grid 12) := box30328_20_gram192_run0Rows.map Grid.ofRows
private theorem box30328_20_gram192_run0_eq : (box30328_20_gram152_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_20_gram192_run0 := by decide +kernel

private theorem box30328_20_gram192_run : box30328_20_gram152_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_20_gram192_run0 :=
  box30328_20_gram192_run0_eq

private def box30328_20_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram192_run0 0 0 0 7 (93128684350646) false).map Grid.toRows)
private def box30328_20_gram192_left : Option (Grid 12) := box30328_20_gram192_leftRows.map Grid.ofRows
private theorem box30328_20_gram192_left_eq : splitChild? row30328Orientation.signs box30328_20_gram192_run0 0 0 0 7 (93128684350646) false = box30328_20_gram192_left := by decide +kernel

private def box30328_20_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram192_run0 0 0 0 7 (93128684350646) true).map Grid.toRows)
private def box30328_20_gram192_right : Option (Grid 12) := box30328_20_gram192_rightRows.map Grid.ofRows
private theorem box30328_20_gram192_right_eq : splitChild? row30328Orientation.signs box30328_20_gram192_run0 0 0 0 7 (93128684350646) true = box30328_20_gram192_right := by decide +kernel

private theorem box30328_20_gram193_run : box30328_20_gram192_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram192_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram192_left

private def box30328_20_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram192_left 0 0 5 7 (-186531036850064) false).map Grid.toRows)
private def box30328_20_gram193_left : Option (Grid 12) := box30328_20_gram193_leftRows.map Grid.ofRows
private theorem box30328_20_gram193_left_eq : splitChild? row30328Orientation.signs box30328_20_gram192_left 0 0 5 7 (-186531036850064) false = box30328_20_gram193_left := by decide +kernel

private def box30328_20_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram192_left 0 0 5 7 (-186531036850064) true).map Grid.toRows)
private def box30328_20_gram193_right : Option (Grid 12) := box30328_20_gram193_rightRows.map Grid.ofRows
private theorem box30328_20_gram193_right_eq : splitChild? row30328Orientation.signs box30328_20_gram192_left 0 0 5 7 (-186531036850064) true = box30328_20_gram193_right := by decide +kernel

private def box30328_20_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram193_left.bind (run row30328Orientation.signs 15 0x6372327072b571a5a1b0b2a072a0a0b5b0a5b052a051a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram194_run0 : Option (Grid 12) := box30328_20_gram194_run0Rows.map Grid.ofRows
private theorem box30328_20_gram194_run0_eq : (box30328_20_gram193_left.bind (run row30328Orientation.signs 15 0x6372327072b571a5a1b0b2a072a0a0b5b0a5b052a051a8b5a1b5b2a5ba75)) = box30328_20_gram194_run0 := by decide +kernel

private theorem box30328_20_gram194_run : box30328_20_gram193_left.bind (run row30328Orientation.signs 15 0x6372327072b571a5a1b0b2a072a0a0b5b0a5b052a051a8b5a1b5b2a5ba75) = box30328_20_gram194_run0 :=
  box30328_20_gram194_run0_eq

private def box30328_20_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram194_run0 0 0 0 5 (150397822255976) false).map Grid.toRows)
private def box30328_20_gram194_left : Option (Grid 12) := box30328_20_gram194_leftRows.map Grid.ofRows
private theorem box30328_20_gram194_left_eq : splitChild? row30328Orientation.signs box30328_20_gram194_run0 0 0 0 5 (150397822255976) false = box30328_20_gram194_left := by decide +kernel

private def box30328_20_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram194_run0 0 0 0 5 (150397822255976) true).map Grid.toRows)
private def box30328_20_gram194_right : Option (Grid 12) := box30328_20_gram194_rightRows.map Grid.ofRows
private theorem box30328_20_gram194_right_eq : splitChild? row30328Orientation.signs box30328_20_gram194_run0 0 0 0 5 (150397822255976) true = box30328_20_gram194_right := by decide +kernel

private def box30328_20_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram194_left.bind (run row30328Orientation.signs 11 0x31b7a672607271b0b3a0a370a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_20_gram195_run0 : Option (Grid 12) := box30328_20_gram195_run0Rows.map Grid.ofRows
private theorem box30328_20_gram195_run0_eq : (box30328_20_gram194_left.bind (run row30328Orientation.signs 11 0x31b7a672607271b0b3a0a370a0b5b0a5b052a0512150)) = box30328_20_gram195_run0 := by decide +kernel

private theorem box30328_20_gram195_run : box30328_20_gram194_left.bind (run row30328Orientation.signs 11 0x31b7a672607271b0b3a0a370a0b5b0a5b052a0512150) = box30328_20_gram195_run0 :=
  box30328_20_gram195_run0_eq

private def box30328_20_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram195_run0 0 0 0 7 (81674856769580) false).map Grid.toRows)
private def box30328_20_gram195_left : Option (Grid 12) := box30328_20_gram195_leftRows.map Grid.ofRows
private theorem box30328_20_gram195_left_eq : splitChild? row30328Orientation.signs box30328_20_gram195_run0 0 0 0 7 (81674856769580) false = box30328_20_gram195_left := by decide +kernel

private def box30328_20_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram195_run0 0 0 0 7 (81674856769580) true).map Grid.toRows)
private def box30328_20_gram195_right : Option (Grid 12) := box30328_20_gram195_rightRows.map Grid.ofRows
private theorem box30328_20_gram195_right_eq : splitChild? row30328Orientation.signs box30328_20_gram195_run0 0 0 0 7 (81674856769580) true = box30328_20_gram195_right := by decide +kernel

private def box30328_20_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram195_left.bind (run row30328Orientation.signs 32 0x61a991849872917261728732813297a072a082b68653825390a2813063b882b680b692a68653a253a3725310321086baa853a6b065b0a37063703170ba5053b7a8b5a0b5b0a5607271b065a0b2a072a0ba70a670b370))).map Grid.toRows)
private def box30328_20_gram196_run0 : Option (Grid 12) := box30328_20_gram196_run0Rows.map Grid.ofRows
private theorem box30328_20_gram196_run0_eq : (box30328_20_gram195_left.bind (run row30328Orientation.signs 32 0x61a991849872917261728732813297a072a082b68653825390a2813063b882b680b692a68653a253a3725310321086baa853a6b065b0a37063703170ba5053b7a8b5a0b5b0a5607271b065a0b2a072a0ba70a670b370)) = box30328_20_gram196_run0 := by decide +kernel

private def box30328_20_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram196_run0.bind (run row30328Orientation.signs 11 0x61a991849872917261728732813297a072a082b68653))).map Grid.toRows)
private def box30328_20_gram196_run32 : Option (Grid 12) := box30328_20_gram196_run32Rows.map Grid.ofRows
private theorem box30328_20_gram196_run32_eq : (box30328_20_gram196_run0.bind (run row30328Orientation.signs 11 0x61a991849872917261728732813297a072a082b68653)) = box30328_20_gram196_run32 := by decide +kernel

private theorem box30328_20_gram196_run : box30328_20_gram195_left.bind (run row30328Orientation.signs 43 0x61a991849872917261728732813297a072a082b68653825390a2813063b882b680b692a68653a253a3725310321086baa853a6b065b0a37063703170ba5053b7a8b5a0b5b0a5607271b065a0b2a072a0ba70a670b370) = box30328_20_gram196_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x61a991849872917261728732813297a072a082b68653825390a2813063b882b680b692a68653a253a3725310321086baa853a6b065b0a37063703170ba5053b7a8b5a0b5b0a5607271b065a0b2a072a0ba70a670b370 box30328_20_gram196_run0_eq (box30328_20_gram196_run32_eq)

def box30328_20_gram196 : Tree 12 := .close 43 0x61a991849872917261728732813297a072a082b68653825390a2813063b882b680b692a68653a253a3725310321086baa853a6b065b0a37063703170ba5053b7a8b5a0b5b0a5607271b065a0b2a072a0ba70a670b370
private theorem box30328_20_gram196_checked : box30328_20_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram195_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram196_run (by decide +kernel)

private def box30328_20_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram195_right.bind (run row30328Orientation.signs 10 0x8273a8538753a37231505310321053b7b3703170))).map Grid.toRows)
private def box30328_20_gram197_run0 : Option (Grid 12) := box30328_20_gram197_run0Rows.map Grid.ofRows
private theorem box30328_20_gram197_run0_eq : (box30328_20_gram195_right.bind (run row30328Orientation.signs 10 0x8273a8538753a37231505310321053b7b3703170)) = box30328_20_gram197_run0 := by decide +kernel

private theorem box30328_20_gram197_run : box30328_20_gram195_right.bind (run row30328Orientation.signs 10 0x8273a8538753a37231505310321053b7b3703170) = box30328_20_gram197_run0 :=
  box30328_20_gram197_run0_eq

private def box30328_20_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram197_run0 0 0 5 7 (-197098998505686) false).map Grid.toRows)
private def box30328_20_gram197_left : Option (Grid 12) := box30328_20_gram197_leftRows.map Grid.ofRows
private theorem box30328_20_gram197_left_eq : splitChild? row30328Orientation.signs box30328_20_gram197_run0 0 0 5 7 (-197098998505686) false = box30328_20_gram197_left := by decide +kernel

private def box30328_20_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram197_run0 0 0 5 7 (-197098998505686) true).map Grid.toRows)
private def box30328_20_gram197_right : Option (Grid 12) := box30328_20_gram197_rightRows.map Grid.ofRows
private theorem box30328_20_gram197_right_eq : splitChild? row30328Orientation.signs box30328_20_gram197_run0 0 0 5 7 (-197098998505686) true = box30328_20_gram197_right := by decide +kernel

private def box30328_20_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram197_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram198_run0 : Option (Grid 12) := box30328_20_gram198_run0Rows.map Grid.ofRows
private theorem box30328_20_gram198_run0_eq : (box30328_20_gram197_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram198_run0 := by decide +kernel

private theorem box30328_20_gram198_run : box30328_20_gram197_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram198_run0 :=
  box30328_20_gram198_run0_eq

def box30328_20_gram198 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram198_checked : box30328_20_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram197_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram198_run (by decide +kernel)

private def box30328_20_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram197_right.bind (run row30328Orientation.signs 32 0x807676b5608565837083807386535382637287628052605287328532653272a0321063b882b665838653a2538253637265b072a031505310321063b853b7a253a372607286a065a072a0b370317072b5a0b571a5b0a5ba7580738753))).map Grid.toRows)
private def box30328_20_gram199_run0 : Option (Grid 12) := box30328_20_gram199_run0Rows.map Grid.ofRows
private theorem box30328_20_gram199_run0_eq : (box30328_20_gram197_right.bind (run row30328Orientation.signs 32 0x807676b5608565837083807386535382637287628052605287328532653272a0321063b882b665838653a2538253637265b072a031505310321063b853b7a253a372607286a065a072a0b370317072b5a0b571a5b0a5ba7580738753)) = box30328_20_gram199_run0 := by decide +kernel

private def box30328_20_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram199_run0.bind (run row30328Orientation.signs 14 0x807676b5608565837083807386535382637287628052605287328532))).map Grid.toRows)
private def box30328_20_gram199_run32 : Option (Grid 12) := box30328_20_gram199_run32Rows.map Grid.ofRows
private theorem box30328_20_gram199_run32_eq : (box30328_20_gram199_run0.bind (run row30328Orientation.signs 14 0x807676b5608565837083807386535382637287628052605287328532)) = box30328_20_gram199_run32 := by decide +kernel

private theorem box30328_20_gram199_run : box30328_20_gram197_right.bind (run row30328Orientation.signs 46 0x807676b5608565837083807386535382637287628052605287328532653272a0321063b882b665838653a2538253637265b072a031505310321063b853b7a253a372607286a065a072a0b370317072b5a0b571a5b0a5ba7580738753) = box30328_20_gram199_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x807676b5608565837083807386535382637287628052605287328532653272a0321063b882b665838653a2538253637265b072a031505310321063b853b7a253a372607286a065a072a0b370317072b5a0b571a5b0a5ba7580738753 box30328_20_gram199_run0_eq (box30328_20_gram199_run32_eq)

def box30328_20_gram199 : Tree 12 := .close 46 0x807676b5608565837083807386535382637287628052605287328532653272a0321063b882b665838653a2538253637265b072a031505310321063b853b7a253a372607286a065a072a0b370317072b5a0b571a5b0a5ba7580738753
private theorem box30328_20_gram199_checked : box30328_20_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram197_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram199_run (by decide +kernel)

def box30328_20_gram197 : Tree 12 := .split 10 0x8273a8538753a37231505310321053b7b3703170 5 7 (-197098998505686) box30328_20_gram198 box30328_20_gram199
private theorem box30328_20_gram197_checked : box30328_20_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram195_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram197_run box30328_20_gram197_left_eq box30328_20_gram197_right_eq box30328_20_gram198_checked box30328_20_gram199_checked

def box30328_20_gram195 : Tree 12 := .split 11 0x31b7a672607271b0b3a0a370a0b5b0a5b052a0512150 0 7 (81674856769580) box30328_20_gram196 box30328_20_gram197
private theorem box30328_20_gram195_checked : box30328_20_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram194_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram195_run box30328_20_gram195_left_eq box30328_20_gram195_right_eq box30328_20_gram196_checked box30328_20_gram197_checked

private def box30328_20_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram194_right.bind (run row30328Orientation.signs 13 0xb0a5b052a051a1b0b3a0b2a0a370a0b5b0a5b052a05140512150))).map Grid.toRows)
private def box30328_20_gram200_run0 : Option (Grid 12) := box30328_20_gram200_run0Rows.map Grid.ofRows
private theorem box30328_20_gram200_run0_eq : (box30328_20_gram194_right.bind (run row30328Orientation.signs 13 0xb0a5b052a051a1b0b3a0b2a0a370a0b5b0a5b052a05140512150)) = box30328_20_gram200_run0 := by decide +kernel

private theorem box30328_20_gram200_run : box30328_20_gram194_right.bind (run row30328Orientation.signs 13 0xb0a5b052a051a1b0b3a0b2a0a370a0b5b0a5b052a05140512150) = box30328_20_gram200_run0 :=
  box30328_20_gram200_run0_eq

private def box30328_20_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram200_run0 0 0 0 7 (81674856769580) false).map Grid.toRows)
private def box30328_20_gram200_left : Option (Grid 12) := box30328_20_gram200_leftRows.map Grid.ofRows
private theorem box30328_20_gram200_left_eq : splitChild? row30328Orientation.signs box30328_20_gram200_run0 0 0 0 7 (81674856769580) false = box30328_20_gram200_left := by decide +kernel

private def box30328_20_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram200_run0 0 0 0 7 (81674856769580) true).map Grid.toRows)
private def box30328_20_gram200_right : Option (Grid 12) := box30328_20_gram200_rightRows.map Grid.ofRows
private theorem box30328_20_gram200_right_eq : splitChild? row30328Orientation.signs box30328_20_gram200_run0 0 0 0 7 (81674856769580) true = box30328_20_gram200_right := by decide +kernel

private def box30328_20_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram200_left.bind (run row30328Orientation.signs 32 0xa461a64164316321a1b0a48043803180a870a8508150873064a961a96385a08591848073a8729872a6728672a17291726172b052805285326532408187b0a6b065b071b0b2a072a0a480ba70a870a8508730813063b882b692a6a0b5b0a58073607387538653a25397a26072b05280526532a051a6b0b2a072a0ba70637063b853b782b692a6a0b5b0a58653a2538253a672a372a1726072b052a6b065b0b2a072a0ba70b37063b853b7a0b5b0a5867382738753a253a3726072b052a051a1b071b0b2a05310321072a0ba70b3706370317053b731b7a0b5b0a565b26072b052a051a1b071b0b2a072a0ba70b370))).map Grid.toRows)
private def box30328_20_gram201_run0 : Option (Grid 12) := box30328_20_gram201_run0Rows.map Grid.ofRows
private theorem box30328_20_gram201_run0_eq : (box30328_20_gram200_left.bind (run row30328Orientation.signs 32 0xa461a64164316321a1b0a48043803180a870a8508150873064a961a96385a08591848073a8729872a6728672a17291726172b052805285326532408187b0a6b065b071b0b2a072a0a480ba70a870a8508730813063b882b692a6a0b5b0a58073607387538653a25397a26072b05280526532a051a6b0b2a072a0ba70637063b853b782b692a6a0b5b0a58653a2538253a672a372a1726072b052a6b065b0b2a072a0ba70b37063b853b7a0b5b0a5867382738753a253a3726072b052a051a1b071b0b2a05310321072a0ba70b3706370317053b731b7a0b5b0a565b26072b052a051a1b071b0b2a072a0ba70b370)) = box30328_20_gram201_run0 := by decide +kernel

private def box30328_20_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram201_run0.bind (run row30328Orientation.signs 32 0xa461a64164316321a1b0a48043803180a870a8508150873064a961a96385a08591848073a8729872a6728672a17291726172b052805285326532408187b0a6b065b071b0b2a072a0a480ba70a870a8508730813063b882b692a6a0b5b0a58073607387538653a25397a26072b05280526532a051a6b0b2a072a0ba70637063b853b782b692a6a0b5b0a58653a2538253a672a372a1726072b052a6b065b0b2a072a0ba70b37063b853b7a0b5b0a5))).map Grid.toRows)
private def box30328_20_gram201_run32 : Option (Grid 12) := box30328_20_gram201_run32Rows.map Grid.ofRows
private theorem box30328_20_gram201_run32_eq : (box30328_20_gram201_run0.bind (run row30328Orientation.signs 32 0xa461a64164316321a1b0a48043803180a870a8508150873064a961a96385a08591848073a8729872a6728672a17291726172b052805285326532408187b0a6b065b071b0b2a072a0a480ba70a870a8508730813063b882b692a6a0b5b0a58073607387538653a25397a26072b05280526532a051a6b0b2a072a0ba70637063b853b782b692a6a0b5b0a58653a2538253a672a372a1726072b052a6b065b0b2a072a0ba70b37063b853b7a0b5b0a5)) = box30328_20_gram201_run32 := by decide +kernel

private def box30328_20_gram201_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram201_run32.bind (run row30328Orientation.signs 32 0xa461a64164316321a1b0a48043803180a870a8508150873064a961a96385a08591848073a8729872a6728672a17291726172b052805285326532408187b0a6b065b071b0b2a072a0a480ba70a870a8508730813063b882b692a6a0b5b0a58073607387538653a25397a26072b052))).map Grid.toRows)
private def box30328_20_gram201_run64 : Option (Grid 12) := box30328_20_gram201_run64Rows.map Grid.ofRows
private theorem box30328_20_gram201_run64_eq : (box30328_20_gram201_run32.bind (run row30328Orientation.signs 32 0xa461a64164316321a1b0a48043803180a870a8508150873064a961a96385a08591848073a8729872a6728672a17291726172b052805285326532408187b0a6b065b071b0b2a072a0a480ba70a870a8508730813063b882b692a6a0b5b0a58073607387538653a25397a26072b052)) = box30328_20_gram201_run64 := by decide +kernel

private def box30328_20_gram201_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram201_run64.bind (run row30328Orientation.signs 23 0xa461a64164316321a1b0a48043803180a870a8508150873064a961a96385a08591848073a8729872a6728672a172))).map Grid.toRows)
private def box30328_20_gram201_run96 : Option (Grid 12) := box30328_20_gram201_run96Rows.map Grid.ofRows
private theorem box30328_20_gram201_run96_eq : (box30328_20_gram201_run64.bind (run row30328Orientation.signs 23 0xa461a64164316321a1b0a48043803180a870a8508150873064a961a96385a08591848073a8729872a6728672a172)) = box30328_20_gram201_run96 := by decide +kernel

private theorem box30328_20_gram201_run : box30328_20_gram200_left.bind (run row30328Orientation.signs 119 0xa461a64164316321a1b0a48043803180a870a8508150873064a961a96385a08591848073a8729872a6728672a17291726172b052805285326532408187b0a6b065b071b0b2a072a0a480ba70a870a8508730813063b882b692a6a0b5b0a58073607387538653a25397a26072b05280526532a051a6b0b2a072a0ba70637063b853b782b692a6a0b5b0a58653a2538253a672a372a1726072b052a6b065b0b2a072a0ba70b37063b853b7a0b5b0a5867382738753a253a3726072b052a051a1b071b0b2a05310321072a0ba70b3706370317053b731b7a0b5b0a565b26072b052a051a1b071b0b2a072a0ba70b370) = box30328_20_gram201_run96 :=
  run_from_eq row30328Orientation.signs 32 87 0xa461a64164316321a1b0a48043803180a870a8508150873064a961a96385a08591848073a8729872a6728672a17291726172b052805285326532408187b0a6b065b071b0b2a072a0a480ba70a870a8508730813063b882b692a6a0b5b0a58073607387538653a25397a26072b05280526532a051a6b0b2a072a0ba70637063b853b782b692a6a0b5b0a58653a2538253a672a372a1726072b052a6b065b0b2a072a0ba70b37063b853b7a0b5b0a5867382738753a253a3726072b052a051a1b071b0b2a05310321072a0ba70b3706370317053b731b7a0b5b0a565b26072b052a051a1b071b0b2a072a0ba70b370 box30328_20_gram201_run0_eq (run_from_eq row30328Orientation.signs 32 55 0xa461a64164316321a1b0a48043803180a870a8508150873064a961a96385a08591848073a8729872a6728672a17291726172b052805285326532408187b0a6b065b071b0b2a072a0a480ba70a870a8508730813063b882b692a6a0b5b0a58073607387538653a25397a26072b05280526532a051a6b0b2a072a0ba70637063b853b782b692a6a0b5b0a58653a2538253a672a372a1726072b052a6b065b0b2a072a0ba70b37063b853b7a0b5b0a5 box30328_20_gram201_run32_eq (run_from_eq row30328Orientation.signs 32 23 0xa461a64164316321a1b0a48043803180a870a8508150873064a961a96385a08591848073a8729872a6728672a17291726172b052805285326532408187b0a6b065b071b0b2a072a0a480ba70a870a8508730813063b882b692a6a0b5b0a58073607387538653a25397a26072b052 box30328_20_gram201_run64_eq (box30328_20_gram201_run96_eq)))

def box30328_20_gram201 : Tree 12 := .close 119 0xa461a64164316321a1b0a48043803180a870a8508150873064a961a96385a08591848073a8729872a6728672a17291726172b052805285326532408187b0a6b065b071b0b2a072a0a480ba70a870a8508730813063b882b692a6a0b5b0a58073607387538653a25397a26072b05280526532a051a6b0b2a072a0ba70637063b853b782b692a6a0b5b0a58653a2538253a672a372a1726072b052a6b065b0b2a072a0ba70b37063b853b7a0b5b0a5867382738753a253a3726072b052a051a1b071b0b2a05310321072a0ba70b3706370317053b731b7a0b5b0a565b26072b052a051a1b071b0b2a072a0ba70b370
private theorem box30328_20_gram201_checked : box30328_20_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram200_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram201_run (by decide +kernel)

private def box30328_20_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram200_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram202_run0 : Option (Grid 12) := box30328_20_gram202_run0Rows.map Grid.ofRows
private theorem box30328_20_gram202_run0_eq : (box30328_20_gram200_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram202_run0 := by decide +kernel

private theorem box30328_20_gram202_run : box30328_20_gram200_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram202_run0 :=
  box30328_20_gram202_run0_eq

def box30328_20_gram202 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram202_checked : box30328_20_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram200_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram202_run (by decide +kernel)

def box30328_20_gram200 : Tree 12 := .split 13 0xb0a5b052a051a1b0b3a0b2a0a370a0b5b0a5b052a05140512150 0 7 (81674856769580) box30328_20_gram201 box30328_20_gram202
private theorem box30328_20_gram200_checked : box30328_20_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram194_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram200_run box30328_20_gram200_left_eq box30328_20_gram200_right_eq box30328_20_gram201_checked box30328_20_gram202_checked

def box30328_20_gram194 : Tree 12 := .split 15 0x6372327072b571a5a1b0b2a072a0a0b5b0a5b052a051a8b5a1b5b2a5ba75 0 5 (150397822255976) box30328_20_gram195 box30328_20_gram200
private theorem box30328_20_gram194_checked : box30328_20_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram193_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram194_run box30328_20_gram194_left_eq box30328_20_gram194_right_eq box30328_20_gram195_checked box30328_20_gram200_checked

private def box30328_20_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram193_right.bind (run row30328Orientation.signs 32 0xa8b787535310317031b7b3a0a372a0726072b052a051a1b071b0b2a072a032a0a372a072b052b071a05172a0327072b571a5a172a072b271a051a1b071b072a0712072b571a5b0a5a072b052a051a1b0b2a072a0a0b5b0a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram203_run0 : Option (Grid 12) := box30328_20_gram203_run0Rows.map Grid.ofRows
private theorem box30328_20_gram203_run0_eq : (box30328_20_gram193_right.bind (run row30328Orientation.signs 32 0xa8b787535310317031b7b3a0a372a0726072b052a051a1b071b0b2a072a032a0a372a072b052b071a05172a0327072b571a5a172a072b271a051a1b071b072a0712072b571a5b0a5a072b052a051a1b0b2a072a0a0b5b0a5b052a05172b5a1b5b2a5ba75)) = box30328_20_gram203_run0 := by decide +kernel

private def box30328_20_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram203_run0.bind (run row30328Orientation.signs 18 0xa8b787535310317031b7b3a0a372a0726072b052a051a1b071b0b2a072a032a0a372a072))).map Grid.toRows)
private def box30328_20_gram203_run32 : Option (Grid 12) := box30328_20_gram203_run32Rows.map Grid.ofRows
private theorem box30328_20_gram203_run32_eq : (box30328_20_gram203_run0.bind (run row30328Orientation.signs 18 0xa8b787535310317031b7b3a0a372a0726072b052a051a1b071b0b2a072a032a0a372a072)) = box30328_20_gram203_run32 := by decide +kernel

private theorem box30328_20_gram203_run : box30328_20_gram193_right.bind (run row30328Orientation.signs 50 0xa8b787535310317031b7b3a0a372a0726072b052a051a1b071b0b2a072a032a0a372a072b052b071a05172a0327072b571a5a172a072b271a051a1b071b072a0712072b571a5b0a5a072b052a051a1b0b2a072a0a0b5b0a5b052a05172b5a1b5b2a5ba75) = box30328_20_gram203_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0xa8b787535310317031b7b3a0a372a0726072b052a051a1b071b0b2a072a032a0a372a072b052b071a05172a0327072b571a5a172a072b271a051a1b071b072a0712072b571a5b0a5a072b052a051a1b0b2a072a0a0b5b0a5b052a05172b5a1b5b2a5ba75 box30328_20_gram203_run0_eq (box30328_20_gram203_run32_eq)

private def box30328_20_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram203_run32 0 0 0 5 (150397822255976) false).map Grid.toRows)
private def box30328_20_gram203_left : Option (Grid 12) := box30328_20_gram203_leftRows.map Grid.ofRows
private theorem box30328_20_gram203_left_eq : splitChild? row30328Orientation.signs box30328_20_gram203_run32 0 0 0 5 (150397822255976) false = box30328_20_gram203_left := by decide +kernel

private def box30328_20_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram203_run32 0 0 0 5 (150397822255976) true).map Grid.toRows)
private def box30328_20_gram203_right : Option (Grid 12) := box30328_20_gram203_rightRows.map Grid.ofRows
private theorem box30328_20_gram203_right_eq : splitChild? row30328Orientation.signs box30328_20_gram203_run32 0 0 0 5 (150397822255976) true = box30328_20_gram203_right := by decide +kernel

private def box30328_20_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram203_left.bind (run row30328Orientation.signs 32 0x61a991849872a1729172817261728762873282b68653825397a2637272a063b892a6a253a6b065b086a0531031b782a380a382738073a853a672a3726072b07171b0b3705310321031b7a8b587656572b07165b071b072a0ba70b370b052a05165a02150))).map Grid.toRows)
private def box30328_20_gram204_run0 : Option (Grid 12) := box30328_20_gram204_run0Rows.map Grid.ofRows
private theorem box30328_20_gram204_run0_eq : (box30328_20_gram203_left.bind (run row30328Orientation.signs 32 0x61a991849872a1729172817261728762873282b68653825397a2637272a063b892a6a253a6b065b086a0531031b782a380a382738073a853a672a3726072b07171b0b3705310321031b7a8b587656572b07165b071b072a0ba70b370b052a05165a02150)) = box30328_20_gram204_run0 := by decide +kernel

private def box30328_20_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram204_run0.bind (run row30328Orientation.signs 18 0x61a991849872a1729172817261728762873282b68653825397a2637272a063b892a6a253))).map Grid.toRows)
private def box30328_20_gram204_run32 : Option (Grid 12) := box30328_20_gram204_run32Rows.map Grid.ofRows
private theorem box30328_20_gram204_run32_eq : (box30328_20_gram204_run0.bind (run row30328Orientation.signs 18 0x61a991849872a1729172817261728762873282b68653825397a2637272a063b892a6a253)) = box30328_20_gram204_run32 := by decide +kernel

private theorem box30328_20_gram204_run : box30328_20_gram203_left.bind (run row30328Orientation.signs 50 0x61a991849872a1729172817261728762873282b68653825397a2637272a063b892a6a253a6b065b086a0531031b782a380a382738073a853a672a3726072b07171b0b3705310321031b7a8b587656572b07165b071b072a0ba70b370b052a05165a02150) = box30328_20_gram204_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x61a991849872a1729172817261728762873282b68653825397a2637272a063b892a6a253a6b065b086a0531031b782a380a382738073a853a672a3726072b07171b0b3705310321031b7a8b587656572b07165b071b072a0ba70b370b052a05165a02150 box30328_20_gram204_run0_eq (box30328_20_gram204_run32_eq)

def box30328_20_gram204 : Tree 12 := .close 50 0x61a991849872a1729172817261728762873282b68653825397a2637272a063b892a6a253a6b065b086a0531031b782a380a382738073a853a672a3726072b07171b0b3705310321031b7a8b587656572b07165b071b072a0ba70b370b052a05165a02150
private theorem box30328_20_gram204_checked : box30328_20_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram203_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram204_run (by decide +kernel)

private def box30328_20_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram203_right.bind (run row30328Orientation.signs 32 0x63b8867363b882b6867363b886738073a8538753a372637272a0321053b731b792a6a672a051a6b071b0b370a172a072b052b271b07171b065a072a0b071a051b052b27121505310))).map Grid.toRows)
private def box30328_20_gram205_run0 : Option (Grid 12) := box30328_20_gram205_run0Rows.map Grid.ofRows
private theorem box30328_20_gram205_run0_eq : (box30328_20_gram203_right.bind (run row30328Orientation.signs 32 0x63b8867363b882b6867363b886738073a8538753a372637272a0321053b731b792a6a672a051a6b071b0b370a172a072b052b271b07171b065a072a0b071a051b052b27121505310)) = box30328_20_gram205_run0 := by decide +kernel

private def box30328_20_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram205_run0.bind (run row30328Orientation.signs 4 0x63b8867363b882b6))).map Grid.toRows)
private def box30328_20_gram205_run32 : Option (Grid 12) := box30328_20_gram205_run32Rows.map Grid.ofRows
private theorem box30328_20_gram205_run32_eq : (box30328_20_gram205_run0.bind (run row30328Orientation.signs 4 0x63b8867363b882b6)) = box30328_20_gram205_run32 := by decide +kernel

private theorem box30328_20_gram205_run : box30328_20_gram203_right.bind (run row30328Orientation.signs 36 0x63b8867363b882b6867363b886738073a8538753a372637272a0321053b731b792a6a672a051a6b071b0b370a172a072b052b271b07171b065a072a0b071a051b052b27121505310) = box30328_20_gram205_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x63b8867363b882b6867363b886738073a8538753a372637272a0321053b731b792a6a672a051a6b071b0b370a172a072b052b271b07171b065a072a0b071a051b052b27121505310 box30328_20_gram205_run0_eq (box30328_20_gram205_run32_eq)

private def box30328_20_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram205_run32 0 0 0 7 (81674856769580) false).map Grid.toRows)
private def box30328_20_gram205_left : Option (Grid 12) := box30328_20_gram205_leftRows.map Grid.ofRows
private theorem box30328_20_gram205_left_eq : splitChild? row30328Orientation.signs box30328_20_gram205_run32 0 0 0 7 (81674856769580) false = box30328_20_gram205_left := by decide +kernel

private def box30328_20_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram205_run32 0 0 0 7 (81674856769580) true).map Grid.toRows)
private def box30328_20_gram205_right : Option (Grid 12) := box30328_20_gram205_rightRows.map Grid.ofRows
private theorem box30328_20_gram205_right_eq : splitChild? row30328Orientation.signs box30328_20_gram205_run32 0 0 0 7 (81674856769580) true = box30328_20_gram205_right := by decide +kernel

private def box30328_20_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram205_left.bind (run row30328Orientation.signs 24 0x918498729172873297a08130321031b782b680b68653825390a26572a072607271b065a082a072a06370a270b1703170))).map Grid.toRows)
private def box30328_20_gram206_run0 : Option (Grid 12) := box30328_20_gram206_run0Rows.map Grid.ofRows
private theorem box30328_20_gram206_run0_eq : (box30328_20_gram205_left.bind (run row30328Orientation.signs 24 0x918498729172873297a08130321031b782b680b68653825390a26572a072607271b065a082a072a06370a270b1703170)) = box30328_20_gram206_run0 := by decide +kernel

private theorem box30328_20_gram206_run : box30328_20_gram205_left.bind (run row30328Orientation.signs 24 0x918498729172873297a08130321031b782b680b68653825390a26572a072607271b065a082a072a06370a270b1703170) = box30328_20_gram206_run0 :=
  box30328_20_gram206_run0_eq

def box30328_20_gram206 : Tree 12 := .close 24 0x918498729172873297a08130321031b782b680b68653825390a26572a072607271b065a082a072a06370a270b1703170
private theorem box30328_20_gram206_checked : box30328_20_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram205_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram206_run (by decide +kernel)

private def box30328_20_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram205_right.bind (run row30328Orientation.signs 14 0x80738762805282b686538253653282a05310321063b8867363703170))).map Grid.toRows)
private def box30328_20_gram207_run0 : Option (Grid 12) := box30328_20_gram207_run0Rows.map Grid.ofRows
private theorem box30328_20_gram207_run0_eq : (box30328_20_gram205_right.bind (run row30328Orientation.signs 14 0x80738762805282b686538253653282a05310321063b8867363703170)) = box30328_20_gram207_run0 := by decide +kernel

private theorem box30328_20_gram207_run : box30328_20_gram205_right.bind (run row30328Orientation.signs 14 0x80738762805282b686538253653282a05310321063b8867363703170) = box30328_20_gram207_run0 :=
  box30328_20_gram207_run0_eq

def box30328_20_gram207 : Tree 12 := .close 14 0x80738762805282b686538253653282a05310321063b8867363703170
private theorem box30328_20_gram207_checked : box30328_20_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram205_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram207_run (by decide +kernel)

def box30328_20_gram205 : Tree 12 := .split 36 0x63b8867363b882b6867363b886738073a8538753a372637272a0321053b731b792a6a672a051a6b071b0b370a172a072b052b271b07171b065a072a0b071a051b052b27121505310 0 7 (81674856769580) box30328_20_gram206 box30328_20_gram207
private theorem box30328_20_gram205_checked : box30328_20_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram203_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram205_run box30328_20_gram205_left_eq box30328_20_gram205_right_eq box30328_20_gram206_checked box30328_20_gram207_checked

def box30328_20_gram203 : Tree 12 := .split 50 0xa8b787535310317031b7b3a0a372a0726072b052a051a1b071b0b2a072a032a0a372a072b052b071a05172a0327072b571a5a172a072b271a051a1b071b072a0712072b571a5b0a5a072b052a051a1b0b2a072a0a0b5b0a5b052a05172b5a1b5b2a5ba75 0 5 (150397822255976) box30328_20_gram204 box30328_20_gram205
private theorem box30328_20_gram203_checked : box30328_20_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram193_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram203_run box30328_20_gram203_left_eq box30328_20_gram203_right_eq box30328_20_gram204_checked box30328_20_gram205_checked

def box30328_20_gram193 : Tree 12 := .split 0 0x0 5 7 (-186531036850064) box30328_20_gram194 box30328_20_gram203
private theorem box30328_20_gram193_checked : box30328_20_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram192_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram193_run box30328_20_gram193_left_eq box30328_20_gram193_right_eq box30328_20_gram194_checked box30328_20_gram203_checked

private theorem box30328_20_gram208_run : box30328_20_gram192_right.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram192_right :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram192_right

private def box30328_20_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram192_right 0 0 5 7 (-186531036850064) false).map Grid.toRows)
private def box30328_20_gram208_left : Option (Grid 12) := box30328_20_gram208_leftRows.map Grid.ofRows
private theorem box30328_20_gram208_left_eq : splitChild? row30328Orientation.signs box30328_20_gram192_right 0 0 5 7 (-186531036850064) false = box30328_20_gram208_left := by decide +kernel

private def box30328_20_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram192_right 0 0 5 7 (-186531036850064) true).map Grid.toRows)
private def box30328_20_gram208_right : Option (Grid 12) := box30328_20_gram208_rightRows.map Grid.ofRows
private theorem box30328_20_gram208_right_eq : splitChild? row30328Orientation.signs box30328_20_gram192_right 0 0 5 7 (-186531036850064) true = box30328_20_gram208_right := by decide +kernel

private def box30328_20_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram208_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram209_run0 : Option (Grid 12) := box30328_20_gram209_run0Rows.map Grid.ofRows
private theorem box30328_20_gram209_run0_eq : (box30328_20_gram208_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram209_run0 := by decide +kernel

private theorem box30328_20_gram209_run : box30328_20_gram208_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram209_run0 :=
  box30328_20_gram209_run0_eq

def box30328_20_gram209 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram209_checked : box30328_20_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram208_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram209_run (by decide +kernel)

private def box30328_20_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram208_right.bind (run row30328Orientation.signs 27 0x72b571a56372a1b0b2a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram210_run0 : Option (Grid 12) := box30328_20_gram210_run0Rows.map Grid.ofRows
private theorem box30328_20_gram210_run0_eq : (box30328_20_gram208_right.bind (run row30328Orientation.signs 27 0x72b571a56372a1b0b2a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_20_gram210_run0 := by decide +kernel

private theorem box30328_20_gram210_run : box30328_20_gram208_right.bind (run row30328Orientation.signs 27 0x72b571a56372a1b0b2a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_20_gram210_run0 :=
  box30328_20_gram210_run0_eq

private def box30328_20_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram210_run0 0 0 0 5 (150397822255976) false).map Grid.toRows)
private def box30328_20_gram210_left : Option (Grid 12) := box30328_20_gram210_leftRows.map Grid.ofRows
private theorem box30328_20_gram210_left_eq : splitChild? row30328Orientation.signs box30328_20_gram210_run0 0 0 0 5 (150397822255976) false = box30328_20_gram210_left := by decide +kernel

private def box30328_20_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram210_run0 0 0 0 5 (150397822255976) true).map Grid.toRows)
private def box30328_20_gram210_right : Option (Grid 12) := box30328_20_gram210_rightRows.map Grid.ofRows
private theorem box30328_20_gram210_right_eq : splitChild? row30328Orientation.signs box30328_20_gram210_run0 0 0 0 5 (150397822255976) true = box30328_20_gram210_right := by decide +kernel

private def box30328_20_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram210_left.bind (run row30328Orientation.signs 10 0xa37232a0b3a072a0a3703120a0b5b052a0512150))).map Grid.toRows)
private def box30328_20_gram211_run0 : Option (Grid 12) := box30328_20_gram211_run0Rows.map Grid.ofRows
private theorem box30328_20_gram211_run0_eq : (box30328_20_gram210_left.bind (run row30328Orientation.signs 10 0xa37232a0b3a072a0a3703120a0b5b052a0512150)) = box30328_20_gram211_run0 := by decide +kernel

private theorem box30328_20_gram211_run : box30328_20_gram210_left.bind (run row30328Orientation.signs 10 0xa37232a0b3a072a0a3703120a0b5b052a0512150) = box30328_20_gram211_run0 :=
  box30328_20_gram211_run0_eq

private def box30328_20_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram211_run0 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram211_left : Option (Grid 12) := box30328_20_gram211_leftRows.map Grid.ofRows
private theorem box30328_20_gram211_left_eq : splitChild? row30328Orientation.signs box30328_20_gram211_run0 0 0 0 7 (104582511931712) false = box30328_20_gram211_left := by decide +kernel

private def box30328_20_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram211_run0 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram211_right : Option (Grid 12) := box30328_20_gram211_rightRows.map Grid.ofRows
private theorem box30328_20_gram211_right_eq : splitChild? row30328Orientation.signs box30328_20_gram211_run0 0 0 0 7 (104582511931712) true = box30328_20_gram211_right := by decide +kernel

private def box30328_20_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram211_left.bind (run row30328Orientation.signs 32 0x85208276807387628052873282b68672873272a082b6a253825386a08073a8538753a8b753b782738753a672a372b37053103210317031726072b07171b072a0))).map Grid.toRows)
private def box30328_20_gram212_run0 : Option (Grid 12) := box30328_20_gram212_run0Rows.map Grid.ofRows
private theorem box30328_20_gram212_run0_eq : (box30328_20_gram211_left.bind (run row30328Orientation.signs 32 0x85208276807387628052873282b68672873272a082b6a253825386a08073a8538753a8b753b782738753a672a372b37053103210317031726072b07171b072a0)) = box30328_20_gram212_run0 := by decide +kernel

private theorem box30328_20_gram212_run : box30328_20_gram211_left.bind (run row30328Orientation.signs 32 0x85208276807387628052873282b68672873272a082b6a253825386a08073a8538753a8b753b782738753a672a372b37053103210317031726072b07171b072a0) = box30328_20_gram212_run0 :=
  box30328_20_gram212_run0_eq

def box30328_20_gram212 : Tree 12 := .close 32 0x85208276807387628052873282b68672873272a082b6a253825386a08073a8538753a8b753b782738753a672a372b37053103210317031726072b07171b072a0
private theorem box30328_20_gram212_checked : box30328_20_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram211_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram212_run (by decide +kernel)

private def box30328_20_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram211_right.bind (run row30328Orientation.signs 12 0x823032103170317271b032a0b370b0738073a37232a07230))).map Grid.toRows)
private def box30328_20_gram213_run0 : Option (Grid 12) := box30328_20_gram213_run0Rows.map Grid.ofRows
private theorem box30328_20_gram213_run0_eq : (box30328_20_gram211_right.bind (run row30328Orientation.signs 12 0x823032103170317271b032a0b370b0738073a37232a07230)) = box30328_20_gram213_run0 := by decide +kernel

private theorem box30328_20_gram213_run : box30328_20_gram211_right.bind (run row30328Orientation.signs 12 0x823032103170317271b032a0b370b0738073a37232a07230) = box30328_20_gram213_run0 :=
  box30328_20_gram213_run0_eq

private def box30328_20_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram213_run0 0 0 5 7 (-175963075194442) false).map Grid.toRows)
private def box30328_20_gram213_left : Option (Grid 12) := box30328_20_gram213_leftRows.map Grid.ofRows
private theorem box30328_20_gram213_left_eq : splitChild? row30328Orientation.signs box30328_20_gram213_run0 0 0 5 7 (-175963075194442) false = box30328_20_gram213_left := by decide +kernel

private def box30328_20_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram213_run0 0 0 5 7 (-175963075194442) true).map Grid.toRows)
private def box30328_20_gram213_right : Option (Grid 12) := box30328_20_gram213_rightRows.map Grid.ofRows
private theorem box30328_20_gram213_right_eq : splitChild? row30328Orientation.signs box30328_20_gram213_run0 0 0 5 7 (-175963075194442) true = box30328_20_gram213_right := by decide +kernel

private def box30328_20_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram213_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram214_run0 : Option (Grid 12) := box30328_20_gram214_run0Rows.map Grid.ofRows
private theorem box30328_20_gram214_run0_eq : (box30328_20_gram213_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram214_run0 := by decide +kernel

private theorem box30328_20_gram214_run : box30328_20_gram213_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram214_run0 :=
  box30328_20_gram214_run0_eq

def box30328_20_gram214 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram214_checked : box30328_20_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram213_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram214_run (by decide +kernel)

private def box30328_20_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram213_right.bind (run row30328Orientation.signs 32 0x807676857083807386538762805260528732653263b882b6658382536572637286a05310321063b853b782a386738073a8538753a672a3726372607272a0b370317053b7a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_20_gram215_run0 : Option (Grid 12) := box30328_20_gram215_run0Rows.map Grid.ofRows
private theorem box30328_20_gram215_run0_eq : (box30328_20_gram213_right.bind (run row30328Orientation.signs 32 0x807676857083807386538762805260528732653263b882b6658382536572637286a05310321063b853b782a386738073a8538753a672a3726372607272a0b370317053b7a8b572b5a0b571a5b0a5ba75)) = box30328_20_gram215_run0 := by decide +kernel

private def box30328_20_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram215_run0.bind (run row30328Orientation.signs 8 0x80767685708380738653876280526052))).map Grid.toRows)
private def box30328_20_gram215_run32 : Option (Grid 12) := box30328_20_gram215_run32Rows.map Grid.ofRows
private theorem box30328_20_gram215_run32_eq : (box30328_20_gram215_run0.bind (run row30328Orientation.signs 8 0x80767685708380738653876280526052)) = box30328_20_gram215_run32 := by decide +kernel

private theorem box30328_20_gram215_run : box30328_20_gram213_right.bind (run row30328Orientation.signs 40 0x807676857083807386538762805260528732653263b882b6658382536572637286a05310321063b853b782a386738073a8538753a672a3726372607272a0b370317053b7a8b572b5a0b571a5b0a5ba75) = box30328_20_gram215_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x807676857083807386538762805260528732653263b882b6658382536572637286a05310321063b853b782a386738073a8538753a672a3726372607272a0b370317053b7a8b572b5a0b571a5b0a5ba75 box30328_20_gram215_run0_eq (box30328_20_gram215_run32_eq)

def box30328_20_gram215 : Tree 12 := .close 40 0x807676857083807386538762805260528732653263b882b6658382536572637286a05310321063b853b782a386738073a8538753a672a3726372607272a0b370317053b7a8b572b5a0b571a5b0a5ba75
private theorem box30328_20_gram215_checked : box30328_20_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram213_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram215_run (by decide +kernel)

def box30328_20_gram213 : Tree 12 := .split 12 0x823032103170317271b032a0b370b0738073a37232a07230 5 7 (-175963075194442) box30328_20_gram214 box30328_20_gram215
private theorem box30328_20_gram213_checked : box30328_20_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram211_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram213_run box30328_20_gram213_left_eq box30328_20_gram213_right_eq box30328_20_gram214_checked box30328_20_gram215_checked

def box30328_20_gram211 : Tree 12 := .split 10 0xa37232a0b3a072a0a3703120a0b5b052a0512150 0 7 (104582511931712) box30328_20_gram212 box30328_20_gram213
private theorem box30328_20_gram211_checked : box30328_20_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram210_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram211_run box30328_20_gram211_left_eq box30328_20_gram211_right_eq box30328_20_gram212_checked box30328_20_gram213_checked

private def box30328_20_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram210_right.bind (run row30328Orientation.signs 16 0xb3a0a0b5b0a5a372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_20_gram216_run0 : Option (Grid 12) := box30328_20_gram216_run0Rows.map Grid.ofRows
private theorem box30328_20_gram216_run0_eq : (box30328_20_gram210_right.bind (run row30328Orientation.signs 16 0xb3a0a0b5b0a5a372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a0512150)) = box30328_20_gram216_run0 := by decide +kernel

private theorem box30328_20_gram216_run : box30328_20_gram210_right.bind (run row30328Orientation.signs 16 0xb3a0a0b5b0a5a372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a0512150) = box30328_20_gram216_run0 :=
  box30328_20_gram216_run0_eq

private def box30328_20_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram216_run0 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram216_left : Option (Grid 12) := box30328_20_gram216_leftRows.map Grid.ofRows
private theorem box30328_20_gram216_left_eq : splitChild? row30328Orientation.signs box30328_20_gram216_run0 0 0 0 7 (104582511931712) false = box30328_20_gram216_left := by decide +kernel

private def box30328_20_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram216_run0 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram216_right : Option (Grid 12) := box30328_20_gram216_rightRows.map Grid.ofRows
private theorem box30328_20_gram216_right_eq : splitChild? row30328Orientation.signs box30328_20_gram216_run0 0 0 0 7 (104582511931712) true = box30328_20_gram216_right := by decide +kernel

private def box30328_20_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram216_left.bind (run row30328Orientation.signs 32 0x3076768563856583708360735382867280526052853287b08730652063b8658782b66073865380526532873063b882b68073865386728762805265a0637063b882b68253867082738073875353103210317053b73172607271b072a032a0b370a370))).map Grid.toRows)
private def box30328_20_gram217_run0 : Option (Grid 12) := box30328_20_gram217_run0Rows.map Grid.ofRows
private theorem box30328_20_gram217_run0_eq : (box30328_20_gram216_left.bind (run row30328Orientation.signs 32 0x3076768563856583708360735382867280526052853287b08730652063b8658782b66073865380526532873063b882b68073865386728762805265a0637063b882b68253867082738073875353103210317053b73172607271b072a032a0b370a370)) = box30328_20_gram217_run0 := by decide +kernel

private def box30328_20_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram217_run0.bind (run row30328Orientation.signs 17 0x3076768563856583708360735382867280526052853287b08730652063b8658782b6))).map Grid.toRows)
private def box30328_20_gram217_run32 : Option (Grid 12) := box30328_20_gram217_run32Rows.map Grid.ofRows
private theorem box30328_20_gram217_run32_eq : (box30328_20_gram217_run0.bind (run row30328Orientation.signs 17 0x3076768563856583708360735382867280526052853287b08730652063b8658782b6)) = box30328_20_gram217_run32 := by decide +kernel

private theorem box30328_20_gram217_run : box30328_20_gram216_left.bind (run row30328Orientation.signs 49 0x3076768563856583708360735382867280526052853287b08730652063b8658782b66073865380526532873063b882b68073865386728762805265a0637063b882b68253867082738073875353103210317053b73172607271b072a032a0b370a370) = box30328_20_gram217_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x3076768563856583708360735382867280526052853287b08730652063b8658782b66073865380526532873063b882b68073865386728762805265a0637063b882b68253867082738073875353103210317053b73172607271b072a032a0b370a370 box30328_20_gram217_run0_eq (box30328_20_gram217_run32_eq)

def box30328_20_gram217 : Tree 12 := .close 49 0x3076768563856583708360735382867280526052853287b08730652063b8658782b66073865380526532873063b882b68073865386728762805265a0637063b882b68253867082738073875353103210317053b73172607271b072a032a0b370a370
private theorem box30328_20_gram217_checked : box30328_20_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram216_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram217_run (by decide +kernel)

private def box30328_20_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram216_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram218_run0 : Option (Grid 12) := box30328_20_gram218_run0Rows.map Grid.ofRows
private theorem box30328_20_gram218_run0_eq : (box30328_20_gram216_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram218_run0 := by decide +kernel

private theorem box30328_20_gram218_run : box30328_20_gram216_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram218_run0 :=
  box30328_20_gram218_run0_eq

def box30328_20_gram218 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram218_checked : box30328_20_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram216_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram218_run (by decide +kernel)

def box30328_20_gram216 : Tree 12 := .split 16 0xb3a0a0b5b0a5a372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a0512150 0 7 (104582511931712) box30328_20_gram217 box30328_20_gram218
private theorem box30328_20_gram216_checked : box30328_20_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram210_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram216_run box30328_20_gram216_left_eq box30328_20_gram216_right_eq box30328_20_gram217_checked box30328_20_gram218_checked

def box30328_20_gram210 : Tree 12 := .split 27 0x72b571a56372a1b0b2a032a0a37072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (150397822255976) box30328_20_gram211 box30328_20_gram216
private theorem box30328_20_gram210_checked : box30328_20_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram208_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram210_run box30328_20_gram210_left_eq box30328_20_gram210_right_eq box30328_20_gram211_checked box30328_20_gram216_checked

def box30328_20_gram208 : Tree 12 := .split 0 0x0 5 7 (-186531036850064) box30328_20_gram209 box30328_20_gram210
private theorem box30328_20_gram208_checked : box30328_20_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram192_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram208_run box30328_20_gram208_left_eq box30328_20_gram208_right_eq box30328_20_gram209_checked box30328_20_gram210_checked

def box30328_20_gram192 : Tree 12 := .split 1 0x2150 0 7 (93128684350646) box30328_20_gram193 box30328_20_gram208
theorem box30328_20_gram192_checked : box30328_20_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram152_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram192_run box30328_20_gram192_left_eq box30328_20_gram192_right_eq box30328_20_gram193_checked box30328_20_gram208_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
