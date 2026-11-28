module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17629 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17629_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17629Pattern row17629Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box17629_8_start : Option (Grid 12) := box17629_8_startRows.map Grid.ofRows
private theorem box17629_8_start_eq : (some (angleStart row17629Pattern row17629Cuts (207482242207841, 207851678114774))) = box17629_8_start := by decide +kernel

private def box17629_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_8_start.bind (run row17629Orientation.signs 24 0x324040314321213032404031432132402130432132404321432032104265216440627452514242b6a87561b476b2b062))).map Grid.toRows)
private def box17629_8_gram0_run0 : Option (Grid 12) := box17629_8_gram0_run0Rows.map Grid.ofRows
private theorem box17629_8_gram0_run0_eq : (box17629_8_start.bind (run row17629Orientation.signs 24 0x324040314321213032404031432132402130432132404321432032104265216440627452514242b6a87561b476b2b062)) = box17629_8_gram0_run0 := by decide +kernel

private theorem box17629_8_gram0_run : box17629_8_start.bind (run row17629Orientation.signs 24 0x324040314321213032404031432132402130432132404321432032104265216440627452514242b6a87561b476b2b062) = box17629_8_gram0_run0 :=
  box17629_8_gram0_run0_eq

private def box17629_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_8_gram0_run0 0 0 4 7 (-125828835509787) false).map Grid.toRows)
private def box17629_8_gram0_left : Option (Grid 12) := box17629_8_gram0_leftRows.map Grid.ofRows
private theorem box17629_8_gram0_left_eq : splitChild? row17629Orientation.signs box17629_8_gram0_run0 0 0 4 7 (-125828835509787) false = box17629_8_gram0_left := by decide +kernel

private def box17629_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_8_gram0_run0 0 0 4 7 (-125828835509787) true).map Grid.toRows)
private def box17629_8_gram0_right : Option (Grid 12) := box17629_8_gram0_rightRows.map Grid.ofRows
private theorem box17629_8_gram0_right_eq : splitChild? row17629Orientation.signs box17629_8_gram0_run0 0 0 4 7 (-125828835509787) true = box17629_8_gram0_right := by decide +kernel

private def box17629_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_8_gram0_left.bind (run row17629Orientation.signs 14 0xa1855164b34263426142213032404031432121303240403143212130))).map Grid.toRows)
private def box17629_8_gram1_run0 : Option (Grid 12) := box17629_8_gram1_run0Rows.map Grid.ofRows
private theorem box17629_8_gram1_run0_eq : (box17629_8_gram0_left.bind (run row17629Orientation.signs 14 0xa1855164b34263426142213032404031432121303240403143212130)) = box17629_8_gram1_run0 := by decide +kernel

private theorem box17629_8_gram1_run : box17629_8_gram0_left.bind (run row17629Orientation.signs 14 0xa1855164b34263426142213032404031432121303240403143212130) = box17629_8_gram1_run0 :=
  box17629_8_gram1_run0_eq

private def box17629_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_8_gram1_run0 0 0 4 7 (-158538047443979) false).map Grid.toRows)
private def box17629_8_gram1_left : Option (Grid 12) := box17629_8_gram1_leftRows.map Grid.ofRows
private theorem box17629_8_gram1_left_eq : splitChild? row17629Orientation.signs box17629_8_gram1_run0 0 0 4 7 (-158538047443979) false = box17629_8_gram1_left := by decide +kernel

private def box17629_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_8_gram1_run0 0 0 4 7 (-158538047443979) true).map Grid.toRows)
private def box17629_8_gram1_right : Option (Grid 12) := box17629_8_gram1_rightRows.map Grid.ofRows
private theorem box17629_8_gram1_right_eq : splitChild? row17629Orientation.signs box17629_8_gram1_run0 0 0 4 7 (-158538047443979) true = box17629_8_gram1_right := by decide +kernel

private def box17629_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_8_gram1_left.bind (run row17629Orientation.signs 26 0x82b494a77096976070966042843240314321217471a476b27642a1b797a58475b765b7a471a4ba747452b7427642754271427042))).map Grid.toRows)
private def box17629_8_gram2_run0 : Option (Grid 12) := box17629_8_gram2_run0Rows.map Grid.ofRows
private theorem box17629_8_gram2_run0_eq : (box17629_8_gram1_left.bind (run row17629Orientation.signs 26 0x82b494a77096976070966042843240314321217471a476b27642a1b797a58475b765b7a471a4ba747452b7427642754271427042)) = box17629_8_gram2_run0 := by decide +kernel

private theorem box17629_8_gram2_run : box17629_8_gram1_left.bind (run row17629Orientation.signs 26 0x82b494a77096976070966042843240314321217471a476b27642a1b797a58475b765b7a471a4ba747452b7427642754271427042) = box17629_8_gram2_run0 :=
  box17629_8_gram2_run0_eq

private def box17629_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_8_gram2_run0 0 0 4 7 (-174176377741264) false).map Grid.toRows)
private def box17629_8_gram2_left : Option (Grid 12) := box17629_8_gram2_leftRows.map Grid.ofRows
private theorem box17629_8_gram2_left_eq : splitChild? row17629Orientation.signs box17629_8_gram2_run0 0 0 4 7 (-174176377741264) false = box17629_8_gram2_left := by decide +kernel

private def box17629_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_8_gram2_run0 0 0 4 7 (-174176377741264) true).map Grid.toRows)
private def box17629_8_gram2_right : Option (Grid 12) := box17629_8_gram2_rightRows.map Grid.ofRows
private theorem box17629_8_gram2_right_eq : splitChild? row17629Orientation.signs box17629_8_gram2_run0 0 0 4 7 (-174176377741264) true = box17629_8_gram2_right := by decide +kernel

private def box17629_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_8_gram2_left.bind (run row17629Orientation.signs 1 0x7042))).map Grid.toRows)
private def box17629_8_gram3_run0 : Option (Grid 12) := box17629_8_gram3_run0Rows.map Grid.ofRows
private theorem box17629_8_gram3_run0_eq : (box17629_8_gram2_left.bind (run row17629Orientation.signs 1 0x7042)) = box17629_8_gram3_run0 := by decide +kernel

private theorem box17629_8_gram3_run : box17629_8_gram2_left.bind (run row17629Orientation.signs 1 0x7042) = box17629_8_gram3_run0 :=
  box17629_8_gram3_run0_eq

def box17629_8_gram3 : Tree 12 := .close 1 0x7042
private theorem box17629_8_gram3_checked : box17629_8_gram3.checkToFrom row17629Orientation.signs (fun _ => false) box17629_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box17629_8_gram3_run (by decide +kernel)

private def box17629_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_8_gram2_right.bind (run row17629Orientation.signs 32 0x9086987586b485b497a4956486938093908398639072807297629462634270426042406143212130321063a994a784b67096987586b482b497a4926486939243a3426342614260428432406140314321976094602130321094a77096a6b5a2b5987597a4ba74217476b261426042b781403143219760213094a72187709682b4b7a497a471a4a274b15476428432976094603240))).map Grid.toRows)
private def box17629_8_gram4_run0 : Option (Grid 12) := box17629_8_gram4_run0Rows.map Grid.ofRows
private theorem box17629_8_gram4_run0_eq : (box17629_8_gram2_right.bind (run row17629Orientation.signs 32 0x9086987586b485b497a4956486938093908398639072807297629462634270426042406143212130321063a994a784b67096987586b482b497a4926486939243a3426342614260428432406140314321976094602130321094a77096a6b5a2b5987597a4ba74217476b261426042b781403143219760213094a72187709682b4b7a497a471a4a274b15476428432976094603240)) = box17629_8_gram4_run0 := by decide +kernel

private def box17629_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_8_gram4_run0.bind (run row17629Orientation.signs 32 0x9086987586b485b497a4956486938093908398639072807297629462634270426042406143212130321063a994a784b67096987586b482b497a4926486939243a342634261426042843240614031432197609460))).map Grid.toRows)
private def box17629_8_gram4_run32 : Option (Grid 12) := box17629_8_gram4_run32Rows.map Grid.ofRows
private theorem box17629_8_gram4_run32_eq : (box17629_8_gram4_run0.bind (run row17629Orientation.signs 32 0x9086987586b485b497a4956486938093908398639072807297629462634270426042406143212130321063a994a784b67096987586b482b497a4926486939243a342634261426042843240614031432197609460)) = box17629_8_gram4_run32 := by decide +kernel

private def box17629_8_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_8_gram4_run32.bind (run row17629Orientation.signs 10 0x9086987586b485b497a495648693809390839863))).map Grid.toRows)
private def box17629_8_gram4_run64 : Option (Grid 12) := box17629_8_gram4_run64Rows.map Grid.ofRows
private theorem box17629_8_gram4_run64_eq : (box17629_8_gram4_run32.bind (run row17629Orientation.signs 10 0x9086987586b485b497a495648693809390839863)) = box17629_8_gram4_run64 := by decide +kernel

private theorem box17629_8_gram4_run : box17629_8_gram2_right.bind (run row17629Orientation.signs 74 0x9086987586b485b497a4956486938093908398639072807297629462634270426042406143212130321063a994a784b67096987586b482b497a4926486939243a3426342614260428432406140314321976094602130321094a77096a6b5a2b5987597a4ba74217476b261426042b781403143219760213094a72187709682b4b7a497a471a4a274b15476428432976094603240) = box17629_8_gram4_run64 :=
  run_from_eq row17629Orientation.signs 32 42 0x9086987586b485b497a4956486938093908398639072807297629462634270426042406143212130321063a994a784b67096987586b482b497a4926486939243a3426342614260428432406140314321976094602130321094a77096a6b5a2b5987597a4ba74217476b261426042b781403143219760213094a72187709682b4b7a497a471a4a274b15476428432976094603240 box17629_8_gram4_run0_eq (run_from_eq row17629Orientation.signs 32 10 0x9086987586b485b497a4956486938093908398639072807297629462634270426042406143212130321063a994a784b67096987586b482b497a4926486939243a342634261426042843240614031432197609460 box17629_8_gram4_run32_eq (box17629_8_gram4_run64_eq))

def box17629_8_gram4 : Tree 12 := .close 74 0x9086987586b485b497a4956486938093908398639072807297629462634270426042406143212130321063a994a784b67096987586b482b497a4926486939243a3426342614260428432406140314321976094602130321094a77096a6b5a2b5987597a4ba74217476b261426042b781403143219760213094a72187709682b4b7a497a471a4a274b15476428432976094603240
private theorem box17629_8_gram4_checked : box17629_8_gram4.checkToFrom row17629Orientation.signs (fun _ => false) box17629_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box17629_8_gram4_run (by decide +kernel)

def box17629_8_gram2 : Tree 12 := .split 26 0x82b494a77096976070966042843240314321217471a476b27642a1b797a58475b765b7a471a4ba747452b7427642754271427042 4 7 (-174176377741264) box17629_8_gram3 box17629_8_gram4
private theorem box17629_8_gram2_checked : box17629_8_gram2.checkToFrom row17629Orientation.signs (fun _ => false) box17629_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box17629_8_gram2_run box17629_8_gram2_left_eq box17629_8_gram2_right_eq box17629_8_gram3_checked box17629_8_gram4_checked

private def box17629_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_8_gram1_right.bind (run row17629Orientation.signs 9 0x71a4a1b4ba74b78171a4a1b4ba74b154b742))).map Grid.toRows)
private def box17629_8_gram5_run0 : Option (Grid 12) := box17629_8_gram5_run0Rows.map Grid.ofRows
private theorem box17629_8_gram5_run0_eq : (box17629_8_gram1_right.bind (run row17629Orientation.signs 9 0x71a4a1b4ba74b78171a4a1b4ba74b154b742)) = box17629_8_gram5_run0 := by decide +kernel

private theorem box17629_8_gram5_run : box17629_8_gram1_right.bind (run row17629Orientation.signs 9 0x71a4a1b4ba74b78171a4a1b4ba74b154b742) = box17629_8_gram5_run0 :=
  box17629_8_gram5_run0_eq

private def box17629_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_8_gram5_run0 0 0 4 7 (-142183441476883) false).map Grid.toRows)
private def box17629_8_gram5_left : Option (Grid 12) := box17629_8_gram5_leftRows.map Grid.ofRows
private theorem box17629_8_gram5_left_eq : splitChild? row17629Orientation.signs box17629_8_gram5_run0 0 0 4 7 (-142183441476883) false = box17629_8_gram5_left := by decide +kernel

private def box17629_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_8_gram5_run0 0 0 4 7 (-142183441476883) true).map Grid.toRows)
private def box17629_8_gram5_right : Option (Grid 12) := box17629_8_gram5_rightRows.map Grid.ofRows
private theorem box17629_8_gram5_right_eq : splitChild? row17629Orientation.signs box17629_8_gram5_run0 0 0 4 7 (-142183441476883) true = box17629_8_gram5_right := by decide +kernel

private def box17629_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_8_gram5_left.bind (run row17629Orientation.signs 8 0xb781a2b571a476b2a1b4b7a4ba74b781))).map Grid.toRows)
private def box17629_8_gram6_run0 : Option (Grid 12) := box17629_8_gram6_run0Rows.map Grid.ofRows
private theorem box17629_8_gram6_run0_eq : (box17629_8_gram5_left.bind (run row17629Orientation.signs 8 0xb781a2b571a476b2a1b4b7a4ba74b781)) = box17629_8_gram6_run0 := by decide +kernel

private theorem box17629_8_gram6_run : box17629_8_gram5_left.bind (run row17629Orientation.signs 8 0xb781a2b571a476b2a1b4b7a4ba74b781) = box17629_8_gram6_run0 :=
  box17629_8_gram6_run0_eq

private def box17629_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_8_gram6_run0 0 0 4 7 (-150360744460431) false).map Grid.toRows)
private def box17629_8_gram6_left : Option (Grid 12) := box17629_8_gram6_leftRows.map Grid.ofRows
private theorem box17629_8_gram6_left_eq : splitChild? row17629Orientation.signs box17629_8_gram6_run0 0 0 4 7 (-150360744460431) false = box17629_8_gram6_left := by decide +kernel

private def box17629_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_8_gram6_run0 0 0 4 7 (-150360744460431) true).map Grid.toRows)
private def box17629_8_gram6_right : Option (Grid 12) := box17629_8_gram6_rightRows.map Grid.ofRows
private theorem box17629_8_gram6_right_eq : splitChild? row17629Orientation.signs box17629_8_gram6_run0 0 0 4 7 (-150360744460431) true = box17629_8_gram6_right := by decide +kernel

private def box17629_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_8_gram6_left.bind (run row17629Orientation.signs 32 0xb3a8a8b7a396ba74a67476b2b7427642b34263424321a690324063a92174a0b2b7a276a2a072a642a342b0426042b7814031432171a4ba74a274a174217471647642))).map Grid.toRows)
private def box17629_8_gram7_run0 : Option (Grid 12) := box17629_8_gram7_run0Rows.map Grid.ofRows
private theorem box17629_8_gram7_run0_eq : (box17629_8_gram6_left.bind (run row17629Orientation.signs 32 0xb3a8a8b7a396ba74a67476b2b7427642b34263424321a690324063a92174a0b2b7a276a2a072a642a342b0426042b7814031432171a4ba74a274a174217471647642)) = box17629_8_gram7_run0 := by decide +kernel

private def box17629_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_8_gram7_run0.bind (run row17629Orientation.signs 1 0xb3a8))).map Grid.toRows)
private def box17629_8_gram7_run32 : Option (Grid 12) := box17629_8_gram7_run32Rows.map Grid.ofRows
private theorem box17629_8_gram7_run32_eq : (box17629_8_gram7_run0.bind (run row17629Orientation.signs 1 0xb3a8)) = box17629_8_gram7_run32 := by decide +kernel

private theorem box17629_8_gram7_run : box17629_8_gram6_left.bind (run row17629Orientation.signs 33 0xb3a8a8b7a396ba74a67476b2b7427642b34263424321a690324063a92174a0b2b7a276a2a072a642a342b0426042b7814031432171a4ba74a274a174217471647642) = box17629_8_gram7_run32 :=
  run_from_eq row17629Orientation.signs 32 1 0xb3a8a8b7a396ba74a67476b2b7427642b34263424321a690324063a92174a0b2b7a276a2a072a642a342b0426042b7814031432171a4ba74a274a174217471647642 box17629_8_gram7_run0_eq (box17629_8_gram7_run32_eq)

def box17629_8_gram7 : Tree 12 := .close 33 0xb3a8a8b7a396ba74a67476b2b7427642b34263424321a690324063a92174a0b2b7a276a2a072a642a342b0426042b7814031432171a4ba74a274a174217471647642
private theorem box17629_8_gram7_checked : box17629_8_gram7.checkToFrom row17629Orientation.signs (fun _ => false) box17629_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box17629_8_gram7_run (by decide +kernel)

private def box17629_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_8_gram6_right.bind (run row17629Orientation.signs 8 0xb3a8a8b7a396ba74a67476b2b7427642))).map Grid.toRows)
private def box17629_8_gram8_run0 : Option (Grid 12) := box17629_8_gram8_run0Rows.map Grid.ofRows
private theorem box17629_8_gram8_run0_eq : (box17629_8_gram6_right.bind (run row17629Orientation.signs 8 0xb3a8a8b7a396ba74a67476b2b7427642)) = box17629_8_gram8_run0 := by decide +kernel

private theorem box17629_8_gram8_run : box17629_8_gram6_right.bind (run row17629Orientation.signs 8 0xb3a8a8b7a396ba74a67476b2b7427642) = box17629_8_gram8_run0 :=
  box17629_8_gram8_run0_eq

def box17629_8_gram8 : Tree 12 := .close 8 0xb3a8a8b7a396ba74a67476b2b7427642
private theorem box17629_8_gram8_checked : box17629_8_gram8.checkToFrom row17629Orientation.signs (fun _ => false) box17629_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box17629_8_gram8_run (by decide +kernel)

def box17629_8_gram6 : Tree 12 := .split 8 0xb781a2b571a476b2a1b4b7a4ba74b781 4 7 (-150360744460431) box17629_8_gram7 box17629_8_gram8
private theorem box17629_8_gram6_checked : box17629_8_gram6.checkToFrom row17629Orientation.signs (fun _ => false) box17629_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box17629_8_gram6_run box17629_8_gram6_left_eq box17629_8_gram6_right_eq box17629_8_gram7_checked box17629_8_gram8_checked

private def box17629_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_8_gram5_right.bind (run row17629Orientation.signs 9 0x613063a9a3b8a8b7ba74a674b7427642b781))).map Grid.toRows)
private def box17629_8_gram9_run0 : Option (Grid 12) := box17629_8_gram9_run0Rows.map Grid.ofRows
private theorem box17629_8_gram9_run0_eq : (box17629_8_gram5_right.bind (run row17629Orientation.signs 9 0x613063a9a3b8a8b7ba74a674b7427642b781)) = box17629_8_gram9_run0 := by decide +kernel

private theorem box17629_8_gram9_run : box17629_8_gram5_right.bind (run row17629Orientation.signs 9 0x613063a9a3b8a8b7ba74a674b7427642b781) = box17629_8_gram9_run0 :=
  box17629_8_gram9_run0_eq

def box17629_8_gram9 : Tree 12 := .close 9 0x613063a9a3b8a8b7ba74a674b7427642b781
private theorem box17629_8_gram9_checked : box17629_8_gram9.checkToFrom row17629Orientation.signs (fun _ => false) box17629_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box17629_8_gram9_run (by decide +kernel)

def box17629_8_gram5 : Tree 12 := .split 9 0x71a4a1b4ba74b78171a4a1b4ba74b154b742 4 7 (-142183441476883) box17629_8_gram6 box17629_8_gram9
private theorem box17629_8_gram5_checked : box17629_8_gram5.checkToFrom row17629Orientation.signs (fun _ => false) box17629_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box17629_8_gram5_run box17629_8_gram5_left_eq box17629_8_gram5_right_eq box17629_8_gram6_checked box17629_8_gram9_checked

def box17629_8_gram1 : Tree 12 := .split 14 0xa1855164b34263426142213032404031432121303240403143212130 4 7 (-158538047443979) box17629_8_gram2 box17629_8_gram5
private theorem box17629_8_gram1_checked : box17629_8_gram1.checkToFrom row17629Orientation.signs (fun _ => false) box17629_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box17629_8_gram1_run box17629_8_gram1_left_eq box17629_8_gram1_right_eq box17629_8_gram2_checked box17629_8_gram5_checked

private def box17629_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_8_gram0_right.bind (run row17629Orientation.signs 17 0x743243213240213073b83287b7654072706276427542b342734282b1403143212130))).map Grid.toRows)
private def box17629_8_gram10_run0 : Option (Grid 12) := box17629_8_gram10_run0Rows.map Grid.ofRows
private theorem box17629_8_gram10_run0_eq : (box17629_8_gram0_right.bind (run row17629Orientation.signs 17 0x743243213240213073b83287b7654072706276427542b342734282b1403143212130)) = box17629_8_gram10_run0 := by decide +kernel

private theorem box17629_8_gram10_run : box17629_8_gram0_right.bind (run row17629Orientation.signs 17 0x743243213240213073b83287b7654072706276427542b342734282b1403143212130) = box17629_8_gram10_run0 :=
  box17629_8_gram10_run0_eq

def box17629_8_gram10 : Tree 12 := .close 17 0x743243213240213073b83287b7654072706276427542b342734282b1403143212130
private theorem box17629_8_gram10_checked : box17629_8_gram10.checkToFrom row17629Orientation.signs (fun _ => false) box17629_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box17629_8_gram10_run (by decide +kernel)

def box17629_8_gram0 : Tree 12 := .split 24 0x324040314321213032404031432132402130432132404321432032104265216440627452514242b6a87561b476b2b062 4 7 (-125828835509787) box17629_8_gram1 box17629_8_gram10
private theorem box17629_8_gram0_checked : box17629_8_gram0.checkToFrom row17629Orientation.signs (fun _ => false) box17629_8_start = true :=
  Tree.checkToFrom_split_eq box17629_8_gram0_run box17629_8_gram0_left_eq box17629_8_gram0_right_eq box17629_8_gram1_checked box17629_8_gram10_checked

def box17629_8 : CoherenceTree 12 := .box box17629_8_gram0

theorem box17629_8_checked : box17629_8.withAngles row17629Pattern row17629Orientation.signs row17629Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17629Pattern) (s := row17629Orientation.signs) (cuts := row17629Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box17629_8_gram0)
    box17629_8_start_eq box17629_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
