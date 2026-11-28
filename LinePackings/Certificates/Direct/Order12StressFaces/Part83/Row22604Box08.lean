module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22604 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22604_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22604Pattern row22604Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box22604_8_start : Option (Grid 12) := box22604_8_startRows.map Grid.ofRows
private theorem box22604_8_start_eq : (some (angleStart row22604Pattern row22604Cuts (206743370393976, 207112806300908))) = box22604_8_start := by decide +kernel

private def box22604_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_start.bind (run row22604Orientation.signs 13 0x7154215354713210a4962153a8b2718273518531649032802130))).map Grid.toRows)
private def box22604_8_gram0_run0 : Option (Grid 12) := box22604_8_gram0_run0Rows.map Grid.ofRows
private theorem box22604_8_gram0_run0_eq : (box22604_8_start.bind (run row22604Orientation.signs 13 0x7154215354713210a4962153a8b2718273518531649032802130)) = box22604_8_gram0_run0 := by decide +kernel

private theorem box22604_8_gram0_run : box22604_8_start.bind (run row22604Orientation.signs 13 0x7154215354713210a4962153a8b2718273518531649032802130) = box22604_8_gram0_run0 :=
  box22604_8_gram0_run0_eq

private def box22604_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram0_run0 0 0 2 3 (47284793988336) false).map Grid.toRows)
private def box22604_8_gram0_left : Option (Grid 12) := box22604_8_gram0_leftRows.map Grid.ofRows
private theorem box22604_8_gram0_left_eq : splitChild? row22604Orientation.signs box22604_8_gram0_run0 0 0 2 3 (47284793988336) false = box22604_8_gram0_left := by decide +kernel

private def box22604_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram0_run0 0 0 2 3 (47284793988336) true).map Grid.toRows)
private def box22604_8_gram0_right : Option (Grid 12) := box22604_8_gram0_rightRows.map Grid.ofRows
private theorem box22604_8_gram0_right_eq : splitChild? row22604Orientation.signs box22604_8_gram0_run0 0 0 2 3 (47284793988336) true = box22604_8_gram0_right := by decide +kernel

private def box22604_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram0_left.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_8_gram1_run0 : Option (Grid 12) := box22604_8_gram1_run0Rows.map Grid.ofRows
private theorem box22604_8_gram1_run0_eq : (box22604_8_gram0_left.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_8_gram1_run0 := by decide +kernel

private theorem box22604_8_gram1_run : box22604_8_gram0_left.bind (run row22604Orientation.signs 2 0x50212130) = box22604_8_gram1_run0 :=
  box22604_8_gram1_run0_eq

private def box22604_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram1_run0 0 0 0 9 (45968643367218) false).map Grid.toRows)
private def box22604_8_gram1_left : Option (Grid 12) := box22604_8_gram1_leftRows.map Grid.ofRows
private theorem box22604_8_gram1_left_eq : splitChild? row22604Orientation.signs box22604_8_gram1_run0 0 0 0 9 (45968643367218) false = box22604_8_gram1_left := by decide +kernel

private def box22604_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram1_run0 0 0 0 9 (45968643367218) true).map Grid.toRows)
private def box22604_8_gram1_right : Option (Grid 12) := box22604_8_gram1_rightRows.map Grid.ofRows
private theorem box22604_8_gram1_right_eq : splitChild? row22604Orientation.signs box22604_8_gram1_run0 0 0 0 9 (45968643367218) true = box22604_8_gram1_right := by decide +kernel

private def box22604_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram1_left.bind (run row22604Orientation.signs 2 0x65406490))).map Grid.toRows)
private def box22604_8_gram2_run0 : Option (Grid 12) := box22604_8_gram2_run0Rows.map Grid.ofRows
private theorem box22604_8_gram2_run0_eq : (box22604_8_gram1_left.bind (run row22604Orientation.signs 2 0x65406490)) = box22604_8_gram2_run0 := by decide +kernel

private theorem box22604_8_gram2_run : box22604_8_gram1_left.bind (run row22604Orientation.signs 2 0x65406490) = box22604_8_gram2_run0 :=
  box22604_8_gram2_run0_eq

private def box22604_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram2_run0 0 0 2 3 (34757914193214) false).map Grid.toRows)
private def box22604_8_gram2_left : Option (Grid 12) := box22604_8_gram2_leftRows.map Grid.ofRows
private theorem box22604_8_gram2_left_eq : splitChild? row22604Orientation.signs box22604_8_gram2_run0 0 0 2 3 (34757914193214) false = box22604_8_gram2_left := by decide +kernel

private def box22604_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram2_run0 0 0 2 3 (34757914193214) true).map Grid.toRows)
private def box22604_8_gram2_right : Option (Grid 12) := box22604_8_gram2_rightRows.map Grid.ofRows
private theorem box22604_8_gram2_right_eq : splitChild? row22604Orientation.signs box22604_8_gram2_run0 0 0 2 3 (34757914193214) true = box22604_8_gram2_right := by decide +kernel

private def box22604_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram2_left.bind (run row22604Orientation.signs 4 0x2153635261522130))).map Grid.toRows)
private def box22604_8_gram3_run0 : Option (Grid 12) := box22604_8_gram3_run0Rows.map Grid.ofRows
private theorem box22604_8_gram3_run0_eq : (box22604_8_gram2_left.bind (run row22604Orientation.signs 4 0x2153635261522130)) = box22604_8_gram3_run0 := by decide +kernel

private theorem box22604_8_gram3_run : box22604_8_gram2_left.bind (run row22604Orientation.signs 4 0x2153635261522130) = box22604_8_gram3_run0 :=
  box22604_8_gram3_run0_eq

private def box22604_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram3_run0 0 0 0 9 (34099838882655) false).map Grid.toRows)
private def box22604_8_gram3_left : Option (Grid 12) := box22604_8_gram3_leftRows.map Grid.ofRows
private theorem box22604_8_gram3_left_eq : splitChild? row22604Orientation.signs box22604_8_gram3_run0 0 0 0 9 (34099838882655) false = box22604_8_gram3_left := by decide +kernel

private def box22604_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram3_run0 0 0 0 9 (34099838882655) true).map Grid.toRows)
private def box22604_8_gram3_right : Option (Grid 12) := box22604_8_gram3_rightRows.map Grid.ofRows
private theorem box22604_8_gram3_right_eq : splitChild? row22604Orientation.signs box22604_8_gram3_run0 0 0 0 9 (34099838882655) true = box22604_8_gram3_right := by decide +kernel

private def box22604_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram3_left.bind (run row22604Orientation.signs 19 0x95866582853285a6658282969830853280326190916061949863956264906390439092309130))).map Grid.toRows)
private def box22604_8_gram4_run0 : Option (Grid 12) := box22604_8_gram4_run0Rows.map Grid.ofRows
private theorem box22604_8_gram4_run0_eq : (box22604_8_gram3_left.bind (run row22604Orientation.signs 19 0x95866582853285a6658282969830853280326190916061949863956264906390439092309130)) = box22604_8_gram4_run0 := by decide +kernel

private theorem box22604_8_gram4_run : box22604_8_gram3_left.bind (run row22604Orientation.signs 19 0x95866582853285a6658282969830853280326190916061949863956264906390439092309130) = box22604_8_gram4_run0 :=
  box22604_8_gram4_run0_eq

private def box22604_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram4_run0 0 0 2 3 (28494474295653) false).map Grid.toRows)
private def box22604_8_gram4_left : Option (Grid 12) := box22604_8_gram4_leftRows.map Grid.ofRows
private theorem box22604_8_gram4_left_eq : splitChild? row22604Orientation.signs box22604_8_gram4_run0 0 0 2 3 (28494474295653) false = box22604_8_gram4_left := by decide +kernel

private def box22604_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram4_run0 0 0 2 3 (28494474295653) true).map Grid.toRows)
private def box22604_8_gram4_right : Option (Grid 12) := box22604_8_gram4_rightRows.map Grid.ofRows
private theorem box22604_8_gram4_right_eq : splitChild? row22604Orientation.signs box22604_8_gram4_run0 0 0 2 3 (28494474295653) true = box22604_8_gram4_right := by decide +kernel

private def box22604_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram4_left.bind (run row22604Orientation.signs 32 0xa3b89586a2656582b38285329830b28782969283813280329830829692838032829692839830829692838032829692839830829692839863635261528032502192302130))).map Grid.toRows)
private def box22604_8_gram5_run0 : Option (Grid 12) := box22604_8_gram5_run0Rows.map Grid.ofRows
private theorem box22604_8_gram5_run0_eq : (box22604_8_gram4_left.bind (run row22604Orientation.signs 32 0xa3b89586a2656582b38285329830b28782969283813280329830829692838032829692839830829692838032829692839830829692839863635261528032502192302130)) = box22604_8_gram5_run0 := by decide +kernel

private def box22604_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram5_run0.bind (run row22604Orientation.signs 2 0xa3b89586))).map Grid.toRows)
private def box22604_8_gram5_run32 : Option (Grid 12) := box22604_8_gram5_run32Rows.map Grid.ofRows
private theorem box22604_8_gram5_run32_eq : (box22604_8_gram5_run0.bind (run row22604Orientation.signs 2 0xa3b89586)) = box22604_8_gram5_run32 := by decide +kernel

private theorem box22604_8_gram5_run : box22604_8_gram4_left.bind (run row22604Orientation.signs 34 0xa3b89586a2656582b38285329830b28782969283813280329830829692838032829692839830829692838032829692839830829692839863635261528032502192302130) = box22604_8_gram5_run32 :=
  run_from_eq row22604Orientation.signs 32 2 0xa3b89586a2656582b38285329830b28782969283813280329830829692838032829692839830829692838032829692839830829692839863635261528032502192302130 box22604_8_gram5_run0_eq (box22604_8_gram5_run32_eq)

private def box22604_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram5_run32 0 0 0 9 (28165436640373) false).map Grid.toRows)
private def box22604_8_gram5_left : Option (Grid 12) := box22604_8_gram5_leftRows.map Grid.ofRows
private theorem box22604_8_gram5_left_eq : splitChild? row22604Orientation.signs box22604_8_gram5_run32 0 0 0 9 (28165436640373) false = box22604_8_gram5_left := by decide +kernel

private def box22604_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram5_run32 0 0 0 9 (28165436640373) true).map Grid.toRows)
private def box22604_8_gram5_right : Option (Grid 12) := box22604_8_gram5_rightRows.map Grid.ofRows
private theorem box22604_8_gram5_right_eq : splitChild? row22604Orientation.signs box22604_8_gram5_run32 0 0 0 9 (28165436640373) true = box22604_8_gram5_right := by decide +kernel

private def box22604_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram5_left.bind (run row22604Orientation.signs 23 0x10a5a195a095a985a1855091a890a1909510a09885a695869186a095a8939863a362a05265326390983091309510))).map Grid.toRows)
private def box22604_8_gram6_run0 : Option (Grid 12) := box22604_8_gram6_run0Rows.map Grid.ofRows
private theorem box22604_8_gram6_run0_eq : (box22604_8_gram5_left.bind (run row22604Orientation.signs 23 0x10a5a195a095a985a1855091a890a1909510a09885a695869186a095a8939863a362a05265326390983091309510)) = box22604_8_gram6_run0 := by decide +kernel

private theorem box22604_8_gram6_run : box22604_8_gram5_left.bind (run row22604Orientation.signs 23 0x10a5a195a095a985a1855091a890a1909510a09885a695869186a095a8939863a362a05265326390983091309510) = box22604_8_gram6_run0 :=
  box22604_8_gram6_run0_eq

def box22604_8_gram6 : Tree 12 := .close 23 0x10a5a195a095a985a1855091a890a1909510a09885a695869186a095a8939863a362a05265326390983091309510
private theorem box22604_8_gram6_checked : box22604_8_gram6.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box22604_8_gram6_run (by decide +kernel)

private def box22604_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram5_right.bind (run row22604Orientation.signs 5 0x85a6a890a095a0529510))).map Grid.toRows)
private def box22604_8_gram7_run0 : Option (Grid 12) := box22604_8_gram7_run0Rows.map Grid.ofRows
private theorem box22604_8_gram7_run0_eq : (box22604_8_gram5_right.bind (run row22604Orientation.signs 5 0x85a6a890a095a0529510)) = box22604_8_gram7_run0 := by decide +kernel

private theorem box22604_8_gram7_run : box22604_8_gram5_right.bind (run row22604Orientation.signs 5 0x85a6a890a095a0529510) = box22604_8_gram7_run0 :=
  box22604_8_gram7_run0_eq

def box22604_8_gram7 : Tree 12 := .close 5 0x85a6a890a095a0529510
private theorem box22604_8_gram7_checked : box22604_8_gram7.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box22604_8_gram7_run (by decide +kernel)

def box22604_8_gram5 : Tree 12 := .split 34 0xa3b89586a2656582b38285329830b28782969283813280329830829692838032829692839830829692838032829692839830829692839863635261528032502192302130 0 9 (28165436640373) box22604_8_gram6 box22604_8_gram7
private theorem box22604_8_gram5_checked : box22604_8_gram5.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box22604_8_gram5_run box22604_8_gram5_left_eq box22604_8_gram5_right_eq box22604_8_gram6_checked box22604_8_gram7_checked

private def box22604_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram4_right.bind (run row22604Orientation.signs 17 0x85a6a895658485648493986395434362635285328432325154314231632153212130))).map Grid.toRows)
private def box22604_8_gram8_run0 : Option (Grid 12) := box22604_8_gram8_run0Rows.map Grid.ofRows
private theorem box22604_8_gram8_run0_eq : (box22604_8_gram4_right.bind (run row22604Orientation.signs 17 0x85a6a895658485648493986395434362635285328432325154314231632153212130)) = box22604_8_gram8_run0 := by decide +kernel

private theorem box22604_8_gram8_run : box22604_8_gram4_right.bind (run row22604Orientation.signs 17 0x85a6a895658485648493986395434362635285328432325154314231632153212130) = box22604_8_gram8_run0 :=
  box22604_8_gram8_run0_eq

def box22604_8_gram8 : Tree 12 := .close 17 0x85a6a895658485648493986395434362635285328432325154314231632153212130
private theorem box22604_8_gram8_checked : box22604_8_gram8.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box22604_8_gram8_run (by decide +kernel)

def box22604_8_gram4 : Tree 12 := .split 19 0x95866582853285a6658282969830853280326190916061949863956264906390439092309130 2 3 (28494474295653) box22604_8_gram5 box22604_8_gram8
private theorem box22604_8_gram4_checked : box22604_8_gram4.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box22604_8_gram4_run box22604_8_gram4_left_eq box22604_8_gram4_right_eq box22604_8_gram5_checked box22604_8_gram8_checked

private def box22604_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram3_right.bind (run row22604Orientation.signs 6 0x654054716174976443909140))).map Grid.toRows)
private def box22604_8_gram9_run0 : Option (Grid 12) := box22604_8_gram9_run0Rows.map Grid.ofRows
private theorem box22604_8_gram9_run0_eq : (box22604_8_gram3_right.bind (run row22604Orientation.signs 6 0x654054716174976443909140)) = box22604_8_gram9_run0 := by decide +kernel

private theorem box22604_8_gram9_run : box22604_8_gram3_right.bind (run row22604Orientation.signs 6 0x654054716174976443909140) = box22604_8_gram9_run0 :=
  box22604_8_gram9_run0_eq

private def box22604_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram9_run0 0 0 2 3 (28494474295653) false).map Grid.toRows)
private def box22604_8_gram9_left : Option (Grid 12) := box22604_8_gram9_leftRows.map Grid.ofRows
private theorem box22604_8_gram9_left_eq : splitChild? row22604Orientation.signs box22604_8_gram9_run0 0 0 2 3 (28494474295653) false = box22604_8_gram9_left := by decide +kernel

private def box22604_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram9_run0 0 0 2 3 (28494474295653) true).map Grid.toRows)
private def box22604_8_gram9_right : Option (Grid 12) := box22604_8_gram9_rightRows.map Grid.ofRows
private theorem box22604_8_gram9_right_eq : splitChild? row22604Orientation.signs box22604_8_gram9_run0 0 0 2 3 (28494474295653) true = box22604_8_gram9_right := by decide +kernel

private def box22604_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram9_left.bind (run row22604Orientation.signs 23 0x71949764974140316490439071944031439075329741403173217394719443919130916063526152813280322130))).map Grid.toRows)
private def box22604_8_gram10_run0 : Option (Grid 12) := box22604_8_gram10_run0Rows.map Grid.ofRows
private theorem box22604_8_gram10_run0_eq : (box22604_8_gram9_left.bind (run row22604Orientation.signs 23 0x71949764974140316490439071944031439075329741403173217394719443919130916063526152813280322130)) = box22604_8_gram10_run0 := by decide +kernel

private theorem box22604_8_gram10_run : box22604_8_gram9_left.bind (run row22604Orientation.signs 23 0x71949764974140316490439071944031439075329741403173217394719443919130916063526152813280322130) = box22604_8_gram10_run0 :=
  box22604_8_gram10_run0_eq

private def box22604_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram10_run0 0 0 0 9 (40034241124936) false).map Grid.toRows)
private def box22604_8_gram10_left : Option (Grid 12) := box22604_8_gram10_leftRows.map Grid.ofRows
private theorem box22604_8_gram10_left_eq : splitChild? row22604Orientation.signs box22604_8_gram10_run0 0 0 0 9 (40034241124936) false = box22604_8_gram10_left := by decide +kernel

private def box22604_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram10_run0 0 0 0 9 (40034241124936) true).map Grid.toRows)
private def box22604_8_gram10_right : Option (Grid 12) := box22604_8_gram10_rightRows.map Grid.ofRows
private theorem box22604_8_gram10_right_eq : splitChild? row22604Orientation.signs box22604_8_gram10_run0 0 0 0 9 (40034241124936) true = box22604_8_gram10_right := by decide +kernel

private def box22604_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram10_left.bind (run row22604Orientation.signs 32 0x85baa895985395415431439085bab5a9b9749764b983b573b382b532b43297419541534154314231403173216490439071949764b273b38254714031732164904390829671949764b273b38240317321649043909830b28771949764853280329741403187216490439082967194976481939863956297414031649063904390983092309130))).map Grid.toRows)
private def box22604_8_gram11_run0 : Option (Grid 12) := box22604_8_gram11_run0Rows.map Grid.ofRows
private theorem box22604_8_gram11_run0_eq : (box22604_8_gram10_left.bind (run row22604Orientation.signs 32 0x85baa895985395415431439085bab5a9b9749764b983b573b382b532b43297419541534154314231403173216490439071949764b273b38254714031732164904390829671949764b273b38240317321649043909830b28771949764853280329741403187216490439082967194976481939863956297414031649063904390983092309130)) = box22604_8_gram11_run0 := by decide +kernel

private def box22604_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram11_run0.bind (run row22604Orientation.signs 32 0x85baa895985395415431439085bab5a9b9749764b983b573b382b532b43297419541534154314231403173216490439071949764b273b3825471403173216490439082967194))).map Grid.toRows)
private def box22604_8_gram11_run32 : Option (Grid 12) := box22604_8_gram11_run32Rows.map Grid.ofRows
private theorem box22604_8_gram11_run32_eq : (box22604_8_gram11_run0.bind (run row22604Orientation.signs 32 0x85baa895985395415431439085bab5a9b9749764b983b573b382b532b43297419541534154314231403173216490439071949764b273b3825471403173216490439082967194)) = box22604_8_gram11_run32 := by decide +kernel

private def box22604_8_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram11_run32.bind (run row22604Orientation.signs 3 0x85baa8959853))).map Grid.toRows)
private def box22604_8_gram11_run64 : Option (Grid 12) := box22604_8_gram11_run64Rows.map Grid.ofRows
private theorem box22604_8_gram11_run64_eq : (box22604_8_gram11_run32.bind (run row22604Orientation.signs 3 0x85baa8959853)) = box22604_8_gram11_run64 := by decide +kernel

private theorem box22604_8_gram11_run : box22604_8_gram10_left.bind (run row22604Orientation.signs 67 0x85baa895985395415431439085bab5a9b9749764b983b573b382b532b43297419541534154314231403173216490439071949764b273b38254714031732164904390829671949764b273b38240317321649043909830b28771949764853280329741403187216490439082967194976481939863956297414031649063904390983092309130) = box22604_8_gram11_run64 :=
  run_from_eq row22604Orientation.signs 32 35 0x85baa895985395415431439085bab5a9b9749764b983b573b382b532b43297419541534154314231403173216490439071949764b273b38254714031732164904390829671949764b273b38240317321649043909830b28771949764853280329741403187216490439082967194976481939863956297414031649063904390983092309130 box22604_8_gram11_run0_eq (run_from_eq row22604Orientation.signs 32 3 0x85baa895985395415431439085bab5a9b9749764b983b573b382b532b43297419541534154314231403173216490439071949764b273b3825471403173216490439082967194 box22604_8_gram11_run32_eq (box22604_8_gram11_run64_eq))

def box22604_8_gram11 : Tree 12 := .close 67 0x85baa895985395415431439085bab5a9b9749764b983b573b382b532b43297419541534154314231403173216490439071949764b273b38254714031732164904390829671949764b273b38240317321649043909830b28771949764853280329741403187216490439082967194976481939863956297414031649063904390983092309130
private theorem box22604_8_gram11_checked : box22604_8_gram11.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box22604_8_gram11_run (by decide +kernel)

private def box22604_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram10_right.bind (run row22604Orientation.signs 32 0xa795a095a275a0529541a795a275547197419541543140314390a795719454719741954154314031439040314390a296719497646193403164906390439092309130))).map Grid.toRows)
private def box22604_8_gram12_run0 : Option (Grid 12) := box22604_8_gram12_run0Rows.map Grid.ofRows
private theorem box22604_8_gram12_run0_eq : (box22604_8_gram10_right.bind (run row22604Orientation.signs 32 0xa795a095a275a0529541a795a275547197419541543140314390a795719454719741954154314031439040314390a296719497646193403164906390439092309130)) = box22604_8_gram12_run0 := by decide +kernel

private def box22604_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram12_run0.bind (run row22604Orientation.signs 1 0xa795))).map Grid.toRows)
private def box22604_8_gram12_run32 : Option (Grid 12) := box22604_8_gram12_run32Rows.map Grid.ofRows
private theorem box22604_8_gram12_run32_eq : (box22604_8_gram12_run0.bind (run row22604Orientation.signs 1 0xa795)) = box22604_8_gram12_run32 := by decide +kernel

private theorem box22604_8_gram12_run : box22604_8_gram10_right.bind (run row22604Orientation.signs 33 0xa795a095a275a0529541a795a275547197419541543140314390a795719454719741954154314031439040314390a296719497646193403164906390439092309130) = box22604_8_gram12_run32 :=
  run_from_eq row22604Orientation.signs 32 1 0xa795a095a275a0529541a795a275547197419541543140314390a795719454719741954154314031439040314390a296719497646193403164906390439092309130 box22604_8_gram12_run0_eq (box22604_8_gram12_run32_eq)

private def box22604_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram12_run32 0 0 2 3 (25362754346872) false).map Grid.toRows)
private def box22604_8_gram12_left : Option (Grid 12) := box22604_8_gram12_leftRows.map Grid.ofRows
private theorem box22604_8_gram12_left_eq : splitChild? row22604Orientation.signs box22604_8_gram12_run32 0 0 2 3 (25362754346872) false = box22604_8_gram12_left := by decide +kernel

private def box22604_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram12_run32 0 0 2 3 (25362754346872) true).map Grid.toRows)
private def box22604_8_gram12_right : Option (Grid 12) := box22604_8_gram12_rightRows.map Grid.ofRows
private theorem box22604_8_gram12_right_eq : splitChild? row22604Orientation.signs box22604_8_gram12_run32 0 0 2 3 (25362754346872) true = box22604_8_gram12_right := by decide +kernel

private def box22604_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram12_left.bind (run row22604Orientation.signs 10 0x8253853285a6a8906540a0959562502192302130))).map Grid.toRows)
private def box22604_8_gram13_run0 : Option (Grid 12) := box22604_8_gram13_run0Rows.map Grid.ofRows
private theorem box22604_8_gram13_run0_eq : (box22604_8_gram12_left.bind (run row22604Orientation.signs 10 0x8253853285a6a8906540a0959562502192302130)) = box22604_8_gram13_run0 := by decide +kernel

private theorem box22604_8_gram13_run : box22604_8_gram12_left.bind (run row22604Orientation.signs 10 0x8253853285a6a8906540a0959562502192302130) = box22604_8_gram13_run0 :=
  box22604_8_gram13_run0_eq

def box22604_8_gram13 : Tree 12 := .close 10 0x8253853285a6a8906540a0959562502192302130
private theorem box22604_8_gram13_checked : box22604_8_gram13.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box22604_8_gram13_run (by decide +kernel)

private def box22604_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram12_right.bind (run row22604Orientation.signs 32 0xb2a3b273a253b382a382a8909860b287a2968296a395a295a095a275a35498639562a3626352983287327532803282619531543192318721732153215021a490439092302130))).map Grid.toRows)
private def box22604_8_gram14_run0 : Option (Grid 12) := box22604_8_gram14_run0Rows.map Grid.ofRows
private theorem box22604_8_gram14_run0_eq : (box22604_8_gram12_right.bind (run row22604Orientation.signs 32 0xb2a3b273a253b382a382a8909860b287a2968296a395a295a095a275a35498639562a3626352983287327532803282619531543192318721732153215021a490439092302130)) = box22604_8_gram14_run0 := by decide +kernel

private def box22604_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram14_run0.bind (run row22604Orientation.signs 3 0xb2a3b273a253))).map Grid.toRows)
private def box22604_8_gram14_run32 : Option (Grid 12) := box22604_8_gram14_run32Rows.map Grid.ofRows
private theorem box22604_8_gram14_run32_eq : (box22604_8_gram14_run0.bind (run row22604Orientation.signs 3 0xb2a3b273a253)) = box22604_8_gram14_run32 := by decide +kernel

private theorem box22604_8_gram14_run : box22604_8_gram12_right.bind (run row22604Orientation.signs 35 0xb2a3b273a253b382a382a8909860b287a2968296a395a295a095a275a35498639562a3626352983287327532803282619531543192318721732153215021a490439092302130) = box22604_8_gram14_run32 :=
  run_from_eq row22604Orientation.signs 32 3 0xb2a3b273a253b382a382a8909860b287a2968296a395a295a095a275a35498639562a3626352983287327532803282619531543192318721732153215021a490439092302130 box22604_8_gram14_run0_eq (box22604_8_gram14_run32_eq)

def box22604_8_gram14 : Tree 12 := .close 35 0xb2a3b273a253b382a382a8909860b287a2968296a395a295a095a275a35498639562a3626352983287327532803282619531543192318721732153215021a490439092302130
private theorem box22604_8_gram14_checked : box22604_8_gram14.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box22604_8_gram14_run (by decide +kernel)

def box22604_8_gram12 : Tree 12 := .split 33 0xa795a095a275a0529541a795a275547197419541543140314390a795719454719741954154314031439040314390a296719497646193403164906390439092309130 2 3 (25362754346872) box22604_8_gram13 box22604_8_gram14
private theorem box22604_8_gram12_checked : box22604_8_gram12.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box22604_8_gram12_run box22604_8_gram12_left_eq box22604_8_gram12_right_eq box22604_8_gram13_checked box22604_8_gram14_checked

def box22604_8_gram10 : Tree 12 := .split 23 0x71949764974140316490439071944031439075329741403173217394719443919130916063526152813280322130 0 9 (40034241124936) box22604_8_gram11 box22604_8_gram12
private theorem box22604_8_gram10_checked : box22604_8_gram10.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box22604_8_gram10_run box22604_8_gram10_left_eq box22604_8_gram10_right_eq box22604_8_gram11_checked box22604_8_gram12_checked

private def box22604_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram9_right.bind (run row22604Orientation.signs 29 0x95a8958698a5a8959562983285328261325195319231852161909860654095309130213061202153916281326132803232515321502192302130))).map Grid.toRows)
private def box22604_8_gram15_run0 : Option (Grid 12) := box22604_8_gram15_run0Rows.map Grid.ofRows
private theorem box22604_8_gram15_run0_eq : (box22604_8_gram9_right.bind (run row22604Orientation.signs 29 0x95a8958698a5a8959562983285328261325195319231852161909860654095309130213061202153916281326132803232515321502192302130)) = box22604_8_gram15_run0 := by decide +kernel

private theorem box22604_8_gram15_run : box22604_8_gram9_right.bind (run row22604Orientation.signs 29 0x95a8958698a5a8959562983285328261325195319231852161909860654095309130213061202153916281326132803232515321502192302130) = box22604_8_gram15_run0 :=
  box22604_8_gram15_run0_eq

def box22604_8_gram15 : Tree 12 := .close 29 0x95a8958698a5a8959562983285328261325195319231852161909860654095309130213061202153916281326132803232515321502192302130
private theorem box22604_8_gram15_checked : box22604_8_gram15.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box22604_8_gram15_run (by decide +kernel)

def box22604_8_gram9 : Tree 12 := .split 6 0x654054716174976443909140 2 3 (28494474295653) box22604_8_gram10 box22604_8_gram15
private theorem box22604_8_gram9_checked : box22604_8_gram9.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box22604_8_gram9_run box22604_8_gram9_left_eq box22604_8_gram9_right_eq box22604_8_gram10_checked box22604_8_gram15_checked

def box22604_8_gram3 : Tree 12 := .split 4 0x2153635261522130 0 9 (34099838882655) box22604_8_gram4 box22604_8_gram9
private theorem box22604_8_gram3_checked : box22604_8_gram3.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box22604_8_gram3_run box22604_8_gram3_left_eq box22604_8_gram3_right_eq box22604_8_gram4_checked box22604_8_gram9_checked

private def box22604_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram2_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_8_gram16_run0 : Option (Grid 12) := box22604_8_gram16_run0Rows.map Grid.ofRows
private theorem box22604_8_gram16_run0_eq : (box22604_8_gram2_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_8_gram16_run0 := by decide +kernel

private theorem box22604_8_gram16_run : box22604_8_gram2_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_8_gram16_run0 :=
  box22604_8_gram16_run0_eq

def box22604_8_gram16 : Tree 12 := .close 2 0x50212130
private theorem box22604_8_gram16_checked : box22604_8_gram16.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box22604_8_gram16_run (by decide +kernel)

def box22604_8_gram2 : Tree 12 := .split 2 0x65406490 2 3 (34757914193214) box22604_8_gram3 box22604_8_gram16
private theorem box22604_8_gram2_checked : box22604_8_gram2.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box22604_8_gram2_run box22604_8_gram2_left_eq box22604_8_gram2_right_eq box22604_8_gram3_checked box22604_8_gram16_checked

private def box22604_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram1_right.bind (run row22604Orientation.signs 7 0x5471719443919130976464909140))).map Grid.toRows)
private def box22604_8_gram17_run0 : Option (Grid 12) := box22604_8_gram17_run0Rows.map Grid.ofRows
private theorem box22604_8_gram17_run0_eq : (box22604_8_gram1_right.bind (run row22604Orientation.signs 7 0x5471719443919130976464909140)) = box22604_8_gram17_run0 := by decide +kernel

private theorem box22604_8_gram17_run : box22604_8_gram1_right.bind (run row22604Orientation.signs 7 0x5471719443919130976464909140) = box22604_8_gram17_run0 :=
  box22604_8_gram17_run0_eq

private def box22604_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram17_run0 0 0 2 3 (34757914193214) false).map Grid.toRows)
private def box22604_8_gram17_left : Option (Grid 12) := box22604_8_gram17_leftRows.map Grid.ofRows
private theorem box22604_8_gram17_left_eq : splitChild? row22604Orientation.signs box22604_8_gram17_run0 0 0 2 3 (34757914193214) false = box22604_8_gram17_left := by decide +kernel

private def box22604_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram17_run0 0 0 2 3 (34757914193214) true).map Grid.toRows)
private def box22604_8_gram17_right : Option (Grid 12) := box22604_8_gram17_rightRows.map Grid.ofRows
private theorem box22604_8_gram17_right_eq : splitChild? row22604Orientation.signs box22604_8_gram17_run0 0 0 2 3 (34757914193214) true = box22604_8_gram17_right := by decide +kernel

private def box22604_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram17_left.bind (run row22604Orientation.signs 1 0x8032))).map Grid.toRows)
private def box22604_8_gram18_run0 : Option (Grid 12) := box22604_8_gram18_run0Rows.map Grid.ofRows
private theorem box22604_8_gram18_run0_eq : (box22604_8_gram17_left.bind (run row22604Orientation.signs 1 0x8032)) = box22604_8_gram18_run0 := by decide +kernel

private theorem box22604_8_gram18_run : box22604_8_gram17_left.bind (run row22604Orientation.signs 1 0x8032) = box22604_8_gram18_run0 :=
  box22604_8_gram18_run0_eq

private def box22604_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram18_run0 0 0 0 9 (57837447851781) false).map Grid.toRows)
private def box22604_8_gram18_left : Option (Grid 12) := box22604_8_gram18_leftRows.map Grid.ofRows
private theorem box22604_8_gram18_left_eq : splitChild? row22604Orientation.signs box22604_8_gram18_run0 0 0 0 9 (57837447851781) false = box22604_8_gram18_left := by decide +kernel

private def box22604_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram18_run0 0 0 0 9 (57837447851781) true).map Grid.toRows)
private def box22604_8_gram18_right : Option (Grid 12) := box22604_8_gram18_rightRows.map Grid.ofRows
private theorem box22604_8_gram18_right_eq : splitChild? row22604Orientation.signs box22604_8_gram18_run0 0 0 0 9 (57837447851781) true = box22604_8_gram18_right := by decide +kernel

private def box22604_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram18_left.bind (run row22604Orientation.signs 13 0x40314390a052954140314390a275215375327341403143909130))).map Grid.toRows)
private def box22604_8_gram19_run0 : Option (Grid 12) := box22604_8_gram19_run0Rows.map Grid.ofRows
private theorem box22604_8_gram19_run0_eq : (box22604_8_gram18_left.bind (run row22604Orientation.signs 13 0x40314390a052954140314390a275215375327341403143909130)) = box22604_8_gram19_run0 := by decide +kernel

private theorem box22604_8_gram19_run : box22604_8_gram18_left.bind (run row22604Orientation.signs 13 0x40314390a052954140314390a275215375327341403143909130) = box22604_8_gram19_run0 :=
  box22604_8_gram19_run0_eq

private def box22604_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram19_run0 0 0 2 3 (28494474295653) false).map Grid.toRows)
private def box22604_8_gram19_left : Option (Grid 12) := box22604_8_gram19_leftRows.map Grid.ofRows
private theorem box22604_8_gram19_left_eq : splitChild? row22604Orientation.signs box22604_8_gram19_run0 0 0 2 3 (28494474295653) false = box22604_8_gram19_left := by decide +kernel

private def box22604_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram19_run0 0 0 2 3 (28494474295653) true).map Grid.toRows)
private def box22604_8_gram19_right : Option (Grid 12) := box22604_8_gram19_rightRows.map Grid.ofRows
private theorem box22604_8_gram19_right_eq : splitChild? row22604Orientation.signs box22604_8_gram19_run0 0 0 2 3 (28494474295653) true = box22604_8_gram19_right := by decide +kernel

private def box22604_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram19_left.bind (run row22604Orientation.signs 7 0xa052a29663525021654092302130))).map Grid.toRows)
private def box22604_8_gram20_run0 : Option (Grid 12) := box22604_8_gram20_run0Rows.map Grid.ofRows
private theorem box22604_8_gram20_run0_eq : (box22604_8_gram19_left.bind (run row22604Orientation.signs 7 0xa052a29663525021654092302130)) = box22604_8_gram20_run0 := by decide +kernel

private theorem box22604_8_gram20_run : box22604_8_gram19_left.bind (run row22604Orientation.signs 7 0xa052a29663525021654092302130) = box22604_8_gram20_run0 :=
  box22604_8_gram20_run0_eq

private def box22604_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram20_run0 0 0 0 9 (51903045609499) false).map Grid.toRows)
private def box22604_8_gram20_left : Option (Grid 12) := box22604_8_gram20_leftRows.map Grid.ofRows
private theorem box22604_8_gram20_left_eq : splitChild? row22604Orientation.signs box22604_8_gram20_run0 0 0 0 9 (51903045609499) false = box22604_8_gram20_left := by decide +kernel

private def box22604_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_8_gram20_run0 0 0 0 9 (51903045609499) true).map Grid.toRows)
private def box22604_8_gram20_right : Option (Grid 12) := box22604_8_gram20_rightRows.map Grid.ofRows
private theorem box22604_8_gram20_right_eq : splitChild? row22604Orientation.signs box22604_8_gram20_run0 0 0 0 9 (51903045609499) true = box22604_8_gram20_right := by decide +kernel

private def box22604_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram20_left.bind (run row22604Orientation.signs 24 0xa283a853a25382535382a832853285a6a386a395954153415431a890a3606540a0954391954154316490639043909130))).map Grid.toRows)
private def box22604_8_gram21_run0 : Option (Grid 12) := box22604_8_gram21_run0Rows.map Grid.ofRows
private theorem box22604_8_gram21_run0_eq : (box22604_8_gram20_left.bind (run row22604Orientation.signs 24 0xa283a853a25382535382a832853285a6a386a395954153415431a890a3606540a0954391954154316490639043909130)) = box22604_8_gram21_run0 := by decide +kernel

private theorem box22604_8_gram21_run : box22604_8_gram20_left.bind (run row22604Orientation.signs 24 0xa283a853a25382535382a832853285a6a386a395954153415431a890a3606540a0954391954154316490639043909130) = box22604_8_gram21_run0 :=
  box22604_8_gram21_run0_eq

def box22604_8_gram21 : Tree 12 := .close 24 0xa283a853a25382535382a832853285a6a386a395954153415431a890a3606540a0954391954154316490639043909130
private theorem box22604_8_gram21_checked : box22604_8_gram21.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box22604_8_gram21_run (by decide +kernel)

private def box22604_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram20_right.bind (run row22604Orientation.signs 14 0xa283a253a832a386a395a890a360a296a09595415431439092309130))).map Grid.toRows)
private def box22604_8_gram22_run0 : Option (Grid 12) := box22604_8_gram22_run0Rows.map Grid.ofRows
private theorem box22604_8_gram22_run0_eq : (box22604_8_gram20_right.bind (run row22604Orientation.signs 14 0xa283a253a832a386a395a890a360a296a09595415431439092309130)) = box22604_8_gram22_run0 := by decide +kernel

private theorem box22604_8_gram22_run : box22604_8_gram20_right.bind (run row22604Orientation.signs 14 0xa283a253a832a386a395a890a360a296a09595415431439092309130) = box22604_8_gram22_run0 :=
  box22604_8_gram22_run0_eq

def box22604_8_gram22 : Tree 12 := .close 14 0xa283a253a832a386a395a890a360a296a09595415431439092309130
private theorem box22604_8_gram22_checked : box22604_8_gram22.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box22604_8_gram22_run (by decide +kernel)

def box22604_8_gram20 : Tree 12 := .split 7 0xa052a29663525021654092302130 0 9 (51903045609499) box22604_8_gram21 box22604_8_gram22
private theorem box22604_8_gram20_checked : box22604_8_gram20.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box22604_8_gram20_run box22604_8_gram20_left_eq box22604_8_gram20_right_eq box22604_8_gram21_checked box22604_8_gram22_checked

private def box22604_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram19_right.bind (run row22604Orientation.signs 32 0xa283a253a38232515321a890a390a290a9809860a3409230213053208296a386a295a0952153a362635298328032503232519531923153215021a490439065402130))).map Grid.toRows)
private def box22604_8_gram23_run0 : Option (Grid 12) := box22604_8_gram23_run0Rows.map Grid.ofRows
private theorem box22604_8_gram23_run0_eq : (box22604_8_gram19_right.bind (run row22604Orientation.signs 32 0xa283a253a38232515321a890a390a290a9809860a3409230213053208296a386a295a0952153a362635298328032503232519531923153215021a490439065402130)) = box22604_8_gram23_run0 := by decide +kernel

private def box22604_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram23_run0.bind (run row22604Orientation.signs 1 0xa283))).map Grid.toRows)
private def box22604_8_gram23_run32 : Option (Grid 12) := box22604_8_gram23_run32Rows.map Grid.ofRows
private theorem box22604_8_gram23_run32_eq : (box22604_8_gram23_run0.bind (run row22604Orientation.signs 1 0xa283)) = box22604_8_gram23_run32 := by decide +kernel

private theorem box22604_8_gram23_run : box22604_8_gram19_right.bind (run row22604Orientation.signs 33 0xa283a253a38232515321a890a390a290a9809860a3409230213053208296a386a295a0952153a362635298328032503232519531923153215021a490439065402130) = box22604_8_gram23_run32 :=
  run_from_eq row22604Orientation.signs 32 1 0xa283a253a38232515321a890a390a290a9809860a3409230213053208296a386a295a0952153a362635298328032503232519531923153215021a490439065402130 box22604_8_gram23_run0_eq (box22604_8_gram23_run32_eq)

def box22604_8_gram23 : Tree 12 := .close 33 0xa283a253a38232515321a890a390a290a9809860a3409230213053208296a386a295a0952153a362635298328032503232519531923153215021a490439065402130
private theorem box22604_8_gram23_checked : box22604_8_gram23.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box22604_8_gram23_run (by decide +kernel)

def box22604_8_gram19 : Tree 12 := .split 13 0x40314390a052954140314390a275215375327341403143909130 2 3 (28494474295653) box22604_8_gram20 box22604_8_gram23
private theorem box22604_8_gram19_checked : box22604_8_gram19.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box22604_8_gram19_run box22604_8_gram19_left_eq box22604_8_gram19_right_eq box22604_8_gram20_checked box22604_8_gram23_checked

private def box22604_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram18_right.bind (run row22604Orientation.signs 29 0xa283a253a386a395a354a890a460a360a09595419531543150316352a052547153416540a296a275719475324391974173416390439092309130))).map Grid.toRows)
private def box22604_8_gram24_run0 : Option (Grid 12) := box22604_8_gram24_run0Rows.map Grid.ofRows
private theorem box22604_8_gram24_run0_eq : (box22604_8_gram18_right.bind (run row22604Orientation.signs 29 0xa283a253a386a395a354a890a460a360a09595419531543150316352a052547153416540a296a275719475324391974173416390439092309130)) = box22604_8_gram24_run0 := by decide +kernel

private theorem box22604_8_gram24_run : box22604_8_gram18_right.bind (run row22604Orientation.signs 29 0xa283a253a386a395a354a890a460a360a09595419531543150316352a052547153416540a296a275719475324391974173416390439092309130) = box22604_8_gram24_run0 :=
  box22604_8_gram24_run0_eq

def box22604_8_gram24 : Tree 12 := .close 29 0xa283a253a386a395a354a890a460a360a09595419531543150316352a052547153416540a296a275719475324391974173416390439092309130
private theorem box22604_8_gram24_checked : box22604_8_gram24.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box22604_8_gram24_run (by decide +kernel)

def box22604_8_gram18 : Tree 12 := .split 1 0x8032 0 9 (57837447851781) box22604_8_gram19 box22604_8_gram24
private theorem box22604_8_gram18_checked : box22604_8_gram18.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box22604_8_gram18_run box22604_8_gram18_left_eq box22604_8_gram18_right_eq box22604_8_gram19_checked box22604_8_gram24_checked

private def box22604_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram17_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_8_gram25_run0 : Option (Grid 12) := box22604_8_gram25_run0Rows.map Grid.ofRows
private theorem box22604_8_gram25_run0_eq : (box22604_8_gram17_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_8_gram25_run0 := by decide +kernel

private theorem box22604_8_gram25_run : box22604_8_gram17_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_8_gram25_run0 :=
  box22604_8_gram25_run0_eq

def box22604_8_gram25 : Tree 12 := .close 2 0x50212130
private theorem box22604_8_gram25_checked : box22604_8_gram25.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box22604_8_gram25_run (by decide +kernel)

def box22604_8_gram17 : Tree 12 := .split 7 0x5471719443919130976464909140 2 3 (34757914193214) box22604_8_gram18 box22604_8_gram25
private theorem box22604_8_gram17_checked : box22604_8_gram17.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box22604_8_gram17_run box22604_8_gram17_left_eq box22604_8_gram17_right_eq box22604_8_gram18_checked box22604_8_gram25_checked

def box22604_8_gram1 : Tree 12 := .split 2 0x50212130 0 9 (45968643367218) box22604_8_gram2 box22604_8_gram17
private theorem box22604_8_gram1_checked : box22604_8_gram1.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box22604_8_gram1_run box22604_8_gram1_left_eq box22604_8_gram1_right_eq box22604_8_gram2_checked box22604_8_gram17_checked

private def box22604_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_8_gram0_right.bind (run row22604Orientation.signs 1 0x3120))).map Grid.toRows)
private def box22604_8_gram26_run0 : Option (Grid 12) := box22604_8_gram26_run0Rows.map Grid.ofRows
private theorem box22604_8_gram26_run0_eq : (box22604_8_gram0_right.bind (run row22604Orientation.signs 1 0x3120)) = box22604_8_gram26_run0 := by decide +kernel

private theorem box22604_8_gram26_run : box22604_8_gram0_right.bind (run row22604Orientation.signs 1 0x3120) = box22604_8_gram26_run0 :=
  box22604_8_gram26_run0_eq

def box22604_8_gram26 : Tree 12 := .close 1 0x3120
private theorem box22604_8_gram26_checked : box22604_8_gram26.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box22604_8_gram26_run (by decide +kernel)

def box22604_8_gram0 : Tree 12 := .split 13 0x7154215354713210a4962153a8b2718273518531649032802130 2 3 (47284793988336) box22604_8_gram1 box22604_8_gram26
private theorem box22604_8_gram0_checked : box22604_8_gram0.checkToFrom row22604Orientation.signs (fun _ => false) box22604_8_start = true :=
  Tree.checkToFrom_split_eq box22604_8_gram0_run box22604_8_gram0_left_eq box22604_8_gram0_right_eq box22604_8_gram1_checked box22604_8_gram26_checked

def box22604_8 : CoherenceTree 12 := .box box22604_8_gram0

theorem box22604_8_checked : box22604_8.withAngles row22604Pattern row22604Orientation.signs row22604Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22604Pattern) (s := row22604Orientation.signs) (cuts := row22604Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box22604_8_gram0)
    box22604_8_start_eq box22604_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
