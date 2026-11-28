module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27641 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27641_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27641Pattern row27641Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27641_4_start : Option (Grid 12) := box27641_4_startRows.map Grid.ofRows
private theorem box27641_4_start_eq : (some (angleStart row27641Pattern row27641Cuts (205265626766245, 205635062673177))) = box27641_4_start := by decide +kernel

private def box27641_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_start.bind (run row27641Orientation.signs 2 0x91848531))).map Grid.toRows)
private def box27641_4_gram0_run0 : Option (Grid 12) := box27641_4_gram0_run0Rows.map Grid.ofRows
private theorem box27641_4_gram0_run0_eq : (box27641_4_start.bind (run row27641Orientation.signs 2 0x91848531)) = box27641_4_gram0_run0 := by decide +kernel

private theorem box27641_4_gram0_run : box27641_4_start.bind (run row27641Orientation.signs 2 0x91848531) = box27641_4_gram0_run0 :=
  box27641_4_gram0_run0_eq

private def box27641_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram0_run0 0 0 5 9 (-103534397539113) false).map Grid.toRows)
private def box27641_4_gram0_left : Option (Grid 12) := box27641_4_gram0_leftRows.map Grid.ofRows
private theorem box27641_4_gram0_left_eq : splitChild? row27641Orientation.signs box27641_4_gram0_run0 0 0 5 9 (-103534397539113) false = box27641_4_gram0_left := by decide +kernel

private def box27641_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram0_run0 0 0 5 9 (-103534397539113) true).map Grid.toRows)
private def box27641_4_gram0_right : Option (Grid 12) := box27641_4_gram0_rightRows.map Grid.ofRows
private theorem box27641_4_gram0_right_eq : splitChild? row27641Orientation.signs box27641_4_gram0_run0 0 0 5 9 (-103534397539113) true = box27641_4_gram0_right := by decide +kernel

private def box27641_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram0_left.bind (run row27641Orientation.signs 23 0xa89797a87398a84197a8a89771a5a395a195a84195ba97a8a195ba53a34195ba75a9a9b5ba95a3954395a1959153))).map Grid.toRows)
private def box27641_4_gram1_run0 : Option (Grid 12) := box27641_4_gram1_run0Rows.map Grid.ofRows
private theorem box27641_4_gram1_run0_eq : (box27641_4_gram0_left.bind (run row27641Orientation.signs 23 0xa89797a87398a84197a8a89771a5a395a195a84195ba97a8a195ba53a34195ba75a9a9b5ba95a3954395a1959153)) = box27641_4_gram1_run0 := by decide +kernel

private theorem box27641_4_gram1_run : box27641_4_gram0_left.bind (run row27641Orientation.signs 23 0xa89797a87398a84197a8a89771a5a395a195a84195ba97a8a195ba53a34195ba75a9a9b5ba95a3954395a1959153) = box27641_4_gram1_run0 :=
  box27641_4_gram1_run0_eq

private def box27641_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram1_run0 0 0 1 9 (96563697165873) false).map Grid.toRows)
private def box27641_4_gram1_left : Option (Grid 12) := box27641_4_gram1_leftRows.map Grid.ofRows
private theorem box27641_4_gram1_left_eq : splitChild? row27641Orientation.signs box27641_4_gram1_run0 0 0 1 9 (96563697165873) false = box27641_4_gram1_left := by decide +kernel

private def box27641_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram1_run0 0 0 1 9 (96563697165873) true).map Grid.toRows)
private def box27641_4_gram1_right : Option (Grid 12) := box27641_4_gram1_rightRows.map Grid.ofRows
private theorem box27641_4_gram1_right_eq : splitChild? row27641Orientation.signs box27641_4_gram1_run0 0 0 1 9 (96563697165873) true = box27641_4_gram1_right := by decide +kernel

private def box27641_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram1_left.bind (run row27641Orientation.signs 8 0x86b9b8a997a8ba53a841a34181939641))).map Grid.toRows)
private def box27641_4_gram2_run0 : Option (Grid 12) := box27641_4_gram2_run0Rows.map Grid.ofRows
private theorem box27641_4_gram2_run0_eq : (box27641_4_gram1_left.bind (run row27641Orientation.signs 8 0x86b9b8a997a8ba53a841a34181939641)) = box27641_4_gram2_run0 := by decide +kernel

private theorem box27641_4_gram2_run : box27641_4_gram1_left.bind (run row27641Orientation.signs 8 0x86b9b8a997a8ba53a841a34181939641) = box27641_4_gram2_run0 :=
  box27641_4_gram2_run0_eq

private def box27641_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram2_run0 0 0 1 9 (72290079314146) false).map Grid.toRows)
private def box27641_4_gram2_left : Option (Grid 12) := box27641_4_gram2_leftRows.map Grid.ofRows
private theorem box27641_4_gram2_left_eq : splitChild? row27641Orientation.signs box27641_4_gram2_run0 0 0 1 9 (72290079314146) false = box27641_4_gram2_left := by decide +kernel

private def box27641_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram2_run0 0 0 1 9 (72290079314146) true).map Grid.toRows)
private def box27641_4_gram2_right : Option (Grid 12) := box27641_4_gram2_rightRows.map Grid.ofRows
private theorem box27641_4_gram2_right_eq : splitChild? row27641Orientation.signs box27641_4_gram2_run0 0 0 1 9 (72290079314146) true = box27641_4_gram2_right := by decide +kernel

private def box27641_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram2_left.bind (run row27641Orientation.signs 12 0x7062709197817681612071a9a19481946094869140919641))).map Grid.toRows)
private def box27641_4_gram3_run0 : Option (Grid 12) := box27641_4_gram3_run0Rows.map Grid.ofRows
private theorem box27641_4_gram3_run0_eq : (box27641_4_gram2_left.bind (run row27641Orientation.signs 12 0x7062709197817681612071a9a19481946094869140919641)) = box27641_4_gram3_run0 := by decide +kernel

private theorem box27641_4_gram3_run : box27641_4_gram2_left.bind (run row27641Orientation.signs 12 0x7062709197817681612071a9a19481946094869140919641) = box27641_4_gram3_run0 :=
  box27641_4_gram3_run0_eq

def box27641_4_gram3 : Tree 12 := .close 12 0x7062709197817681612071a9a19481946094869140919641
private theorem box27641_4_gram3_checked : box27641_4_gram3.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27641_4_gram3_run (by decide +kernel)

private def box27641_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram2_right.bind (run row27641Orientation.signs 14 0x7062768171a970a997a86094719371838691a091a841a19581939031))).map Grid.toRows)
private def box27641_4_gram4_run0 : Option (Grid 12) := box27641_4_gram4_run0Rows.map Grid.ofRows
private theorem box27641_4_gram4_run0_eq : (box27641_4_gram2_right.bind (run row27641Orientation.signs 14 0x7062768171a970a997a86094719371838691a091a841a19581939031)) = box27641_4_gram4_run0 := by decide +kernel

private theorem box27641_4_gram4_run : box27641_4_gram2_right.bind (run row27641Orientation.signs 14 0x7062768171a970a997a86094719371838691a091a841a19581939031) = box27641_4_gram4_run0 :=
  box27641_4_gram4_run0_eq

def box27641_4_gram4 : Tree 12 := .close 14 0x7062768171a970a997a86094719371838691a091a841a19581939031
private theorem box27641_4_gram4_checked : box27641_4_gram4.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box27641_4_gram4_run (by decide +kernel)

def box27641_4_gram2 : Tree 12 := .split 8 0x86b9b8a997a8ba53a841a34181939641 1 9 (72290079314146) box27641_4_gram3 box27641_4_gram4
private theorem box27641_4_gram2_checked : box27641_4_gram2.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27641_4_gram2_run box27641_4_gram2_left_eq box27641_4_gram2_right_eq box27641_4_gram3_checked box27641_4_gram4_checked

private def box27641_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram1_right.bind (run row27641Orientation.signs 32 0x906490a360727062768196718641a3414031a940762086b9b8a970a997a871a8a398a897609490a381937193ba53607276914391a841a3414031b3a971a970a997a8a398a98791a54395965481937193ba5354a1a051a841a341951091a571a5a1958193439150919031))).map Grid.toRows)
private def box27641_4_gram5_run0 : Option (Grid 12) := box27641_4_gram5_run0Rows.map Grid.ofRows
private theorem box27641_4_gram5_run0_eq : (box27641_4_gram1_right.bind (run row27641Orientation.signs 32 0x906490a360727062768196718641a3414031a940762086b9b8a970a997a871a8a398a897609490a381937193ba53607276914391a841a3414031b3a971a970a997a8a398a98791a54395965481937193ba5354a1a051a841a341951091a571a5a1958193439150919031)) = box27641_4_gram5_run0 := by decide +kernel

private def box27641_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram5_run0.bind (run row27641Orientation.signs 21 0x906490a360727062768196718641a3414031a940762086b9b8a970a997a871a8a398a897609490a38193))).map Grid.toRows)
private def box27641_4_gram5_run32 : Option (Grid 12) := box27641_4_gram5_run32Rows.map Grid.ofRows
private theorem box27641_4_gram5_run32_eq : (box27641_4_gram5_run0.bind (run row27641Orientation.signs 21 0x906490a360727062768196718641a3414031a940762086b9b8a970a997a871a8a398a897609490a38193)) = box27641_4_gram5_run32 := by decide +kernel

private theorem box27641_4_gram5_run : box27641_4_gram1_right.bind (run row27641Orientation.signs 53 0x906490a360727062768196718641a3414031a940762086b9b8a970a997a871a8a398a897609490a381937193ba53607276914391a841a3414031b3a971a970a997a8a398a98791a54395965481937193ba5354a1a051a841a341951091a571a5a1958193439150919031) = box27641_4_gram5_run32 :=
  run_from_eq row27641Orientation.signs 32 21 0x906490a360727062768196718641a3414031a940762086b9b8a970a997a871a8a398a897609490a381937193ba53607276914391a841a3414031b3a971a970a997a8a398a98791a54395965481937193ba5354a1a051a841a341951091a571a5a1958193439150919031 box27641_4_gram5_run0_eq (box27641_4_gram5_run32_eq)

def box27641_4_gram5 : Tree 12 := .close 53 0x906490a360727062768196718641a3414031a940762086b9b8a970a997a871a8a398a897609490a381937193ba53607276914391a841a3414031b3a971a970a997a8a398a98791a54395965481937193ba5354a1a051a841a341951091a571a5a1958193439150919031
private theorem box27641_4_gram5_checked : box27641_4_gram5.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27641_4_gram5_run (by decide +kernel)

def box27641_4_gram1 : Tree 12 := .split 23 0xa89797a87398a84197a8a89771a5a395a195a84195ba97a8a195ba53a34195ba75a9a9b5ba95a3954395a1959153 1 9 (96563697165873) box27641_4_gram2 box27641_4_gram5
private theorem box27641_4_gram1_checked : box27641_4_gram1.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27641_4_gram1_run box27641_4_gram1_left_eq box27641_4_gram1_right_eq box27641_4_gram2_checked box27641_4_gram5_checked

private theorem box27641_4_gram6_run : box27641_4_gram0_right.bind (run row27641Orientation.signs 0 0x0) = box27641_4_gram0_right :=
  run_from_zero row27641Orientation.signs 0 box27641_4_gram0_right

private def box27641_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram0_right 0 0 1 9 (126825762067798) false).map Grid.toRows)
private def box27641_4_gram6_left : Option (Grid 12) := box27641_4_gram6_leftRows.map Grid.ofRows
private theorem box27641_4_gram6_left_eq : splitChild? row27641Orientation.signs box27641_4_gram0_right 0 0 1 9 (126825762067798) false = box27641_4_gram6_left := by decide +kernel

private def box27641_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram0_right 0 0 1 9 (126825762067798) true).map Grid.toRows)
private def box27641_4_gram6_right : Option (Grid 12) := box27641_4_gram6_rightRows.map Grid.ofRows
private theorem box27641_4_gram6_right_eq : splitChild? row27641Orientation.signs box27641_4_gram0_right 0 0 1 9 (126825762067798) true = box27641_4_gram6_right := by decide +kernel

private def box27641_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram6_left.bind (run row27641Orientation.signs 3 0xa89797a8a194))).map Grid.toRows)
private def box27641_4_gram7_run0 : Option (Grid 12) := box27641_4_gram7_run0Rows.map Grid.ofRows
private theorem box27641_4_gram7_run0_eq : (box27641_4_gram6_left.bind (run row27641Orientation.signs 3 0xa89797a8a194)) = box27641_4_gram7_run0 := by decide +kernel

private theorem box27641_4_gram7_run : box27641_4_gram6_left.bind (run row27641Orientation.signs 3 0xa89797a8a194) = box27641_4_gram7_run0 :=
  box27641_4_gram7_run0_eq

private def box27641_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram7_run0 0 0 5 9 (-60719668733512) false).map Grid.toRows)
private def box27641_4_gram7_left : Option (Grid 12) := box27641_4_gram7_leftRows.map Grid.ofRows
private theorem box27641_4_gram7_left_eq : splitChild? row27641Orientation.signs box27641_4_gram7_run0 0 0 5 9 (-60719668733512) false = box27641_4_gram7_left := by decide +kernel

private def box27641_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram7_run0 0 0 5 9 (-60719668733512) true).map Grid.toRows)
private def box27641_4_gram7_right : Option (Grid 12) := box27641_4_gram7_rightRows.map Grid.ofRows
private theorem box27641_4_gram7_right_eq : splitChild? row27641Orientation.signs box27641_4_gram7_run0 0 0 5 9 (-60719668733512) true = box27641_4_gram7_right := by decide +kernel

private theorem box27641_4_gram8_run : box27641_4_gram7_left.bind (run row27641Orientation.signs 0 0x0) = box27641_4_gram7_left :=
  run_from_zero row27641Orientation.signs 0 box27641_4_gram7_left

private def box27641_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram7_left 0 0 1 9 (87421111765109) false).map Grid.toRows)
private def box27641_4_gram8_left : Option (Grid 12) := box27641_4_gram8_leftRows.map Grid.ofRows
private theorem box27641_4_gram8_left_eq : splitChild? row27641Orientation.signs box27641_4_gram7_left 0 0 1 9 (87421111765109) false = box27641_4_gram8_left := by decide +kernel

private def box27641_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram7_left 0 0 1 9 (87421111765109) true).map Grid.toRows)
private def box27641_4_gram8_right : Option (Grid 12) := box27641_4_gram8_rightRows.map Grid.ofRows
private theorem box27641_4_gram8_right_eq : splitChild? row27641Orientation.signs box27641_4_gram7_left 0 0 1 9 (87421111765109) true = box27641_4_gram8_right := by decide +kernel

private def box27641_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram8_left.bind (run row27641Orientation.signs 12 0x739897a8a89786b9b8a997a8a051a84196419031a1948193))).map Grid.toRows)
private def box27641_4_gram9_run0 : Option (Grid 12) := box27641_4_gram9_run0Rows.map Grid.ofRows
private theorem box27641_4_gram9_run0_eq : (box27641_4_gram8_left.bind (run row27641Orientation.signs 12 0x739897a8a89786b9b8a997a8a051a84196419031a1948193)) = box27641_4_gram9_run0 := by decide +kernel

private theorem box27641_4_gram9_run : box27641_4_gram8_left.bind (run row27641Orientation.signs 12 0x739897a8a89786b9b8a997a8a051a84196419031a1948193) = box27641_4_gram9_run0 :=
  box27641_4_gram9_run0_eq

private def box27641_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram9_run0 0 0 5 9 (-82127033136313) false).map Grid.toRows)
private def box27641_4_gram9_left : Option (Grid 12) := box27641_4_gram9_leftRows.map Grid.ofRows
private theorem box27641_4_gram9_left_eq : splitChild? row27641Orientation.signs box27641_4_gram9_run0 0 0 5 9 (-82127033136313) false = box27641_4_gram9_left := by decide +kernel

private def box27641_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram9_run0 0 0 5 9 (-82127033136313) true).map Grid.toRows)
private def box27641_4_gram9_right : Option (Grid 12) := box27641_4_gram9_rightRows.map Grid.ofRows
private theorem box27641_4_gram9_right_eq : splitChild? row27641Orientation.signs box27641_4_gram9_run0 0 0 5 9 (-82127033136313) true = box27641_4_gram9_right := by decide +kernel

private theorem box27641_4_gram10_run : box27641_4_gram9_left.bind (run row27641Orientation.signs 0 0x0) = box27641_4_gram9_left :=
  run_from_zero row27641Orientation.signs 0 box27641_4_gram9_left

private def box27641_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram9_left 0 0 1 9 (68201995047029) false).map Grid.toRows)
private def box27641_4_gram10_left : Option (Grid 12) := box27641_4_gram10_leftRows.map Grid.ofRows
private theorem box27641_4_gram10_left_eq : splitChild? row27641Orientation.signs box27641_4_gram9_left 0 0 1 9 (68201995047029) false = box27641_4_gram10_left := by decide +kernel

private def box27641_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram9_left 0 0 1 9 (68201995047029) true).map Grid.toRows)
private def box27641_4_gram10_right : Option (Grid 12) := box27641_4_gram10_rightRows.map Grid.ofRows
private theorem box27641_4_gram10_right_eq : splitChild? row27641Orientation.signs box27641_4_gram9_left 0 0 1 9 (68201995047029) true = box27641_4_gram10_right := by decide +kernel

private def box27641_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram10_left.bind (run row27641Orientation.signs 19 0x7062768186417190612071a970a9a087a09581946094809386918491a0918091509196419041))).map Grid.toRows)
private def box27641_4_gram11_run0 : Option (Grid 12) := box27641_4_gram11_run0Rows.map Grid.ofRows
private theorem box27641_4_gram11_run0_eq : (box27641_4_gram10_left.bind (run row27641Orientation.signs 19 0x7062768186417190612071a970a9a087a09581946094809386918491a0918091509196419041)) = box27641_4_gram11_run0 := by decide +kernel

private theorem box27641_4_gram11_run : box27641_4_gram10_left.bind (run row27641Orientation.signs 19 0x7062768186417190612071a970a9a087a09581946094809386918491a0918091509196419041) = box27641_4_gram11_run0 :=
  box27641_4_gram11_run0_eq

def box27641_4_gram11 : Tree 12 := .close 19 0x7062768186417190612071a970a9a087a09581946094809386918491a0918091509196419041
private theorem box27641_4_gram11_checked : box27641_4_gram11.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box27641_4_gram11_run (by decide +kernel)

private def box27641_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram10_right.bind (run row27641Orientation.signs 32 0x90646072768196418641612070a997a8a89771a560949654719386915491549075a997a87598a08771838591849180915091a841403150a9859381934391a0919031))).map Grid.toRows)
private def box27641_4_gram12_run0 : Option (Grid 12) := box27641_4_gram12_run0Rows.map Grid.ofRows
private theorem box27641_4_gram12_run0_eq : (box27641_4_gram10_right.bind (run row27641Orientation.signs 32 0x90646072768196418641612070a997a8a89771a560949654719386915491549075a997a87598a08771838591849180915091a841403150a9859381934391a0919031)) = box27641_4_gram12_run0 := by decide +kernel

private def box27641_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram12_run0.bind (run row27641Orientation.signs 1 0x9064))).map Grid.toRows)
private def box27641_4_gram12_run32 : Option (Grid 12) := box27641_4_gram12_run32Rows.map Grid.ofRows
private theorem box27641_4_gram12_run32_eq : (box27641_4_gram12_run0.bind (run row27641Orientation.signs 1 0x9064)) = box27641_4_gram12_run32 := by decide +kernel

private theorem box27641_4_gram12_run : box27641_4_gram10_right.bind (run row27641Orientation.signs 33 0x90646072768196418641612070a997a8a89771a560949654719386915491549075a997a87598a08771838591849180915091a841403150a9859381934391a0919031) = box27641_4_gram12_run32 :=
  run_from_eq row27641Orientation.signs 32 1 0x90646072768196418641612070a997a8a89771a560949654719386915491549075a997a87598a08771838591849180915091a841403150a9859381934391a0919031 box27641_4_gram12_run0_eq (box27641_4_gram12_run32_eq)

def box27641_4_gram12 : Tree 12 := .close 33 0x90646072768196418641612070a997a8a89771a560949654719386915491549075a997a87598a08771838591849180915091a841403150a9859381934391a0919031
private theorem box27641_4_gram12_checked : box27641_4_gram12.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box27641_4_gram12_run (by decide +kernel)

def box27641_4_gram10 : Tree 12 := .split 0 0x0 1 9 (68201995047029) box27641_4_gram11 box27641_4_gram12
private theorem box27641_4_gram10_checked : box27641_4_gram10.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box27641_4_gram10_run box27641_4_gram10_left_eq box27641_4_gram10_right_eq box27641_4_gram11_checked box27641_4_gram12_checked

private def box27641_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram9_right.bind (run row27641Orientation.signs 18 0x7062709197817681719070a971a5709561a46094a6918691a09175a97598a19585935091))).map Grid.toRows)
private def box27641_4_gram13_run0 : Option (Grid 12) := box27641_4_gram13_run0Rows.map Grid.ofRows
private theorem box27641_4_gram13_run0_eq : (box27641_4_gram9_right.bind (run row27641Orientation.signs 18 0x7062709197817681719070a971a5709561a46094a6918691a09175a97598a19585935091)) = box27641_4_gram13_run0 := by decide +kernel

private theorem box27641_4_gram13_run : box27641_4_gram9_right.bind (run row27641Orientation.signs 18 0x7062709197817681719070a971a5709561a46094a6918691a09175a97598a19585935091) = box27641_4_gram13_run0 :=
  box27641_4_gram13_run0_eq

def box27641_4_gram13 : Tree 12 := .close 18 0x7062709197817681719070a971a5709561a46094a6918691a09175a97598a19585935091
private theorem box27641_4_gram13_checked : box27641_4_gram13.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box27641_4_gram13_run (by decide +kernel)

def box27641_4_gram9 : Tree 12 := .split 12 0x739897a8a89786b9b8a997a8a051a84196419031a1948193 5 9 (-82127033136313) box27641_4_gram10 box27641_4_gram13
private theorem box27641_4_gram9_checked : box27641_4_gram9.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box27641_4_gram9_run box27641_4_gram9_left_eq box27641_4_gram9_right_eq box27641_4_gram10_checked box27641_4_gram13_checked

private def box27641_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram8_right.bind (run row27641Orientation.signs 18 0x719397a87398a89797a8a897718397a87398a89797a86091a051a8414031a19581934391))).map Grid.toRows)
private def box27641_4_gram14_run0 : Option (Grid 12) := box27641_4_gram14_run0Rows.map Grid.ofRows
private theorem box27641_4_gram14_run0_eq : (box27641_4_gram8_right.bind (run row27641Orientation.signs 18 0x719397a87398a89797a8a897718397a87398a89797a86091a051a8414031a19581934391)) = box27641_4_gram14_run0 := by decide +kernel

private theorem box27641_4_gram14_run : box27641_4_gram8_right.bind (run row27641Orientation.signs 18 0x719397a87398a89797a8a897718397a87398a89797a86091a051a8414031a19581934391) = box27641_4_gram14_run0 :=
  box27641_4_gram14_run0_eq

private def box27641_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram14_run0 0 0 5 9 (-82127033136313) false).map Grid.toRows)
private def box27641_4_gram14_left : Option (Grid 12) := box27641_4_gram14_leftRows.map Grid.ofRows
private theorem box27641_4_gram14_left_eq : splitChild? row27641Orientation.signs box27641_4_gram14_run0 0 0 5 9 (-82127033136313) false = box27641_4_gram14_left := by decide +kernel

private def box27641_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram14_run0 0 0 5 9 (-82127033136313) true).map Grid.toRows)
private def box27641_4_gram14_right : Option (Grid 12) := box27641_4_gram14_rightRows.map Grid.ofRows
private theorem box27641_4_gram14_right_eq : splitChild? row27641Orientation.signs box27641_4_gram14_run0 0 0 5 9 (-82127033136313) true = box27641_4_gram14_right := by decide +kernel

private def box27641_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram14_left.bind (run row27641Orientation.signs 9 0x71a5719375a997a87398a89797a8a841a195))).map Grid.toRows)
private def box27641_4_gram15_run0 : Option (Grid 12) := box27641_4_gram15_run0Rows.map Grid.ofRows
private theorem box27641_4_gram15_run0_eq : (box27641_4_gram14_left.bind (run row27641Orientation.signs 9 0x71a5719375a997a87398a89797a8a841a195)) = box27641_4_gram15_run0 := by decide +kernel

private theorem box27641_4_gram15_run : box27641_4_gram14_left.bind (run row27641Orientation.signs 9 0x71a5719375a997a87398a89797a8a841a195) = box27641_4_gram15_run0 :=
  box27641_4_gram15_run0_eq

private def box27641_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram15_run0 0 0 1 9 (107123436916453) false).map Grid.toRows)
private def box27641_4_gram15_left : Option (Grid 12) := box27641_4_gram15_leftRows.map Grid.ofRows
private theorem box27641_4_gram15_left_eq : splitChild? row27641Orientation.signs box27641_4_gram15_run0 0 0 1 9 (107123436916453) false = box27641_4_gram15_left := by decide +kernel

private def box27641_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram15_run0 0 0 1 9 (107123436916453) true).map Grid.toRows)
private def box27641_4_gram15_right : Option (Grid 12) := box27641_4_gram15_rightRows.map Grid.ofRows
private theorem box27641_4_gram15_right_eq : splitChild? row27641Orientation.signs box27641_4_gram15_run0 0 0 1 9 (107123436916453) true = box27641_4_gram15_right := by decide +kernel

private def box27641_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram15_left.bind (run row27641Orientation.signs 32 0x80a7706276919781a841a1907190a94070a9a987a0877193706276919781a841719070a997a87398a897a987a08760947193849180919781a841403170a9849381934391a091709196419031))).map Grid.toRows)
private def box27641_4_gram16_run0 : Option (Grid 12) := box27641_4_gram16_run0Rows.map Grid.ofRows
private theorem box27641_4_gram16_run0_eq : (box27641_4_gram15_left.bind (run row27641Orientation.signs 32 0x80a7706276919781a841a1907190a94070a9a987a0877193706276919781a841719070a997a87398a897a987a08760947193849180919781a841403170a9849381934391a091709196419031)) = box27641_4_gram16_run0 := by decide +kernel

private def box27641_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram16_run0.bind (run row27641Orientation.signs 6 0x80a7706276919781a841a190))).map Grid.toRows)
private def box27641_4_gram16_run32 : Option (Grid 12) := box27641_4_gram16_run32Rows.map Grid.ofRows
private theorem box27641_4_gram16_run32_eq : (box27641_4_gram16_run0.bind (run row27641Orientation.signs 6 0x80a7706276919781a841a190)) = box27641_4_gram16_run32 := by decide +kernel

private theorem box27641_4_gram16_run : box27641_4_gram15_left.bind (run row27641Orientation.signs 38 0x80a7706276919781a841a1907190a94070a9a987a0877193706276919781a841719070a997a87398a897a987a08760947193849180919781a841403170a9849381934391a091709196419031) = box27641_4_gram16_run32 :=
  run_from_eq row27641Orientation.signs 32 6 0x80a7706276919781a841a1907190a94070a9a987a0877193706276919781a841719070a997a87398a897a987a08760947193849180919781a841403170a9849381934391a091709196419031 box27641_4_gram16_run0_eq (box27641_4_gram16_run32_eq)

def box27641_4_gram16 : Tree 12 := .close 38 0x80a7706276919781a841a1907190a94070a9a987a0877193706276919781a841719070a997a87398a897a987a08760947193849180919781a841403170a9849381934391a091709196419031
private theorem box27641_4_gram16_checked : box27641_4_gram16.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box27641_4_gram16_run (by decide +kernel)

private def box27641_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram15_right.bind (run row27641Orientation.signs 8 0xa398a987a841a341a184849381934391))).map Grid.toRows)
private def box27641_4_gram17_run0 : Option (Grid 12) := box27641_4_gram17_run0Rows.map Grid.ofRows
private theorem box27641_4_gram17_run0_eq : (box27641_4_gram15_right.bind (run row27641Orientation.signs 8 0xa398a987a841a341a184849381934391)) = box27641_4_gram17_run0 := by decide +kernel

private theorem box27641_4_gram17_run : box27641_4_gram15_right.bind (run row27641Orientation.signs 8 0xa398a987a841a341a184849381934391) = box27641_4_gram17_run0 :=
  box27641_4_gram17_run0_eq

def box27641_4_gram17 : Tree 12 := .close 8 0xa398a987a841a341a184849381934391
private theorem box27641_4_gram17_checked : box27641_4_gram17.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box27641_4_gram17_run (by decide +kernel)

def box27641_4_gram15 : Tree 12 := .split 9 0x71a5719375a997a87398a89797a8a841a195 1 9 (107123436916453) box27641_4_gram16 box27641_4_gram17
private theorem box27641_4_gram15_checked : box27641_4_gram15.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box27641_4_gram15_run box27641_4_gram15_left_eq box27641_4_gram15_right_eq box27641_4_gram16_checked box27641_4_gram17_checked

private def box27641_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram14_right.bind (run row27641Orientation.signs 32 0x906490a360729671a051a341762070a950a9a097a987a387a18771a573956094719360727062769197819671a84175a970a971a87398a897a987a1847193a0919781a8417398a897a18771a571939781a84175a97398a897a18771a571939781a84175a997a8a18771a5a84175a97598a1958593))).map Grid.toRows)
private def box27641_4_gram18_run0 : Option (Grid 12) := box27641_4_gram18_run0Rows.map Grid.ofRows
private theorem box27641_4_gram18_run0_eq : (box27641_4_gram14_right.bind (run row27641Orientation.signs 32 0x906490a360729671a051a341762070a950a9a097a987a387a18771a573956094719360727062769197819671a84175a970a971a87398a897a987a1847193a0919781a8417398a897a18771a571939781a84175a97398a897a18771a571939781a84175a997a8a18771a5a84175a97598a1958593)) = box27641_4_gram18_run0 := by decide +kernel

private def box27641_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram18_run0.bind (run row27641Orientation.signs 26 0x906490a360729671a051a341762070a950a9a097a987a387a18771a573956094719360727062769197819671a84175a970a971a8))).map Grid.toRows)
private def box27641_4_gram18_run32 : Option (Grid 12) := box27641_4_gram18_run32Rows.map Grid.ofRows
private theorem box27641_4_gram18_run32_eq : (box27641_4_gram18_run0.bind (run row27641Orientation.signs 26 0x906490a360729671a051a341762070a950a9a097a987a387a18771a573956094719360727062769197819671a84175a970a971a8)) = box27641_4_gram18_run32 := by decide +kernel

private theorem box27641_4_gram18_run : box27641_4_gram14_right.bind (run row27641Orientation.signs 58 0x906490a360729671a051a341762070a950a9a097a987a387a18771a573956094719360727062769197819671a84175a970a971a87398a897a987a1847193a0919781a8417398a897a18771a571939781a84175a97398a897a18771a571939781a84175a997a8a18771a5a84175a97598a1958593) = box27641_4_gram18_run32 :=
  run_from_eq row27641Orientation.signs 32 26 0x906490a360729671a051a341762070a950a9a097a987a387a18771a573956094719360727062769197819671a84175a970a971a87398a897a987a1847193a0919781a8417398a897a18771a571939781a84175a97398a897a18771a571939781a84175a997a8a18771a5a84175a97598a1958593 box27641_4_gram18_run0_eq (box27641_4_gram18_run32_eq)

def box27641_4_gram18 : Tree 12 := .close 58 0x906490a360729671a051a341762070a950a9a097a987a387a18771a573956094719360727062769197819671a84175a970a971a87398a897a987a1847193a0919781a8417398a897a18771a571939781a84175a97398a897a18771a571939781a84175a997a8a18771a5a84175a97598a1958593
private theorem box27641_4_gram18_checked : box27641_4_gram18.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box27641_4_gram18_run (by decide +kernel)

def box27641_4_gram14 : Tree 12 := .split 18 0x719397a87398a89797a8a897718397a87398a89797a86091a051a8414031a19581934391 5 9 (-82127033136313) box27641_4_gram15 box27641_4_gram18
private theorem box27641_4_gram14_checked : box27641_4_gram14.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box27641_4_gram14_run box27641_4_gram14_left_eq box27641_4_gram14_right_eq box27641_4_gram15_checked box27641_4_gram18_checked

def box27641_4_gram8 : Tree 12 := .split 0 0x0 1 9 (87421111765109) box27641_4_gram9 box27641_4_gram14
private theorem box27641_4_gram8_checked : box27641_4_gram8.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box27641_4_gram8_run box27641_4_gram8_left_eq box27641_4_gram8_right_eq box27641_4_gram9_checked box27641_4_gram14_checked

private def box27641_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram7_right.bind (run row27641Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27641_4_gram19_run0 : Option (Grid 12) := box27641_4_gram19_run0Rows.map Grid.ofRows
private theorem box27641_4_gram19_run0_eq : (box27641_4_gram7_right.bind (run row27641Orientation.signs 1 0x8593)) = box27641_4_gram19_run0 := by decide +kernel

private theorem box27641_4_gram19_run : box27641_4_gram7_right.bind (run row27641Orientation.signs 1 0x8593) = box27641_4_gram19_run0 :=
  box27641_4_gram19_run0_eq

private def box27641_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram19_run0 0 0 1 9 (87421111765109) false).map Grid.toRows)
private def box27641_4_gram19_left : Option (Grid 12) := box27641_4_gram19_leftRows.map Grid.ofRows
private theorem box27641_4_gram19_left_eq : splitChild? row27641Orientation.signs box27641_4_gram19_run0 0 0 1 9 (87421111765109) false = box27641_4_gram19_left := by decide +kernel

private def box27641_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram19_run0 0 0 1 9 (87421111765109) true).map Grid.toRows)
private def box27641_4_gram19_right : Option (Grid 12) := box27641_4_gram19_rightRows.map Grid.ofRows
private theorem box27641_4_gram19_right_eq : splitChild? row27641Orientation.signs box27641_4_gram19_run0 0 0 1 9 (87421111765109) true = box27641_4_gram19_right := by decide +kernel

private def box27641_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram19_left.bind (run row27641Orientation.signs 15 0x86a18691a6519651651086b9a195a1946094819365915091409196419031))).map Grid.toRows)
private def box27641_4_gram20_run0 : Option (Grid 12) := box27641_4_gram20_run0Rows.map Grid.ofRows
private theorem box27641_4_gram20_run0_eq : (box27641_4_gram19_left.bind (run row27641Orientation.signs 15 0x86a18691a6519651651086b9a195a1946094819365915091409196419031)) = box27641_4_gram20_run0 := by decide +kernel

private theorem box27641_4_gram20_run : box27641_4_gram19_left.bind (run row27641Orientation.signs 15 0x86a18691a6519651651086b9a195a1946094819365915091409196419031) = box27641_4_gram20_run0 :=
  box27641_4_gram20_run0_eq

def box27641_4_gram20 : Tree 12 := .close 15 0x86a18691a6519651651086b9a195a1946094819365915091409196419031
private theorem box27641_4_gram20_checked : box27641_4_gram20.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box27641_4_gram20_run (by decide +kernel)

private def box27641_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram19_right.bind (run row27641Orientation.signs 32 0x719597a375a375937193975375a97398a38771a57395a893975375a97398a897a38773a5a89397817398a3877193978373a571a5a893718375a997a87598a3987398a89797a8a395a841a34181934391))).map Grid.toRows)
private def box27641_4_gram21_run0 : Option (Grid 12) := box27641_4_gram21_run0Rows.map Grid.ofRows
private theorem box27641_4_gram21_run0_eq : (box27641_4_gram19_right.bind (run row27641Orientation.signs 32 0x719597a375a375937193975375a97398a38771a57395a893975375a97398a897a38773a5a89397817398a3877193978373a571a5a893718375a997a87598a3987398a89797a8a395a841a34181934391)) = box27641_4_gram21_run0 := by decide +kernel

private def box27641_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram21_run0.bind (run row27641Orientation.signs 8 0x719597a375a375937193975375a97398))).map Grid.toRows)
private def box27641_4_gram21_run32 : Option (Grid 12) := box27641_4_gram21_run32Rows.map Grid.ofRows
private theorem box27641_4_gram21_run32_eq : (box27641_4_gram21_run0.bind (run row27641Orientation.signs 8 0x719597a375a375937193975375a97398)) = box27641_4_gram21_run32 := by decide +kernel

private theorem box27641_4_gram21_run : box27641_4_gram19_right.bind (run row27641Orientation.signs 40 0x719597a375a375937193975375a97398a38771a57395a893975375a97398a897a38773a5a89397817398a3877193978373a571a5a893718375a997a87598a3987398a89797a8a395a841a34181934391) = box27641_4_gram21_run32 :=
  run_from_eq row27641Orientation.signs 32 8 0x719597a375a375937193975375a97398a38771a57395a893975375a97398a897a38773a5a89397817398a3877193978373a571a5a893718375a997a87598a3987398a89797a8a395a841a34181934391 box27641_4_gram21_run0_eq (box27641_4_gram21_run32_eq)

def box27641_4_gram21 : Tree 12 := .close 40 0x719597a375a375937193975375a97398a38771a57395a893975375a97398a897a38773a5a89397817398a3877193978373a571a5a893718375a997a87598a3987398a89797a8a395a841a34181934391
private theorem box27641_4_gram21_checked : box27641_4_gram21.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box27641_4_gram21_run (by decide +kernel)

def box27641_4_gram19 : Tree 12 := .split 1 0x8593 1 9 (87421111765109) box27641_4_gram20 box27641_4_gram21
private theorem box27641_4_gram19_checked : box27641_4_gram19.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box27641_4_gram19_run box27641_4_gram19_left_eq box27641_4_gram19_right_eq box27641_4_gram20_checked box27641_4_gram21_checked

def box27641_4_gram7 : Tree 12 := .split 3 0xa89797a8a194 5 9 (-60719668733512) box27641_4_gram8 box27641_4_gram19
private theorem box27641_4_gram7_checked : box27641_4_gram7.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box27641_4_gram7_run box27641_4_gram7_left_eq box27641_4_gram7_right_eq box27641_4_gram8_checked box27641_4_gram19_checked

private def box27641_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram6_right.bind (run row27641Orientation.signs 4 0x32102160609496b1))).map Grid.toRows)
private def box27641_4_gram22_run0 : Option (Grid 12) := box27641_4_gram22_run0Rows.map Grid.ofRows
private theorem box27641_4_gram22_run0_eq : (box27641_4_gram6_right.bind (run row27641Orientation.signs 4 0x32102160609496b1)) = box27641_4_gram22_run0 := by decide +kernel

private theorem box27641_4_gram22_run : box27641_4_gram6_right.bind (run row27641Orientation.signs 4 0x32102160609496b1) = box27641_4_gram22_run0 :=
  box27641_4_gram22_run0_eq

private def box27641_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram22_run0 0 0 5 9 (-60719668733512) false).map Grid.toRows)
private def box27641_4_gram22_left : Option (Grid 12) := box27641_4_gram22_leftRows.map Grid.ofRows
private theorem box27641_4_gram22_left_eq : splitChild? row27641Orientation.signs box27641_4_gram22_run0 0 0 5 9 (-60719668733512) false = box27641_4_gram22_left := by decide +kernel

private def box27641_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram22_run0 0 0 5 9 (-60719668733512) true).map Grid.toRows)
private def box27641_4_gram22_right : Option (Grid 12) := box27641_4_gram22_rightRows.map Grid.ofRows
private theorem box27641_4_gram22_right_eq : splitChild? row27641Orientation.signs box27641_4_gram22_run0 0 0 5 9 (-60719668733512) true = box27641_4_gram22_right := by decide +kernel

private def box27641_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram22_left.bind (run row27641Orientation.signs 3 0xa89797a8a195))).map Grid.toRows)
private def box27641_4_gram23_run0 : Option (Grid 12) := box27641_4_gram23_run0Rows.map Grid.ofRows
private theorem box27641_4_gram23_run0_eq : (box27641_4_gram22_left.bind (run row27641Orientation.signs 3 0xa89797a8a195)) = box27641_4_gram23_run0 := by decide +kernel

private theorem box27641_4_gram23_run : box27641_4_gram22_left.bind (run row27641Orientation.signs 3 0xa89797a8a195) = box27641_4_gram23_run0 :=
  box27641_4_gram23_run0_eq

private def box27641_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram23_run0 0 0 1 9 (153605889195070) false).map Grid.toRows)
private def box27641_4_gram23_left : Option (Grid 12) := box27641_4_gram23_leftRows.map Grid.ofRows
private theorem box27641_4_gram23_left_eq : splitChild? row27641Orientation.signs box27641_4_gram23_run0 0 0 1 9 (153605889195070) false = box27641_4_gram23_left := by decide +kernel

private def box27641_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram23_run0 0 0 1 9 (153605889195070) true).map Grid.toRows)
private def box27641_4_gram23_right : Option (Grid 12) := box27641_4_gram23_rightRows.map Grid.ofRows
private theorem box27641_4_gram23_right_eq : splitChild? row27641Orientation.signs box27641_4_gram23_run0 0 0 1 9 (153605889195070) true = box27641_4_gram23_right := by decide +kernel

private def box27641_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram23_left.bind (run row27641Orientation.signs 13 0x93a8a398a897a987a841a34197a8a18484934381a84181934391))).map Grid.toRows)
private def box27641_4_gram24_run0 : Option (Grid 12) := box27641_4_gram24_run0Rows.map Grid.ofRows
private theorem box27641_4_gram24_run0_eq : (box27641_4_gram23_left.bind (run row27641Orientation.signs 13 0x93a8a398a897a987a841a34197a8a18484934381a84181934391)) = box27641_4_gram24_run0 := by decide +kernel

private theorem box27641_4_gram24_run : box27641_4_gram23_left.bind (run row27641Orientation.signs 13 0x93a8a398a897a987a841a34197a8a18484934381a84181934391) = box27641_4_gram24_run0 :=
  box27641_4_gram24_run0_eq

def box27641_4_gram24 : Tree 12 := .close 13 0x93a8a398a897a987a841a34197a8a18484934381a84181934391
private theorem box27641_4_gram24_checked : box27641_4_gram24.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box27641_4_gram24_run (by decide +kernel)

private def box27641_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram23_right.bind (run row27641Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27641_4_gram25_run0 : Option (Grid 12) := box27641_4_gram25_run0Rows.map Grid.ofRows
private theorem box27641_4_gram25_run0_eq : (box27641_4_gram23_right.bind (run row27641Orientation.signs 1 0x9051)) = box27641_4_gram25_run0 := by decide +kernel

private theorem box27641_4_gram25_run : box27641_4_gram23_right.bind (run row27641Orientation.signs 1 0x9051) = box27641_4_gram25_run0 :=
  box27641_4_gram25_run0_eq

def box27641_4_gram25 : Tree 12 := .close 1 0x9051
private theorem box27641_4_gram25_checked : box27641_4_gram25.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box27641_4_gram25_run (by decide +kernel)

def box27641_4_gram23 : Tree 12 := .split 3 0xa89797a8a195 1 9 (153605889195070) box27641_4_gram24 box27641_4_gram25
private theorem box27641_4_gram23_checked : box27641_4_gram23.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box27641_4_gram23_run box27641_4_gram23_left_eq box27641_4_gram23_right_eq box27641_4_gram24_checked box27641_4_gram25_checked

private def box27641_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram22_right.bind (run row27641Orientation.signs 11 0x75a997a87598a3987398a89797a8a897a841a1958593))).map Grid.toRows)
private def box27641_4_gram26_run0 : Option (Grid 12) := box27641_4_gram26_run0Rows.map Grid.ofRows
private theorem box27641_4_gram26_run0_eq : (box27641_4_gram22_right.bind (run row27641Orientation.signs 11 0x75a997a87598a3987398a89797a8a897a841a1958593)) = box27641_4_gram26_run0 := by decide +kernel

private theorem box27641_4_gram26_run : box27641_4_gram22_right.bind (run row27641Orientation.signs 11 0x75a997a87598a3987398a89797a8a897a841a1958593) = box27641_4_gram26_run0 :=
  box27641_4_gram26_run0_eq

private def box27641_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram26_run0 0 0 1 9 (166230412370487) false).map Grid.toRows)
private def box27641_4_gram26_left : Option (Grid 12) := box27641_4_gram26_leftRows.map Grid.ofRows
private theorem box27641_4_gram26_left_eq : splitChild? row27641Orientation.signs box27641_4_gram26_run0 0 0 1 9 (166230412370487) false = box27641_4_gram26_left := by decide +kernel

private def box27641_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_4_gram26_run0 0 0 1 9 (166230412370487) true).map Grid.toRows)
private def box27641_4_gram26_right : Option (Grid 12) := box27641_4_gram26_rightRows.map Grid.ofRows
private theorem box27641_4_gram26_right_eq : splitChild? row27641Orientation.signs box27641_4_gram26_run0 0 0 1 9 (166230412370487) true = box27641_4_gram26_right := by decide +kernel

private def box27641_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram26_left.bind (run row27641Orientation.signs 32 0x51a7a18771a575a375937193a84175a97398a897a387a18771a5739571939781a84197a87398a897a18771a5a193719375a997a8a38773a5a3957183a841a34181934391))).map Grid.toRows)
private def box27641_4_gram27_run0 : Option (Grid 12) := box27641_4_gram27_run0Rows.map Grid.ofRows
private theorem box27641_4_gram27_run0_eq : (box27641_4_gram26_left.bind (run row27641Orientation.signs 32 0x51a7a18771a575a375937193a84175a97398a897a387a18771a5739571939781a84197a87398a897a18771a5a193719375a997a8a38773a5a3957183a841a34181934391)) = box27641_4_gram27_run0 := by decide +kernel

private def box27641_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram27_run0.bind (run row27641Orientation.signs 2 0x51a7a187))).map Grid.toRows)
private def box27641_4_gram27_run32 : Option (Grid 12) := box27641_4_gram27_run32Rows.map Grid.ofRows
private theorem box27641_4_gram27_run32_eq : (box27641_4_gram27_run0.bind (run row27641Orientation.signs 2 0x51a7a187)) = box27641_4_gram27_run32 := by decide +kernel

private theorem box27641_4_gram27_run : box27641_4_gram26_left.bind (run row27641Orientation.signs 34 0x51a7a18771a575a375937193a84175a97398a897a387a18771a5739571939781a84197a87398a897a18771a5a193719375a997a8a38773a5a3957183a841a34181934391) = box27641_4_gram27_run32 :=
  run_from_eq row27641Orientation.signs 32 2 0x51a7a18771a575a375937193a84175a97398a897a387a18771a5739571939781a84197a87398a897a18771a5a193719375a997a8a38773a5a3957183a841a34181934391 box27641_4_gram27_run0_eq (box27641_4_gram27_run32_eq)

def box27641_4_gram27 : Tree 12 := .close 34 0x51a7a18771a575a375937193a84175a97398a897a387a18771a5739571939781a84197a87398a897a18771a5a193719375a997a8a38773a5a3957183a841a34181934391
private theorem box27641_4_gram27_checked : box27641_4_gram27.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box27641_4_gram27_run (by decide +kernel)

private def box27641_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_4_gram26_right.bind (run row27641Orientation.signs 22 0x8061602121306120321086b9609432b1b8914081b2618031849021808230b19381938093804396b143919031))).map Grid.toRows)
private def box27641_4_gram28_run0 : Option (Grid 12) := box27641_4_gram28_run0Rows.map Grid.ofRows
private theorem box27641_4_gram28_run0_eq : (box27641_4_gram26_right.bind (run row27641Orientation.signs 22 0x8061602121306120321086b9609432b1b8914081b2618031849021808230b19381938093804396b143919031)) = box27641_4_gram28_run0 := by decide +kernel

private theorem box27641_4_gram28_run : box27641_4_gram26_right.bind (run row27641Orientation.signs 22 0x8061602121306120321086b9609432b1b8914081b2618031849021808230b19381938093804396b143919031) = box27641_4_gram28_run0 :=
  box27641_4_gram28_run0_eq

def box27641_4_gram28 : Tree 12 := .close 22 0x8061602121306120321086b9609432b1b8914081b2618031849021808230b19381938093804396b143919031
private theorem box27641_4_gram28_checked : box27641_4_gram28.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box27641_4_gram28_run (by decide +kernel)

def box27641_4_gram26 : Tree 12 := .split 11 0x75a997a87598a3987398a89797a8a897a841a1958593 1 9 (166230412370487) box27641_4_gram27 box27641_4_gram28
private theorem box27641_4_gram26_checked : box27641_4_gram26.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box27641_4_gram26_run box27641_4_gram26_left_eq box27641_4_gram26_right_eq box27641_4_gram27_checked box27641_4_gram28_checked

def box27641_4_gram22 : Tree 12 := .split 4 0x32102160609496b1 5 9 (-60719668733512) box27641_4_gram23 box27641_4_gram26
private theorem box27641_4_gram22_checked : box27641_4_gram22.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box27641_4_gram22_run box27641_4_gram22_left_eq box27641_4_gram22_right_eq box27641_4_gram23_checked box27641_4_gram26_checked

def box27641_4_gram6 : Tree 12 := .split 0 0x0 1 9 (126825762067798) box27641_4_gram7 box27641_4_gram22
private theorem box27641_4_gram6_checked : box27641_4_gram6.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27641_4_gram6_run box27641_4_gram6_left_eq box27641_4_gram6_right_eq box27641_4_gram7_checked box27641_4_gram22_checked

def box27641_4_gram0 : Tree 12 := .split 2 0x91848531 5 9 (-103534397539113) box27641_4_gram1 box27641_4_gram6
private theorem box27641_4_gram0_checked : box27641_4_gram0.checkToFrom row27641Orientation.signs (fun _ => false) box27641_4_start = true :=
  Tree.checkToFrom_split_eq box27641_4_gram0_run box27641_4_gram0_left_eq box27641_4_gram0_right_eq box27641_4_gram1_checked box27641_4_gram6_checked

def box27641_4 : CoherenceTree 12 := .box box27641_4_gram0

theorem box27641_4_checked : box27641_4.withAngles row27641Pattern row27641Orientation.signs row27641Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27641Pattern) (s := row27641Orientation.signs) (cuts := row27641Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27641_4_gram0)
    box27641_4_start_eq box27641_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
