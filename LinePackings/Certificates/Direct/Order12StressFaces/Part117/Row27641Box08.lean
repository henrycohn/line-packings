module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27641 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27641_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27641Pattern row27641Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27641_8_start : Option (Grid 12) := box27641_8_startRows.map Grid.ofRows
private theorem box27641_8_start_eq : (some (angleStart row27641Pattern row27641Cuts (206743370393976, 207112806300908))) = box27641_8_start := by decide +kernel

private def box27641_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_start.bind (run row27641Orientation.signs 3 0xa89791848531))).map Grid.toRows)
private def box27641_8_gram0_run0 : Option (Grid 12) := box27641_8_gram0_run0Rows.map Grid.ofRows
private theorem box27641_8_gram0_run0_eq : (box27641_8_start.bind (run row27641Orientation.signs 3 0xa89791848531)) = box27641_8_gram0_run0 := by decide +kernel

private theorem box27641_8_gram0_run : box27641_8_start.bind (run row27641Orientation.signs 3 0xa89791848531) = box27641_8_gram0_run0 :=
  box27641_8_gram0_run0_eq

private def box27641_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram0_run0 0 0 5 9 (-104278773876240) false).map Grid.toRows)
private def box27641_8_gram0_left : Option (Grid 12) := box27641_8_gram0_leftRows.map Grid.ofRows
private theorem box27641_8_gram0_left_eq : splitChild? row27641Orientation.signs box27641_8_gram0_run0 0 0 5 9 (-104278773876240) false = box27641_8_gram0_left := by decide +kernel

private def box27641_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram0_run0 0 0 5 9 (-104278773876240) true).map Grid.toRows)
private def box27641_8_gram0_right : Option (Grid 12) := box27641_8_gram0_rightRows.map Grid.ofRows
private theorem box27641_8_gram0_right_eq : splitChild? row27641Orientation.signs box27641_8_gram0_run0 0 0 5 9 (-104278773876240) true = box27641_8_gram0_right := by decide +kernel

private def box27641_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram0_left.bind (run row27641Orientation.signs 27 0xa89791a595ba97a87398a897a893ba53a34197a8a897a395a195a893a34195ba97a8a19595a3ba53a34175a9a9b5ba95a3954395a195))).map Grid.toRows)
private def box27641_8_gram1_run0 : Option (Grid 12) := box27641_8_gram1_run0Rows.map Grid.ofRows
private theorem box27641_8_gram1_run0_eq : (box27641_8_gram0_left.bind (run row27641Orientation.signs 27 0xa89791a595ba97a87398a897a893ba53a34197a8a897a395a195a893a34195ba97a8a19595a3ba53a34175a9a9b5ba95a3954395a195)) = box27641_8_gram1_run0 := by decide +kernel

private theorem box27641_8_gram1_run : box27641_8_gram0_left.bind (run row27641Orientation.signs 27 0xa89791a595ba97a87398a897a893ba53a34197a8a897a395a195a893a34195ba97a8a19595a3ba53a34175a9a9b5ba95a3954395a195) = box27641_8_gram1_run0 :=
  box27641_8_gram1_run0_eq

private def box27641_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram1_run0 0 0 1 9 (97072741397252) false).map Grid.toRows)
private def box27641_8_gram1_left : Option (Grid 12) := box27641_8_gram1_leftRows.map Grid.ofRows
private theorem box27641_8_gram1_left_eq : splitChild? row27641Orientation.signs box27641_8_gram1_run0 0 0 1 9 (97072741397252) false = box27641_8_gram1_left := by decide +kernel

private def box27641_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram1_run0 0 0 1 9 (97072741397252) true).map Grid.toRows)
private def box27641_8_gram1_right : Option (Grid 12) := box27641_8_gram1_rightRows.map Grid.ofRows
private theorem box27641_8_gram1_right_eq : splitChild? row27641Orientation.signs box27641_8_gram1_run0 0 0 1 9 (97072741397252) true = box27641_8_gram1_right := by decide +kernel

private def box27641_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram1_left.bind (run row27641Orientation.signs 2 0x81939641))).map Grid.toRows)
private def box27641_8_gram2_run0 : Option (Grid 12) := box27641_8_gram2_run0Rows.map Grid.ofRows
private theorem box27641_8_gram2_run0_eq : (box27641_8_gram1_left.bind (run row27641Orientation.signs 2 0x81939641)) = box27641_8_gram2_run0 := by decide +kernel

private theorem box27641_8_gram2_run : box27641_8_gram1_left.bind (run row27641Orientation.signs 2 0x81939641) = box27641_8_gram2_run0 :=
  box27641_8_gram2_run0_eq

private def box27641_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram2_run0 0 0 5 9 (-127682505532065) false).map Grid.toRows)
private def box27641_8_gram2_left : Option (Grid 12) := box27641_8_gram2_leftRows.map Grid.ofRows
private theorem box27641_8_gram2_left_eq : splitChild? row27641Orientation.signs box27641_8_gram2_run0 0 0 5 9 (-127682505532065) false = box27641_8_gram2_left := by decide +kernel

private def box27641_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram2_run0 0 0 5 9 (-127682505532065) true).map Grid.toRows)
private def box27641_8_gram2_right : Option (Grid 12) := box27641_8_gram2_rightRows.map Grid.ofRows
private theorem box27641_8_gram2_right_eq : splitChild? row27641Orientation.signs box27641_8_gram2_run0 0 0 5 9 (-127682505532065) true = box27641_8_gram2_right := by decide +kernel

private def box27641_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5))).map Grid.toRows)
private def box27641_8_gram3_run0 : Option (Grid 12) := box27641_8_gram3_run0Rows.map Grid.ofRows
private theorem box27641_8_gram3_run0_eq : (box27641_8_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5)) = box27641_8_gram3_run0 := by decide +kernel

private theorem box27641_8_gram3_run : box27641_8_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5) = box27641_8_gram3_run0 :=
  box27641_8_gram3_run0_eq

def box27641_8_gram3 : Tree 12 := .close 1 0xa9b5
private theorem box27641_8_gram3_checked : box27641_8_gram3.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27641_8_gram3_run (by decide +kernel)

private def box27641_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram2_right.bind (run row27641Orientation.signs 8 0x739871a597a8a84186b9b8a9ba95a195))).map Grid.toRows)
private def box27641_8_gram4_run0 : Option (Grid 12) := box27641_8_gram4_run0Rows.map Grid.ofRows
private theorem box27641_8_gram4_run0_eq : (box27641_8_gram2_right.bind (run row27641Orientation.signs 8 0x739871a597a8a84186b9b8a9ba95a195)) = box27641_8_gram4_run0 := by decide +kernel

private theorem box27641_8_gram4_run : box27641_8_gram2_right.bind (run row27641Orientation.signs 8 0x739871a597a8a84186b9b8a9ba95a195) = box27641_8_gram4_run0 :=
  box27641_8_gram4_run0_eq

private def box27641_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram4_run0 0 0 1 9 (74345987697020) false).map Grid.toRows)
private def box27641_8_gram4_left : Option (Grid 12) := box27641_8_gram4_leftRows.map Grid.ofRows
private theorem box27641_8_gram4_left_eq : splitChild? row27641Orientation.signs box27641_8_gram4_run0 0 0 1 9 (74345987697020) false = box27641_8_gram4_left := by decide +kernel

private def box27641_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram4_run0 0 0 1 9 (74345987697020) true).map Grid.toRows)
private def box27641_8_gram4_right : Option (Grid 12) := box27641_8_gram4_rightRows.map Grid.ofRows
private theorem box27641_8_gram4_right_eq : splitChild? row27641Orientation.signs box27641_8_gram4_run0 0 0 1 9 (74345987697020) true = box27641_8_gram4_right := by decide +kernel

private def box27641_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram4_left.bind (run row27641Orientation.signs 16 0x7062768186417190612071a970a9819460949184849386914391a09196419041))).map Grid.toRows)
private def box27641_8_gram5_run0 : Option (Grid 12) := box27641_8_gram5_run0Rows.map Grid.ofRows
private theorem box27641_8_gram5_run0_eq : (box27641_8_gram4_left.bind (run row27641Orientation.signs 16 0x7062768186417190612071a970a9819460949184849386914391a09196419041)) = box27641_8_gram5_run0 := by decide +kernel

private theorem box27641_8_gram5_run : box27641_8_gram4_left.bind (run row27641Orientation.signs 16 0x7062768186417190612071a970a9819460949184849386914391a09196419041) = box27641_8_gram5_run0 :=
  box27641_8_gram5_run0_eq

def box27641_8_gram5 : Tree 12 := .close 16 0x7062768186417190612071a970a9819460949184849386914391a09196419041
private theorem box27641_8_gram5_checked : box27641_8_gram5.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27641_8_gram5_run (by decide +kernel)

private def box27641_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram4_right.bind (run row27641Orientation.signs 26 0x9064607276819671762071a970a997a8a89760947193706286917691a0919781a841403171a971a5a19560948193439196419031))).map Grid.toRows)
private def box27641_8_gram6_run0 : Option (Grid 12) := box27641_8_gram6_run0Rows.map Grid.ofRows
private theorem box27641_8_gram6_run0_eq : (box27641_8_gram4_right.bind (run row27641Orientation.signs 26 0x9064607276819671762071a970a997a8a89760947193706286917691a0919781a841403171a971a5a19560948193439196419031)) = box27641_8_gram6_run0 := by decide +kernel

private theorem box27641_8_gram6_run : box27641_8_gram4_right.bind (run row27641Orientation.signs 26 0x9064607276819671762071a970a997a8a89760947193706286917691a0919781a841403171a971a5a19560948193439196419031) = box27641_8_gram6_run0 :=
  box27641_8_gram6_run0_eq

def box27641_8_gram6 : Tree 12 := .close 26 0x9064607276819671762071a970a997a8a89760947193706286917691a0919781a841403171a971a5a19560948193439196419031
private theorem box27641_8_gram6_checked : box27641_8_gram6.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box27641_8_gram6_run (by decide +kernel)

def box27641_8_gram4 : Tree 12 := .split 8 0x739871a597a8a84186b9b8a9ba95a195 1 9 (74345987697020) box27641_8_gram5 box27641_8_gram6
private theorem box27641_8_gram4_checked : box27641_8_gram4.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27641_8_gram4_run box27641_8_gram4_left_eq box27641_8_gram4_right_eq box27641_8_gram5_checked box27641_8_gram6_checked

def box27641_8_gram2 : Tree 12 := .split 2 0x81939641 5 9 (-127682505532065) box27641_8_gram3 box27641_8_gram4
private theorem box27641_8_gram2_checked : box27641_8_gram2.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27641_8_gram2_run box27641_8_gram2_left_eq box27641_8_gram2_right_eq box27641_8_gram3_checked box27641_8_gram4_checked

private def box27641_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram1_right.bind (run row27641Orientation.signs 32 0xa08780a38073706280917681a051a841a341612086b9b8a973a971a970a950a997a8a98760949654915481937193ba5395a154a143915091a051a841a3419031403191a571a5a1958193439150919031))).map Grid.toRows)
private def box27641_8_gram7_run0 : Option (Grid 12) := box27641_8_gram7_run0Rows.map Grid.ofRows
private theorem box27641_8_gram7_run0_eq : (box27641_8_gram1_right.bind (run row27641Orientation.signs 32 0xa08780a38073706280917681a051a841a341612086b9b8a973a971a970a950a997a8a98760949654915481937193ba5395a154a143915091a051a841a3419031403191a571a5a1958193439150919031)) = box27641_8_gram7_run0 := by decide +kernel

private def box27641_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram7_run0.bind (run row27641Orientation.signs 8 0xa08780a38073706280917681a051a841))).map Grid.toRows)
private def box27641_8_gram7_run32 : Option (Grid 12) := box27641_8_gram7_run32Rows.map Grid.ofRows
private theorem box27641_8_gram7_run32_eq : (box27641_8_gram7_run0.bind (run row27641Orientation.signs 8 0xa08780a38073706280917681a051a841)) = box27641_8_gram7_run32 := by decide +kernel

private theorem box27641_8_gram7_run : box27641_8_gram1_right.bind (run row27641Orientation.signs 40 0xa08780a38073706280917681a051a841a341612086b9b8a973a971a970a950a997a8a98760949654915481937193ba5395a154a143915091a051a841a3419031403191a571a5a1958193439150919031) = box27641_8_gram7_run32 :=
  run_from_eq row27641Orientation.signs 32 8 0xa08780a38073706280917681a051a841a341612086b9b8a973a971a970a950a997a8a98760949654915481937193ba5395a154a143915091a051a841a3419031403191a571a5a1958193439150919031 box27641_8_gram7_run0_eq (box27641_8_gram7_run32_eq)

def box27641_8_gram7 : Tree 12 := .close 40 0xa08780a38073706280917681a051a841a341612086b9b8a973a971a970a950a997a8a98760949654915481937193ba5395a154a143915091a051a841a3419031403191a571a5a1958193439150919031
private theorem box27641_8_gram7_checked : box27641_8_gram7.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box27641_8_gram7_run (by decide +kernel)

def box27641_8_gram1 : Tree 12 := .split 27 0xa89791a595ba97a87398a897a893ba53a34197a8a897a395a195a893a34195ba97a8a19595a3ba53a34175a9a9b5ba95a3954395a195 1 9 (97072741397252) box27641_8_gram2 box27641_8_gram7
private theorem box27641_8_gram1_checked : box27641_8_gram1.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27641_8_gram1_run box27641_8_gram1_left_eq box27641_8_gram1_right_eq box27641_8_gram2_checked box27641_8_gram7_checked

private theorem box27641_8_gram8_run : box27641_8_gram0_right.bind (run row27641Orientation.signs 0 0x0) = box27641_8_gram0_right :=
  run_from_zero row27641Orientation.signs 0 box27641_8_gram0_right

private def box27641_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram0_right 0 0 1 9 (129366020148848) false).map Grid.toRows)
private def box27641_8_gram8_left : Option (Grid 12) := box27641_8_gram8_leftRows.map Grid.ofRows
private theorem box27641_8_gram8_left_eq : splitChild? row27641Orientation.signs box27641_8_gram0_right 0 0 1 9 (129366020148848) false = box27641_8_gram8_left := by decide +kernel

private def box27641_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram0_right 0 0 1 9 (129366020148848) true).map Grid.toRows)
private def box27641_8_gram8_right : Option (Grid 12) := box27641_8_gram8_rightRows.map Grid.ofRows
private theorem box27641_8_gram8_right_eq : splitChild? row27641Orientation.signs box27641_8_gram0_right 0 0 1 9 (129366020148848) true = box27641_8_gram8_right := by decide +kernel

private def box27641_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram8_left.bind (run row27641Orientation.signs 1 0xa194))).map Grid.toRows)
private def box27641_8_gram9_run0 : Option (Grid 12) := box27641_8_gram9_run0Rows.map Grid.ofRows
private theorem box27641_8_gram9_run0_eq : (box27641_8_gram8_left.bind (run row27641Orientation.signs 1 0xa194)) = box27641_8_gram9_run0 := by decide +kernel

private theorem box27641_8_gram9_run : box27641_8_gram8_left.bind (run row27641Orientation.signs 1 0xa194) = box27641_8_gram9_run0 :=
  box27641_8_gram9_run0_eq

private def box27641_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram9_run0 0 0 5 9 (-63254904137166) false).map Grid.toRows)
private def box27641_8_gram9_left : Option (Grid 12) := box27641_8_gram9_leftRows.map Grid.ofRows
private theorem box27641_8_gram9_left_eq : splitChild? row27641Orientation.signs box27641_8_gram9_run0 0 0 5 9 (-63254904137166) false = box27641_8_gram9_left := by decide +kernel

private def box27641_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram9_run0 0 0 5 9 (-63254904137166) true).map Grid.toRows)
private def box27641_8_gram9_right : Option (Grid 12) := box27641_8_gram9_rightRows.map Grid.ofRows
private theorem box27641_8_gram9_right_eq : splitChild? row27641Orientation.signs box27641_8_gram9_run0 0 0 5 9 (-63254904137166) true = box27641_8_gram9_right := by decide +kernel

private def box27641_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram9_left.bind (run row27641Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27641_8_gram10_run0 : Option (Grid 12) := box27641_8_gram10_run0Rows.map Grid.ofRows
private theorem box27641_8_gram10_run0_eq : (box27641_8_gram9_left.bind (run row27641Orientation.signs 1 0x8593)) = box27641_8_gram10_run0 := by decide +kernel

private theorem box27641_8_gram10_run : box27641_8_gram9_left.bind (run row27641Orientation.signs 1 0x8593) = box27641_8_gram10_run0 :=
  box27641_8_gram10_run0_eq

private def box27641_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram10_run0 0 0 1 9 (90492627072818) false).map Grid.toRows)
private def box27641_8_gram10_left : Option (Grid 12) := box27641_8_gram10_leftRows.map Grid.ofRows
private theorem box27641_8_gram10_left_eq : splitChild? row27641Orientation.signs box27641_8_gram10_run0 0 0 1 9 (90492627072818) false = box27641_8_gram10_left := by decide +kernel

private def box27641_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram10_run0 0 0 1 9 (90492627072818) true).map Grid.toRows)
private def box27641_8_gram10_right : Option (Grid 12) := box27641_8_gram10_rightRows.map Grid.ofRows
private theorem box27641_8_gram10_right_eq : splitChild? row27641Orientation.signs box27641_8_gram10_run0 0 0 1 9 (90492627072818) true = box27641_8_gram10_right := by decide +kernel

private def box27641_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram10_left.bind (run row27641Orientation.signs 20 0x804186b9b8a997a8609465b38193a051a8419031403165b96394a194918484938193439180919641))).map Grid.toRows)
private def box27641_8_gram11_run0 : Option (Grid 12) := box27641_8_gram11_run0Rows.map Grid.ofRows
private theorem box27641_8_gram11_run0_eq : (box27641_8_gram10_left.bind (run row27641Orientation.signs 20 0x804186b9b8a997a8609465b38193a051a8419031403165b96394a194918484938193439180919641)) = box27641_8_gram11_run0 := by decide +kernel

private theorem box27641_8_gram11_run : box27641_8_gram10_left.bind (run row27641Orientation.signs 20 0x804186b9b8a997a8609465b38193a051a8419031403165b96394a194918484938193439180919641) = box27641_8_gram11_run0 :=
  box27641_8_gram11_run0_eq

private def box27641_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram11_run0 0 0 5 9 (-83766839006703) false).map Grid.toRows)
private def box27641_8_gram11_left : Option (Grid 12) := box27641_8_gram11_leftRows.map Grid.ofRows
private theorem box27641_8_gram11_left_eq : splitChild? row27641Orientation.signs box27641_8_gram11_run0 0 0 5 9 (-83766839006703) false = box27641_8_gram11_left := by decide +kernel

private def box27641_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram11_run0 0 0 5 9 (-83766839006703) true).map Grid.toRows)
private def box27641_8_gram11_right : Option (Grid 12) := box27641_8_gram11_rightRows.map Grid.ofRows
private theorem box27641_8_gram11_right_eq : splitChild? row27641Orientation.signs box27641_8_gram11_run0 0 0 5 9 (-83766839006703) true = box27641_8_gram11_right := by decide +kernel

private def box27641_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram11_left.bind (run row27641Orientation.signs 2 0x75a98593))).map Grid.toRows)
private def box27641_8_gram12_run0 : Option (Grid 12) := box27641_8_gram12_run0Rows.map Grid.ofRows
private theorem box27641_8_gram12_run0_eq : (box27641_8_gram11_left.bind (run row27641Orientation.signs 2 0x75a98593)) = box27641_8_gram12_run0 := by decide +kernel

private theorem box27641_8_gram12_run : box27641_8_gram11_left.bind (run row27641Orientation.signs 2 0x75a98593) = box27641_8_gram12_run0 :=
  box27641_8_gram12_run0_eq

private def box27641_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram12_run0 0 0 1 9 (71585947119180) false).map Grid.toRows)
private def box27641_8_gram12_left : Option (Grid 12) := box27641_8_gram12_leftRows.map Grid.ofRows
private theorem box27641_8_gram12_left_eq : splitChild? row27641Orientation.signs box27641_8_gram12_run0 0 0 1 9 (71585947119180) false = box27641_8_gram12_left := by decide +kernel

private def box27641_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram12_run0 0 0 1 9 (71585947119180) true).map Grid.toRows)
private def box27641_8_gram12_right : Option (Grid 12) := box27641_8_gram12_rightRows.map Grid.ofRows
private theorem box27641_8_gram12_right_eq : splitChild? row27641Orientation.signs box27641_8_gram12_run0 0 0 1 9 (71585947119180) true = box27641_8_gram12_right := by decide +kernel

private def box27641_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram12_left.bind (run row27641Orientation.signs 31 0xa0877095a05470625491a0918091509197817681a84186414031549071906120759871a5a195a19481947194609491848691859184914391509196419041))).map Grid.toRows)
private def box27641_8_gram13_run0 : Option (Grid 12) := box27641_8_gram13_run0Rows.map Grid.ofRows
private theorem box27641_8_gram13_run0_eq : (box27641_8_gram12_left.bind (run row27641Orientation.signs 31 0xa0877095a05470625491a0918091509197817681a84186414031549071906120759871a5a195a19481947194609491848691859184914391509196419041)) = box27641_8_gram13_run0 := by decide +kernel

private theorem box27641_8_gram13_run : box27641_8_gram12_left.bind (run row27641Orientation.signs 31 0xa0877095a05470625491a0918091509197817681a84186414031549071906120759871a5a195a19481947194609491848691859184914391509196419041) = box27641_8_gram13_run0 :=
  box27641_8_gram13_run0_eq

def box27641_8_gram13 : Tree 12 := .close 31 0xa0877095a05470625491a0918091509197817681a84186414031549071906120759871a5a195a19481947194609491848691859184914391509196419041
private theorem box27641_8_gram13_checked : box27641_8_gram13.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box27641_8_gram13_run (by decide +kernel)

private def box27641_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram12_right.bind (run row27641Orientation.signs 12 0x71837398a89797a8a897a0918091a8418193869184919031))).map Grid.toRows)
private def box27641_8_gram14_run0 : Option (Grid 12) := box27641_8_gram14_run0Rows.map Grid.ofRows
private theorem box27641_8_gram14_run0_eq : (box27641_8_gram12_right.bind (run row27641Orientation.signs 12 0x71837398a89797a8a897a0918091a8418193869184919031)) = box27641_8_gram14_run0 := by decide +kernel

private theorem box27641_8_gram14_run : box27641_8_gram12_right.bind (run row27641Orientation.signs 12 0x71837398a89797a8a897a0918091a8418193869184919031) = box27641_8_gram14_run0 :=
  box27641_8_gram14_run0_eq

private def box27641_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram14_run0 0 0 5 9 (-94022806441472) false).map Grid.toRows)
private def box27641_8_gram14_left : Option (Grid 12) := box27641_8_gram14_leftRows.map Grid.ofRows
private theorem box27641_8_gram14_left_eq : splitChild? row27641Orientation.signs box27641_8_gram14_run0 0 0 5 9 (-94022806441472) false = box27641_8_gram14_left := by decide +kernel

private def box27641_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram14_run0 0 0 5 9 (-94022806441472) true).map Grid.toRows)
private def box27641_8_gram14_right : Option (Grid 12) := box27641_8_gram14_rightRows.map Grid.ofRows
private theorem box27641_8_gram14_right_eq : splitChild? row27641Orientation.signs box27641_8_gram14_run0 0 0 5 9 (-94022806441472) true = box27641_8_gram14_right := by decide +kernel

private def box27641_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram14_left.bind (run row27641Orientation.signs 32 0xa0877062768171a970a971a5978175a971a57193978175a9739871a57193978175a87398a89771a57193978175a87398a89771a57193978175a87398a89771a571937183978175a87398a89771a58654549097a875a85091a84150a97598a195a0958593859154915091))).map Grid.toRows)
private def box27641_8_gram15_run0 : Option (Grid 12) := box27641_8_gram15_run0Rows.map Grid.ofRows
private theorem box27641_8_gram15_run0_eq : (box27641_8_gram14_left.bind (run row27641Orientation.signs 32 0xa0877062768171a970a971a5978175a971a57193978175a9739871a57193978175a87398a89771a57193978175a87398a89771a57193978175a87398a89771a571937183978175a87398a89771a58654549097a875a85091a84150a97598a195a0958593859154915091)) = box27641_8_gram15_run0 := by decide +kernel

private def box27641_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram15_run0.bind (run row27641Orientation.signs 21 0xa0877062768171a970a971a5978175a971a57193978175a9739871a57193978175a87398a89771a57193))).map Grid.toRows)
private def box27641_8_gram15_run32 : Option (Grid 12) := box27641_8_gram15_run32Rows.map Grid.ofRows
private theorem box27641_8_gram15_run32_eq : (box27641_8_gram15_run0.bind (run row27641Orientation.signs 21 0xa0877062768171a970a971a5978175a971a57193978175a9739871a57193978175a87398a89771a57193)) = box27641_8_gram15_run32 := by decide +kernel

private theorem box27641_8_gram15_run : box27641_8_gram14_left.bind (run row27641Orientation.signs 53 0xa0877062768171a970a971a5978175a971a57193978175a9739871a57193978175a87398a89771a57193978175a87398a89771a57193978175a87398a89771a571937183978175a87398a89771a58654549097a875a85091a84150a97598a195a0958593859154915091) = box27641_8_gram15_run32 :=
  run_from_eq row27641Orientation.signs 32 21 0xa0877062768171a970a971a5978175a971a57193978175a9739871a57193978175a87398a89771a57193978175a87398a89771a57193978175a87398a89771a571937183978175a87398a89771a58654549097a875a85091a84150a97598a195a0958593859154915091 box27641_8_gram15_run0_eq (box27641_8_gram15_run32_eq)

def box27641_8_gram15 : Tree 12 := .close 53 0xa0877062768171a970a971a5978175a971a57193978175a9739871a57193978175a87398a89771a57193978175a87398a89771a57193978175a87398a89771a571937183978175a87398a89771a58654549097a875a85091a84150a97598a195a0958593859154915091
private theorem box27641_8_gram15_checked : box27641_8_gram15.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box27641_8_gram15_run (by decide +kernel)

private def box27641_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram14_right.bind (run row27641Orientation.signs 16 0xa087a0957095706297817681612071a560949654865454907598859353915091))).map Grid.toRows)
private def box27641_8_gram16_run0 : Option (Grid 12) := box27641_8_gram16_run0Rows.map Grid.ofRows
private theorem box27641_8_gram16_run0_eq : (box27641_8_gram14_right.bind (run row27641Orientation.signs 16 0xa087a0957095706297817681612071a560949654865454907598859353915091)) = box27641_8_gram16_run0 := by decide +kernel

private theorem box27641_8_gram16_run : box27641_8_gram14_right.bind (run row27641Orientation.signs 16 0xa087a0957095706297817681612071a560949654865454907598859353915091) = box27641_8_gram16_run0 :=
  box27641_8_gram16_run0_eq

def box27641_8_gram16 : Tree 12 := .close 16 0xa087a0957095706297817681612071a560949654865454907598859353915091
private theorem box27641_8_gram16_checked : box27641_8_gram16.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box27641_8_gram16_run (by decide +kernel)

def box27641_8_gram14 : Tree 12 := .split 12 0x71837398a89797a8a897a0918091a8418193869184919031 5 9 (-94022806441472) box27641_8_gram15 box27641_8_gram16
private theorem box27641_8_gram14_checked : box27641_8_gram14.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box27641_8_gram14_run box27641_8_gram14_left_eq box27641_8_gram14_right_eq box27641_8_gram15_checked box27641_8_gram16_checked

def box27641_8_gram12 : Tree 12 := .split 2 0x75a98593 1 9 (71585947119180) box27641_8_gram13 box27641_8_gram14
private theorem box27641_8_gram12_checked : box27641_8_gram12.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box27641_8_gram12_run box27641_8_gram12_left_eq box27641_8_gram12_right_eq box27641_8_gram13_checked box27641_8_gram14_checked

private def box27641_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram11_right.bind (run row27641Orientation.signs 32 0xa0877062a0917681a841a190719070a997a8a08771a5a195709561a4a194a964706286917681a6519651a84175a9759871a5a19561a4a1946094a96465b3859371838691a651534154909650635075a997a87398a89761a4609465b3a6915061a65160519641635097a8a89761a46094a69150915061a651964150a961a4a691a091a8417598a1958591))).map Grid.toRows)
private def box27641_8_gram17_run0 : Option (Grid 12) := box27641_8_gram17_run0Rows.map Grid.ofRows
private theorem box27641_8_gram17_run0_eq : (box27641_8_gram11_right.bind (run row27641Orientation.signs 32 0xa0877062a0917681a841a190719070a997a8a08771a5a195709561a4a194a964706286917681a6519651a84175a9759871a5a19561a4a1946094a96465b3859371838691a651534154909650635075a997a87398a89761a4609465b3a6915061a65160519641635097a8a89761a46094a69150915061a651964150a961a4a691a091a8417598a1958591)) = box27641_8_gram17_run0 := by decide +kernel

private def box27641_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram17_run0.bind (run row27641Orientation.signs 32 0xa0877062a0917681a841a190719070a997a8a08771a5a195709561a4a194a964706286917681a6519651a84175a9759871a5a19561a4a1946094a96465b3859371838691a65153415490))).map Grid.toRows)
private def box27641_8_gram17_run32 : Option (Grid 12) := box27641_8_gram17_run32Rows.map Grid.ofRows
private theorem box27641_8_gram17_run32_eq : (box27641_8_gram17_run0.bind (run row27641Orientation.signs 32 0xa0877062a0917681a841a190719070a997a8a08771a5a195709561a4a194a964706286917681a6519651a84175a9759871a5a19561a4a1946094a96465b3859371838691a65153415490)) = box27641_8_gram17_run32 := by decide +kernel

private def box27641_8_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram17_run32.bind (run row27641Orientation.signs 5 0xa0877062a0917681a841))).map Grid.toRows)
private def box27641_8_gram17_run64 : Option (Grid 12) := box27641_8_gram17_run64Rows.map Grid.ofRows
private theorem box27641_8_gram17_run64_eq : (box27641_8_gram17_run32.bind (run row27641Orientation.signs 5 0xa0877062a0917681a841)) = box27641_8_gram17_run64 := by decide +kernel

private theorem box27641_8_gram17_run : box27641_8_gram11_right.bind (run row27641Orientation.signs 69 0xa0877062a0917681a841a190719070a997a8a08771a5a195709561a4a194a964706286917681a6519651a84175a9759871a5a19561a4a1946094a96465b3859371838691a651534154909650635075a997a87398a89761a4609465b3a6915061a65160519641635097a8a89761a46094a69150915061a651964150a961a4a691a091a8417598a1958591) = box27641_8_gram17_run64 :=
  run_from_eq row27641Orientation.signs 32 37 0xa0877062a0917681a841a190719070a997a8a08771a5a195709561a4a194a964706286917681a6519651a84175a9759871a5a19561a4a1946094a96465b3859371838691a651534154909650635075a997a87398a89761a4609465b3a6915061a65160519641635097a8a89761a46094a69150915061a651964150a961a4a691a091a8417598a1958591 box27641_8_gram17_run0_eq (run_from_eq row27641Orientation.signs 32 5 0xa0877062a0917681a841a190719070a997a8a08771a5a195709561a4a194a964706286917681a6519651a84175a9759871a5a19561a4a1946094a96465b3859371838691a65153415490 box27641_8_gram17_run32_eq (box27641_8_gram17_run64_eq))

def box27641_8_gram17 : Tree 12 := .close 69 0xa0877062a0917681a841a190719070a997a8a08771a5a195709561a4a194a964706286917681a6519651a84175a9759871a5a19561a4a1946094a96465b3859371838691a651534154909650635075a997a87398a89761a4609465b3a6915061a65160519641635097a8a89761a46094a69150915061a651964150a961a4a691a091a8417598a1958591
private theorem box27641_8_gram17_checked : box27641_8_gram17.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box27641_8_gram17_run (by decide +kernel)

def box27641_8_gram11 : Tree 12 := .split 20 0x804186b9b8a997a8609465b38193a051a8419031403165b96394a194918484938193439180919641 5 9 (-83766839006703) box27641_8_gram12 box27641_8_gram17
private theorem box27641_8_gram11_checked : box27641_8_gram11.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box27641_8_gram11_run box27641_8_gram11_left_eq box27641_8_gram11_right_eq box27641_8_gram12_checked box27641_8_gram17_checked

private def box27641_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram10_right.bind (run row27641Orientation.signs 8 0x7183739897a8a051a841a19581935091))).map Grid.toRows)
private def box27641_8_gram18_run0 : Option (Grid 12) := box27641_8_gram18_run0Rows.map Grid.ofRows
private theorem box27641_8_gram18_run0_eq : (box27641_8_gram10_right.bind (run row27641Orientation.signs 8 0x7183739897a8a051a841a19581935091)) = box27641_8_gram18_run0 := by decide +kernel

private theorem box27641_8_gram18_run : box27641_8_gram10_right.bind (run row27641Orientation.signs 8 0x7183739897a8a051a841a19581935091) = box27641_8_gram18_run0 :=
  box27641_8_gram18_run0_eq

private def box27641_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram18_run0 0 0 5 9 (-83766839006703) false).map Grid.toRows)
private def box27641_8_gram18_left : Option (Grid 12) := box27641_8_gram18_leftRows.map Grid.ofRows
private theorem box27641_8_gram18_left_eq : splitChild? row27641Orientation.signs box27641_8_gram18_run0 0 0 5 9 (-83766839006703) false = box27641_8_gram18_left := by decide +kernel

private def box27641_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram18_run0 0 0 5 9 (-83766839006703) true).map Grid.toRows)
private def box27641_8_gram18_right : Option (Grid 12) := box27641_8_gram18_rightRows.map Grid.ofRows
private theorem box27641_8_gram18_right_eq : splitChild? row27641Orientation.signs box27641_8_gram18_run0 0 0 5 9 (-83766839006703) true = box27641_8_gram18_right := by decide +kernel

private def box27641_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram18_left.bind (run row27641Orientation.signs 8 0xa897b7a997a871a5a84175a9ba95a195))).map Grid.toRows)
private def box27641_8_gram19_run0 : Option (Grid 12) := box27641_8_gram19_run0Rows.map Grid.ofRows
private theorem box27641_8_gram19_run0_eq : (box27641_8_gram18_left.bind (run row27641Orientation.signs 8 0xa897b7a997a871a5a84175a9ba95a195)) = box27641_8_gram19_run0 := by decide +kernel

private theorem box27641_8_gram19_run : box27641_8_gram18_left.bind (run row27641Orientation.signs 8 0xa897b7a997a871a5a84175a9ba95a195) = box27641_8_gram19_run0 :=
  box27641_8_gram19_run0_eq

private def box27641_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram19_run0 0 0 1 9 (109929323610833) false).map Grid.toRows)
private def box27641_8_gram19_left : Option (Grid 12) := box27641_8_gram19_leftRows.map Grid.ofRows
private theorem box27641_8_gram19_left_eq : splitChild? row27641Orientation.signs box27641_8_gram19_run0 0 0 1 9 (109929323610833) false = box27641_8_gram19_left := by decide +kernel

private def box27641_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram19_run0 0 0 1 9 (109929323610833) true).map Grid.toRows)
private def box27641_8_gram19_right : Option (Grid 12) := box27641_8_gram19_rightRows.map Grid.ofRows
private theorem box27641_8_gram19_right_eq : splitChild? row27641Orientation.signs box27641_8_gram19_run0 0 0 1 9 (109929323610833) true = box27641_8_gram19_right := by decide +kernel

private def box27641_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram19_left.bind (run row27641Orientation.signs 15 0x97a87398a89797a8a987a841609484918091403181934391a09196419031))).map Grid.toRows)
private def box27641_8_gram20_run0 : Option (Grid 12) := box27641_8_gram20_run0Rows.map Grid.ofRows
private theorem box27641_8_gram20_run0_eq : (box27641_8_gram19_left.bind (run row27641Orientation.signs 15 0x97a87398a89797a8a987a841609484918091403181934391a09196419031)) = box27641_8_gram20_run0 := by decide +kernel

private theorem box27641_8_gram20_run : box27641_8_gram19_left.bind (run row27641Orientation.signs 15 0x97a87398a89797a8a987a841609484918091403181934391a09196419031) = box27641_8_gram20_run0 :=
  box27641_8_gram20_run0_eq

private def box27641_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram20_run0 0 0 5 9 (-94022806441472) false).map Grid.toRows)
private def box27641_8_gram20_left : Option (Grid 12) := box27641_8_gram20_leftRows.map Grid.ofRows
private theorem box27641_8_gram20_left_eq : splitChild? row27641Orientation.signs box27641_8_gram20_run0 0 0 5 9 (-94022806441472) false = box27641_8_gram20_left := by decide +kernel

private def box27641_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram20_run0 0 0 5 9 (-94022806441472) true).map Grid.toRows)
private def box27641_8_gram20_right : Option (Grid 12) := box27641_8_gram20_rightRows.map Grid.ofRows
private theorem box27641_8_gram20_right_eq : splitChild? row27641Orientation.signs box27641_8_gram20_run0 0 0 5 9 (-94022806441472) true = box27641_8_gram20_right := by decide +kernel

private def box27641_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram20_left.bind (run row27641Orientation.signs 19 0x90646072769197819671762071a970a9a987706276919781a84171bab7a9ba95b195a1957193))).map Grid.toRows)
private def box27641_8_gram21_run0 : Option (Grid 12) := box27641_8_gram21_run0Rows.map Grid.ofRows
private theorem box27641_8_gram21_run0_eq : (box27641_8_gram20_left.bind (run row27641Orientation.signs 19 0x90646072769197819671762071a970a9a987706276919781a84171bab7a9ba95b195a1957193)) = box27641_8_gram21_run0 := by decide +kernel

private theorem box27641_8_gram21_run : box27641_8_gram20_left.bind (run row27641Orientation.signs 19 0x90646072769197819671762071a970a9a987706276919781a84171bab7a9ba95b195a1957193) = box27641_8_gram21_run0 :=
  box27641_8_gram21_run0_eq

def box27641_8_gram21 : Tree 12 := .close 19 0x90646072769197819671762071a970a9a987706276919781a84171bab7a9ba95b195a1957193
private theorem box27641_8_gram21_checked : box27641_8_gram21.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box27641_8_gram21_run (by decide +kernel)

private def box27641_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram20_right.bind (run row27641Orientation.signs 32 0x90646072769197819671762071a970a9a087719370627691978171bab7a9739871a5ba957193978175a997a87398a98771a57193a84175a997a87398a897b195a195))).map Grid.toRows)
private def box27641_8_gram22_run0 : Option (Grid 12) := box27641_8_gram22_run0Rows.map Grid.ofRows
private theorem box27641_8_gram22_run0_eq : (box27641_8_gram20_right.bind (run row27641Orientation.signs 32 0x90646072769197819671762071a970a9a087719370627691978171bab7a9739871a5ba957193978175a997a87398a98771a57193a84175a997a87398a897b195a195)) = box27641_8_gram22_run0 := by decide +kernel

private def box27641_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram22_run0.bind (run row27641Orientation.signs 1 0x9064))).map Grid.toRows)
private def box27641_8_gram22_run32 : Option (Grid 12) := box27641_8_gram22_run32Rows.map Grid.ofRows
private theorem box27641_8_gram22_run32_eq : (box27641_8_gram22_run0.bind (run row27641Orientation.signs 1 0x9064)) = box27641_8_gram22_run32 := by decide +kernel

private theorem box27641_8_gram22_run : box27641_8_gram20_right.bind (run row27641Orientation.signs 33 0x90646072769197819671762071a970a9a087719370627691978171bab7a9739871a5ba957193978175a997a87398a98771a57193a84175a997a87398a897b195a195) = box27641_8_gram22_run32 :=
  run_from_eq row27641Orientation.signs 32 1 0x90646072769197819671762071a970a9a087719370627691978171bab7a9739871a5ba957193978175a997a87398a98771a57193a84175a997a87398a897b195a195 box27641_8_gram22_run0_eq (box27641_8_gram22_run32_eq)

def box27641_8_gram22 : Tree 12 := .close 33 0x90646072769197819671762071a970a9a087719370627691978171bab7a9739871a5ba957193978175a997a87398a98771a57193a84175a997a87398a897b195a195
private theorem box27641_8_gram22_checked : box27641_8_gram22.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box27641_8_gram22_run (by decide +kernel)

def box27641_8_gram20 : Tree 12 := .split 15 0x97a87398a89797a8a987a841609484918091403181934391a09196419031 5 9 (-94022806441472) box27641_8_gram21 box27641_8_gram22
private theorem box27641_8_gram20_checked : box27641_8_gram20.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box27641_8_gram20_run box27641_8_gram20_left_eq box27641_8_gram20_right_eq box27641_8_gram21_checked box27641_8_gram22_checked

private def box27641_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram19_right.bind (run row27641Orientation.signs 13 0x93a8a897a9879781a841a34171bab195a1848493819371934391))).map Grid.toRows)
private def box27641_8_gram23_run0 : Option (Grid 12) := box27641_8_gram23_run0Rows.map Grid.ofRows
private theorem box27641_8_gram23_run0_eq : (box27641_8_gram19_right.bind (run row27641Orientation.signs 13 0x93a8a897a9879781a841a34171bab195a1848493819371934391)) = box27641_8_gram23_run0 := by decide +kernel

private theorem box27641_8_gram23_run : box27641_8_gram19_right.bind (run row27641Orientation.signs 13 0x93a8a897a9879781a841a34171bab195a1848493819371934391) = box27641_8_gram23_run0 :=
  box27641_8_gram23_run0_eq

def box27641_8_gram23 : Tree 12 := .close 13 0x93a8a897a9879781a841a34171bab195a1848493819371934391
private theorem box27641_8_gram23_checked : box27641_8_gram23.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box27641_8_gram23_run (by decide +kernel)

def box27641_8_gram19 : Tree 12 := .split 8 0xa897b7a997a871a5a84175a9ba95a195 1 9 (109929323610833) box27641_8_gram20 box27641_8_gram23
private theorem box27641_8_gram19_checked : box27641_8_gram19.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box27641_8_gram19_run box27641_8_gram19_left_eq box27641_8_gram19_right_eq box27641_8_gram20_checked box27641_8_gram23_checked

private def box27641_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram18_right.bind (run row27641Orientation.signs 2 0xa897ba95))).map Grid.toRows)
private def box27641_8_gram24_run0 : Option (Grid 12) := box27641_8_gram24_run0Rows.map Grid.ofRows
private theorem box27641_8_gram24_run0_eq : (box27641_8_gram18_right.bind (run row27641Orientation.signs 2 0xa897ba95)) = box27641_8_gram24_run0 := by decide +kernel

private theorem box27641_8_gram24_run : box27641_8_gram18_right.bind (run row27641Orientation.signs 2 0xa897ba95) = box27641_8_gram24_run0 :=
  box27641_8_gram24_run0_eq

private def box27641_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram24_run0 0 0 1 9 (109929323610833) false).map Grid.toRows)
private def box27641_8_gram24_left : Option (Grid 12) := box27641_8_gram24_leftRows.map Grid.ofRows
private theorem box27641_8_gram24_left_eq : splitChild? row27641Orientation.signs box27641_8_gram24_run0 0 0 1 9 (109929323610833) false = box27641_8_gram24_left := by decide +kernel

private def box27641_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram24_run0 0 0 1 9 (109929323610833) true).map Grid.toRows)
private def box27641_8_gram24_right : Option (Grid 12) := box27641_8_gram24_rightRows.map Grid.ofRows
private theorem box27641_8_gram24_right_eq : splitChild? row27641Orientation.signs box27641_8_gram24_run0 0 0 1 9 (109929323610833) true = box27641_8_gram24_right := by decide +kernel

private def box27641_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram24_left.bind (run row27641Orientation.signs 32 0x70627681867186417620612070a9a087a0956094706286919781768196418641612086b971a5b8956094965471935491549075a997a87598859180915091a8415031403185938193539143919031))).map Grid.toRows)
private def box27641_8_gram25_run0 : Option (Grid 12) := box27641_8_gram25_run0Rows.map Grid.ofRows
private theorem box27641_8_gram25_run0_eq : (box27641_8_gram24_left.bind (run row27641Orientation.signs 32 0x70627681867186417620612070a9a087a0956094706286919781768196418641612086b971a5b8956094965471935491549075a997a87598859180915091a8415031403185938193539143919031)) = box27641_8_gram25_run0 := by decide +kernel

private def box27641_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram25_run0.bind (run row27641Orientation.signs 7 0x70627681867186417620612070a9))).map Grid.toRows)
private def box27641_8_gram25_run32 : Option (Grid 12) := box27641_8_gram25_run32Rows.map Grid.ofRows
private theorem box27641_8_gram25_run32_eq : (box27641_8_gram25_run0.bind (run row27641Orientation.signs 7 0x70627681867186417620612070a9)) = box27641_8_gram25_run32 := by decide +kernel

private theorem box27641_8_gram25_run : box27641_8_gram24_left.bind (run row27641Orientation.signs 39 0x70627681867186417620612070a9a087a0956094706286919781768196418641612086b971a5b8956094965471935491549075a997a87598859180915091a8415031403185938193539143919031) = box27641_8_gram25_run32 :=
  run_from_eq row27641Orientation.signs 32 7 0x70627681867186417620612070a9a087a0956094706286919781768196418641612086b971a5b8956094965471935491549075a997a87598859180915091a8415031403185938193539143919031 box27641_8_gram25_run0_eq (box27641_8_gram25_run32_eq)

def box27641_8_gram25 : Tree 12 := .close 39 0x70627681867186417620612070a9a087a0956094706286919781768196418641612086b971a5b8956094965471935491549075a997a87598859180915091a8415031403185938193539143919031
private theorem box27641_8_gram25_checked : box27641_8_gram25.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box27641_8_gram25_run (by decide +kernel)

private def box27641_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram24_right.bind (run row27641Orientation.signs 32 0x7062768170a971a8a897a09771a5a184a193719397838691612086b9b8a975a973a970a997a8a398a9876094a841a3414031a1958493819396b14391a0919031))).map Grid.toRows)
private def box27641_8_gram26_run0 : Option (Grid 12) := box27641_8_gram26_run0Rows.map Grid.ofRows
private theorem box27641_8_gram26_run0_eq : (box27641_8_gram24_right.bind (run row27641Orientation.signs 32 0x7062768170a971a8a897a09771a5a184a193719397838691612086b9b8a975a973a970a997a8a398a9876094a841a3414031a1958493819396b14391a0919031)) = box27641_8_gram26_run0 := by decide +kernel

private theorem box27641_8_gram26_run : box27641_8_gram24_right.bind (run row27641Orientation.signs 32 0x7062768170a971a8a897a09771a5a184a193719397838691612086b9b8a975a973a970a997a8a398a9876094a841a3414031a1958493819396b14391a0919031) = box27641_8_gram26_run0 :=
  box27641_8_gram26_run0_eq

def box27641_8_gram26 : Tree 12 := .close 32 0x7062768170a971a8a897a09771a5a184a193719397838691612086b9b8a975a973a970a997a8a398a9876094a841a3414031a1958493819396b14391a0919031
private theorem box27641_8_gram26_checked : box27641_8_gram26.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box27641_8_gram26_run (by decide +kernel)

def box27641_8_gram24 : Tree 12 := .split 2 0xa897ba95 1 9 (109929323610833) box27641_8_gram25 box27641_8_gram26
private theorem box27641_8_gram24_checked : box27641_8_gram24.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box27641_8_gram24_run box27641_8_gram24_left_eq box27641_8_gram24_right_eq box27641_8_gram25_checked box27641_8_gram26_checked

def box27641_8_gram18 : Tree 12 := .split 8 0x7183739897a8a051a841a19581935091 5 9 (-83766839006703) box27641_8_gram19 box27641_8_gram24
private theorem box27641_8_gram18_checked : box27641_8_gram18.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box27641_8_gram18_run box27641_8_gram18_left_eq box27641_8_gram18_right_eq box27641_8_gram19_checked box27641_8_gram24_checked

def box27641_8_gram10 : Tree 12 := .split 1 0x8593 1 9 (90492627072818) box27641_8_gram11 box27641_8_gram18
private theorem box27641_8_gram10_checked : box27641_8_gram10.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box27641_8_gram10_run box27641_8_gram10_left_eq box27641_8_gram10_right_eq box27641_8_gram11_checked box27641_8_gram18_checked

private def box27641_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram9_right.bind (run row27641Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27641_8_gram27_run0 : Option (Grid 12) := box27641_8_gram27_run0Rows.map Grid.ofRows
private theorem box27641_8_gram27_run0_eq : (box27641_8_gram9_right.bind (run row27641Orientation.signs 1 0x8593)) = box27641_8_gram27_run0 := by decide +kernel

private theorem box27641_8_gram27_run : box27641_8_gram9_right.bind (run row27641Orientation.signs 1 0x8593) = box27641_8_gram27_run0 :=
  box27641_8_gram27_run0_eq

private def box27641_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram27_run0 0 0 1 9 (90492627072818) false).map Grid.toRows)
private def box27641_8_gram27_left : Option (Grid 12) := box27641_8_gram27_leftRows.map Grid.ofRows
private theorem box27641_8_gram27_left_eq : splitChild? row27641Orientation.signs box27641_8_gram27_run0 0 0 1 9 (90492627072818) false = box27641_8_gram27_left := by decide +kernel

private def box27641_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram27_run0 0 0 1 9 (90492627072818) true).map Grid.toRows)
private def box27641_8_gram27_right : Option (Grid 12) := box27641_8_gram27_rightRows.map Grid.ofRows
private theorem box27641_8_gram27_right_eq : splitChild? row27641Orientation.signs box27641_8_gram27_run0 0 0 1 9 (90492627072818) true = box27641_8_gram27_right := by decide +kernel

private def box27641_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram27_left.bind (run row27641Orientation.signs 12 0x6195916565a461a4a194a96496a154a1a691a651a195a194))).map Grid.toRows)
private def box27641_8_gram28_run0 : Option (Grid 12) := box27641_8_gram28_run0Rows.map Grid.ofRows
private theorem box27641_8_gram28_run0_eq : (box27641_8_gram27_left.bind (run row27641Orientation.signs 12 0x6195916565a461a4a194a96496a154a1a691a651a195a194)) = box27641_8_gram28_run0 := by decide +kernel

private theorem box27641_8_gram28_run : box27641_8_gram27_left.bind (run row27641Orientation.signs 12 0x6195916565a461a4a194a96496a154a1a691a651a195a194) = box27641_8_gram28_run0 :=
  box27641_8_gram28_run0_eq

def box27641_8_gram28 : Tree 12 := .close 12 0x6195916565a461a4a194a96496a154a1a691a651a195a194
private theorem box27641_8_gram28_checked : box27641_8_gram28.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box27641_8_gram28_run (by decide +kernel)

private def box27641_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram27_right.bind (run row27641Orientation.signs 8 0x71837598739897a8a841a34181934391))).map Grid.toRows)
private def box27641_8_gram29_run0 : Option (Grid 12) := box27641_8_gram29_run0Rows.map Grid.ofRows
private theorem box27641_8_gram29_run0_eq : (box27641_8_gram27_right.bind (run row27641Orientation.signs 8 0x71837598739897a8a841a34181934391)) = box27641_8_gram29_run0 := by decide +kernel

private theorem box27641_8_gram29_run : box27641_8_gram27_right.bind (run row27641Orientation.signs 8 0x71837598739897a8a841a34181934391) = box27641_8_gram29_run0 :=
  box27641_8_gram29_run0_eq

private def box27641_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram29_run0 0 0 5 9 (-42742969267629) false).map Grid.toRows)
private def box27641_8_gram29_left : Option (Grid 12) := box27641_8_gram29_leftRows.map Grid.ofRows
private theorem box27641_8_gram29_left_eq : splitChild? row27641Orientation.signs box27641_8_gram29_run0 0 0 5 9 (-42742969267629) false = box27641_8_gram29_left := by decide +kernel

private def box27641_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram29_run0 0 0 5 9 (-42742969267629) true).map Grid.toRows)
private def box27641_8_gram29_right : Option (Grid 12) := box27641_8_gram29_rightRows.map Grid.ofRows
private theorem box27641_8_gram29_right_eq : splitChild? row27641Orientation.signs box27641_8_gram29_run0 0 0 5 9 (-42742969267629) true = box27641_8_gram29_right := by decide +kernel

private def box27641_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram29_left.bind (run row27641Orientation.signs 7 0x7598739897a8a841ba95a1958593))).map Grid.toRows)
private def box27641_8_gram30_run0 : Option (Grid 12) := box27641_8_gram30_run0Rows.map Grid.ofRows
private theorem box27641_8_gram30_run0_eq : (box27641_8_gram29_left.bind (run row27641Orientation.signs 7 0x7598739897a8a841ba95a1958593)) = box27641_8_gram30_run0 := by decide +kernel

private theorem box27641_8_gram30_run : box27641_8_gram29_left.bind (run row27641Orientation.signs 7 0x7598739897a8a841ba95a1958593) = box27641_8_gram30_run0 :=
  box27641_8_gram30_run0_eq

private def box27641_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram30_run0 0 0 1 9 (109929323610833) false).map Grid.toRows)
private def box27641_8_gram30_left : Option (Grid 12) := box27641_8_gram30_leftRows.map Grid.ofRows
private theorem box27641_8_gram30_left_eq : splitChild? row27641Orientation.signs box27641_8_gram30_run0 0 0 1 9 (109929323610833) false = box27641_8_gram30_left := by decide +kernel

private def box27641_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram30_run0 0 0 1 9 (109929323610833) true).map Grid.toRows)
private def box27641_8_gram30_right : Option (Grid 12) := box27641_8_gram30_rightRows.map Grid.ofRows
private theorem box27641_8_gram30_right_eq : splitChild? row27641Orientation.signs box27641_8_gram30_run0 0 0 1 9 (109929323610833) true = box27641_8_gram30_right := by decide +kernel

private def box27641_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram30_left.bind (run row27641Orientation.signs 32 0x7631762121606350612071a9739897a56395a19565a46094a96496547183a653a6915491978163516051534140315490759871a5a395a1956394a19485938193549153914391509196419031))).map Grid.toRows)
private def box27641_8_gram31_run0 : Option (Grid 12) := box27641_8_gram31_run0Rows.map Grid.ofRows
private theorem box27641_8_gram31_run0_eq : (box27641_8_gram30_left.bind (run row27641Orientation.signs 32 0x7631762121606350612071a9739897a56395a19565a46094a96496547183a653a6915491978163516051534140315490759871a5a395a1956394a19485938193549153914391509196419031)) = box27641_8_gram31_run0 := by decide +kernel

private def box27641_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram31_run0.bind (run row27641Orientation.signs 6 0x7631762121606350612071a9))).map Grid.toRows)
private def box27641_8_gram31_run32 : Option (Grid 12) := box27641_8_gram31_run32Rows.map Grid.ofRows
private theorem box27641_8_gram31_run32_eq : (box27641_8_gram31_run0.bind (run row27641Orientation.signs 6 0x7631762121606350612071a9)) = box27641_8_gram31_run32 := by decide +kernel

private theorem box27641_8_gram31_run : box27641_8_gram30_left.bind (run row27641Orientation.signs 38 0x7631762121606350612071a9739897a56395a19565a46094a96496547183a653a6915491978163516051534140315490759871a5a395a1956394a19485938193549153914391509196419031) = box27641_8_gram31_run32 :=
  run_from_eq row27641Orientation.signs 32 6 0x7631762121606350612071a9739897a56395a19565a46094a96496547183a653a6915491978163516051534140315490759871a5a395a1956394a19485938193549153914391509196419031 box27641_8_gram31_run0_eq (box27641_8_gram31_run32_eq)

def box27641_8_gram31 : Tree 12 := .close 38 0x7631762121606350612071a9739897a56395a19565a46094a96496547183a653a6915491978163516051534140315490759871a5a395a1956394a19485938193549153914391509196419031
private theorem box27641_8_gram31_checked : box27641_8_gram31.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box27641_8_gram31_run (by decide +kernel)

private def box27641_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram30_right.bind (run row27641Orientation.signs 30 0x75a37593a341534173bab7a975a9b798a3987398a897a987a187719354919781a841a341549071a5b895a19585938493819371935391439150919031))).map Grid.toRows)
private def box27641_8_gram32_run0 : Option (Grid 12) := box27641_8_gram32_run0Rows.map Grid.ofRows
private theorem box27641_8_gram32_run0_eq : (box27641_8_gram30_right.bind (run row27641Orientation.signs 30 0x75a37593a341534173bab7a975a9b798a3987398a897a987a187719354919781a841a341549071a5b895a19585938493819371935391439150919031)) = box27641_8_gram32_run0 := by decide +kernel

private theorem box27641_8_gram32_run : box27641_8_gram30_right.bind (run row27641Orientation.signs 30 0x75a37593a341534173bab7a975a9b798a3987398a897a987a187719354919781a841a341549071a5b895a19585938493819371935391439150919031) = box27641_8_gram32_run0 :=
  box27641_8_gram32_run0_eq

def box27641_8_gram32 : Tree 12 := .close 30 0x75a37593a341534173bab7a975a9b798a3987398a897a987a187719354919781a841a341549071a5b895a19585938493819371935391439150919031
private theorem box27641_8_gram32_checked : box27641_8_gram32.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box27641_8_gram32_run (by decide +kernel)

def box27641_8_gram30 : Tree 12 := .split 7 0x7598739897a8a841ba95a1958593 1 9 (109929323610833) box27641_8_gram31 box27641_8_gram32
private theorem box27641_8_gram30_checked : box27641_8_gram30.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box27641_8_gram30_run box27641_8_gram30_left_eq box27641_8_gram30_right_eq box27641_8_gram31_checked box27641_8_gram32_checked

private def box27641_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram29_right.bind (run row27641Orientation.signs 17 0x75a375a975987398a38797a573a5a39573958593a891978153b9759871a5a1958593))).map Grid.toRows)
private def box27641_8_gram33_run0 : Option (Grid 12) := box27641_8_gram33_run0Rows.map Grid.ofRows
private theorem box27641_8_gram33_run0_eq : (box27641_8_gram29_right.bind (run row27641Orientation.signs 17 0x75a375a975987398a38797a573a5a39573958593a891978153b9759871a5a1958593)) = box27641_8_gram33_run0 := by decide +kernel

private theorem box27641_8_gram33_run : box27641_8_gram29_right.bind (run row27641Orientation.signs 17 0x75a375a975987398a38797a573a5a39573958593a891978153b9759871a5a1958593) = box27641_8_gram33_run0 :=
  box27641_8_gram33_run0_eq

def box27641_8_gram33 : Tree 12 := .close 17 0x75a375a975987398a38797a573a5a39573958593a891978153b9759871a5a1958593
private theorem box27641_8_gram33_checked : box27641_8_gram33.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box27641_8_gram33_run (by decide +kernel)

def box27641_8_gram29 : Tree 12 := .split 8 0x71837598739897a8a841a34181934391 5 9 (-42742969267629) box27641_8_gram30 box27641_8_gram33
private theorem box27641_8_gram29_checked : box27641_8_gram29.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box27641_8_gram29_run box27641_8_gram29_left_eq box27641_8_gram29_right_eq box27641_8_gram30_checked box27641_8_gram33_checked

def box27641_8_gram27 : Tree 12 := .split 1 0x8593 1 9 (90492627072818) box27641_8_gram28 box27641_8_gram29
private theorem box27641_8_gram27_checked : box27641_8_gram27.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box27641_8_gram27_run box27641_8_gram27_left_eq box27641_8_gram27_right_eq box27641_8_gram28_checked box27641_8_gram29_checked

def box27641_8_gram9 : Tree 12 := .split 1 0xa194 5 9 (-63254904137166) box27641_8_gram10 box27641_8_gram27
private theorem box27641_8_gram9_checked : box27641_8_gram9.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box27641_8_gram9_run box27641_8_gram9_left_eq box27641_8_gram9_right_eq box27641_8_gram10_checked box27641_8_gram27_checked

private def box27641_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram8_right.bind (run row27641Orientation.signs 5 0x216060212160609496b1))).map Grid.toRows)
private def box27641_8_gram34_run0 : Option (Grid 12) := box27641_8_gram34_run0Rows.map Grid.ofRows
private theorem box27641_8_gram34_run0_eq : (box27641_8_gram8_right.bind (run row27641Orientation.signs 5 0x216060212160609496b1)) = box27641_8_gram34_run0 := by decide +kernel

private theorem box27641_8_gram34_run : box27641_8_gram8_right.bind (run row27641Orientation.signs 5 0x216060212160609496b1) = box27641_8_gram34_run0 :=
  box27641_8_gram34_run0_eq

private def box27641_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram34_run0 0 0 5 9 (-63254904137166) false).map Grid.toRows)
private def box27641_8_gram34_left : Option (Grid 12) := box27641_8_gram34_leftRows.map Grid.ofRows
private theorem box27641_8_gram34_left_eq : splitChild? row27641Orientation.signs box27641_8_gram34_run0 0 0 5 9 (-63254904137166) false = box27641_8_gram34_left := by decide +kernel

private def box27641_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram34_run0 0 0 5 9 (-63254904137166) true).map Grid.toRows)
private def box27641_8_gram34_right : Option (Grid 12) := box27641_8_gram34_rightRows.map Grid.ofRows
private theorem box27641_8_gram34_right_eq : splitChild? row27641Orientation.signs box27641_8_gram34_run0 0 0 5 9 (-63254904137166) true = box27641_8_gram34_right := by decide +kernel

private def box27641_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram34_left.bind (run row27641Orientation.signs 7 0x7398a89797a8a841a19581939153))).map Grid.toRows)
private def box27641_8_gram35_run0 : Option (Grid 12) := box27641_8_gram35_run0Rows.map Grid.ofRows
private theorem box27641_8_gram35_run0_eq : (box27641_8_gram34_left.bind (run row27641Orientation.signs 7 0x7398a89797a8a841a19581939153)) = box27641_8_gram35_run0 := by decide +kernel

private theorem box27641_8_gram35_run : box27641_8_gram34_left.bind (run row27641Orientation.signs 7 0x7398a89797a8a841a19581939153) = box27641_8_gram35_run0 :=
  box27641_8_gram35_run0_eq

private def box27641_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram35_run0 0 0 1 9 (153467338814884) false).map Grid.toRows)
private def box27641_8_gram35_left : Option (Grid 12) := box27641_8_gram35_leftRows.map Grid.ofRows
private theorem box27641_8_gram35_left_eq : splitChild? row27641Orientation.signs box27641_8_gram35_run0 0 0 1 9 (153467338814884) false = box27641_8_gram35_left := by decide +kernel

private def box27641_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram35_run0 0 0 1 9 (153467338814884) true).map Grid.toRows)
private def box27641_8_gram35_right : Option (Grid 12) := box27641_8_gram35_rightRows.map Grid.ofRows
private theorem box27641_8_gram35_right_eq : splitChild? row27641Orientation.signs box27641_8_gram35_run0 0 0 1 9 (153467338814884) true = box27641_8_gram35_right := by decide +kernel

private def box27641_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram35_left.bind (run row27641Orientation.signs 18 0x73a87398a8979783a841a34173a997a8a398a987a18484934381a841a341849381934391))).map Grid.toRows)
private def box27641_8_gram36_run0 : Option (Grid 12) := box27641_8_gram36_run0Rows.map Grid.ofRows
private theorem box27641_8_gram36_run0_eq : (box27641_8_gram35_left.bind (run row27641Orientation.signs 18 0x73a87398a8979783a841a34173a997a8a398a987a18484934381a841a341849381934391)) = box27641_8_gram36_run0 := by decide +kernel

private theorem box27641_8_gram36_run : box27641_8_gram35_left.bind (run row27641Orientation.signs 18 0x73a87398a8979783a841a34173a997a8a398a987a18484934381a841a341849381934391) = box27641_8_gram36_run0 :=
  box27641_8_gram36_run0_eq

def box27641_8_gram36 : Tree 12 := .close 18 0x73a87398a8979783a841a34173a997a8a398a987a18484934381a841a341849381934391
private theorem box27641_8_gram36_checked : box27641_8_gram36.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box27641_8_gram36_run (by decide +kernel)

private def box27641_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram35_right.bind (run row27641Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27641_8_gram37_run0 : Option (Grid 12) := box27641_8_gram37_run0Rows.map Grid.ofRows
private theorem box27641_8_gram37_run0_eq : (box27641_8_gram35_right.bind (run row27641Orientation.signs 1 0x9051)) = box27641_8_gram37_run0 := by decide +kernel

private theorem box27641_8_gram37_run : box27641_8_gram35_right.bind (run row27641Orientation.signs 1 0x9051) = box27641_8_gram37_run0 :=
  box27641_8_gram37_run0_eq

def box27641_8_gram37 : Tree 12 := .close 1 0x9051
private theorem box27641_8_gram37_checked : box27641_8_gram37.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box27641_8_gram37_run (by decide +kernel)

def box27641_8_gram35 : Tree 12 := .split 7 0x7398a89797a8a841a19581939153 1 9 (153467338814884) box27641_8_gram36 box27641_8_gram37
private theorem box27641_8_gram35_checked : box27641_8_gram35.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box27641_8_gram35_run box27641_8_gram35_left_eq box27641_8_gram35_right_eq box27641_8_gram36_checked box27641_8_gram37_checked

private def box27641_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram34_right.bind (run row27641Orientation.signs 2 0xa1953210))).map Grid.toRows)
private def box27641_8_gram38_run0 : Option (Grid 12) := box27641_8_gram38_run0Rows.map Grid.ofRows
private theorem box27641_8_gram38_run0_eq : (box27641_8_gram34_right.bind (run row27641Orientation.signs 2 0xa1953210)) = box27641_8_gram38_run0 := by decide +kernel

private theorem box27641_8_gram38_run : box27641_8_gram34_right.bind (run row27641Orientation.signs 2 0xa1953210) = box27641_8_gram38_run0 :=
  box27641_8_gram38_run0_eq

private def box27641_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram38_run0 0 0 1 9 (168239413224878) false).map Grid.toRows)
private def box27641_8_gram38_left : Option (Grid 12) := box27641_8_gram38_leftRows.map Grid.ofRows
private theorem box27641_8_gram38_left_eq : splitChild? row27641Orientation.signs box27641_8_gram38_run0 0 0 1 9 (168239413224878) false = box27641_8_gram38_left := by decide +kernel

private def box27641_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram38_run0 0 0 1 9 (168239413224878) true).map Grid.toRows)
private def box27641_8_gram38_right : Option (Grid 12) := box27641_8_gram38_rightRows.map Grid.ofRows
private theorem box27641_8_gram38_right_eq : splitChild? row27641Orientation.signs box27641_8_gram38_run0 0 0 1 9 (168239413224878) true = box27641_8_gram38_right := by decide +kernel

private def box27641_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram38_left.bind (run row27641Orientation.signs 7 0x7398a89797a84381a84181934391))).map Grid.toRows)
private def box27641_8_gram39_run0 : Option (Grid 12) := box27641_8_gram39_run0Rows.map Grid.ofRows
private theorem box27641_8_gram39_run0_eq : (box27641_8_gram38_left.bind (run row27641Orientation.signs 7 0x7398a89797a84381a84181934391)) = box27641_8_gram39_run0 := by decide +kernel

private theorem box27641_8_gram39_run : box27641_8_gram38_left.bind (run row27641Orientation.signs 7 0x7398a89797a84381a84181934391) = box27641_8_gram39_run0 :=
  box27641_8_gram39_run0_eq

private def box27641_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram39_run0 0 0 5 9 (-42742969267629) false).map Grid.toRows)
private def box27641_8_gram39_left : Option (Grid 12) := box27641_8_gram39_leftRows.map Grid.ofRows
private theorem box27641_8_gram39_left_eq : splitChild? row27641Orientation.signs box27641_8_gram39_run0 0 0 5 9 (-42742969267629) false = box27641_8_gram39_left := by decide +kernel

private def box27641_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_8_gram39_run0 0 0 5 9 (-42742969267629) true).map Grid.toRows)
private def box27641_8_gram39_right : Option (Grid 12) := box27641_8_gram39_rightRows.map Grid.ofRows
private theorem box27641_8_gram39_right_eq : splitChild? row27641Orientation.signs box27641_8_gram39_run0 0 0 5 9 (-42742969267629) true = box27641_8_gram39_right := by decide +kernel

private def box27641_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram39_left.bind (run row27641Orientation.signs 30 0x71a575a375937193a3417398a387a18771a57395978175a971a57193978175a9759873987193978171a57395719375a997a871a5a8417598a1958593))).map Grid.toRows)
private def box27641_8_gram40_run0 : Option (Grid 12) := box27641_8_gram40_run0Rows.map Grid.ofRows
private theorem box27641_8_gram40_run0_eq : (box27641_8_gram39_left.bind (run row27641Orientation.signs 30 0x71a575a375937193a3417398a387a18771a57395978175a971a57193978175a9759873987193978171a57395719375a997a871a5a8417598a1958593)) = box27641_8_gram40_run0 := by decide +kernel

private theorem box27641_8_gram40_run : box27641_8_gram39_left.bind (run row27641Orientation.signs 30 0x71a575a375937193a3417398a387a18771a57395978175a971a57193978175a9759873987193978171a57395719375a997a871a5a8417598a1958593) = box27641_8_gram40_run0 :=
  box27641_8_gram40_run0_eq

def box27641_8_gram40 : Tree 12 := .close 30 0x71a575a375937193a3417398a387a18771a57395978175a971a57193978175a9759873987193978171a57395719375a997a871a5a8417598a1958593
private theorem box27641_8_gram40_checked : box27641_8_gram40.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box27641_8_gram40_run (by decide +kernel)

private def box27641_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram39_right.bind (run row27641Orientation.signs 11 0x975375a997a87398a897a98797a5a8417598a1958593))).map Grid.toRows)
private def box27641_8_gram41_run0 : Option (Grid 12) := box27641_8_gram41_run0Rows.map Grid.ofRows
private theorem box27641_8_gram41_run0_eq : (box27641_8_gram39_right.bind (run row27641Orientation.signs 11 0x975375a997a87398a897a98797a5a8417598a1958593)) = box27641_8_gram41_run0 := by decide +kernel

private theorem box27641_8_gram41_run : box27641_8_gram39_right.bind (run row27641Orientation.signs 11 0x975375a997a87398a897a98797a5a8417598a1958593) = box27641_8_gram41_run0 :=
  box27641_8_gram41_run0_eq

def box27641_8_gram41 : Tree 12 := .close 11 0x975375a997a87398a897a98797a5a8417598a1958593
private theorem box27641_8_gram41_checked : box27641_8_gram41.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box27641_8_gram41_run (by decide +kernel)

def box27641_8_gram39 : Tree 12 := .split 7 0x7398a89797a84381a84181934391 5 9 (-42742969267629) box27641_8_gram40 box27641_8_gram41
private theorem box27641_8_gram39_checked : box27641_8_gram39.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram38_left = true :=
  Tree.checkToFrom_split_eq box27641_8_gram39_run box27641_8_gram39_left_eq box27641_8_gram39_right_eq box27641_8_gram40_checked box27641_8_gram41_checked

private def box27641_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram38_right.bind (run row27641Orientation.signs 32 0x53b2b36263b132b1b261526121808230632061206310b2103210609465b132b14081b261b03180318490218082305210b19581938093804396b14391b091509195319031))).map Grid.toRows)
private def box27641_8_gram42_run0 : Option (Grid 12) := box27641_8_gram42_run0Rows.map Grid.ofRows
private theorem box27641_8_gram42_run0_eq : (box27641_8_gram38_right.bind (run row27641Orientation.signs 32 0x53b2b36263b132b1b261526121808230632061206310b2103210609465b132b14081b261b03180318490218082305210b19581938093804396b14391b091509195319031)) = box27641_8_gram42_run0 := by decide +kernel

private def box27641_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_8_gram42_run0.bind (run row27641Orientation.signs 2 0x53b2b362))).map Grid.toRows)
private def box27641_8_gram42_run32 : Option (Grid 12) := box27641_8_gram42_run32Rows.map Grid.ofRows
private theorem box27641_8_gram42_run32_eq : (box27641_8_gram42_run0.bind (run row27641Orientation.signs 2 0x53b2b362)) = box27641_8_gram42_run32 := by decide +kernel

private theorem box27641_8_gram42_run : box27641_8_gram38_right.bind (run row27641Orientation.signs 34 0x53b2b36263b132b1b261526121808230632061206310b2103210609465b132b14081b261b03180318490218082305210b19581938093804396b14391b091509195319031) = box27641_8_gram42_run32 :=
  run_from_eq row27641Orientation.signs 32 2 0x53b2b36263b132b1b261526121808230632061206310b2103210609465b132b14081b261b03180318490218082305210b19581938093804396b14391b091509195319031 box27641_8_gram42_run0_eq (box27641_8_gram42_run32_eq)

def box27641_8_gram42 : Tree 12 := .close 34 0x53b2b36263b132b1b261526121808230632061206310b2103210609465b132b14081b261b03180318490218082305210b19581938093804396b14391b091509195319031
private theorem box27641_8_gram42_checked : box27641_8_gram42.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box27641_8_gram42_run (by decide +kernel)

def box27641_8_gram38 : Tree 12 := .split 2 0xa1953210 1 9 (168239413224878) box27641_8_gram39 box27641_8_gram42
private theorem box27641_8_gram38_checked : box27641_8_gram38.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box27641_8_gram38_run box27641_8_gram38_left_eq box27641_8_gram38_right_eq box27641_8_gram39_checked box27641_8_gram42_checked

def box27641_8_gram34 : Tree 12 := .split 5 0x216060212160609496b1 5 9 (-63254904137166) box27641_8_gram35 box27641_8_gram38
private theorem box27641_8_gram34_checked : box27641_8_gram34.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box27641_8_gram34_run box27641_8_gram34_left_eq box27641_8_gram34_right_eq box27641_8_gram35_checked box27641_8_gram38_checked

def box27641_8_gram8 : Tree 12 := .split 0 0x0 1 9 (129366020148848) box27641_8_gram9 box27641_8_gram34
private theorem box27641_8_gram8_checked : box27641_8_gram8.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27641_8_gram8_run box27641_8_gram8_left_eq box27641_8_gram8_right_eq box27641_8_gram9_checked box27641_8_gram34_checked

def box27641_8_gram0 : Tree 12 := .split 3 0xa89791848531 5 9 (-104278773876240) box27641_8_gram1 box27641_8_gram8
private theorem box27641_8_gram0_checked : box27641_8_gram0.checkToFrom row27641Orientation.signs (fun _ => false) box27641_8_start = true :=
  Tree.checkToFrom_split_eq box27641_8_gram0_run box27641_8_gram0_left_eq box27641_8_gram0_right_eq box27641_8_gram1_checked box27641_8_gram8_checked

def box27641_8 : CoherenceTree 12 := .box box27641_8_gram0

theorem box27641_8_checked : box27641_8.withAngles row27641Pattern row27641Orientation.signs row27641Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27641Pattern) (s := row27641Orientation.signs) (cuts := row27641Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27641_8_gram0)
    box27641_8_start_eq box27641_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
