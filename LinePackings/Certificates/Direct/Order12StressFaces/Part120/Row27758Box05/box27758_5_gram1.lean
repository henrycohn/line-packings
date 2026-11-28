module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box05.Bounds

/-! # Gram checks for row 27758 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_5_gram1_run : box27758_5_gram0_left.bind (run row27758Orientation.signs 0 0x0) = box27758_5_gram0_left :=
  run_from_zero row27758Orientation.signs 0 box27758_5_gram0_left

private def box27758_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram0_left 0 0 1 9 (127459561297800) false).map Grid.toRows)
private def box27758_5_gram1_left : Option (Grid 12) := box27758_5_gram1_leftRows.map Grid.ofRows
private theorem box27758_5_gram1_left_eq : splitChild? row27758Orientation.signs box27758_5_gram0_left 0 0 1 9 (127459561297800) false = box27758_5_gram1_left := by decide +kernel

private def box27758_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram0_left 0 0 1 9 (127459561297800) true).map Grid.toRows)
private def box27758_5_gram1_right : Option (Grid 12) := box27758_5_gram1_rightRows.map Grid.ofRows
private theorem box27758_5_gram1_right_eq : splitChild? row27758Orientation.signs box27758_5_gram0_left 0 0 1 9 (127459561297800) true = box27758_5_gram1_right := by decide +kernel

private def box27758_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram1_left.bind (run row27758Orientation.signs 8 0x90539540905395407694905350919741))).map Grid.toRows)
private def box27758_5_gram2_run0 : Option (Grid 12) := box27758_5_gram2_run0Rows.map Grid.ofRows
private theorem box27758_5_gram2_run0_eq : (box27758_5_gram1_left.bind (run row27758Orientation.signs 8 0x90539540905395407694905350919741)) = box27758_5_gram2_run0 := by decide +kernel

private theorem box27758_5_gram2_run : box27758_5_gram1_left.bind (run row27758Orientation.signs 8 0x90539540905395407694905350919741) = box27758_5_gram2_run0 :=
  box27758_5_gram2_run0_eq

private def box27758_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram2_run0 0 0 4 6 (-160380393783413) false).map Grid.toRows)
private def box27758_5_gram2_left : Option (Grid 12) := box27758_5_gram2_leftRows.map Grid.ofRows
private theorem box27758_5_gram2_left_eq : splitChild? row27758Orientation.signs box27758_5_gram2_run0 0 0 4 6 (-160380393783413) false = box27758_5_gram2_left := by decide +kernel

private def box27758_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram2_run0 0 0 4 6 (-160380393783413) true).map Grid.toRows)
private def box27758_5_gram2_right : Option (Grid 12) := box27758_5_gram2_rightRows.map Grid.ofRows
private theorem box27758_5_gram2_right_eq : splitChild? row27758Orientation.signs box27758_5_gram2_run0 0 0 4 6 (-160380393783413) true = box27758_5_gram2_right := by decide +kernel

private def box27758_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram2_left.bind (run row27758Orientation.signs 6 0x607270916095769465949764))).map Grid.toRows)
private def box27758_5_gram3_run0 : Option (Grid 12) := box27758_5_gram3_run0Rows.map Grid.ofRows
private theorem box27758_5_gram3_run0_eq : (box27758_5_gram2_left.bind (run row27758Orientation.signs 6 0x607270916095769465949764)) = box27758_5_gram3_run0 := by decide +kernel

private theorem box27758_5_gram3_run : box27758_5_gram2_left.bind (run row27758Orientation.signs 6 0x607270916095769465949764) = box27758_5_gram3_run0 :=
  box27758_5_gram3_run0_eq

def box27758_5_gram3 : Tree 12 := .close 6 0x607270916095769465949764
private theorem box27758_5_gram3_checked : box27758_5_gram3.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram3_run (by decide +kernel)

private def box27758_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram2_right.bind (run row27758Orientation.signs 32 0x106360727691709197417190917061707620619776946194617497646072974176207194917497647054607270627590762070546072706275917091769460949764))).map Grid.toRows)
private def box27758_5_gram4_run0 : Option (Grid 12) := box27758_5_gram4_run0Rows.map Grid.ofRows
private theorem box27758_5_gram4_run0_eq : (box27758_5_gram2_right.bind (run row27758Orientation.signs 32 0x106360727691709197417190917061707620619776946194617497646072974176207194917497647054607270627590762070546072706275917091769460949764)) = box27758_5_gram4_run0 := by decide +kernel

private def box27758_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram4_run0.bind (run row27758Orientation.signs 1 0x1063))).map Grid.toRows)
private def box27758_5_gram4_run32 : Option (Grid 12) := box27758_5_gram4_run32Rows.map Grid.ofRows
private theorem box27758_5_gram4_run32_eq : (box27758_5_gram4_run0.bind (run row27758Orientation.signs 1 0x1063)) = box27758_5_gram4_run32 := by decide +kernel

private theorem box27758_5_gram4_run : box27758_5_gram2_right.bind (run row27758Orientation.signs 33 0x106360727691709197417190917061707620619776946194617497646072974176207194917497647054607270627590762070546072706275917091769460949764) = box27758_5_gram4_run32 :=
  run_from_eq row27758Orientation.signs 32 1 0x106360727691709197417190917061707620619776946194617497646072974176207194917497647054607270627590762070546072706275917091769460949764 box27758_5_gram4_run0_eq (box27758_5_gram4_run32_eq)

def box27758_5_gram4 : Tree 12 := .close 33 0x106360727691709197417190917061707620619776946194617497646072974176207194917497647054607270627590762070546072706275917091769460949764
private theorem box27758_5_gram4_checked : box27758_5_gram4.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box27758_5_gram4_run (by decide +kernel)

def box27758_5_gram2 : Tree 12 := .split 8 0x90539540905395407694905350919741 4 6 (-160380393783413) box27758_5_gram3 box27758_5_gram4
private theorem box27758_5_gram2_checked : box27758_5_gram2.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27758_5_gram2_run box27758_5_gram2_left_eq box27758_5_gram2_right_eq box27758_5_gram3_checked box27758_5_gram4_checked

private theorem box27758_5_gram5_run : box27758_5_gram1_right.bind (run row27758Orientation.signs 0 0x0) = box27758_5_gram1_right :=
  run_from_zero row27758Orientation.signs 0 box27758_5_gram1_right

private def box27758_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram1_right 0 0 4 6 (-160380393783413) false).map Grid.toRows)
private def box27758_5_gram5_left : Option (Grid 12) := box27758_5_gram5_leftRows.map Grid.ofRows
private theorem box27758_5_gram5_left_eq : splitChild? row27758Orientation.signs box27758_5_gram1_right 0 0 4 6 (-160380393783413) false = box27758_5_gram5_left := by decide +kernel

private def box27758_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram1_right 0 0 4 6 (-160380393783413) true).map Grid.toRows)
private def box27758_5_gram5_right : Option (Grid 12) := box27758_5_gram5_rightRows.map Grid.ofRows
private theorem box27758_5_gram5_right_eq : splitChild? row27758Orientation.signs box27758_5_gram1_right 0 0 4 6 (-160380393783413) true = box27758_5_gram5_right := by decide +kernel

private def box27758_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram5_left.bind (run row27758Orientation.signs 6 0xb1a5a465a165769465946194))).map Grid.toRows)
private def box27758_5_gram6_run0 : Option (Grid 12) := box27758_5_gram6_run0Rows.map Grid.ofRows
private theorem box27758_5_gram6_run0_eq : (box27758_5_gram5_left.bind (run row27758Orientation.signs 6 0xb1a5a465a165769465946194)) = box27758_5_gram6_run0 := by decide +kernel

private theorem box27758_5_gram6_run : box27758_5_gram5_left.bind (run row27758Orientation.signs 6 0xb1a5a465a165769465946194) = box27758_5_gram6_run0 :=
  box27758_5_gram6_run0_eq

private def box27758_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram6_run0 0 0 1 9 (166732029938955) false).map Grid.toRows)
private def box27758_5_gram6_left : Option (Grid 12) := box27758_5_gram6_leftRows.map Grid.ofRows
private theorem box27758_5_gram6_left_eq : splitChild? row27758Orientation.signs box27758_5_gram6_run0 0 0 1 9 (166732029938955) false = box27758_5_gram6_left := by decide +kernel

private def box27758_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram6_run0 0 0 1 9 (166732029938955) true).map Grid.toRows)
private def box27758_5_gram6_right : Option (Grid 12) := box27758_5_gram6_rightRows.map Grid.ofRows
private theorem box27758_5_gram6_right_eq : splitChild? row27758Orientation.signs box27758_5_gram6_run0 0 0 1 9 (166732029938955) true = box27758_5_gram6_right := by decide +kernel

private def box27758_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram6_left.bind (run row27758Orientation.signs 14 0x85bab563b6715361a841854163956195b1a465946194a18481939541))).map Grid.toRows)
private def box27758_5_gram7_run0 : Option (Grid 12) := box27758_5_gram7_run0Rows.map Grid.ofRows
private theorem box27758_5_gram7_run0_eq : (box27758_5_gram6_left.bind (run row27758Orientation.signs 14 0x85bab563b6715361a841854163956195b1a465946194a18481939541)) = box27758_5_gram7_run0 := by decide +kernel

private theorem box27758_5_gram7_run : box27758_5_gram6_left.bind (run row27758Orientation.signs 14 0x85bab563b6715361a841854163956195b1a465946194a18481939541) = box27758_5_gram7_run0 :=
  box27758_5_gram7_run0_eq

def box27758_5_gram7 : Tree 12 := .close 14 0x85bab563b6715361a841854163956195b1a465946194a18481939541
private theorem box27758_5_gram7_checked : box27758_5_gram7.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram7_run (by decide +kernel)

private def box27758_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram6_right.bind (run row27758Orientation.signs 24 0x85bab5747540b4a875847062a84170415041849087406094a15470624081854180318490609481938093804343919031))).map Grid.toRows)
private def box27758_5_gram8_run0 : Option (Grid 12) := box27758_5_gram8_run0Rows.map Grid.ofRows
private theorem box27758_5_gram8_run0_eq : (box27758_5_gram6_right.bind (run row27758Orientation.signs 24 0x85bab5747540b4a875847062a84170415041849087406094a15470624081854180318490609481938093804343919031)) = box27758_5_gram8_run0 := by decide +kernel

private theorem box27758_5_gram8_run : box27758_5_gram6_right.bind (run row27758Orientation.signs 24 0x85bab5747540b4a875847062a84170415041849087406094a15470624081854180318490609481938093804343919031) = box27758_5_gram8_run0 :=
  box27758_5_gram8_run0_eq

def box27758_5_gram8 : Tree 12 := .close 24 0x85bab5747540b4a875847062a84170415041849087406094a15470624081854180318490609481938093804343919031
private theorem box27758_5_gram8_checked : box27758_5_gram8.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box27758_5_gram8_run (by decide +kernel)

def box27758_5_gram6 : Tree 12 := .split 6 0xb1a5a465a165769465946194 1 9 (166732029938955) box27758_5_gram7 box27758_5_gram8
private theorem box27758_5_gram6_checked : box27758_5_gram6.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box27758_5_gram6_run box27758_5_gram6_left_eq box27758_5_gram6_right_eq box27758_5_gram7_checked box27758_5_gram8_checked

private theorem box27758_5_gram9_run : box27758_5_gram5_right.bind (run row27758Orientation.signs 0 0x0) = box27758_5_gram5_right :=
  run_from_zero row27758Orientation.signs 0 box27758_5_gram5_right

private def box27758_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram5_right 0 0 1 9 (166732029938955) false).map Grid.toRows)
private def box27758_5_gram9_left : Option (Grid 12) := box27758_5_gram9_leftRows.map Grid.ofRows
private theorem box27758_5_gram9_left_eq : splitChild? row27758Orientation.signs box27758_5_gram5_right 0 0 1 9 (166732029938955) false = box27758_5_gram9_left := by decide +kernel

private def box27758_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram5_right 0 0 1 9 (166732029938955) true).map Grid.toRows)
private def box27758_5_gram9_right : Option (Grid 12) := box27758_5_gram9_rightRows.map Grid.ofRows
private theorem box27758_5_gram9_right_eq : splitChild? row27758Orientation.signs box27758_5_gram5_right 0 0 1 9 (166732029938955) true = box27758_5_gram9_right := by decide +kernel

private def box27758_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram9_left.bind (run row27758Orientation.signs 11 0x40314381708187416194609481938043439180919031))).map Grid.toRows)
private def box27758_5_gram10_run0 : Option (Grid 12) := box27758_5_gram10_run0Rows.map Grid.ofRows
private theorem box27758_5_gram10_run0_eq : (box27758_5_gram9_left.bind (run row27758Orientation.signs 11 0x40314381708187416194609481938043439180919031)) = box27758_5_gram10_run0 := by decide +kernel

private theorem box27758_5_gram10_run : box27758_5_gram9_left.bind (run row27758Orientation.signs 11 0x40314381708187416194609481938043439180919031) = box27758_5_gram10_run0 :=
  box27758_5_gram10_run0_eq

private def box27758_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram10_run0 0 0 4 6 (-137568341385064) false).map Grid.toRows)
private def box27758_5_gram10_left : Option (Grid 12) := box27758_5_gram10_leftRows.map Grid.ofRows
private theorem box27758_5_gram10_left_eq : splitChild? row27758Orientation.signs box27758_5_gram10_run0 0 0 4 6 (-137568341385064) false = box27758_5_gram10_left := by decide +kernel

private def box27758_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram10_run0 0 0 4 6 (-137568341385064) true).map Grid.toRows)
private def box27758_5_gram10_right : Option (Grid 12) := box27758_5_gram10_rightRows.map Grid.ofRows
private theorem box27758_5_gram10_right_eq : splitChild? row27758Orientation.signs box27758_5_gram10_run0 0 0 4 6 (-137568341385064) true = box27758_5_gram10_right := by decide +kernel

private def box27758_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram10_left.bind (run row27758Orientation.signs 22 0x6094607270814081907180718741719097108710706290719710976460727062764176206194609470627641))).map Grid.toRows)
private def box27758_5_gram11_run0 : Option (Grid 12) := box27758_5_gram11_run0Rows.map Grid.ofRows
private theorem box27758_5_gram11_run0_eq : (box27758_5_gram10_left.bind (run row27758Orientation.signs 22 0x6094607270814081907180718741719097108710706290719710976460727062764176206194609470627641)) = box27758_5_gram11_run0 := by decide +kernel

private theorem box27758_5_gram11_run : box27758_5_gram10_left.bind (run row27758Orientation.signs 22 0x6094607270814081907180718741719097108710706290719710976460727062764176206194609470627641) = box27758_5_gram11_run0 :=
  box27758_5_gram11_run0_eq

def box27758_5_gram11 : Tree 12 := .close 22 0x6094607270814081907180718741719097108710706290719710976460727062764176206194609470627641
private theorem box27758_5_gram11_checked : box27758_5_gram11.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram11_run (by decide +kernel)

private theorem box27758_5_gram12_run : box27758_5_gram10_right.bind (run row27758Orientation.signs 0 0x0) = box27758_5_gram10_right :=
  run_from_zero row27758Orientation.signs 0 box27758_5_gram10_right

private def box27758_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram10_right 0 0 1 9 (147095795618377) false).map Grid.toRows)
private def box27758_5_gram12_left : Option (Grid 12) := box27758_5_gram12_leftRows.map Grid.ofRows
private theorem box27758_5_gram12_left_eq : splitChild? row27758Orientation.signs box27758_5_gram10_right 0 0 1 9 (147095795618377) false = box27758_5_gram12_left := by decide +kernel

private def box27758_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram10_right 0 0 1 9 (147095795618377) true).map Grid.toRows)
private def box27758_5_gram12_right : Option (Grid 12) := box27758_5_gram12_rightRows.map Grid.ofRows
private theorem box27758_5_gram12_right_eq : splitChild? row27758Orientation.signs box27758_5_gram10_right 0 0 1 9 (147095795618377) true = box27758_5_gram12_right := by decide +kernel

private def box27758_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram12_left.bind (run row27758Orientation.signs 19 0x7062708180718710609460727062708187417641803140317620619460948193804343919031))).map Grid.toRows)
private def box27758_5_gram13_run0 : Option (Grid 12) := box27758_5_gram13_run0Rows.map Grid.ofRows
private theorem box27758_5_gram13_run0_eq : (box27758_5_gram12_left.bind (run row27758Orientation.signs 19 0x7062708180718710609460727062708187417641803140317620619460948193804343919031)) = box27758_5_gram13_run0 := by decide +kernel

private theorem box27758_5_gram13_run : box27758_5_gram12_left.bind (run row27758Orientation.signs 19 0x7062708180718710609460727062708187417641803140317620619460948193804343919031) = box27758_5_gram13_run0 :=
  box27758_5_gram13_run0_eq

def box27758_5_gram13 : Tree 12 := .close 19 0x7062708180718710609460727062708187417641803140317620619460948193804343919031
private theorem box27758_5_gram13_checked : box27758_5_gram13.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram13_run (by decide +kernel)

private def box27758_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram12_right.bind (run row27758Orientation.signs 32 0x21b7b287b187b1a5b285a165527461747164b593b193a1824281827187617561a26182615261854176218490b980218082303210b183b083826121608230b3986094b9844081326153418490b48021606094b0838643b072438170814081874180318490a1656594619481938043439195419031))).map Grid.toRows)
private def box27758_5_gram14_run0 : Option (Grid 12) := box27758_5_gram14_run0Rows.map Grid.ofRows
private theorem box27758_5_gram14_run0_eq : (box27758_5_gram12_right.bind (run row27758Orientation.signs 32 0x21b7b287b187b1a5b285a165527461747164b593b193a1824281827187617561a26182615261854176218490b980218082303210b183b083826121608230b3986094b9844081326153418490b48021606094b0838643b072438170814081874180318490a1656594619481938043439195419031)) = box27758_5_gram14_run0 := by decide +kernel

private def box27758_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram14_run0.bind (run row27758Orientation.signs 26 0x21b7b287b187b1a5b285a165527461747164b593b193a1824281827187617561a26182615261854176218490b980218082303210))).map Grid.toRows)
private def box27758_5_gram14_run32 : Option (Grid 12) := box27758_5_gram14_run32Rows.map Grid.ofRows
private theorem box27758_5_gram14_run32_eq : (box27758_5_gram14_run0.bind (run row27758Orientation.signs 26 0x21b7b287b187b1a5b285a165527461747164b593b193a1824281827187617561a26182615261854176218490b980218082303210)) = box27758_5_gram14_run32 := by decide +kernel

private theorem box27758_5_gram14_run : box27758_5_gram12_right.bind (run row27758Orientation.signs 58 0x21b7b287b187b1a5b285a165527461747164b593b193a1824281827187617561a26182615261854176218490b980218082303210b183b083826121608230b3986094b9844081326153418490b48021606094b0838643b072438170814081874180318490a1656594619481938043439195419031) = box27758_5_gram14_run32 :=
  run_from_eq row27758Orientation.signs 32 26 0x21b7b287b187b1a5b285a165527461747164b593b193a1824281827187617561a26182615261854176218490b980218082303210b183b083826121608230b3986094b9844081326153418490b48021606094b0838643b072438170814081874180318490a1656594619481938043439195419031 box27758_5_gram14_run0_eq (box27758_5_gram14_run32_eq)

def box27758_5_gram14 : Tree 12 := .close 58 0x21b7b287b187b1a5b285a165527461747164b593b193a1824281827187617561a26182615261854176218490b980218082303210b183b083826121608230b3986094b9844081326153418490b48021606094b0838643b072438170814081874180318490a1656594619481938043439195419031
private theorem box27758_5_gram14_checked : box27758_5_gram14.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box27758_5_gram14_run (by decide +kernel)

def box27758_5_gram12 : Tree 12 := .split 0 0x0 1 9 (147095795618377) box27758_5_gram13 box27758_5_gram14
private theorem box27758_5_gram12_checked : box27758_5_gram12.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box27758_5_gram12_run box27758_5_gram12_left_eq box27758_5_gram12_right_eq box27758_5_gram13_checked box27758_5_gram14_checked

def box27758_5_gram10 : Tree 12 := .split 11 0x40314381708187416194609481938043439180919031 4 6 (-137568341385064) box27758_5_gram11 box27758_5_gram12
private theorem box27758_5_gram10_checked : box27758_5_gram10.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box27758_5_gram10_run box27758_5_gram10_left_eq box27758_5_gram10_right_eq box27758_5_gram11_checked box27758_5_gram12_checked

private def box27758_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram9_right.bind (run row27758Orientation.signs 14 0xb398b984b07285417041849040818490408187418031819380919031))).map Grid.toRows)
private def box27758_5_gram15_run0 : Option (Grid 12) := box27758_5_gram15_run0Rows.map Grid.ofRows
private theorem box27758_5_gram15_run0_eq : (box27758_5_gram9_right.bind (run row27758Orientation.signs 14 0xb398b984b07285417041849040818490408187418031819380919031)) = box27758_5_gram15_run0 := by decide +kernel

private theorem box27758_5_gram15_run : box27758_5_gram9_right.bind (run row27758Orientation.signs 14 0xb398b984b07285417041849040818490408187418031819380919031) = box27758_5_gram15_run0 :=
  box27758_5_gram15_run0_eq

private def box27758_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram15_run0 0 0 4 6 (-137568341385064) false).map Grid.toRows)
private def box27758_5_gram15_left : Option (Grid 12) := box27758_5_gram15_leftRows.map Grid.ofRows
private theorem box27758_5_gram15_left_eq : splitChild? row27758Orientation.signs box27758_5_gram15_run0 0 0 4 6 (-137568341385064) false = box27758_5_gram15_left := by decide +kernel

private def box27758_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram15_run0 0 0 4 6 (-137568341385064) true).map Grid.toRows)
private def box27758_5_gram15_right : Option (Grid 12) := box27758_5_gram15_rightRows.map Grid.ofRows
private theorem box27758_5_gram15_right_eq : splitChild? row27758Orientation.signs box27758_5_gram15_run0 0 0 4 6 (-137568341385064) true = box27758_5_gram15_right := by decide +kernel

private def box27758_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram15_left.bind (run row27758Orientation.signs 32 0x82b7b2855274b5325281428187618261823176212130321085bab2876174b53253615261326165418231a8217621632121303210b287a1655274617442818761a26182613261823176212130321061748271326176212130321075943261213032103261218082b797408740823032109764706221606120a1657694659461946094))).map Grid.toRows)
private def box27758_5_gram16_run0 : Option (Grid 12) := box27758_5_gram16_run0Rows.map Grid.ofRows
private theorem box27758_5_gram16_run0_eq : (box27758_5_gram15_left.bind (run row27758Orientation.signs 32 0x82b7b2855274b5325281428187618261823176212130321085bab2876174b53253615261326165418231a8217621632121303210b287a1655274617442818761a26182613261823176212130321061748271326176212130321075943261213032103261218082b797408740823032109764706221606120a1657694659461946094)) = box27758_5_gram16_run0 := by decide +kernel

private def box27758_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram16_run0.bind (run row27758Orientation.signs 32 0x82b7b2855274b5325281428187618261823176212130321085bab2876174b53253615261326165418231a8217621632121303210b287a1655274617442818761a261))).map Grid.toRows)
private def box27758_5_gram16_run32 : Option (Grid 12) := box27758_5_gram16_run32Rows.map Grid.ofRows
private theorem box27758_5_gram16_run32_eq : (box27758_5_gram16_run0.bind (run row27758Orientation.signs 32 0x82b7b2855274b5325281428187618261823176212130321085bab2876174b53253615261326165418231a8217621632121303210b287a1655274617442818761a261)) = box27758_5_gram16_run32 := by decide +kernel

private def box27758_5_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram16_run32.bind (run row27758Orientation.signs 1 0x82b7))).map Grid.toRows)
private def box27758_5_gram16_run64 : Option (Grid 12) := box27758_5_gram16_run64Rows.map Grid.ofRows
private theorem box27758_5_gram16_run64_eq : (box27758_5_gram16_run32.bind (run row27758Orientation.signs 1 0x82b7)) = box27758_5_gram16_run64 := by decide +kernel

private theorem box27758_5_gram16_run : box27758_5_gram15_left.bind (run row27758Orientation.signs 65 0x82b7b2855274b5325281428187618261823176212130321085bab2876174b53253615261326165418231a8217621632121303210b287a1655274617442818761a26182613261823176212130321061748271326176212130321075943261213032103261218082b797408740823032109764706221606120a1657694659461946094) = box27758_5_gram16_run64 :=
  run_from_eq row27758Orientation.signs 32 33 0x82b7b2855274b5325281428187618261823176212130321085bab2876174b53253615261326165418231a8217621632121303210b287a1655274617442818761a26182613261823176212130321061748271326176212130321075943261213032103261218082b797408740823032109764706221606120a1657694659461946094 box27758_5_gram16_run0_eq (run_from_eq row27758Orientation.signs 32 1 0x82b7b2855274b5325281428187618261823176212130321085bab2876174b53253615261326165418231a8217621632121303210b287a1655274617442818761a261 box27758_5_gram16_run32_eq (box27758_5_gram16_run64_eq))

def box27758_5_gram16 : Tree 12 := .close 65 0x82b7b2855274b5325281428187618261823176212130321085bab2876174b53253615261326165418231a8217621632121303210b287a1655274617442818761a26182613261823176212130321061748271326176212130321075943261213032103261218082b797408740823032109764706221606120a1657694659461946094
private theorem box27758_5_gram16_checked : box27758_5_gram16.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram16_run (by decide +kernel)

private theorem box27758_5_gram17_run : box27758_5_gram15_right.bind (run row27758Orientation.signs 0 0x0) = box27758_5_gram15_right :=
  run_from_zero row27758Orientation.signs 0 box27758_5_gram15_right

private def box27758_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram15_right 0 0 1 9 (186368264259532) false).map Grid.toRows)
private def box27758_5_gram17_left : Option (Grid 12) := box27758_5_gram17_leftRows.map Grid.ofRows
private theorem box27758_5_gram17_left_eq : splitChild? row27758Orientation.signs box27758_5_gram15_right 0 0 1 9 (186368264259532) false = box27758_5_gram17_left := by decide +kernel

private def box27758_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram15_right 0 0 1 9 (186368264259532) true).map Grid.toRows)
private def box27758_5_gram17_right : Option (Grid 12) := box27758_5_gram17_rightRows.map Grid.ofRows
private theorem box27758_5_gram17_right_eq : splitChild? row27758Orientation.signs box27758_5_gram15_right 0 0 1 9 (186368264259532) true = box27758_5_gram17_right := by decide +kernel

private def box27758_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram17_left.bind (run row27758Orientation.signs 32 0xb182b152b532b27182712180321082b7b2855284b27452747164b154b593b193428182718761756182617621b980b480218085bab398a895b984b584b184b08365438261854153418490b4808640823021303210b3986094b984b083b072438170814081326187418031849021606194609481938093439195419031))).map Grid.toRows)
private def box27758_5_gram18_run0 : Option (Grid 12) := box27758_5_gram18_run0Rows.map Grid.ofRows
private theorem box27758_5_gram18_run0_eq : (box27758_5_gram17_left.bind (run row27758Orientation.signs 32 0xb182b152b532b27182712180321082b7b2855284b27452747164b154b593b193428182718761756182617621b980b480218085bab398a895b984b584b184b08365438261854153418490b4808640823021303210b3986094b984b083b072438170814081326187418031849021606194609481938093439195419031)) = box27758_5_gram18_run0 := by decide +kernel

private def box27758_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram18_run0.bind (run row27758Orientation.signs 30 0xb182b152b532b27182712180321082b7b2855284b27452747164b154b593b193428182718761756182617621b980b480218085bab398a895b984b584))).map Grid.toRows)
private def box27758_5_gram18_run32 : Option (Grid 12) := box27758_5_gram18_run32Rows.map Grid.ofRows
private theorem box27758_5_gram18_run32_eq : (box27758_5_gram18_run0.bind (run row27758Orientation.signs 30 0xb182b152b532b27182712180321082b7b2855284b27452747164b154b593b193428182718761756182617621b980b480218085bab398a895b984b584)) = box27758_5_gram18_run32 := by decide +kernel

private theorem box27758_5_gram18_run : box27758_5_gram17_left.bind (run row27758Orientation.signs 62 0xb182b152b532b27182712180321082b7b2855284b27452747164b154b593b193428182718761756182617621b980b480218085bab398a895b984b584b184b08365438261854153418490b4808640823021303210b3986094b984b083b072438170814081326187418031849021606194609481938093439195419031) = box27758_5_gram18_run32 :=
  run_from_eq row27758Orientation.signs 32 30 0xb182b152b532b27182712180321082b7b2855284b27452747164b154b593b193428182718761756182617621b980b480218085bab398a895b984b584b184b08365438261854153418490b4808640823021303210b3986094b984b083b072438170814081326187418031849021606194609481938093439195419031 box27758_5_gram18_run0_eq (box27758_5_gram18_run32_eq)

def box27758_5_gram18 : Tree 12 := .close 62 0xb182b152b532b27182712180321082b7b2855284b27452747164b154b593b193428182718761756182617621b980b480218085bab398a895b984b584b184b08365438261854153418490b4808640823021303210b3986094b984b083b072438170814081326187418031849021606194609481938093439195419031
private theorem box27758_5_gram18_checked : box27758_5_gram18.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram18_run (by decide +kernel)

private def box27758_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram17_right.bind (run row27758Orientation.signs 32 0x854185ba8154b593a85085bab398b5935341b980b398b984a084b0835043b07243818541704150418490b480b398b984b0834081a061a84180318490b480a465a16565946194609481938093b0838043439195419031))).map Grid.toRows)
private def box27758_5_gram19_run0 : Option (Grid 12) := box27758_5_gram19_run0Rows.map Grid.ofRows
private theorem box27758_5_gram19_run0_eq : (box27758_5_gram17_right.bind (run row27758Orientation.signs 32 0x854185ba8154b593a85085bab398b5935341b980b398b984a084b0835043b07243818541704150418490b480b398b984b0834081a061a84180318490b480a465a16565946194609481938093b0838043439195419031)) = box27758_5_gram19_run0 := by decide +kernel

private def box27758_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram19_run0.bind (run row27758Orientation.signs 11 0x854185ba8154b593a85085bab398b5935341b980b398))).map Grid.toRows)
private def box27758_5_gram19_run32 : Option (Grid 12) := box27758_5_gram19_run32Rows.map Grid.ofRows
private theorem box27758_5_gram19_run32_eq : (box27758_5_gram19_run0.bind (run row27758Orientation.signs 11 0x854185ba8154b593a85085bab398b5935341b980b398)) = box27758_5_gram19_run32 := by decide +kernel

private theorem box27758_5_gram19_run : box27758_5_gram17_right.bind (run row27758Orientation.signs 43 0x854185ba8154b593a85085bab398b5935341b980b398b984a084b0835043b07243818541704150418490b480b398b984b0834081a061a84180318490b480a465a16565946194609481938093b0838043439195419031) = box27758_5_gram19_run32 :=
  run_from_eq row27758Orientation.signs 32 11 0x854185ba8154b593a85085bab398b5935341b980b398b984a084b0835043b07243818541704150418490b480b398b984b0834081a061a84180318490b480a465a16565946194609481938093b0838043439195419031 box27758_5_gram19_run0_eq (box27758_5_gram19_run32_eq)

def box27758_5_gram19 : Tree 12 := .close 43 0x854185ba8154b593a85085bab398b5935341b980b398b984a084b0835043b07243818541704150418490b480b398b984b0834081a061a84180318490b480a465a16565946194609481938093b0838043439195419031
private theorem box27758_5_gram19_checked : box27758_5_gram19.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box27758_5_gram19_run (by decide +kernel)

def box27758_5_gram17 : Tree 12 := .split 0 0x0 1 9 (186368264259532) box27758_5_gram18 box27758_5_gram19
private theorem box27758_5_gram17_checked : box27758_5_gram17.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box27758_5_gram17_run box27758_5_gram17_left_eq box27758_5_gram17_right_eq box27758_5_gram18_checked box27758_5_gram19_checked

def box27758_5_gram15 : Tree 12 := .split 14 0xb398b984b07285417041849040818490408187418031819380919031 4 6 (-137568341385064) box27758_5_gram16 box27758_5_gram17
private theorem box27758_5_gram15_checked : box27758_5_gram15.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box27758_5_gram15_run box27758_5_gram15_left_eq box27758_5_gram15_right_eq box27758_5_gram16_checked box27758_5_gram17_checked

def box27758_5_gram9 : Tree 12 := .split 0 0x0 1 9 (166732029938955) box27758_5_gram10 box27758_5_gram15
private theorem box27758_5_gram9_checked : box27758_5_gram9.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box27758_5_gram9_run box27758_5_gram9_left_eq box27758_5_gram9_right_eq box27758_5_gram10_checked box27758_5_gram15_checked

def box27758_5_gram5 : Tree 12 := .split 0 0x0 4 6 (-160380393783413) box27758_5_gram6 box27758_5_gram9
private theorem box27758_5_gram5_checked : box27758_5_gram5.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27758_5_gram5_run box27758_5_gram5_left_eq box27758_5_gram5_right_eq box27758_5_gram6_checked box27758_5_gram9_checked

def box27758_5_gram1 : Tree 12 := .split 0 0x0 1 9 (127459561297800) box27758_5_gram2 box27758_5_gram5
theorem box27758_5_gram1_checked : box27758_5_gram1.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27758_5_gram1_run box27758_5_gram1_left_eq box27758_5_gram1_right_eq box27758_5_gram2_checked box27758_5_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
