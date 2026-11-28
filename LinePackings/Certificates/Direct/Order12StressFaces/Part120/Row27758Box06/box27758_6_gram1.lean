module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box06.Bounds

/-! # Gram checks for row 27758 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_6_gram1_run : box27758_6_gram0_left.bind (run row27758Orientation.signs 0 0x0) = box27758_6_gram0_left :=
  run_from_zero row27758Orientation.signs 0 box27758_6_gram0_left

private def box27758_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram0_left 0 0 1 9 (128094201590957) false).map Grid.toRows)
private def box27758_6_gram1_left : Option (Grid 12) := box27758_6_gram1_leftRows.map Grid.ofRows
private theorem box27758_6_gram1_left_eq : splitChild? row27758Orientation.signs box27758_6_gram0_left 0 0 1 9 (128094201590957) false = box27758_6_gram1_left := by decide +kernel

private def box27758_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram0_left 0 0 1 9 (128094201590957) true).map Grid.toRows)
private def box27758_6_gram1_right : Option (Grid 12) := box27758_6_gram1_rightRows.map Grid.ofRows
private theorem box27758_6_gram1_right_eq : splitChild? row27758Orientation.signs box27758_6_gram0_left 0 0 1 9 (128094201590957) true = box27758_6_gram1_right := by decide +kernel

private def box27758_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram1_left.bind (run row27758Orientation.signs 9 0x905395409053954076946194905350919741))).map Grid.toRows)
private def box27758_6_gram2_run0 : Option (Grid 12) := box27758_6_gram2_run0Rows.map Grid.ofRows
private theorem box27758_6_gram2_run0_eq : (box27758_6_gram1_left.bind (run row27758Orientation.signs 9 0x905395409053954076946194905350919741)) = box27758_6_gram2_run0 := by decide +kernel

private theorem box27758_6_gram2_run : box27758_6_gram1_left.bind (run row27758Orientation.signs 9 0x905395409053954076946194905350919741) = box27758_6_gram2_run0 :=
  box27758_6_gram2_run0_eq

private def box27758_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram2_run0 0 0 4 6 (-160910657686001) false).map Grid.toRows)
private def box27758_6_gram2_left : Option (Grid 12) := box27758_6_gram2_leftRows.map Grid.ofRows
private theorem box27758_6_gram2_left_eq : splitChild? row27758Orientation.signs box27758_6_gram2_run0 0 0 4 6 (-160910657686001) false = box27758_6_gram2_left := by decide +kernel

private def box27758_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram2_run0 0 0 4 6 (-160910657686001) true).map Grid.toRows)
private def box27758_6_gram2_right : Option (Grid 12) := box27758_6_gram2_rightRows.map Grid.ofRows
private theorem box27758_6_gram2_right_eq : splitChild? row27758Orientation.signs box27758_6_gram2_run0 0 0 4 6 (-160910657686001) true = box27758_6_gram2_right := by decide +kernel

private def box27758_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram2_left.bind (run row27758Orientation.signs 9 0x607270916095916576946594976461546540))).map Grid.toRows)
private def box27758_6_gram3_run0 : Option (Grid 12) := box27758_6_gram3_run0Rows.map Grid.ofRows
private theorem box27758_6_gram3_run0_eq : (box27758_6_gram2_left.bind (run row27758Orientation.signs 9 0x607270916095916576946594976461546540)) = box27758_6_gram3_run0 := by decide +kernel

private theorem box27758_6_gram3_run : box27758_6_gram2_left.bind (run row27758Orientation.signs 9 0x607270916095916576946594976461546540) = box27758_6_gram3_run0 :=
  box27758_6_gram3_run0_eq

def box27758_6_gram3 : Tree 12 := .close 9 0x607270916095916576946594976461546540
private theorem box27758_6_gram3_checked : box27758_6_gram3.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram3_run (by decide +kernel)

private def box27758_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram2_right.bind (run row27758Orientation.signs 32 0x409660949053607270915091917095407694719491749764705490537062509197417590762076947194917497646072706297417620719491749764705460727590762070546072706275917091769460949764))).map Grid.toRows)
private def box27758_6_gram4_run0 : Option (Grid 12) := box27758_6_gram4_run0Rows.map Grid.ofRows
private theorem box27758_6_gram4_run0_eq : (box27758_6_gram2_right.bind (run row27758Orientation.signs 32 0x409660949053607270915091917095407694719491749764705490537062509197417590762076947194917497646072706297417620719491749764705460727590762070546072706275917091769460949764)) = box27758_6_gram4_run0 := by decide +kernel

private def box27758_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram4_run0.bind (run row27758Orientation.signs 10 0x4096609490536072709150919170954076947194))).map Grid.toRows)
private def box27758_6_gram4_run32 : Option (Grid 12) := box27758_6_gram4_run32Rows.map Grid.ofRows
private theorem box27758_6_gram4_run32_eq : (box27758_6_gram4_run0.bind (run row27758Orientation.signs 10 0x4096609490536072709150919170954076947194)) = box27758_6_gram4_run32 := by decide +kernel

private theorem box27758_6_gram4_run : box27758_6_gram2_right.bind (run row27758Orientation.signs 42 0x409660949053607270915091917095407694719491749764705490537062509197417590762076947194917497646072706297417620719491749764705460727590762070546072706275917091769460949764) = box27758_6_gram4_run32 :=
  run_from_eq row27758Orientation.signs 32 10 0x409660949053607270915091917095407694719491749764705490537062509197417590762076947194917497646072706297417620719491749764705460727590762070546072706275917091769460949764 box27758_6_gram4_run0_eq (box27758_6_gram4_run32_eq)

def box27758_6_gram4 : Tree 12 := .close 42 0x409660949053607270915091917095407694719491749764705490537062509197417590762076947194917497646072706297417620719491749764705460727590762070546072706275917091769460949764
private theorem box27758_6_gram4_checked : box27758_6_gram4.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram4_run (by decide +kernel)

def box27758_6_gram2 : Tree 12 := .split 9 0x905395409053954076946194905350919741 4 6 (-160910657686001) box27758_6_gram3 box27758_6_gram4
private theorem box27758_6_gram2_checked : box27758_6_gram2.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram2_run box27758_6_gram2_left_eq box27758_6_gram2_right_eq box27758_6_gram3_checked box27758_6_gram4_checked

private theorem box27758_6_gram5_run : box27758_6_gram1_right.bind (run row27758Orientation.signs 0 0x0) = box27758_6_gram1_right :=
  run_from_zero row27758Orientation.signs 0 box27758_6_gram1_right

private def box27758_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram1_right 0 0 4 6 (-160910657686001) false).map Grid.toRows)
private def box27758_6_gram5_left : Option (Grid 12) := box27758_6_gram5_leftRows.map Grid.ofRows
private theorem box27758_6_gram5_left_eq : splitChild? row27758Orientation.signs box27758_6_gram1_right 0 0 4 6 (-160910657686001) false = box27758_6_gram5_left := by decide +kernel

private def box27758_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram1_right 0 0 4 6 (-160910657686001) true).map Grid.toRows)
private def box27758_6_gram5_right : Option (Grid 12) := box27758_6_gram5_rightRows.map Grid.ofRows
private theorem box27758_6_gram5_right_eq : splitChild? row27758Orientation.signs box27758_6_gram1_right 0 0 4 6 (-160910657686001) true = box27758_6_gram5_right := by decide +kernel

private def box27758_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram5_left.bind (run row27758Orientation.signs 6 0xb1a5a465a165769465946194))).map Grid.toRows)
private def box27758_6_gram6_run0 : Option (Grid 12) := box27758_6_gram6_run0Rows.map Grid.ofRows
private theorem box27758_6_gram6_run0_eq : (box27758_6_gram5_left.bind (run row27758Orientation.signs 6 0xb1a5a465a165769465946194)) = box27758_6_gram6_run0 := by decide +kernel

private theorem box27758_6_gram6_run : box27758_6_gram5_left.bind (run row27758Orientation.signs 6 0xb1a5a465a165769465946194) = box27758_6_gram6_run0 :=
  box27758_6_gram6_run0_eq

private def box27758_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram6_run0 0 0 1 9 (167234068039000) false).map Grid.toRows)
private def box27758_6_gram6_left : Option (Grid 12) := box27758_6_gram6_leftRows.map Grid.ofRows
private theorem box27758_6_gram6_left_eq : splitChild? row27758Orientation.signs box27758_6_gram6_run0 0 0 1 9 (167234068039000) false = box27758_6_gram6_left := by decide +kernel

private def box27758_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram6_run0 0 0 1 9 (167234068039000) true).map Grid.toRows)
private def box27758_6_gram6_right : Option (Grid 12) := box27758_6_gram6_rightRows.map Grid.ofRows
private theorem box27758_6_gram6_right_eq : splitChild? row27758Orientation.signs box27758_6_gram6_run0 0 0 1 9 (167234068039000) true = box27758_6_gram6_right := by decide +kernel

private def box27758_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram6_left.bind (run row27758Orientation.signs 15 0x85bab563b6715361a841854163956195a465b1a465946194a18481939541))).map Grid.toRows)
private def box27758_6_gram7_run0 : Option (Grid 12) := box27758_6_gram7_run0Rows.map Grid.ofRows
private theorem box27758_6_gram7_run0_eq : (box27758_6_gram6_left.bind (run row27758Orientation.signs 15 0x85bab563b6715361a841854163956195a465b1a465946194a18481939541)) = box27758_6_gram7_run0 := by decide +kernel

private theorem box27758_6_gram7_run : box27758_6_gram6_left.bind (run row27758Orientation.signs 15 0x85bab563b6715361a841854163956195a465b1a465946194a18481939541) = box27758_6_gram7_run0 :=
  box27758_6_gram7_run0_eq

def box27758_6_gram7 : Tree 12 := .close 15 0x85bab563b6715361a841854163956195a465b1a465946194a18481939541
private theorem box27758_6_gram7_checked : box27758_6_gram7.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram7_run (by decide +kernel)

private def box27758_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram6_right.bind (run row27758Orientation.signs 24 0x85bab5747540b4a875847062a841854170415041849087406094a1547062408180318490609481938093804343919031))).map Grid.toRows)
private def box27758_6_gram8_run0 : Option (Grid 12) := box27758_6_gram8_run0Rows.map Grid.ofRows
private theorem box27758_6_gram8_run0_eq : (box27758_6_gram6_right.bind (run row27758Orientation.signs 24 0x85bab5747540b4a875847062a841854170415041849087406094a1547062408180318490609481938093804343919031)) = box27758_6_gram8_run0 := by decide +kernel

private theorem box27758_6_gram8_run : box27758_6_gram6_right.bind (run row27758Orientation.signs 24 0x85bab5747540b4a875847062a841854170415041849087406094a1547062408180318490609481938093804343919031) = box27758_6_gram8_run0 :=
  box27758_6_gram8_run0_eq

def box27758_6_gram8 : Tree 12 := .close 24 0x85bab5747540b4a875847062a841854170415041849087406094a1547062408180318490609481938093804343919031
private theorem box27758_6_gram8_checked : box27758_6_gram8.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram8_run (by decide +kernel)

def box27758_6_gram6 : Tree 12 := .split 6 0xb1a5a465a165769465946194 1 9 (167234068039000) box27758_6_gram7 box27758_6_gram8
private theorem box27758_6_gram6_checked : box27758_6_gram6.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram6_run box27758_6_gram6_left_eq box27758_6_gram6_right_eq box27758_6_gram7_checked box27758_6_gram8_checked

private theorem box27758_6_gram9_run : box27758_6_gram5_right.bind (run row27758Orientation.signs 0 0x0) = box27758_6_gram5_right :=
  run_from_zero row27758Orientation.signs 0 box27758_6_gram5_right

private def box27758_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram5_right 0 0 1 9 (167234068039000) false).map Grid.toRows)
private def box27758_6_gram9_left : Option (Grid 12) := box27758_6_gram9_leftRows.map Grid.ofRows
private theorem box27758_6_gram9_left_eq : splitChild? row27758Orientation.signs box27758_6_gram5_right 0 0 1 9 (167234068039000) false = box27758_6_gram9_left := by decide +kernel

private def box27758_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram5_right 0 0 1 9 (167234068039000) true).map Grid.toRows)
private def box27758_6_gram9_right : Option (Grid 12) := box27758_6_gram9_rightRows.map Grid.ofRows
private theorem box27758_6_gram9_right_eq : splitChild? row27758Orientation.signs box27758_6_gram5_right 0 0 1 9 (167234068039000) true = box27758_6_gram9_right := by decide +kernel

private def box27758_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram9_left.bind (run row27758Orientation.signs 13 0x7081403180437381438187416194609481934391509195419031))).map Grid.toRows)
private def box27758_6_gram10_run0 : Option (Grid 12) := box27758_6_gram10_run0Rows.map Grid.ofRows
private theorem box27758_6_gram10_run0_eq : (box27758_6_gram9_left.bind (run row27758Orientation.signs 13 0x7081403180437381438187416194609481934391509195419031)) = box27758_6_gram10_run0 := by decide +kernel

private theorem box27758_6_gram10_run : box27758_6_gram9_left.bind (run row27758Orientation.signs 13 0x7081403180437381438187416194609481934391509195419031) = box27758_6_gram10_run0 :=
  box27758_6_gram10_run0_eq

private def box27758_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram10_run0 0 0 4 6 (-138179019285480) false).map Grid.toRows)
private def box27758_6_gram10_left : Option (Grid 12) := box27758_6_gram10_leftRows.map Grid.ofRows
private theorem box27758_6_gram10_left_eq : splitChild? row27758Orientation.signs box27758_6_gram10_run0 0 0 4 6 (-138179019285480) false = box27758_6_gram10_left := by decide +kernel

private def box27758_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram10_run0 0 0 4 6 (-138179019285480) true).map Grid.toRows)
private def box27758_6_gram10_right : Option (Grid 12) := box27758_6_gram10_rightRows.map Grid.ofRows
private theorem box27758_6_gram10_right_eq : splitChild? row27758Orientation.signs box27758_6_gram10_run0 0 0 4 6 (-138179019285480) true = box27758_6_gram10_right := by decide +kernel

private def box27758_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram10_left.bind (run row27758Orientation.signs 32 0xb182b152827152717561b26182615261b65165417621b590b980b180718021806170b12087107610521082b7b087b1a5a1656094617450747154b073b0726072708140818271907180718741762175902130971087107310321071548273807370627590739032702160974073103210607270627361764121607620659461946094976470627641))).map Grid.toRows)
private def box27758_6_gram11_run0 : Option (Grid 12) := box27758_6_gram11_run0Rows.map Grid.ofRows
private theorem box27758_6_gram11_run0_eq : (box27758_6_gram10_left.bind (run row27758Orientation.signs 32 0xb182b152827152717561b26182615261b65165417621b590b980b180718021806170b12087107610521082b7b087b1a5a1656094617450747154b073b0726072708140818271907180718741762175902130971087107310321071548273807370627590739032702160974073103210607270627361764121607620659461946094976470627641)) = box27758_6_gram11_run0 := by decide +kernel

private def box27758_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram11_run0.bind (run row27758Orientation.signs 32 0xb182b152827152717561b26182615261b65165417621b590b980b180718021806170b12087107610521082b7b087b1a5a1656094617450747154b073b07260727081408182719071))).map Grid.toRows)
private def box27758_6_gram11_run32 : Option (Grid 12) := box27758_6_gram11_run32Rows.map Grid.ofRows
private theorem box27758_6_gram11_run32_eq : (box27758_6_gram11_run0.bind (run row27758Orientation.signs 32 0xb182b152827152717561b26182615261b65165417621b590b980b180718021806170b12087107610521082b7b087b1a5a1656094617450747154b073b07260727081408182719071)) = box27758_6_gram11_run32 := by decide +kernel

private def box27758_6_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram11_run32.bind (run row27758Orientation.signs 4 0xb182b15282715271))).map Grid.toRows)
private def box27758_6_gram11_run64 : Option (Grid 12) := box27758_6_gram11_run64Rows.map Grid.ofRows
private theorem box27758_6_gram11_run64_eq : (box27758_6_gram11_run32.bind (run row27758Orientation.signs 4 0xb182b15282715271)) = box27758_6_gram11_run64 := by decide +kernel

private theorem box27758_6_gram11_run : box27758_6_gram10_left.bind (run row27758Orientation.signs 68 0xb182b152827152717561b26182615261b65165417621b590b980b180718021806170b12087107610521082b7b087b1a5a1656094617450747154b073b0726072708140818271907180718741762175902130971087107310321071548273807370627590739032702160974073103210607270627361764121607620659461946094976470627641) = box27758_6_gram11_run64 :=
  run_from_eq row27758Orientation.signs 32 36 0xb182b152827152717561b26182615261b65165417621b590b980b180718021806170b12087107610521082b7b087b1a5a1656094617450747154b073b0726072708140818271907180718741762175902130971087107310321071548273807370627590739032702160974073103210607270627361764121607620659461946094976470627641 box27758_6_gram11_run0_eq (run_from_eq row27758Orientation.signs 32 4 0xb182b152827152717561b26182615261b65165417621b590b980b180718021806170b12087107610521082b7b087b1a5a1656094617450747154b073b07260727081408182719071 box27758_6_gram11_run32_eq (box27758_6_gram11_run64_eq))

def box27758_6_gram11 : Tree 12 := .close 68 0xb182b152827152717561b26182615261b65165417621b590b980b180718021806170b12087107610521082b7b087b1a5a1656094617450747154b073b0726072708140818271907180718741762175902130971087107310321071548273807370627590739032702160974073103210607270627361764121607620659461946094976470627641
private theorem box27758_6_gram11_checked : box27758_6_gram11.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram11_run (by decide +kernel)

private theorem box27758_6_gram12_run : box27758_6_gram10_right.bind (run row27758Orientation.signs 0 0x0) = box27758_6_gram10_right :=
  run_from_zero row27758Orientation.signs 0 box27758_6_gram10_right

private def box27758_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram10_right 0 0 1 9 (147664134814978) false).map Grid.toRows)
private def box27758_6_gram12_left : Option (Grid 12) := box27758_6_gram12_leftRows.map Grid.ofRows
private theorem box27758_6_gram12_left_eq : splitChild? row27758Orientation.signs box27758_6_gram10_right 0 0 1 9 (147664134814978) false = box27758_6_gram12_left := by decide +kernel

private def box27758_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram10_right 0 0 1 9 (147664134814978) true).map Grid.toRows)
private def box27758_6_gram12_right : Option (Grid 12) := box27758_6_gram12_rightRows.map Grid.ofRows
private theorem box27758_6_gram12_right_eq : splitChild? row27758Orientation.signs box27758_6_gram10_right 0 0 1 9 (147664134814978) true = box27758_6_gram12_right := by decide +kernel

private def box27758_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram12_left.bind (run row27758Orientation.signs 25 0x6094906460727081408190718071974187418490719097408710706270817641803140317620619460948193804343919031))).map Grid.toRows)
private def box27758_6_gram13_run0 : Option (Grid 12) := box27758_6_gram13_run0Rows.map Grid.ofRows
private theorem box27758_6_gram13_run0_eq : (box27758_6_gram12_left.bind (run row27758Orientation.signs 25 0x6094906460727081408190718071974187418490719097408710706270817641803140317620619460948193804343919031)) = box27758_6_gram13_run0 := by decide +kernel

private theorem box27758_6_gram13_run : box27758_6_gram12_left.bind (run row27758Orientation.signs 25 0x6094906460727081408190718071974187418490719097408710706270817641803140317620619460948193804343919031) = box27758_6_gram13_run0 :=
  box27758_6_gram13_run0_eq

def box27758_6_gram13 : Tree 12 := .close 25 0x6094906460727081408190718071974187418490719097408710706270817641803140317620619460948193804343919031
private theorem box27758_6_gram13_checked : box27758_6_gram13.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram13_run (by decide +kernel)

private def box27758_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram12_right.bind (run row27758Orientation.signs 32 0x71b8b1a5a16561747164b593b193a18282718761a26182617621b9802180b183b08382618230b398b98432618490b48021606094b083b07270814081874180318490a16565946194819386438043439195419031))).map Grid.toRows)
private def box27758_6_gram14_run0 : Option (Grid 12) := box27758_6_gram14_run0Rows.map Grid.ofRows
private theorem box27758_6_gram14_run0_eq : (box27758_6_gram12_right.bind (run row27758Orientation.signs 32 0x71b8b1a5a16561747164b593b193a18282718761a26182617621b9802180b183b08382618230b398b98432618490b48021606094b083b07270814081874180318490a16565946194819386438043439195419031)) = box27758_6_gram14_run0 := by decide +kernel

private def box27758_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram14_run0.bind (run row27758Orientation.signs 10 0x71b8b1a5a16561747164b593b193a18282718761))).map Grid.toRows)
private def box27758_6_gram14_run32 : Option (Grid 12) := box27758_6_gram14_run32Rows.map Grid.ofRows
private theorem box27758_6_gram14_run32_eq : (box27758_6_gram14_run0.bind (run row27758Orientation.signs 10 0x71b8b1a5a16561747164b593b193a18282718761)) = box27758_6_gram14_run32 := by decide +kernel

private theorem box27758_6_gram14_run : box27758_6_gram12_right.bind (run row27758Orientation.signs 42 0x71b8b1a5a16561747164b593b193a18282718761a26182617621b9802180b183b08382618230b398b98432618490b48021606094b083b07270814081874180318490a16565946194819386438043439195419031) = box27758_6_gram14_run32 :=
  run_from_eq row27758Orientation.signs 32 10 0x71b8b1a5a16561747164b593b193a18282718761a26182617621b9802180b183b08382618230b398b98432618490b48021606094b083b07270814081874180318490a16565946194819386438043439195419031 box27758_6_gram14_run0_eq (box27758_6_gram14_run32_eq)

def box27758_6_gram14 : Tree 12 := .close 42 0x71b8b1a5a16561747164b593b193a18282718761a26182617621b9802180b183b08382618230b398b98432618490b48021606094b083b07270814081874180318490a16565946194819386438043439195419031
private theorem box27758_6_gram14_checked : box27758_6_gram14.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram14_run (by decide +kernel)

def box27758_6_gram12 : Tree 12 := .split 0 0x0 1 9 (147664134814978) box27758_6_gram13 box27758_6_gram14
private theorem box27758_6_gram12_checked : box27758_6_gram12.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box27758_6_gram12_run box27758_6_gram12_left_eq box27758_6_gram12_right_eq box27758_6_gram13_checked box27758_6_gram14_checked

def box27758_6_gram10 : Tree 12 := .split 13 0x7081403180437381438187416194609481934391509195419031 4 6 (-138179019285480) box27758_6_gram11 box27758_6_gram12
private theorem box27758_6_gram10_checked : box27758_6_gram10.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram10_run box27758_6_gram10_left_eq box27758_6_gram10_right_eq box27758_6_gram11_checked box27758_6_gram12_checked

private def box27758_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram9_right.bind (run row27758Orientation.signs 16 0x8490b398b9848643438140818541849070814081874180318193804343919031))).map Grid.toRows)
private def box27758_6_gram15_run0 : Option (Grid 12) := box27758_6_gram15_run0Rows.map Grid.ofRows
private theorem box27758_6_gram15_run0_eq : (box27758_6_gram9_right.bind (run row27758Orientation.signs 16 0x8490b398b9848643438140818541849070814081874180318193804343919031)) = box27758_6_gram15_run0 := by decide +kernel

private theorem box27758_6_gram15_run : box27758_6_gram9_right.bind (run row27758Orientation.signs 16 0x8490b398b9848643438140818541849070814081874180318193804343919031) = box27758_6_gram15_run0 :=
  box27758_6_gram15_run0_eq

private def box27758_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram15_run0 0 0 4 6 (-138179019285480) false).map Grid.toRows)
private def box27758_6_gram15_left : Option (Grid 12) := box27758_6_gram15_leftRows.map Grid.ofRows
private theorem box27758_6_gram15_left_eq : splitChild? row27758Orientation.signs box27758_6_gram15_run0 0 0 4 6 (-138179019285480) false = box27758_6_gram15_left := by decide +kernel

private def box27758_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram15_run0 0 0 4 6 (-138179019285480) true).map Grid.toRows)
private def box27758_6_gram15_right : Option (Grid 12) := box27758_6_gram15_rightRows.map Grid.ofRows
private theorem box27758_6_gram15_right_eq : splitChild? row27758Orientation.signs box27758_6_gram15_run0 0 0 4 6 (-138179019285480) true = box27758_6_gram15_right := by decide +kernel

private def box27758_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram15_left.bind (run row27758Orientation.signs 32 0x85ba52b882b7b287b2855274b532528142818761536182615261326165418231a82176212130321085bab287a16552746174b532428187615361a2615261326165418231a8217621632121303210b287a1655274617442818761a261826132618231762121303210a165759461743261762121303210617497643261762121303210827132612130321032612180823032108261213032103261218082b78740823032107062216061207694659461946094))).map Grid.toRows)
private def box27758_6_gram16_run0 : Option (Grid 12) := box27758_6_gram16_run0Rows.map Grid.ofRows
private theorem box27758_6_gram16_run0_eq : (box27758_6_gram15_left.bind (run row27758Orientation.signs 32 0x85ba52b882b7b287b2855274b532528142818761536182615261326165418231a82176212130321085bab287a16552746174b532428187615361a2615261326165418231a8217621632121303210b287a1655274617442818761a261826132618231762121303210a165759461743261762121303210617497643261762121303210827132612130321032612180823032108261213032103261218082b78740823032107062216061207694659461946094)) = box27758_6_gram16_run0 := by decide +kernel

private def box27758_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram16_run0.bind (run row27758Orientation.signs 32 0x85ba52b882b7b287b2855274b532528142818761536182615261326165418231a82176212130321085bab287a16552746174b532428187615361a2615261326165418231a8217621632121303210b287a1655274617442818761a261826132618231762121303210a1657594617432617621))).map Grid.toRows)
private def box27758_6_gram16_run32 : Option (Grid 12) := box27758_6_gram16_run32Rows.map Grid.ofRows
private theorem box27758_6_gram16_run32_eq : (box27758_6_gram16_run0.bind (run row27758Orientation.signs 32 0x85ba52b882b7b287b2855274b532528142818761536182615261326165418231a82176212130321085bab287a16552746174b532428187615361a2615261326165418231a8217621632121303210b287a1655274617442818761a261826132618231762121303210a1657594617432617621)) = box27758_6_gram16_run32 := by decide +kernel

private def box27758_6_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram16_run32.bind (run row27758Orientation.signs 25 0x85ba52b882b7b287b2855274b532528142818761536182615261326165418231a82176212130321085bab287a16552746174))).map Grid.toRows)
private def box27758_6_gram16_run64 : Option (Grid 12) := box27758_6_gram16_run64Rows.map Grid.ofRows
private theorem box27758_6_gram16_run64_eq : (box27758_6_gram16_run32.bind (run row27758Orientation.signs 25 0x85ba52b882b7b287b2855274b532528142818761536182615261326165418231a82176212130321085bab287a16552746174)) = box27758_6_gram16_run64 := by decide +kernel

private theorem box27758_6_gram16_run : box27758_6_gram15_left.bind (run row27758Orientation.signs 89 0x85ba52b882b7b287b2855274b532528142818761536182615261326165418231a82176212130321085bab287a16552746174b532428187615361a2615261326165418231a8217621632121303210b287a1655274617442818761a261826132618231762121303210a165759461743261762121303210617497643261762121303210827132612130321032612180823032108261213032103261218082b78740823032107062216061207694659461946094) = box27758_6_gram16_run64 :=
  run_from_eq row27758Orientation.signs 32 57 0x85ba52b882b7b287b2855274b532528142818761536182615261326165418231a82176212130321085bab287a16552746174b532428187615361a2615261326165418231a8217621632121303210b287a1655274617442818761a261826132618231762121303210a165759461743261762121303210617497643261762121303210827132612130321032612180823032108261213032103261218082b78740823032107062216061207694659461946094 box27758_6_gram16_run0_eq (run_from_eq row27758Orientation.signs 32 25 0x85ba52b882b7b287b2855274b532528142818761536182615261326165418231a82176212130321085bab287a16552746174b532428187615361a2615261326165418231a8217621632121303210b287a1655274617442818761a261826132618231762121303210a1657594617432617621 box27758_6_gram16_run32_eq (box27758_6_gram16_run64_eq))

private def box27758_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram16_run64 0 0 1 9 (186804001263021) false).map Grid.toRows)
private def box27758_6_gram16_left : Option (Grid 12) := box27758_6_gram16_leftRows.map Grid.ofRows
private theorem box27758_6_gram16_left_eq : splitChild? row27758Orientation.signs box27758_6_gram16_run64 0 0 1 9 (186804001263021) false = box27758_6_gram16_left := by decide +kernel

private def box27758_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram16_run64 0 0 1 9 (186804001263021) true).map Grid.toRows)
private def box27758_6_gram16_right : Option (Grid 12) := box27758_6_gram16_rightRows.map Grid.ofRows
private theorem box27758_6_gram16_right_eq : splitChild? row27758Orientation.signs box27758_6_gram16_run64 0 0 1 9 (186804001263021) true = box27758_6_gram16_right := by decide +kernel

private def box27758_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram16_left.bind (run row27758Orientation.signs 2 0x85212180))).map Grid.toRows)
private def box27758_6_gram17_run0 : Option (Grid 12) := box27758_6_gram17_run0Rows.map Grid.ofRows
private theorem box27758_6_gram17_run0_eq : (box27758_6_gram16_left.bind (run row27758Orientation.signs 2 0x85212180)) = box27758_6_gram17_run0 := by decide +kernel

private theorem box27758_6_gram17_run : box27758_6_gram16_left.bind (run row27758Orientation.signs 2 0x85212180) = box27758_6_gram17_run0 :=
  box27758_6_gram17_run0_eq

def box27758_6_gram17 : Tree 12 := .close 2 0x85212180
private theorem box27758_6_gram17_checked : box27758_6_gram17.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram17_run (by decide +kernel)

private def box27758_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram16_right.bind (run row27758Orientation.signs 2 0x85212180))).map Grid.toRows)
private def box27758_6_gram18_run0 : Option (Grid 12) := box27758_6_gram18_run0Rows.map Grid.ofRows
private theorem box27758_6_gram18_run0_eq : (box27758_6_gram16_right.bind (run row27758Orientation.signs 2 0x85212180)) = box27758_6_gram18_run0 := by decide +kernel

private theorem box27758_6_gram18_run : box27758_6_gram16_right.bind (run row27758Orientation.signs 2 0x85212180) = box27758_6_gram18_run0 :=
  box27758_6_gram18_run0_eq

def box27758_6_gram18 : Tree 12 := .close 2 0x85212180
private theorem box27758_6_gram18_checked : box27758_6_gram18.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram18_run (by decide +kernel)

def box27758_6_gram16 : Tree 12 := .split 89 0x85ba52b882b7b287b2855274b532528142818761536182615261326165418231a82176212130321085bab287a16552746174b532428187615361a2615261326165418231a8217621632121303210b287a1655274617442818761a261826132618231762121303210a165759461743261762121303210617497643261762121303210827132612130321032612180823032108261213032103261218082b78740823032107062216061207694659461946094 1 9 (186804001263021) box27758_6_gram17 box27758_6_gram18
private theorem box27758_6_gram16_checked : box27758_6_gram16.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram16_run box27758_6_gram16_left_eq box27758_6_gram16_right_eq box27758_6_gram17_checked box27758_6_gram18_checked

private theorem box27758_6_gram19_run : box27758_6_gram15_right.bind (run row27758Orientation.signs 0 0x0) = box27758_6_gram15_right :=
  run_from_zero row27758Orientation.signs 0 box27758_6_gram15_right

private def box27758_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram15_right 0 0 1 9 (186804001263021) false).map Grid.toRows)
private def box27758_6_gram19_left : Option (Grid 12) := box27758_6_gram19_leftRows.map Grid.ofRows
private theorem box27758_6_gram19_left_eq : splitChild? row27758Orientation.signs box27758_6_gram15_right 0 0 1 9 (186804001263021) false = box27758_6_gram19_left := by decide +kernel

private def box27758_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram15_right 0 0 1 9 (186804001263021) true).map Grid.toRows)
private def box27758_6_gram19_right : Option (Grid 12) := box27758_6_gram19_rightRows.map Grid.ofRows
private theorem box27758_6_gram19_right_eq : splitChild? row27758Orientation.signs box27758_6_gram15_right 0 0 1 9 (186804001263021) true = box27758_6_gram19_right := by decide +kernel

private def box27758_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram19_left.bind (run row27758Orientation.signs 32 0xb5a8a8b5b593b983b352b271a8212180321085bab3985284b27452747164b154b593b193428182717561a2618261326153417621b9802180b398a895a165b984b184b083654343818261854153418490b4808640823021303210b3986094b984b083b07243817081408132618741803184902160619460948193809395419031))).map Grid.toRows)
private def box27758_6_gram20_run0 : Option (Grid 12) := box27758_6_gram20_run0Rows.map Grid.ofRows
private theorem box27758_6_gram20_run0_eq : (box27758_6_gram19_left.bind (run row27758Orientation.signs 32 0xb5a8a8b5b593b983b352b271a8212180321085bab3985284b27452747164b154b593b193428182717561a2618261326153417621b9802180b398a895a165b984b184b083654343818261854153418490b4808640823021303210b3986094b984b083b07243817081408132618741803184902160619460948193809395419031)) = box27758_6_gram20_run0 := by decide +kernel

private def box27758_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram20_run0.bind (run row27758Orientation.signs 32 0xb5a8a8b5b593b983b352b271a8212180321085bab3985284b27452747164b154b593b193428182717561a2618261326153417621b9802180b398a895a165b984))).map Grid.toRows)
private def box27758_6_gram20_run32 : Option (Grid 12) := box27758_6_gram20_run32Rows.map Grid.ofRows
private theorem box27758_6_gram20_run32_eq : (box27758_6_gram20_run0.bind (run row27758Orientation.signs 32 0xb5a8a8b5b593b983b352b271a8212180321085bab3985284b27452747164b154b593b193428182717561a2618261326153417621b9802180b398a895a165b984)) = box27758_6_gram20_run32 := by decide +kernel

private theorem box27758_6_gram20_run : box27758_6_gram19_left.bind (run row27758Orientation.signs 64 0xb5a8a8b5b593b983b352b271a8212180321085bab3985284b27452747164b154b593b193428182717561a2618261326153417621b9802180b398a895a165b984b184b083654343818261854153418490b4808640823021303210b3986094b984b083b07243817081408132618741803184902160619460948193809395419031) = box27758_6_gram20_run32 :=
  run_from_eq row27758Orientation.signs 32 32 0xb5a8a8b5b593b983b352b271a8212180321085bab3985284b27452747164b154b593b193428182717561a2618261326153417621b9802180b398a895a165b984b184b083654343818261854153418490b4808640823021303210b3986094b984b083b07243817081408132618741803184902160619460948193809395419031 box27758_6_gram20_run0_eq (box27758_6_gram20_run32_eq)

def box27758_6_gram20 : Tree 12 := .close 64 0xb5a8a8b5b593b983b352b271a8212180321085bab3985284b27452747164b154b593b193428182717561a2618261326153417621b9802180b398a895a165b984b184b083654343818261854153418490b4808640823021303210b3986094b984b083b07243817081408132618741803184902160619460948193809395419031
private theorem box27758_6_gram20_checked : box27758_6_gram20.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram20_run (by decide +kernel)

private def box27758_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram19_right.bind (run row27758Orientation.signs 32 0x908480545081845185ba50848154b593b98085bab398b593b083b980b398b984b0835341b480b398b984b083b072438170418490b480b398b984b083b07270814081a841874180318490a465a165659461948193809395419031))).map Grid.toRows)
private def box27758_6_gram21_run0 : Option (Grid 12) := box27758_6_gram21_run0Rows.map Grid.ofRows
private theorem box27758_6_gram21_run0_eq : (box27758_6_gram19_right.bind (run row27758Orientation.signs 32 0x908480545081845185ba50848154b593b98085bab398b593b083b980b398b984b0835341b480b398b984b083b072438170418490b480b398b984b083b07270814081a841874180318490a465a165659461948193809395419031)) = box27758_6_gram21_run0 := by decide +kernel

private def box27758_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram21_run0.bind (run row27758Orientation.signs 13 0x908480545081845185ba50848154b593b98085bab398b593b083))).map Grid.toRows)
private def box27758_6_gram21_run32 : Option (Grid 12) := box27758_6_gram21_run32Rows.map Grid.ofRows
private theorem box27758_6_gram21_run32_eq : (box27758_6_gram21_run0.bind (run row27758Orientation.signs 13 0x908480545081845185ba50848154b593b98085bab398b593b083)) = box27758_6_gram21_run32 := by decide +kernel

private theorem box27758_6_gram21_run : box27758_6_gram19_right.bind (run row27758Orientation.signs 45 0x908480545081845185ba50848154b593b98085bab398b593b083b980b398b984b0835341b480b398b984b083b072438170418490b480b398b984b083b07270814081a841874180318490a465a165659461948193809395419031) = box27758_6_gram21_run32 :=
  run_from_eq row27758Orientation.signs 32 13 0x908480545081845185ba50848154b593b98085bab398b593b083b980b398b984b0835341b480b398b984b083b072438170418490b480b398b984b083b07270814081a841874180318490a465a165659461948193809395419031 box27758_6_gram21_run0_eq (box27758_6_gram21_run32_eq)

def box27758_6_gram21 : Tree 12 := .close 45 0x908480545081845185ba50848154b593b98085bab398b593b083b980b398b984b0835341b480b398b984b083b072438170418490b480b398b984b083b07270814081a841874180318490a465a165659461948193809395419031
private theorem box27758_6_gram21_checked : box27758_6_gram21.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram21_run (by decide +kernel)

def box27758_6_gram19 : Tree 12 := .split 0 0x0 1 9 (186804001263021) box27758_6_gram20 box27758_6_gram21
private theorem box27758_6_gram19_checked : box27758_6_gram19.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box27758_6_gram19_run box27758_6_gram19_left_eq box27758_6_gram19_right_eq box27758_6_gram20_checked box27758_6_gram21_checked

def box27758_6_gram15 : Tree 12 := .split 16 0x8490b398b9848643438140818541849070814081874180318193804343919031 4 6 (-138179019285480) box27758_6_gram16 box27758_6_gram19
private theorem box27758_6_gram15_checked : box27758_6_gram15.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box27758_6_gram15_run box27758_6_gram15_left_eq box27758_6_gram15_right_eq box27758_6_gram16_checked box27758_6_gram19_checked

def box27758_6_gram9 : Tree 12 := .split 0 0x0 1 9 (167234068039000) box27758_6_gram10 box27758_6_gram15
private theorem box27758_6_gram9_checked : box27758_6_gram9.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box27758_6_gram9_run box27758_6_gram9_left_eq box27758_6_gram9_right_eq box27758_6_gram10_checked box27758_6_gram15_checked

def box27758_6_gram5 : Tree 12 := .split 0 0x0 4 6 (-160910657686001) box27758_6_gram6 box27758_6_gram9
private theorem box27758_6_gram5_checked : box27758_6_gram5.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27758_6_gram5_run box27758_6_gram5_left_eq box27758_6_gram5_right_eq box27758_6_gram6_checked box27758_6_gram9_checked

def box27758_6_gram1 : Tree 12 := .split 0 0x0 1 9 (128094201590957) box27758_6_gram2 box27758_6_gram5
theorem box27758_6_gram1_checked : box27758_6_gram1.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram1_run box27758_6_gram1_left_eq box27758_6_gram1_right_eq box27758_6_gram2_checked box27758_6_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
