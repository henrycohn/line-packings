module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23071 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23071_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23071Pattern row23071Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box23071_6_start : Option (Grid 12) := box23071_6_startRows.map Grid.ofRows
private theorem box23071_6_start_eq : (some (angleStart row23071Pattern row23071Cuts (207482242207841, 207851678114774))) = box23071_6_start := by decide +kernel

private def box23071_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_6_start.bind (run row23071Orientation.signs 27 0x2153213032102153213032102153213032102153738554818051502121303210a5b785b7a587a287b275a0642153a062649021303210))).map Grid.toRows)
private def box23071_6_gram0_run0 : Option (Grid 12) := box23071_6_gram0_run0Rows.map Grid.ofRows
private theorem box23071_6_gram0_run0_eq : (box23071_6_start.bind (run row23071Orientation.signs 27 0x2153213032102153213032102153213032102153738554818051502121303210a5b785b7a587a287b275a0642153a062649021303210)) = box23071_6_gram0_run0 := by decide +kernel

private theorem box23071_6_gram0_run : box23071_6_start.bind (run row23071Orientation.signs 27 0x2153213032102153213032102153213032102153738554818051502121303210a5b785b7a587a287b275a0642153a062649021303210) = box23071_6_gram0_run0 :=
  box23071_6_gram0_run0_eq

private def box23071_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_6_gram0_run0 0 0 2 11 (97787607416412) false).map Grid.toRows)
private def box23071_6_gram0_left : Option (Grid 12) := box23071_6_gram0_leftRows.map Grid.ofRows
private theorem box23071_6_gram0_left_eq : splitChild? row23071Orientation.signs box23071_6_gram0_run0 0 0 2 11 (97787607416412) false = box23071_6_gram0_left := by decide +kernel

private def box23071_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_6_gram0_run0 0 0 2 11 (97787607416412) true).map Grid.toRows)
private def box23071_6_gram0_right : Option (Grid 12) := box23071_6_gram0_rightRows.map Grid.ofRows
private theorem box23071_6_gram0_right_eq : splitChild? row23071Orientation.signs box23071_6_gram0_run0 0 0 2 11 (97787607416412) true = box23071_6_gram0_right := by decide +kernel

private def box23071_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_6_gram0_left.bind (run row23071Orientation.signs 17 0xa872a2b882a7a28782b7b28782baa2b782a7b28782baa2b782a7a27373b8b3723210))).map Grid.toRows)
private def box23071_6_gram1_run0 : Option (Grid 12) := box23071_6_gram1_run0Rows.map Grid.ofRows
private theorem box23071_6_gram1_run0_eq : (box23071_6_gram0_left.bind (run row23071Orientation.signs 17 0xa872a2b882a7a28782b7b28782baa2b782a7b28782baa2b782a7a27373b8b3723210)) = box23071_6_gram1_run0 := by decide +kernel

private theorem box23071_6_gram1_run : box23071_6_gram0_left.bind (run row23071Orientation.signs 17 0xa872a2b882a7a28782b7b28782baa2b782a7b28782baa2b782a7a27373b8b3723210) = box23071_6_gram1_run0 :=
  box23071_6_gram1_run0_eq

def box23071_6_gram1 : Tree 12 := .close 17 0xa872a2b882a7a28782b7b28782baa2b782a7b28782baa2b782a7a27373b8b3723210
private theorem box23071_6_gram1_checked : box23071_6_gram1.checkToFrom row23071Orientation.signs (fun _ => false) box23071_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box23071_6_gram1_run (by decide +kernel)

private def box23071_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_6_gram0_right.bind (run row23071Orientation.signs 4 0xa2b576a2b0525021))).map Grid.toRows)
private def box23071_6_gram2_run0 : Option (Grid 12) := box23071_6_gram2_run0Rows.map Grid.ofRows
private theorem box23071_6_gram2_run0_eq : (box23071_6_gram0_right.bind (run row23071Orientation.signs 4 0xa2b576a2b0525021)) = box23071_6_gram2_run0 := by decide +kernel

private theorem box23071_6_gram2_run : box23071_6_gram0_right.bind (run row23071Orientation.signs 4 0xa2b576a2b0525021) = box23071_6_gram2_run0 :=
  box23071_6_gram2_run0_eq

private def box23071_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_6_gram2_run0 0 0 0 7 (137646794155272) false).map Grid.toRows)
private def box23071_6_gram2_left : Option (Grid 12) := box23071_6_gram2_leftRows.map Grid.ofRows
private theorem box23071_6_gram2_left_eq : splitChild? row23071Orientation.signs box23071_6_gram2_run0 0 0 0 7 (137646794155272) false = box23071_6_gram2_left := by decide +kernel

private def box23071_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_6_gram2_run0 0 0 0 7 (137646794155272) true).map Grid.toRows)
private def box23071_6_gram2_right : Option (Grid 12) := box23071_6_gram2_rightRows.map Grid.ofRows
private theorem box23071_6_gram2_right_eq : splitChild? row23071Orientation.signs box23071_6_gram2_run0 0 0 0 7 (137646794155272) true = box23071_6_gram2_right := by decide +kernel

private def box23071_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_6_gram2_left.bind (run row23071Orientation.signs 6 0x70bab0a770a4b072a0727460))).map Grid.toRows)
private def box23071_6_gram3_run0 : Option (Grid 12) := box23071_6_gram3_run0Rows.map Grid.ofRows
private theorem box23071_6_gram3_run0_eq : (box23071_6_gram2_left.bind (run row23071Orientation.signs 6 0x70bab0a770a4b072a0727460)) = box23071_6_gram3_run0 := by decide +kernel

private theorem box23071_6_gram3_run : box23071_6_gram2_left.bind (run row23071Orientation.signs 6 0x70bab0a770a4b072a0727460) = box23071_6_gram3_run0 :=
  box23071_6_gram3_run0_eq

def box23071_6_gram3 : Tree 12 := .close 6 0x70bab0a770a4b072a0727460
private theorem box23071_6_gram3_checked : box23071_6_gram3.checkToFrom row23071Orientation.signs (fun _ => false) box23071_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box23071_6_gram3_run (by decide +kernel)

private theorem box23071_6_gram4_run : box23071_6_gram2_right.bind (run row23071Orientation.signs 0 0x0) = box23071_6_gram2_right :=
  run_from_zero row23071Orientation.signs 0 box23071_6_gram2_right

private def box23071_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_6_gram2_right 0 0 2 11 (134478551692493) false).map Grid.toRows)
private def box23071_6_gram4_left : Option (Grid 12) := box23071_6_gram4_leftRows.map Grid.ofRows
private theorem box23071_6_gram4_left_eq : splitChild? row23071Orientation.signs box23071_6_gram2_right 0 0 2 11 (134478551692493) false = box23071_6_gram4_left := by decide +kernel

private def box23071_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_6_gram2_right 0 0 2 11 (134478551692493) true).map Grid.toRows)
private def box23071_6_gram4_right : Option (Grid 12) := box23071_6_gram4_rightRows.map Grid.ofRows
private theorem box23071_6_gram4_right_eq : splitChild? row23071Orientation.signs box23071_6_gram2_right 0 0 2 11 (134478551692493) true = box23071_6_gram4_right := by decide +kernel

private def box23071_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_6_gram4_left.bind (run row23071Orientation.signs 5 0xa0646490605265b2b052))).map Grid.toRows)
private def box23071_6_gram5_run0 : Option (Grid 12) := box23071_6_gram5_run0Rows.map Grid.ofRows
private theorem box23071_6_gram5_run0_eq : (box23071_6_gram4_left.bind (run row23071Orientation.signs 5 0xa0646490605265b2b052)) = box23071_6_gram5_run0 := by decide +kernel

private theorem box23071_6_gram5_run : box23071_6_gram4_left.bind (run row23071Orientation.signs 5 0xa0646490605265b2b052) = box23071_6_gram5_run0 :=
  box23071_6_gram5_run0_eq

private def box23071_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_6_gram5_run0 0 0 0 7 (172749236135023) false).map Grid.toRows)
private def box23071_6_gram5_left : Option (Grid 12) := box23071_6_gram5_leftRows.map Grid.ofRows
private theorem box23071_6_gram5_left_eq : splitChild? row23071Orientation.signs box23071_6_gram5_run0 0 0 0 7 (172749236135023) false = box23071_6_gram5_left := by decide +kernel

private def box23071_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_6_gram5_run0 0 0 0 7 (172749236135023) true).map Grid.toRows)
private def box23071_6_gram5_right : Option (Grid 12) := box23071_6_gram5_rightRows.map Grid.ofRows
private theorem box23071_6_gram5_right_eq : splitChild? row23071Orientation.signs box23071_6_gram5_run0 0 0 0 7 (172749236135023) true = box23071_6_gram5_right := by decide +kernel

private def box23071_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_6_gram5_left.bind (run row23071Orientation.signs 16 0x42a7a2b642b642a6b296b9a0b4a074a092a0a940a640a0b7b0a7a087b0727460))).map Grid.toRows)
private def box23071_6_gram6_run0 : Option (Grid 12) := box23071_6_gram6_run0Rows.map Grid.ofRows
private theorem box23071_6_gram6_run0_eq : (box23071_6_gram5_left.bind (run row23071Orientation.signs 16 0x42a7a2b642b642a6b296b9a0b4a074a092a0a940a640a0b7b0a7a087b0727460)) = box23071_6_gram6_run0 := by decide +kernel

private theorem box23071_6_gram6_run : box23071_6_gram5_left.bind (run row23071Orientation.signs 16 0x42a7a2b642b642a6b296b9a0b4a074a092a0a940a640a0b7b0a7a087b0727460) = box23071_6_gram6_run0 :=
  box23071_6_gram6_run0_eq

def box23071_6_gram6 : Tree 12 := .close 16 0x42a7a2b642b642a6b296b9a0b4a074a092a0a940a640a0b7b0a7a087b0727460
private theorem box23071_6_gram6_checked : box23071_6_gram6.checkToFrom row23071Orientation.signs (fun _ => false) box23071_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box23071_6_gram6_run (by decide +kernel)

private def box23071_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_6_gram5_right.bind (run row23071Orientation.signs 4 0x5021213032a0a087))).map Grid.toRows)
private def box23071_6_gram7_run0 : Option (Grid 12) := box23071_6_gram7_run0Rows.map Grid.ofRows
private theorem box23071_6_gram7_run0_eq : (box23071_6_gram5_right.bind (run row23071Orientation.signs 4 0x5021213032a0a087)) = box23071_6_gram7_run0 := by decide +kernel

private theorem box23071_6_gram7_run : box23071_6_gram5_right.bind (run row23071Orientation.signs 4 0x5021213032a0a087) = box23071_6_gram7_run0 :=
  box23071_6_gram7_run0_eq

private def box23071_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_6_gram7_run0 0 0 2 11 (116133079554452) false).map Grid.toRows)
private def box23071_6_gram7_left : Option (Grid 12) := box23071_6_gram7_leftRows.map Grid.ofRows
private theorem box23071_6_gram7_left_eq : splitChild? row23071Orientation.signs box23071_6_gram7_run0 0 0 2 11 (116133079554452) false = box23071_6_gram7_left := by decide +kernel

private def box23071_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_6_gram7_run0 0 0 2 11 (116133079554452) true).map Grid.toRows)
private def box23071_6_gram7_right : Option (Grid 12) := box23071_6_gram7_rightRows.map Grid.ofRows
private theorem box23071_6_gram7_right_eq : splitChild? row23071Orientation.signs box23071_6_gram7_run0 0 0 2 11 (116133079554452) true = box23071_6_gram7_right := by decide +kernel

private def box23071_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_6_gram7_left.bind (run row23071Orientation.signs 15 0xb26464b2b4a242816490b46082baa2b742a6a2b5b0526052a5b775b265b2))).map Grid.toRows)
private def box23071_6_gram8_run0 : Option (Grid 12) := box23071_6_gram8_run0Rows.map Grid.ofRows
private theorem box23071_6_gram8_run0_eq : (box23071_6_gram7_left.bind (run row23071Orientation.signs 15 0xb26464b2b4a242816490b46082baa2b742a6a2b5b0526052a5b775b265b2)) = box23071_6_gram8_run0 := by decide +kernel

private theorem box23071_6_gram8_run : box23071_6_gram7_left.bind (run row23071Orientation.signs 15 0xb26464b2b4a242816490b46082baa2b742a6a2b5b0526052a5b775b265b2) = box23071_6_gram8_run0 :=
  box23071_6_gram8_run0_eq

def box23071_6_gram8 : Tree 12 := .close 15 0xb26464b2b4a242816490b46082baa2b742a6a2b5b0526052a5b775b265b2
private theorem box23071_6_gram8_checked : box23071_6_gram8.checkToFrom row23071Orientation.signs (fun _ => false) box23071_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box23071_6_gram8_run (by decide +kernel)

private def box23071_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_6_gram7_right.bind (run row23071Orientation.signs 32 0x21b6b175716571a461a4a1647652615276427532a1327132428132a064907460a1302130712074ba73b8b4a5a064a382b4625462b3526052428132a082b742a6a2b576b265b2))).map Grid.toRows)
private def box23071_6_gram9_run0 : Option (Grid 12) := box23071_6_gram9_run0Rows.map Grid.ofRows
private theorem box23071_6_gram9_run0_eq : (box23071_6_gram7_right.bind (run row23071Orientation.signs 32 0x21b6b175716571a461a4a1647652615276427532a1327132428132a064907460a1302130712074ba73b8b4a5a064a382b4625462b3526052428132a082b742a6a2b576b265b2)) = box23071_6_gram9_run0 := by decide +kernel

private def box23071_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_6_gram9_run0.bind (run row23071Orientation.signs 3 0x21b6b1757165))).map Grid.toRows)
private def box23071_6_gram9_run32 : Option (Grid 12) := box23071_6_gram9_run32Rows.map Grid.ofRows
private theorem box23071_6_gram9_run32_eq : (box23071_6_gram9_run0.bind (run row23071Orientation.signs 3 0x21b6b1757165)) = box23071_6_gram9_run32 := by decide +kernel

private theorem box23071_6_gram9_run : box23071_6_gram7_right.bind (run row23071Orientation.signs 35 0x21b6b175716571a461a4a1647652615276427532a1327132428132a064907460a1302130712074ba73b8b4a5a064a382b4625462b3526052428132a082b742a6a2b576b265b2) = box23071_6_gram9_run32 :=
  run_from_eq row23071Orientation.signs 32 3 0x21b6b175716571a461a4a1647652615276427532a1327132428132a064907460a1302130712074ba73b8b4a5a064a382b4625462b3526052428132a082b742a6a2b576b265b2 box23071_6_gram9_run0_eq (box23071_6_gram9_run32_eq)

def box23071_6_gram9 : Tree 12 := .close 35 0x21b6b175716571a461a4a1647652615276427532a1327132428132a064907460a1302130712074ba73b8b4a5a064a382b4625462b3526052428132a082b742a6a2b576b265b2
private theorem box23071_6_gram9_checked : box23071_6_gram9.checkToFrom row23071Orientation.signs (fun _ => false) box23071_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box23071_6_gram9_run (by decide +kernel)

def box23071_6_gram7 : Tree 12 := .split 4 0x5021213032a0a087 2 11 (116133079554452) box23071_6_gram8 box23071_6_gram9
private theorem box23071_6_gram7_checked : box23071_6_gram7.checkToFrom row23071Orientation.signs (fun _ => false) box23071_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box23071_6_gram7_run box23071_6_gram7_left_eq box23071_6_gram7_right_eq box23071_6_gram8_checked box23071_6_gram9_checked

def box23071_6_gram5 : Tree 12 := .split 5 0xa0646490605265b2b052 0 7 (172749236135023) box23071_6_gram6 box23071_6_gram7
private theorem box23071_6_gram5_checked : box23071_6_gram5.checkToFrom row23071Orientation.signs (fun _ => false) box23071_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box23071_6_gram5_run box23071_6_gram5_left_eq box23071_6_gram5_right_eq box23071_6_gram6_checked box23071_6_gram7_checked

private def box23071_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_6_gram4_right.bind (run row23071Orientation.signs 1 0xb072))).map Grid.toRows)
private def box23071_6_gram10_run0 : Option (Grid 12) := box23071_6_gram10_run0Rows.map Grid.ofRows
private theorem box23071_6_gram10_run0_eq : (box23071_6_gram4_right.bind (run row23071Orientation.signs 1 0xb072)) = box23071_6_gram10_run0 := by decide +kernel

private theorem box23071_6_gram10_run : box23071_6_gram4_right.bind (run row23071Orientation.signs 1 0xb072) = box23071_6_gram10_run0 :=
  box23071_6_gram10_run0_eq

def box23071_6_gram10 : Tree 12 := .close 1 0xb072
private theorem box23071_6_gram10_checked : box23071_6_gram10.checkToFrom row23071Orientation.signs (fun _ => false) box23071_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box23071_6_gram10_run (by decide +kernel)

def box23071_6_gram4 : Tree 12 := .split 0 0x0 2 11 (134478551692493) box23071_6_gram5 box23071_6_gram10
private theorem box23071_6_gram4_checked : box23071_6_gram4.checkToFrom row23071Orientation.signs (fun _ => false) box23071_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box23071_6_gram4_run box23071_6_gram4_left_eq box23071_6_gram4_right_eq box23071_6_gram5_checked box23071_6_gram10_checked

def box23071_6_gram2 : Tree 12 := .split 4 0xa2b576a2b0525021 0 7 (137646794155272) box23071_6_gram3 box23071_6_gram4
private theorem box23071_6_gram2_checked : box23071_6_gram2.checkToFrom row23071Orientation.signs (fun _ => false) box23071_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box23071_6_gram2_run box23071_6_gram2_left_eq box23071_6_gram2_right_eq box23071_6_gram3_checked box23071_6_gram4_checked

def box23071_6_gram0 : Tree 12 := .split 27 0x2153213032102153213032102153213032102153738554818051502121303210a5b785b7a587a287b275a0642153a062649021303210 2 11 (97787607416412) box23071_6_gram1 box23071_6_gram2
private theorem box23071_6_gram0_checked : box23071_6_gram0.checkToFrom row23071Orientation.signs (fun _ => false) box23071_6_start = true :=
  Tree.checkToFrom_split_eq box23071_6_gram0_run box23071_6_gram0_left_eq box23071_6_gram0_right_eq box23071_6_gram1_checked box23071_6_gram2_checked

def box23071_6 : CoherenceTree 12 := .box box23071_6_gram0

theorem box23071_6_checked : box23071_6.withAngles row23071Pattern row23071Orientation.signs row23071Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23071Pattern) (s := row23071Orientation.signs) (cuts := row23071Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box23071_6_gram0)
    box23071_6_start_eq box23071_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
