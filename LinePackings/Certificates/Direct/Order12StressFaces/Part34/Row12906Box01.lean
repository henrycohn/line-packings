module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12906 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12906_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12906Pattern row12906Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box12906_1_start : Option (Grid 12) := box12906_1_startRows.map Grid.ofRows
private theorem box12906_1_start_eq : (some (angleStart row12906Pattern row12906Cuts (204157319045446, 204526754952379))) = box12906_1_start := by decide +kernel

private def box12906_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_1_start.bind (run row12906Orientation.signs 9 0x21303210213032102130321061a4a5642130))).map Grid.toRows)
private def box12906_1_gram0_run0 : Option (Grid 12) := box12906_1_gram0_run0Rows.map Grid.ofRows
private theorem box12906_1_gram0_run0_eq : (box12906_1_start.bind (run row12906Orientation.signs 9 0x21303210213032102130321061a4a5642130)) = box12906_1_gram0_run0 := by decide +kernel

private theorem box12906_1_gram0_run : box12906_1_start.bind (run row12906Orientation.signs 9 0x21303210213032102130321061a4a5642130) = box12906_1_gram0_run0 :=
  box12906_1_gram0_run0_eq

private def box12906_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_1_gram0_run0 0 0 0 6 (109603744591009) false).map Grid.toRows)
private def box12906_1_gram0_left : Option (Grid 12) := box12906_1_gram0_leftRows.map Grid.ofRows
private theorem box12906_1_gram0_left_eq : splitChild? row12906Orientation.signs box12906_1_gram0_run0 0 0 0 6 (109603744591009) false = box12906_1_gram0_left := by decide +kernel

private def box12906_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_1_gram0_run0 0 0 0 6 (109603744591009) true).map Grid.toRows)
private def box12906_1_gram0_right : Option (Grid 12) := box12906_1_gram0_rightRows.map Grid.ofRows
private theorem box12906_1_gram0_right_eq : splitChild? row12906Orientation.signs box12906_1_gram0_run0 0 0 0 6 (109603744591009) true = box12906_1_gram0_right := by decide +kernel

private def box12906_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_1_gram0_left.bind (run row12906Orientation.signs 16 0x8064406161306310849660846380864084a68640406140314371746176a16120))).map Grid.toRows)
private def box12906_1_gram1_run0 : Option (Grid 12) := box12906_1_gram1_run0Rows.map Grid.ofRows
private theorem box12906_1_gram1_run0_eq : (box12906_1_gram0_left.bind (run row12906Orientation.signs 16 0x8064406161306310849660846380864084a68640406140314371746176a16120)) = box12906_1_gram1_run0 := by decide +kernel

private theorem box12906_1_gram1_run : box12906_1_gram0_left.bind (run row12906Orientation.signs 16 0x8064406161306310849660846380864084a68640406140314371746176a16120) = box12906_1_gram1_run0 :=
  box12906_1_gram1_run0_eq

def box12906_1_gram1 : Tree 12 := .close 16 0x8064406161306310849660846380864084a68640406140314371746176a16120
private theorem box12906_1_gram1_checked : box12906_1_gram1.checkToFrom row12906Orientation.signs (fun _ => false) box12906_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box12906_1_gram1_run (by decide +kernel)

private def box12906_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_1_gram0_right.bind (run row12906Orientation.signs 1 0x6320))).map Grid.toRows)
private def box12906_1_gram2_run0 : Option (Grid 12) := box12906_1_gram2_run0Rows.map Grid.ofRows
private theorem box12906_1_gram2_run0_eq : (box12906_1_gram0_right.bind (run row12906Orientation.signs 1 0x6320)) = box12906_1_gram2_run0 := by decide +kernel

private theorem box12906_1_gram2_run : box12906_1_gram0_right.bind (run row12906Orientation.signs 1 0x6320) = box12906_1_gram2_run0 :=
  box12906_1_gram2_run0_eq

private def box12906_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_1_gram2_run0 0 0 0 4 (93639293047800) false).map Grid.toRows)
private def box12906_1_gram2_left : Option (Grid 12) := box12906_1_gram2_leftRows.map Grid.ofRows
private theorem box12906_1_gram2_left_eq : splitChild? row12906Orientation.signs box12906_1_gram2_run0 0 0 0 4 (93639293047800) false = box12906_1_gram2_left := by decide +kernel

private def box12906_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_1_gram2_run0 0 0 0 4 (93639293047800) true).map Grid.toRows)
private def box12906_1_gram2_right : Option (Grid 12) := box12906_1_gram2_rightRows.map Grid.ofRows
private theorem box12906_1_gram2_right_eq : splitChild? row12906Orientation.signs box12906_1_gram2_run0 0 0 0 4 (93639293047800) true = box12906_1_gram2_right := by decide +kernel

private theorem box12906_1_gram3_run : box12906_1_gram2_left.bind (run row12906Orientation.signs 0 0x0) = box12906_1_gram2_left :=
  run_from_zero row12906Orientation.signs 0 box12906_1_gram2_left

private def box12906_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_1_gram2_left 0 0 0 6 (157065249771694) false).map Grid.toRows)
private def box12906_1_gram3_left : Option (Grid 12) := box12906_1_gram3_leftRows.map Grid.ofRows
private theorem box12906_1_gram3_left_eq : splitChild? row12906Orientation.signs box12906_1_gram2_left 0 0 0 6 (157065249771694) false = box12906_1_gram3_left := by decide +kernel

private def box12906_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_1_gram2_left 0 0 0 6 (157065249771694) true).map Grid.toRows)
private def box12906_1_gram3_right : Option (Grid 12) := box12906_1_gram3_rightRows.map Grid.ofRows
private theorem box12906_1_gram3_right_eq : splitChild? row12906Orientation.signs box12906_1_gram2_left 0 0 0 6 (157065249771694) true = box12906_1_gram3_right := by decide +kernel

private def box12906_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_1_gram3_left.bind (run row12906Orientation.signs 3 0x638042608640))).map Grid.toRows)
private def box12906_1_gram4_run0 : Option (Grid 12) := box12906_1_gram4_run0Rows.map Grid.ofRows
private theorem box12906_1_gram4_run0_eq : (box12906_1_gram3_left.bind (run row12906Orientation.signs 3 0x638042608640)) = box12906_1_gram4_run0 := by decide +kernel

private theorem box12906_1_gram4_run : box12906_1_gram3_left.bind (run row12906Orientation.signs 3 0x638042608640) = box12906_1_gram4_run0 :=
  box12906_1_gram4_run0_eq

private def box12906_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_1_gram4_run0 0 0 0 4 (54160013638720) false).map Grid.toRows)
private def box12906_1_gram4_left : Option (Grid 12) := box12906_1_gram4_leftRows.map Grid.ofRows
private theorem box12906_1_gram4_left_eq : splitChild? row12906Orientation.signs box12906_1_gram4_run0 0 0 0 4 (54160013638720) false = box12906_1_gram4_left := by decide +kernel

private def box12906_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_1_gram4_run0 0 0 0 4 (54160013638720) true).map Grid.toRows)
private def box12906_1_gram4_right : Option (Grid 12) := box12906_1_gram4_rightRows.map Grid.ofRows
private theorem box12906_1_gram4_right_eq : splitChild? row12906Orientation.signs box12906_1_gram4_run0 0 0 0 4 (54160013638720) true = box12906_1_gram4_right := by decide +kernel

private def box12906_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_1_gram4_left.bind (run row12906Orientation.signs 6 0x406360326340324043204210))).map Grid.toRows)
private def box12906_1_gram5_run0 : Option (Grid 12) := box12906_1_gram5_run0Rows.map Grid.ofRows
private theorem box12906_1_gram5_run0_eq : (box12906_1_gram4_left.bind (run row12906Orientation.signs 6 0x406360326340324043204210)) = box12906_1_gram5_run0 := by decide +kernel

private theorem box12906_1_gram5_run : box12906_1_gram4_left.bind (run row12906Orientation.signs 6 0x406360326340324043204210) = box12906_1_gram5_run0 :=
  box12906_1_gram5_run0_eq

def box12906_1_gram5 : Tree 12 := .close 6 0x406360326340324043204210
private theorem box12906_1_gram5_checked : box12906_1_gram5.checkToFrom row12906Orientation.signs (fun _ => false) box12906_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box12906_1_gram5_run (by decide +kernel)

private def box12906_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_1_gram4_right.bind (run row12906Orientation.signs 21 0x621061942163914361326032326160416340324061402140613021309364426360326340324043104210))).map Grid.toRows)
private def box12906_1_gram6_run0 : Option (Grid 12) := box12906_1_gram6_run0Rows.map Grid.ofRows
private theorem box12906_1_gram6_run0_eq : (box12906_1_gram4_right.bind (run row12906Orientation.signs 21 0x621061942163914361326032326160416340324061402140613021309364426360326340324043104210)) = box12906_1_gram6_run0 := by decide +kernel

private theorem box12906_1_gram6_run : box12906_1_gram4_right.bind (run row12906Orientation.signs 21 0x621061942163914361326032326160416340324061402140613021309364426360326340324043104210) = box12906_1_gram6_run0 :=
  box12906_1_gram6_run0_eq

def box12906_1_gram6 : Tree 12 := .close 21 0x621061942163914361326032326160416340324061402140613021309364426360326340324043104210
private theorem box12906_1_gram6_checked : box12906_1_gram6.checkToFrom row12906Orientation.signs (fun _ => false) box12906_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box12906_1_gram6_run (by decide +kernel)

def box12906_1_gram4 : Tree 12 := .split 3 0x638042608640 0 4 (54160013638720) box12906_1_gram5 box12906_1_gram6
private theorem box12906_1_gram4_checked : box12906_1_gram4.checkToFrom row12906Orientation.signs (fun _ => false) box12906_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box12906_1_gram4_run box12906_1_gram4_left_eq box12906_1_gram4_right_eq box12906_1_gram5_checked box12906_1_gram6_checked

private def box12906_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_1_gram3_right.bind (run row12906Orientation.signs 1 0x6320))).map Grid.toRows)
private def box12906_1_gram7_run0 : Option (Grid 12) := box12906_1_gram7_run0Rows.map Grid.ofRows
private theorem box12906_1_gram7_run0_eq : (box12906_1_gram3_right.bind (run row12906Orientation.signs 1 0x6320)) = box12906_1_gram7_run0 := by decide +kernel

private theorem box12906_1_gram7_run : box12906_1_gram3_right.bind (run row12906Orientation.signs 1 0x6320) = box12906_1_gram7_run0 :=
  box12906_1_gram7_run0_eq

private def box12906_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_1_gram7_run0 0 0 0 4 (54160013638720) false).map Grid.toRows)
private def box12906_1_gram7_left : Option (Grid 12) := box12906_1_gram7_leftRows.map Grid.ofRows
private theorem box12906_1_gram7_left_eq : splitChild? row12906Orientation.signs box12906_1_gram7_run0 0 0 0 4 (54160013638720) false = box12906_1_gram7_left := by decide +kernel

private def box12906_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_1_gram7_run0 0 0 0 4 (54160013638720) true).map Grid.toRows)
private def box12906_1_gram7_right : Option (Grid 12) := box12906_1_gram7_rightRows.map Grid.ofRows
private theorem box12906_1_gram7_right_eq : splitChild? row12906Orientation.signs box12906_1_gram7_run0 0 0 0 4 (54160013638720) true = box12906_1_gram7_right := by decide +kernel

private def box12906_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_1_gram7_left.bind (run row12906Orientation.signs 7 0x6043603263404320321042602140))).map Grid.toRows)
private def box12906_1_gram8_run0 : Option (Grid 12) := box12906_1_gram8_run0Rows.map Grid.ofRows
private theorem box12906_1_gram8_run0_eq : (box12906_1_gram7_left.bind (run row12906Orientation.signs 7 0x6043603263404320321042602140)) = box12906_1_gram8_run0 := by decide +kernel

private theorem box12906_1_gram8_run : box12906_1_gram7_left.bind (run row12906Orientation.signs 7 0x6043603263404320321042602140) = box12906_1_gram8_run0 :=
  box12906_1_gram8_run0_eq

def box12906_1_gram8 : Tree 12 := .close 7 0x6043603263404320321042602140
private theorem box12906_1_gram8_checked : box12906_1_gram8.checkToFrom row12906Orientation.signs (fun _ => false) box12906_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box12906_1_gram8_run (by decide +kernel)

private def box12906_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_1_gram7_right.bind (run row12906Orientation.signs 32 0xa3525342a571a2717561a261a521a321214072307130213043204210321053a77095a1947564a3649164516490647463426350426132703276a172a17561a2619041a521652163214021214072302130532043204210321051977095a194916442639043514250426132a261a2419041632121402130432061204210321091a6726342636592613276a13240214021306120421032104263634032402140213063944260324043104210))).map Grid.toRows)
private def box12906_1_gram9_run0 : Option (Grid 12) := box12906_1_gram9_run0Rows.map Grid.ofRows
private theorem box12906_1_gram9_run0_eq : (box12906_1_gram7_right.bind (run row12906Orientation.signs 32 0xa3525342a571a2717561a261a521a321214072307130213043204210321053a77095a1947564a3649164516490647463426350426132703276a172a17561a2619041a521652163214021214072302130532043204210321051977095a194916442639043514250426132a261a2419041632121402130432061204210321091a6726342636592613276a13240214021306120421032104263634032402140213063944260324043104210)) = box12906_1_gram9_run0 := by decide +kernel

private def box12906_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_1_gram9_run0.bind (run row12906Orientation.signs 32 0xa3525342a571a2717561a261a521a321214072307130213043204210321053a77095a1947564a3649164516490647463426350426132703276a172a17561a2619041a521652163214021214072302130532043204210321051977095a194916442639043514250426132))).map Grid.toRows)
private def box12906_1_gram9_run32 : Option (Grid 12) := box12906_1_gram9_run32Rows.map Grid.ofRows
private theorem box12906_1_gram9_run32_eq : (box12906_1_gram9_run0.bind (run row12906Orientation.signs 32 0xa3525342a571a2717561a261a521a321214072307130213043204210321053a77095a1947564a3649164516490647463426350426132703276a172a17561a2619041a521652163214021214072302130532043204210321051977095a194916442639043514250426132)) = box12906_1_gram9_run32 := by decide +kernel

private def box12906_1_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_1_gram9_run32.bind (run row12906Orientation.signs 21 0xa3525342a571a2717561a261a521a321214072307130213043204210321053a77095a1947564a3649164))).map Grid.toRows)
private def box12906_1_gram9_run64 : Option (Grid 12) := box12906_1_gram9_run64Rows.map Grid.ofRows
private theorem box12906_1_gram9_run64_eq : (box12906_1_gram9_run32.bind (run row12906Orientation.signs 21 0xa3525342a571a2717561a261a521a321214072307130213043204210321053a77095a1947564a3649164)) = box12906_1_gram9_run64 := by decide +kernel

private theorem box12906_1_gram9_run : box12906_1_gram7_right.bind (run row12906Orientation.signs 85 0xa3525342a571a2717561a261a521a321214072307130213043204210321053a77095a1947564a3649164516490647463426350426132703276a172a17561a2619041a521652163214021214072302130532043204210321051977095a194916442639043514250426132a261a2419041632121402130432061204210321091a6726342636592613276a13240214021306120421032104263634032402140213063944260324043104210) = box12906_1_gram9_run64 :=
  run_from_eq row12906Orientation.signs 32 53 0xa3525342a571a2717561a261a521a321214072307130213043204210321053a77095a1947564a3649164516490647463426350426132703276a172a17561a2619041a521652163214021214072302130532043204210321051977095a194916442639043514250426132a261a2419041632121402130432061204210321091a6726342636592613276a13240214021306120421032104263634032402140213063944260324043104210 box12906_1_gram9_run0_eq (run_from_eq row12906Orientation.signs 32 21 0xa3525342a571a2717561a261a521a321214072307130213043204210321053a77095a1947564a3649164516490647463426350426132703276a172a17561a2619041a521652163214021214072302130532043204210321051977095a194916442639043514250426132 box12906_1_gram9_run32_eq (box12906_1_gram9_run64_eq))

def box12906_1_gram9 : Tree 12 := .close 85 0xa3525342a571a2717561a261a521a321214072307130213043204210321053a77095a1947564a3649164516490647463426350426132703276a172a17561a2619041a521652163214021214072302130532043204210321051977095a194916442639043514250426132a261a2419041632121402130432061204210321091a6726342636592613276a13240214021306120421032104263634032402140213063944260324043104210
private theorem box12906_1_gram9_checked : box12906_1_gram9.checkToFrom row12906Orientation.signs (fun _ => false) box12906_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box12906_1_gram9_run (by decide +kernel)

def box12906_1_gram7 : Tree 12 := .split 1 0x6320 0 4 (54160013638720) box12906_1_gram8 box12906_1_gram9
private theorem box12906_1_gram7_checked : box12906_1_gram7.checkToFrom row12906Orientation.signs (fun _ => false) box12906_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box12906_1_gram7_run box12906_1_gram7_left_eq box12906_1_gram7_right_eq box12906_1_gram8_checked box12906_1_gram9_checked

def box12906_1_gram3 : Tree 12 := .split 0 0x0 0 6 (157065249771694) box12906_1_gram4 box12906_1_gram7
private theorem box12906_1_gram3_checked : box12906_1_gram3.checkToFrom row12906Orientation.signs (fun _ => false) box12906_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box12906_1_gram3_run box12906_1_gram3_left_eq box12906_1_gram3_right_eq box12906_1_gram4_checked box12906_1_gram7_checked

private def box12906_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_1_gram2_right.bind (run row12906Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12906_1_gram10_run0 : Option (Grid 12) := box12906_1_gram10_run0Rows.map Grid.ofRows
private theorem box12906_1_gram10_run0_eq : (box12906_1_gram2_right.bind (run row12906Orientation.signs 1 0x3041)) = box12906_1_gram10_run0 := by decide +kernel

private theorem box12906_1_gram10_run : box12906_1_gram2_right.bind (run row12906Orientation.signs 1 0x3041) = box12906_1_gram10_run0 :=
  box12906_1_gram10_run0_eq

def box12906_1_gram10 : Tree 12 := .close 1 0x3041
private theorem box12906_1_gram10_checked : box12906_1_gram10.checkToFrom row12906Orientation.signs (fun _ => false) box12906_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box12906_1_gram10_run (by decide +kernel)

def box12906_1_gram2 : Tree 12 := .split 1 0x6320 0 4 (93639293047800) box12906_1_gram3 box12906_1_gram10
private theorem box12906_1_gram2_checked : box12906_1_gram2.checkToFrom row12906Orientation.signs (fun _ => false) box12906_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box12906_1_gram2_run box12906_1_gram2_left_eq box12906_1_gram2_right_eq box12906_1_gram3_checked box12906_1_gram10_checked

def box12906_1_gram0 : Tree 12 := .split 9 0x21303210213032102130321061a4a5642130 0 6 (109603744591009) box12906_1_gram1 box12906_1_gram2
private theorem box12906_1_gram0_checked : box12906_1_gram0.checkToFrom row12906Orientation.signs (fun _ => false) box12906_1_start = true :=
  Tree.checkToFrom_split_eq box12906_1_gram0_run box12906_1_gram0_left_eq box12906_1_gram0_right_eq box12906_1_gram1_checked box12906_1_gram2_checked

def box12906_1 : CoherenceTree 12 := .box box12906_1_gram0

theorem box12906_1_checked : box12906_1.withAngles row12906Pattern row12906Orientation.signs row12906Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12906Pattern) (s := row12906Orientation.signs) (cuts := row12906Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12906_1_gram0)
    box12906_1_start_eq box12906_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
