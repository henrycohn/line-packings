module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12906 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12906_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12906Pattern row12906Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12906_4_start : Option (Grid 12) := box12906_4_startRows.map Grid.ofRows
private theorem box12906_4_start_eq : (some (angleStart row12906Pattern row12906Cuts (205265626766245, 205635062673177))) = box12906_4_start := by decide +kernel

private def box12906_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_4_start.bind (run row12906Orientation.signs 6 0x2130321061a4a56421303210))).map Grid.toRows)
private def box12906_4_gram0_run0 : Option (Grid 12) := box12906_4_gram0_run0Rows.map Grid.ofRows
private theorem box12906_4_gram0_run0_eq : (box12906_4_start.bind (run row12906Orientation.signs 6 0x2130321061a4a56421303210)) = box12906_4_gram0_run0 := by decide +kernel

private theorem box12906_4_gram0_run : box12906_4_start.bind (run row12906Orientation.signs 6 0x2130321061a4a56421303210) = box12906_4_gram0_run0 :=
  box12906_4_gram0_run0_eq

private def box12906_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_4_gram0_run0 0 0 0 6 (111770001300543) false).map Grid.toRows)
private def box12906_4_gram0_left : Option (Grid 12) := box12906_4_gram0_leftRows.map Grid.ofRows
private theorem box12906_4_gram0_left_eq : splitChild? row12906Orientation.signs box12906_4_gram0_run0 0 0 0 6 (111770001300543) false = box12906_4_gram0_left := by decide +kernel

private def box12906_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_4_gram0_run0 0 0 0 6 (111770001300543) true).map Grid.toRows)
private def box12906_4_gram0_right : Option (Grid 12) := box12906_4_gram0_rightRows.map Grid.ofRows
private theorem box12906_4_gram0_right_eq : splitChild? row12906Orientation.signs box12906_4_gram0_run0 0 0 0 6 (111770001300543) true = box12906_4_gram0_right := by decide +kernel

private def box12906_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_4_gram0_left.bind (run row12906Orientation.signs 1 0x6120))).map Grid.toRows)
private def box12906_4_gram1_run0 : Option (Grid 12) := box12906_4_gram1_run0Rows.map Grid.ofRows
private theorem box12906_4_gram1_run0_eq : (box12906_4_gram0_left.bind (run row12906Orientation.signs 1 0x6120)) = box12906_4_gram1_run0 := by decide +kernel

private theorem box12906_4_gram1_run : box12906_4_gram0_left.bind (run row12906Orientation.signs 1 0x6120) = box12906_4_gram1_run0 :=
  box12906_4_gram1_run0_eq

private def box12906_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_4_gram1_run0 0 0 0 4 (90952118374974) false).map Grid.toRows)
private def box12906_4_gram1_left : Option (Grid 12) := box12906_4_gram1_leftRows.map Grid.ofRows
private theorem box12906_4_gram1_left_eq : splitChild? row12906Orientation.signs box12906_4_gram1_run0 0 0 0 4 (90952118374974) false = box12906_4_gram1_left := by decide +kernel

private def box12906_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_4_gram1_run0 0 0 0 4 (90952118374974) true).map Grid.toRows)
private def box12906_4_gram1_right : Option (Grid 12) := box12906_4_gram1_rightRows.map Grid.ofRows
private theorem box12906_4_gram1_right_eq : splitChild? row12906Orientation.signs box12906_4_gram1_run0 0 0 0 4 (90952118374974) true = box12906_4_gram1_right := by decide +kernel

private def box12906_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_4_gram1_left.bind (run row12906Orientation.signs 13 0x6410408686946084846061306310849660846380864084a68640))).map Grid.toRows)
private def box12906_4_gram2_run0 : Option (Grid 12) := box12906_4_gram2_run0Rows.map Grid.ofRows
private theorem box12906_4_gram2_run0_eq : (box12906_4_gram1_left.bind (run row12906Orientation.signs 13 0x6410408686946084846061306310849660846380864084a68640)) = box12906_4_gram2_run0 := by decide +kernel

private theorem box12906_4_gram2_run : box12906_4_gram1_left.bind (run row12906Orientation.signs 13 0x6410408686946084846061306310849660846380864084a68640) = box12906_4_gram2_run0 :=
  box12906_4_gram2_run0_eq

def box12906_4_gram2 : Tree 12 := .close 13 0x6410408686946084846061306310849660846380864084a68640
private theorem box12906_4_gram2_checked : box12906_4_gram2.checkToFrom row12906Orientation.signs (fun _ => false) box12906_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box12906_4_gram2_run (by decide +kernel)

private def box12906_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_4_gram1_right.bind (run row12906Orientation.signs 4 0x4061604140314310))).map Grid.toRows)
private def box12906_4_gram3_run0 : Option (Grid 12) := box12906_4_gram3_run0Rows.map Grid.ofRows
private theorem box12906_4_gram3_run0_eq : (box12906_4_gram1_right.bind (run row12906Orientation.signs 4 0x4061604140314310)) = box12906_4_gram3_run0 := by decide +kernel

private theorem box12906_4_gram3_run : box12906_4_gram1_right.bind (run row12906Orientation.signs 4 0x4061604140314310) = box12906_4_gram3_run0 :=
  box12906_4_gram3_run0_eq

def box12906_4_gram3 : Tree 12 := .close 4 0x4061604140314310
private theorem box12906_4_gram3_checked : box12906_4_gram3.checkToFrom row12906Orientation.signs (fun _ => false) box12906_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box12906_4_gram3_run (by decide +kernel)

def box12906_4_gram1 : Tree 12 := .split 1 0x6120 0 4 (90952118374974) box12906_4_gram2 box12906_4_gram3
private theorem box12906_4_gram1_checked : box12906_4_gram1.checkToFrom row12906Orientation.signs (fun _ => false) box12906_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12906_4_gram1_run box12906_4_gram1_left_eq box12906_4_gram1_right_eq box12906_4_gram2_checked box12906_4_gram3_checked

private def box12906_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_4_gram0_right.bind (run row12906Orientation.signs 1 0x6320))).map Grid.toRows)
private def box12906_4_gram4_run0 : Option (Grid 12) := box12906_4_gram4_run0Rows.map Grid.ofRows
private theorem box12906_4_gram4_run0_eq : (box12906_4_gram0_right.bind (run row12906Orientation.signs 1 0x6320)) = box12906_4_gram4_run0 := by decide +kernel

private theorem box12906_4_gram4_run : box12906_4_gram0_right.bind (run row12906Orientation.signs 1 0x6320) = box12906_4_gram4_run0 :=
  box12906_4_gram4_run0_eq

private def box12906_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_4_gram4_run0 0 0 0 4 (95990748326034) false).map Grid.toRows)
private def box12906_4_gram4_left : Option (Grid 12) := box12906_4_gram4_leftRows.map Grid.ofRows
private theorem box12906_4_gram4_left_eq : splitChild? row12906Orientation.signs box12906_4_gram4_run0 0 0 0 4 (95990748326034) false = box12906_4_gram4_left := by decide +kernel

private def box12906_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_4_gram4_run0 0 0 0 4 (95990748326034) true).map Grid.toRows)
private def box12906_4_gram4_right : Option (Grid 12) := box12906_4_gram4_rightRows.map Grid.ofRows
private theorem box12906_4_gram4_right_eq : splitChild? row12906Orientation.signs box12906_4_gram4_run0 0 0 0 4 (95990748326034) true = box12906_4_gram4_right := by decide +kernel

private theorem box12906_4_gram5_run : box12906_4_gram4_left.bind (run row12906Orientation.signs 0 0x0) = box12906_4_gram4_left :=
  run_from_zero row12906Orientation.signs 0 box12906_4_gram4_left

private def box12906_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_4_gram4_left 0 0 0 6 (158702531986860) false).map Grid.toRows)
private def box12906_4_gram5_left : Option (Grid 12) := box12906_4_gram5_leftRows.map Grid.ofRows
private theorem box12906_4_gram5_left_eq : splitChild? row12906Orientation.signs box12906_4_gram4_left 0 0 0 6 (158702531986860) false = box12906_4_gram5_left := by decide +kernel

private def box12906_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_4_gram4_left 0 0 0 6 (158702531986860) true).map Grid.toRows)
private def box12906_4_gram5_right : Option (Grid 12) := box12906_4_gram5_rightRows.map Grid.ofRows
private theorem box12906_4_gram5_right_eq : splitChild? row12906Orientation.signs box12906_4_gram4_left 0 0 0 6 (158702531986860) true = box12906_4_gram5_right := by decide +kernel

private def box12906_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_4_gram5_left.bind (run row12906Orientation.signs 3 0x638042608640))).map Grid.toRows)
private def box12906_4_gram6_run0 : Option (Grid 12) := box12906_4_gram6_run0Rows.map Grid.ofRows
private theorem box12906_4_gram6_run0_eq : (box12906_4_gram5_left.bind (run row12906Orientation.signs 3 0x638042608640)) = box12906_4_gram6_run0 := by decide +kernel

private theorem box12906_4_gram6_run : box12906_4_gram5_left.bind (run row12906Orientation.signs 3 0x638042608640) = box12906_4_gram6_run0 :=
  box12906_4_gram6_run0_eq

private def box12906_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_4_gram6_run0 0 0 0 4 (56947844126972) false).map Grid.toRows)
private def box12906_4_gram6_left : Option (Grid 12) := box12906_4_gram6_leftRows.map Grid.ofRows
private theorem box12906_4_gram6_left_eq : splitChild? row12906Orientation.signs box12906_4_gram6_run0 0 0 0 4 (56947844126972) false = box12906_4_gram6_left := by decide +kernel

private def box12906_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_4_gram6_run0 0 0 0 4 (56947844126972) true).map Grid.toRows)
private def box12906_4_gram6_right : Option (Grid 12) := box12906_4_gram6_rightRows.map Grid.ofRows
private theorem box12906_4_gram6_right_eq : splitChild? row12906Orientation.signs box12906_4_gram6_run0 0 0 0 4 (56947844126972) true = box12906_4_gram6_right := by decide +kernel

private def box12906_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_4_gram6_left.bind (run row12906Orientation.signs 9 0x641040636143604360326340324043204210))).map Grid.toRows)
private def box12906_4_gram7_run0 : Option (Grid 12) := box12906_4_gram7_run0Rows.map Grid.ofRows
private theorem box12906_4_gram7_run0_eq : (box12906_4_gram6_left.bind (run row12906Orientation.signs 9 0x641040636143604360326340324043204210)) = box12906_4_gram7_run0 := by decide +kernel

private theorem box12906_4_gram7_run : box12906_4_gram6_left.bind (run row12906Orientation.signs 9 0x641040636143604360326340324043204210) = box12906_4_gram7_run0 :=
  box12906_4_gram7_run0_eq

def box12906_4_gram7 : Tree 12 := .close 9 0x641040636143604360326340324043204210
private theorem box12906_4_gram7_checked : box12906_4_gram7.checkToFrom row12906Orientation.signs (fun _ => false) box12906_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box12906_4_gram7_run (by decide +kernel)

private def box12906_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_4_gram6_right.bind (run row12906Orientation.signs 16 0x6321634021306120321021633240214061302130426360326340324043104210))).map Grid.toRows)
private def box12906_4_gram8_run0 : Option (Grid 12) := box12906_4_gram8_run0Rows.map Grid.ofRows
private theorem box12906_4_gram8_run0_eq : (box12906_4_gram6_right.bind (run row12906Orientation.signs 16 0x6321634021306120321021633240214061302130426360326340324043104210)) = box12906_4_gram8_run0 := by decide +kernel

private theorem box12906_4_gram8_run : box12906_4_gram6_right.bind (run row12906Orientation.signs 16 0x6321634021306120321021633240214061302130426360326340324043104210) = box12906_4_gram8_run0 :=
  box12906_4_gram8_run0_eq

def box12906_4_gram8 : Tree 12 := .close 16 0x6321634021306120321021633240214061302130426360326340324043104210
private theorem box12906_4_gram8_checked : box12906_4_gram8.checkToFrom row12906Orientation.signs (fun _ => false) box12906_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box12906_4_gram8_run (by decide +kernel)

def box12906_4_gram6 : Tree 12 := .split 3 0x638042608640 0 4 (56947844126972) box12906_4_gram7 box12906_4_gram8
private theorem box12906_4_gram6_checked : box12906_4_gram6.checkToFrom row12906Orientation.signs (fun _ => false) box12906_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box12906_4_gram6_run box12906_4_gram6_left_eq box12906_4_gram6_right_eq box12906_4_gram7_checked box12906_4_gram8_checked

private def box12906_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_4_gram5_right.bind (run row12906Orientation.signs 1 0x6320))).map Grid.toRows)
private def box12906_4_gram9_run0 : Option (Grid 12) := box12906_4_gram9_run0Rows.map Grid.ofRows
private theorem box12906_4_gram9_run0_eq : (box12906_4_gram5_right.bind (run row12906Orientation.signs 1 0x6320)) = box12906_4_gram9_run0 := by decide +kernel

private theorem box12906_4_gram9_run : box12906_4_gram5_right.bind (run row12906Orientation.signs 1 0x6320) = box12906_4_gram9_run0 :=
  box12906_4_gram9_run0_eq

private def box12906_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_4_gram9_run0 0 0 0 4 (56947844126972) false).map Grid.toRows)
private def box12906_4_gram9_left : Option (Grid 12) := box12906_4_gram9_leftRows.map Grid.ofRows
private theorem box12906_4_gram9_left_eq : splitChild? row12906Orientation.signs box12906_4_gram9_run0 0 0 0 4 (56947844126972) false = box12906_4_gram9_left := by decide +kernel

private def box12906_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_4_gram9_run0 0 0 0 4 (56947844126972) true).map Grid.toRows)
private def box12906_4_gram9_right : Option (Grid 12) := box12906_4_gram9_rightRows.map Grid.ofRows
private theorem box12906_4_gram9_right_eq : splitChild? row12906Orientation.signs box12906_4_gram9_run0 0 0 0 4 (56947844126972) true = box12906_4_gram9_right := by decide +kernel

private def box12906_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_4_gram9_left.bind (run row12906Orientation.signs 10 0x4063603232616340213043206120321042602140))).map Grid.toRows)
private def box12906_4_gram10_run0 : Option (Grid 12) := box12906_4_gram10_run0Rows.map Grid.ofRows
private theorem box12906_4_gram10_run0_eq : (box12906_4_gram9_left.bind (run row12906Orientation.signs 10 0x4063603232616340213043206120321042602140)) = box12906_4_gram10_run0 := by decide +kernel

private theorem box12906_4_gram10_run : box12906_4_gram9_left.bind (run row12906Orientation.signs 10 0x4063603232616340213043206120321042602140) = box12906_4_gram10_run0 :=
  box12906_4_gram10_run0_eq

def box12906_4_gram10 : Tree 12 := .close 10 0x4063603232616340213043206120321042602140
private theorem box12906_4_gram10_checked : box12906_4_gram10.checkToFrom row12906Orientation.signs (fun _ => false) box12906_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box12906_4_gram10_run (by decide +kernel)

private def box12906_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_4_gram9_right.bind (run row12906Orientation.signs 32 0x53a75164534265327561a261a521a321421053a7a1949164516465326132a261a521a3212130321053a7a194916451646532a261a521a32175902130321053a75164653261327032a261a521a32172302130321053a751426132a261a521a32175902130421032107095a194916453425142504261327032a2617261213042103210a194916451649064613276a1904121303210619491646592613221402130321091a67263426376a121402130532061203210a26342635042324021404210426363402130a3946394324043104210))).map Grid.toRows)
private def box12906_4_gram11_run0 : Option (Grid 12) := box12906_4_gram11_run0Rows.map Grid.ofRows
private theorem box12906_4_gram11_run0_eq : (box12906_4_gram9_right.bind (run row12906Orientation.signs 32 0x53a75164534265327561a261a521a321421053a7a1949164516465326132a261a521a3212130321053a7a194916451646532a261a521a32175902130321053a75164653261327032a261a521a32172302130321053a751426132a261a521a32175902130421032107095a194916453425142504261327032a2617261213042103210a194916451649064613276a1904121303210619491646592613221402130321091a67263426376a121402130532061203210a26342635042324021404210426363402130a3946394324043104210)) = box12906_4_gram11_run0 := by decide +kernel

private def box12906_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_4_gram11_run0.bind (run row12906Orientation.signs 32 0x53a75164534265327561a261a521a321421053a7a1949164516465326132a261a521a3212130321053a7a194916451646532a261a521a32175902130321053a75164653261327032a261a521a32172302130321053a751426132a261a521a32175902130421032107095a194916453425142504261327032a2617261213042103210a194916451649064613276a19041))).map Grid.toRows)
private def box12906_4_gram11_run32 : Option (Grid 12) := box12906_4_gram11_run32Rows.map Grid.ofRows
private theorem box12906_4_gram11_run32_eq : (box12906_4_gram11_run0.bind (run row12906Orientation.signs 32 0x53a75164534265327561a261a521a321421053a7a1949164516465326132a261a521a3212130321053a7a194916451646532a261a521a32175902130321053a75164653261327032a261a521a32172302130321053a751426132a261a521a32175902130421032107095a194916453425142504261327032a2617261213042103210a194916451649064613276a19041)) = box12906_4_gram11_run32 := by decide +kernel

private def box12906_4_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_4_gram11_run32.bind (run row12906Orientation.signs 32 0x53a75164534265327561a261a521a321421053a7a1949164516465326132a261a521a3212130321053a7a194916451646532a261a521a32175902130321053a75164653261327032a261a521a3217230))).map Grid.toRows)
private def box12906_4_gram11_run64 : Option (Grid 12) := box12906_4_gram11_run64Rows.map Grid.ofRows
private theorem box12906_4_gram11_run64_eq : (box12906_4_gram11_run32.bind (run row12906Orientation.signs 32 0x53a75164534265327561a261a521a321421053a7a1949164516465326132a261a521a3212130321053a7a194916451646532a261a521a32175902130321053a75164653261327032a261a521a3217230)) = box12906_4_gram11_run64 := by decide +kernel

private def box12906_4_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_4_gram11_run64.bind (run row12906Orientation.signs 8 0x53a75164534265327561a261a521a321))).map Grid.toRows)
private def box12906_4_gram11_run96 : Option (Grid 12) := box12906_4_gram11_run96Rows.map Grid.ofRows
private theorem box12906_4_gram11_run96_eq : (box12906_4_gram11_run64.bind (run row12906Orientation.signs 8 0x53a75164534265327561a261a521a321)) = box12906_4_gram11_run96 := by decide +kernel

private theorem box12906_4_gram11_run : box12906_4_gram9_right.bind (run row12906Orientation.signs 104 0x53a75164534265327561a261a521a321421053a7a1949164516465326132a261a521a3212130321053a7a194916451646532a261a521a32175902130321053a75164653261327032a261a521a32172302130321053a751426132a261a521a32175902130421032107095a194916453425142504261327032a2617261213042103210a194916451649064613276a1904121303210619491646592613221402130321091a67263426376a121402130532061203210a26342635042324021404210426363402130a3946394324043104210) = box12906_4_gram11_run96 :=
  run_from_eq row12906Orientation.signs 32 72 0x53a75164534265327561a261a521a321421053a7a1949164516465326132a261a521a3212130321053a7a194916451646532a261a521a32175902130321053a75164653261327032a261a521a32172302130321053a751426132a261a521a32175902130421032107095a194916453425142504261327032a2617261213042103210a194916451649064613276a1904121303210619491646592613221402130321091a67263426376a121402130532061203210a26342635042324021404210426363402130a3946394324043104210 box12906_4_gram11_run0_eq (run_from_eq row12906Orientation.signs 32 40 0x53a75164534265327561a261a521a321421053a7a1949164516465326132a261a521a3212130321053a7a194916451646532a261a521a32175902130321053a75164653261327032a261a521a32172302130321053a751426132a261a521a32175902130421032107095a194916453425142504261327032a2617261213042103210a194916451649064613276a19041 box12906_4_gram11_run32_eq (run_from_eq row12906Orientation.signs 32 8 0x53a75164534265327561a261a521a321421053a7a1949164516465326132a261a521a3212130321053a7a194916451646532a261a521a32175902130321053a75164653261327032a261a521a3217230 box12906_4_gram11_run64_eq (box12906_4_gram11_run96_eq)))

private def box12906_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_4_gram11_run96 0 0 0 6 (182168797330018) false).map Grid.toRows)
private def box12906_4_gram11_left : Option (Grid 12) := box12906_4_gram11_leftRows.map Grid.ofRows
private theorem box12906_4_gram11_left_eq : splitChild? row12906Orientation.signs box12906_4_gram11_run96 0 0 0 6 (182168797330018) false = box12906_4_gram11_left := by decide +kernel

private def box12906_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_4_gram11_run96 0 0 0 6 (182168797330018) true).map Grid.toRows)
private def box12906_4_gram11_right : Option (Grid 12) := box12906_4_gram11_rightRows.map Grid.ofRows
private theorem box12906_4_gram11_right_eq : splitChild? row12906Orientation.signs box12906_4_gram11_run96 0 0 0 6 (182168797330018) true = box12906_4_gram11_right := by decide +kernel

private def box12906_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_4_gram11_left.bind (run row12906Orientation.signs 12 0x427575a4a5647463726342636543653276a1436163406120))).map Grid.toRows)
private def box12906_4_gram12_run0 : Option (Grid 12) := box12906_4_gram12_run0Rows.map Grid.ofRows
private theorem box12906_4_gram12_run0_eq : (box12906_4_gram11_left.bind (run row12906Orientation.signs 12 0x427575a4a5647463726342636543653276a1436163406120)) = box12906_4_gram12_run0 := by decide +kernel

private theorem box12906_4_gram12_run : box12906_4_gram11_left.bind (run row12906Orientation.signs 12 0x427575a4a5647463726342636543653276a1436163406120) = box12906_4_gram12_run0 :=
  box12906_4_gram12_run0_eq

def box12906_4_gram12 : Tree 12 := .close 12 0x427575a4a5647463726342636543653276a1436163406120
private theorem box12906_4_gram12_checked : box12906_4_gram12.checkToFrom row12906Orientation.signs (fun _ => false) box12906_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box12906_4_gram12_run (by decide +kernel)

private def box12906_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_4_gram11_right.bind (run row12906Orientation.signs 13 0x10434352432053a775a4a564a364426365327461a52163203210))).map Grid.toRows)
private def box12906_4_gram13_run0 : Option (Grid 12) := box12906_4_gram13_run0Rows.map Grid.ofRows
private theorem box12906_4_gram13_run0_eq : (box12906_4_gram11_right.bind (run row12906Orientation.signs 13 0x10434352432053a775a4a564a364426365327461a52163203210)) = box12906_4_gram13_run0 := by decide +kernel

private theorem box12906_4_gram13_run : box12906_4_gram11_right.bind (run row12906Orientation.signs 13 0x10434352432053a775a4a564a364426365327461a52163203210) = box12906_4_gram13_run0 :=
  box12906_4_gram13_run0_eq

def box12906_4_gram13 : Tree 12 := .close 13 0x10434352432053a775a4a564a364426365327461a52163203210
private theorem box12906_4_gram13_checked : box12906_4_gram13.checkToFrom row12906Orientation.signs (fun _ => false) box12906_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box12906_4_gram13_run (by decide +kernel)

def box12906_4_gram11 : Tree 12 := .split 104 0x53a75164534265327561a261a521a321421053a7a1949164516465326132a261a521a3212130321053a7a194916451646532a261a521a32175902130321053a75164653261327032a261a521a32172302130321053a751426132a261a521a32175902130421032107095a194916453425142504261327032a2617261213042103210a194916451649064613276a1904121303210619491646592613221402130321091a67263426376a121402130532061203210a26342635042324021404210426363402130a3946394324043104210 0 6 (182168797330018) box12906_4_gram12 box12906_4_gram13
private theorem box12906_4_gram11_checked : box12906_4_gram11.checkToFrom row12906Orientation.signs (fun _ => false) box12906_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box12906_4_gram11_run box12906_4_gram11_left_eq box12906_4_gram11_right_eq box12906_4_gram12_checked box12906_4_gram13_checked

def box12906_4_gram9 : Tree 12 := .split 1 0x6320 0 4 (56947844126972) box12906_4_gram10 box12906_4_gram11
private theorem box12906_4_gram9_checked : box12906_4_gram9.checkToFrom row12906Orientation.signs (fun _ => false) box12906_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box12906_4_gram9_run box12906_4_gram9_left_eq box12906_4_gram9_right_eq box12906_4_gram10_checked box12906_4_gram11_checked

def box12906_4_gram5 : Tree 12 := .split 0 0x0 0 6 (158702531986860) box12906_4_gram6 box12906_4_gram9
private theorem box12906_4_gram5_checked : box12906_4_gram5.checkToFrom row12906Orientation.signs (fun _ => false) box12906_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box12906_4_gram5_run box12906_4_gram5_left_eq box12906_4_gram5_right_eq box12906_4_gram6_checked box12906_4_gram9_checked

private def box12906_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_4_gram4_right.bind (run row12906Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12906_4_gram14_run0 : Option (Grid 12) := box12906_4_gram14_run0Rows.map Grid.ofRows
private theorem box12906_4_gram14_run0_eq : (box12906_4_gram4_right.bind (run row12906Orientation.signs 1 0x3041)) = box12906_4_gram14_run0 := by decide +kernel

private theorem box12906_4_gram14_run : box12906_4_gram4_right.bind (run row12906Orientation.signs 1 0x3041) = box12906_4_gram14_run0 :=
  box12906_4_gram14_run0_eq

def box12906_4_gram14 : Tree 12 := .close 1 0x3041
private theorem box12906_4_gram14_checked : box12906_4_gram14.checkToFrom row12906Orientation.signs (fun _ => false) box12906_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box12906_4_gram14_run (by decide +kernel)

def box12906_4_gram4 : Tree 12 := .split 1 0x6320 0 4 (95990748326034) box12906_4_gram5 box12906_4_gram14
private theorem box12906_4_gram4_checked : box12906_4_gram4.checkToFrom row12906Orientation.signs (fun _ => false) box12906_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12906_4_gram4_run box12906_4_gram4_left_eq box12906_4_gram4_right_eq box12906_4_gram5_checked box12906_4_gram14_checked

def box12906_4_gram0 : Tree 12 := .split 6 0x2130321061a4a56421303210 0 6 (111770001300543) box12906_4_gram1 box12906_4_gram4
private theorem box12906_4_gram0_checked : box12906_4_gram0.checkToFrom row12906Orientation.signs (fun _ => false) box12906_4_start = true :=
  Tree.checkToFrom_split_eq box12906_4_gram0_run box12906_4_gram0_left_eq box12906_4_gram0_right_eq box12906_4_gram1_checked box12906_4_gram4_checked

def box12906_4 : CoherenceTree 12 := .box box12906_4_gram0

theorem box12906_4_checked : box12906_4.withAngles row12906Pattern row12906Orientation.signs row12906Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12906Pattern) (s := row12906Orientation.signs) (cuts := row12906Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12906_4_gram0)
    box12906_4_start_eq box12906_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
