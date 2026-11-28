module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12906 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12906_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12906Pattern row12906Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12906_2_start : Option (Grid 12) := box12906_2_startRows.map Grid.ofRows
private theorem box12906_2_start_eq : (some (angleStart row12906Pattern row12906Cuts (204526754952379, 204896190859312))) = box12906_2_start := by decide +kernel

private def box12906_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_2_start.bind (run row12906Orientation.signs 7 0x21303210213032102130321061a4))).map Grid.toRows)
private def box12906_2_gram0_run0 : Option (Grid 12) := box12906_2_gram0_run0Rows.map Grid.ofRows
private theorem box12906_2_gram0_run0_eq : (box12906_2_start.bind (run row12906Orientation.signs 7 0x21303210213032102130321061a4)) = box12906_2_gram0_run0 := by decide +kernel

private theorem box12906_2_gram0_run : box12906_2_start.bind (run row12906Orientation.signs 7 0x21303210213032102130321061a4) = box12906_2_gram0_run0 :=
  box12906_2_gram0_run0_eq

private def box12906_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_2_gram0_run0 0 0 0 6 (110324860391599) false).map Grid.toRows)
private def box12906_2_gram0_left : Option (Grid 12) := box12906_2_gram0_leftRows.map Grid.ofRows
private theorem box12906_2_gram0_left_eq : splitChild? row12906Orientation.signs box12906_2_gram0_run0 0 0 0 6 (110324860391599) false = box12906_2_gram0_left := by decide +kernel

private def box12906_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_2_gram0_run0 0 0 0 6 (110324860391599) true).map Grid.toRows)
private def box12906_2_gram0_right : Option (Grid 12) := box12906_2_gram0_rightRows.map Grid.ofRows
private theorem box12906_2_gram0_right_eq : splitChild? row12906Orientation.signs box12906_2_gram0_run0 0 0 0 6 (110324860391599) true = box12906_2_gram0_right := by decide +kernel

private def box12906_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_2_gram0_left.bind (run row12906Orientation.signs 2 0x40316120))).map Grid.toRows)
private def box12906_2_gram1_run0 : Option (Grid 12) := box12906_2_gram1_run0Rows.map Grid.ofRows
private theorem box12906_2_gram1_run0_eq : (box12906_2_gram0_left.bind (run row12906Orientation.signs 2 0x40316120)) = box12906_2_gram1_run0 := by decide +kernel

private theorem box12906_2_gram1_run : box12906_2_gram0_left.bind (run row12906Orientation.signs 2 0x40316120) = box12906_2_gram1_run0 :=
  box12906_2_gram1_run0_eq

private def box12906_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_2_gram1_run0 0 0 0 4 (88365322251280) false).map Grid.toRows)
private def box12906_2_gram1_left : Option (Grid 12) := box12906_2_gram1_leftRows.map Grid.ofRows
private theorem box12906_2_gram1_left_eq : splitChild? row12906Orientation.signs box12906_2_gram1_run0 0 0 0 4 (88365322251280) false = box12906_2_gram1_left := by decide +kernel

private def box12906_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_2_gram1_run0 0 0 0 4 (88365322251280) true).map Grid.toRows)
private def box12906_2_gram1_right : Option (Grid 12) := box12906_2_gram1_rightRows.map Grid.ofRows
private theorem box12906_2_gram1_right_eq : splitChild? row12906Orientation.signs box12906_2_gram1_run0 0 0 0 4 (88365322251280) true = box12906_2_gram1_right := by decide +kernel

private def box12906_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_2_gram1_left.bind (run row12906Orientation.signs 4 0x86a4869484608640))).map Grid.toRows)
private def box12906_2_gram2_run0 : Option (Grid 12) := box12906_2_gram2_run0Rows.map Grid.ofRows
private theorem box12906_2_gram2_run0_eq : (box12906_2_gram1_left.bind (run row12906Orientation.signs 4 0x86a4869484608640)) = box12906_2_gram2_run0 := by decide +kernel

private theorem box12906_2_gram2_run : box12906_2_gram1_left.bind (run row12906Orientation.signs 4 0x86a4869484608640) = box12906_2_gram2_run0 :=
  box12906_2_gram2_run0_eq

def box12906_2_gram2 : Tree 12 := .close 4 0x86a4869484608640
private theorem box12906_2_gram2_checked : box12906_2_gram2.checkToFrom row12906Orientation.signs (fun _ => false) box12906_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box12906_2_gram2_run (by decide +kernel)

private def box12906_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_2_gram1_right.bind (run row12906Orientation.signs 3 0x604140314310))).map Grid.toRows)
private def box12906_2_gram3_run0 : Option (Grid 12) := box12906_2_gram3_run0Rows.map Grid.ofRows
private theorem box12906_2_gram3_run0_eq : (box12906_2_gram1_right.bind (run row12906Orientation.signs 3 0x604140314310)) = box12906_2_gram3_run0 := by decide +kernel

private theorem box12906_2_gram3_run : box12906_2_gram1_right.bind (run row12906Orientation.signs 3 0x604140314310) = box12906_2_gram3_run0 :=
  box12906_2_gram3_run0_eq

def box12906_2_gram3 : Tree 12 := .close 3 0x604140314310
private theorem box12906_2_gram3_checked : box12906_2_gram3.checkToFrom row12906Orientation.signs (fun _ => false) box12906_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box12906_2_gram3_run (by decide +kernel)

def box12906_2_gram1 : Tree 12 := .split 2 0x40316120 0 4 (88365322251280) box12906_2_gram2 box12906_2_gram3
private theorem box12906_2_gram1_checked : box12906_2_gram1.checkToFrom row12906Orientation.signs (fun _ => false) box12906_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12906_2_gram1_run box12906_2_gram1_left_eq box12906_2_gram1_right_eq box12906_2_gram2_checked box12906_2_gram3_checked

private def box12906_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_2_gram0_right.bind (run row12906Orientation.signs 1 0x6320))).map Grid.toRows)
private def box12906_2_gram4_run0 : Option (Grid 12) := box12906_2_gram4_run0Rows.map Grid.ofRows
private theorem box12906_2_gram4_run0_eq : (box12906_2_gram0_right.bind (run row12906Orientation.signs 1 0x6320)) = box12906_2_gram4_run0 := by decide +kernel

private theorem box12906_2_gram4_run : box12906_2_gram0_right.bind (run row12906Orientation.signs 1 0x6320) = box12906_2_gram4_run0 :=
  box12906_2_gram4_run0_eq

private def box12906_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_2_gram4_run0 0 0 0 4 (94421953301955) false).map Grid.toRows)
private def box12906_2_gram4_left : Option (Grid 12) := box12906_2_gram4_leftRows.map Grid.ofRows
private theorem box12906_2_gram4_left_eq : splitChild? row12906Orientation.signs box12906_2_gram4_run0 0 0 0 4 (94421953301955) false = box12906_2_gram4_left := by decide +kernel

private def box12906_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_2_gram4_run0 0 0 0 4 (94421953301955) true).map Grid.toRows)
private def box12906_2_gram4_right : Option (Grid 12) := box12906_2_gram4_rightRows.map Grid.ofRows
private theorem box12906_2_gram4_right_eq : splitChild? row12906Orientation.signs box12906_2_gram4_run0 0 0 0 4 (94421953301955) true = box12906_2_gram4_right := by decide +kernel

private theorem box12906_2_gram5_run : box12906_2_gram4_left.bind (run row12906Orientation.signs 0 0x0) = box12906_2_gram4_left :=
  run_from_zero row12906Orientation.signs 0 box12906_2_gram4_left

private def box12906_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_2_gram4_left 0 0 0 6 (157610525625455) false).map Grid.toRows)
private def box12906_2_gram5_left : Option (Grid 12) := box12906_2_gram5_leftRows.map Grid.ofRows
private theorem box12906_2_gram5_left_eq : splitChild? row12906Orientation.signs box12906_2_gram4_left 0 0 0 6 (157610525625455) false = box12906_2_gram5_left := by decide +kernel

private def box12906_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_2_gram4_left 0 0 0 6 (157610525625455) true).map Grid.toRows)
private def box12906_2_gram5_right : Option (Grid 12) := box12906_2_gram5_rightRows.map Grid.ofRows
private theorem box12906_2_gram5_right_eq : splitChild? row12906Orientation.signs box12906_2_gram4_left 0 0 0 6 (157610525625455) true = box12906_2_gram5_right := by decide +kernel

private def box12906_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_2_gram5_left.bind (run row12906Orientation.signs 3 0x638042608640))).map Grid.toRows)
private def box12906_2_gram6_run0 : Option (Grid 12) := box12906_2_gram6_run0Rows.map Grid.ofRows
private theorem box12906_2_gram6_run0_eq : (box12906_2_gram5_left.bind (run row12906Orientation.signs 3 0x638042608640)) = box12906_2_gram6_run0 := by decide +kernel

private theorem box12906_2_gram6_run : box12906_2_gram5_left.bind (run row12906Orientation.signs 3 0x638042608640) = box12906_2_gram6_run0 :=
  box12906_2_gram6_run0_eq

private def box12906_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_2_gram6_run0 0 0 0 4 (55087741612920) false).map Grid.toRows)
private def box12906_2_gram6_left : Option (Grid 12) := box12906_2_gram6_leftRows.map Grid.ofRows
private theorem box12906_2_gram6_left_eq : splitChild? row12906Orientation.signs box12906_2_gram6_run0 0 0 0 4 (55087741612920) false = box12906_2_gram6_left := by decide +kernel

private def box12906_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_2_gram6_run0 0 0 0 4 (55087741612920) true).map Grid.toRows)
private def box12906_2_gram6_right : Option (Grid 12) := box12906_2_gram6_rightRows.map Grid.ofRows
private theorem box12906_2_gram6_right_eq : splitChild? row12906Orientation.signs box12906_2_gram6_run0 0 0 0 4 (55087741612920) true = box12906_2_gram6_right := by decide +kernel

private def box12906_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_2_gram6_left.bind (run row12906Orientation.signs 6 0x406360326340324043204210))).map Grid.toRows)
private def box12906_2_gram7_run0 : Option (Grid 12) := box12906_2_gram7_run0Rows.map Grid.ofRows
private theorem box12906_2_gram7_run0_eq : (box12906_2_gram6_left.bind (run row12906Orientation.signs 6 0x406360326340324043204210)) = box12906_2_gram7_run0 := by decide +kernel

private theorem box12906_2_gram7_run : box12906_2_gram6_left.bind (run row12906Orientation.signs 6 0x406360326340324043204210) = box12906_2_gram7_run0 :=
  box12906_2_gram7_run0_eq

def box12906_2_gram7 : Tree 12 := .close 6 0x406360326340324043204210
private theorem box12906_2_gram7_checked : box12906_2_gram7.checkToFrom row12906Orientation.signs (fun _ => false) box12906_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box12906_2_gram7_run (by decide +kernel)

private def box12906_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_2_gram6_right.bind (run row12906Orientation.signs 14 0x31202163326132406140214061302130426360326340324043104210))).map Grid.toRows)
private def box12906_2_gram8_run0 : Option (Grid 12) := box12906_2_gram8_run0Rows.map Grid.ofRows
private theorem box12906_2_gram8_run0_eq : (box12906_2_gram6_right.bind (run row12906Orientation.signs 14 0x31202163326132406140214061302130426360326340324043104210)) = box12906_2_gram8_run0 := by decide +kernel

private theorem box12906_2_gram8_run : box12906_2_gram6_right.bind (run row12906Orientation.signs 14 0x31202163326132406140214061302130426360326340324043104210) = box12906_2_gram8_run0 :=
  box12906_2_gram8_run0_eq

def box12906_2_gram8 : Tree 12 := .close 14 0x31202163326132406140214061302130426360326340324043104210
private theorem box12906_2_gram8_checked : box12906_2_gram8.checkToFrom row12906Orientation.signs (fun _ => false) box12906_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box12906_2_gram8_run (by decide +kernel)

def box12906_2_gram6 : Tree 12 := .split 3 0x638042608640 0 4 (55087741612920) box12906_2_gram7 box12906_2_gram8
private theorem box12906_2_gram6_checked : box12906_2_gram6.checkToFrom row12906Orientation.signs (fun _ => false) box12906_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box12906_2_gram6_run box12906_2_gram6_left_eq box12906_2_gram6_right_eq box12906_2_gram7_checked box12906_2_gram8_checked

private def box12906_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_2_gram5_right.bind (run row12906Orientation.signs 1 0x6320))).map Grid.toRows)
private def box12906_2_gram9_run0 : Option (Grid 12) := box12906_2_gram9_run0Rows.map Grid.ofRows
private theorem box12906_2_gram9_run0_eq : (box12906_2_gram5_right.bind (run row12906Orientation.signs 1 0x6320)) = box12906_2_gram9_run0 := by decide +kernel

private theorem box12906_2_gram9_run : box12906_2_gram5_right.bind (run row12906Orientation.signs 1 0x6320) = box12906_2_gram9_run0 :=
  box12906_2_gram9_run0_eq

private def box12906_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_2_gram9_run0 0 0 0 4 (55087741612920) false).map Grid.toRows)
private def box12906_2_gram9_left : Option (Grid 12) := box12906_2_gram9_leftRows.map Grid.ofRows
private theorem box12906_2_gram9_left_eq : splitChild? row12906Orientation.signs box12906_2_gram9_run0 0 0 0 4 (55087741612920) false = box12906_2_gram9_left := by decide +kernel

private def box12906_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_2_gram9_run0 0 0 0 4 (55087741612920) true).map Grid.toRows)
private def box12906_2_gram9_right : Option (Grid 12) := box12906_2_gram9_rightRows.map Grid.ofRows
private theorem box12906_2_gram9_right_eq : splitChild? row12906Orientation.signs box12906_2_gram9_run0 0 0 0 4 (55087741612920) true = box12906_2_gram9_right := by decide +kernel

private def box12906_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_2_gram9_left.bind (run row12906Orientation.signs 7 0x6043603263404320321042602140))).map Grid.toRows)
private def box12906_2_gram10_run0 : Option (Grid 12) := box12906_2_gram10_run0Rows.map Grid.ofRows
private theorem box12906_2_gram10_run0_eq : (box12906_2_gram9_left.bind (run row12906Orientation.signs 7 0x6043603263404320321042602140)) = box12906_2_gram10_run0 := by decide +kernel

private theorem box12906_2_gram10_run : box12906_2_gram9_left.bind (run row12906Orientation.signs 7 0x6043603263404320321042602140) = box12906_2_gram10_run0 :=
  box12906_2_gram10_run0_eq

def box12906_2_gram10 : Tree 12 := .close 7 0x6043603263404320321042602140
private theorem box12906_2_gram10_checked : box12906_2_gram10.checkToFrom row12906Orientation.signs (fun _ => false) box12906_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box12906_2_gram10_run (by decide +kernel)

private def box12906_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_2_gram9_right.bind (run row12906Orientation.signs 32 0x517071507130513075b885b753a7509787b5709595a485a475a4a56451645042703274617261a5216521a32187908490214072302130421032107095516490644263514250426132703276a172a17561a261904163212140723021304320421032107095a194619491644263904365925142504261322140213043204210321091a6a26372634263613276a1324021402130612042103210a3649364926442636340324021402130639490644260324043104210))).map Grid.toRows)
private def box12906_2_gram11_run0 : Option (Grid 12) := box12906_2_gram11_run0Rows.map Grid.ofRows
private theorem box12906_2_gram11_run0_eq : (box12906_2_gram9_right.bind (run row12906Orientation.signs 32 0x517071507130513075b885b753a7509787b5709595a485a475a4a56451645042703274617261a5216521a32187908490214072302130421032107095516490644263514250426132703276a172a17561a261904163212140723021304320421032107095a194619491644263904365925142504261322140213043204210321091a6a26372634263613276a1324021402130612042103210a3649364926442636340324021402130639490644260324043104210)) = box12906_2_gram11_run0 := by decide +kernel

private def box12906_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_2_gram11_run0.bind (run row12906Orientation.signs 32 0x517071507130513075b885b753a7509787b5709595a485a475a4a56451645042703274617261a5216521a32187908490214072302130421032107095516490644263514250426132703276a172a17561a261904163212140723021304320421032107095a1946194916442639043659251425042))).map Grid.toRows)
private def box12906_2_gram11_run32 : Option (Grid 12) := box12906_2_gram11_run32Rows.map Grid.ofRows
private theorem box12906_2_gram11_run32_eq : (box12906_2_gram11_run0.bind (run row12906Orientation.signs 32 0x517071507130513075b885b753a7509787b5709595a485a475a4a56451645042703274617261a5216521a32187908490214072302130421032107095516490644263514250426132703276a172a17561a261904163212140723021304320421032107095a1946194916442639043659251425042)) = box12906_2_gram11_run32 := by decide +kernel

private def box12906_2_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_2_gram11_run32.bind (run row12906Orientation.signs 26 0x517071507130513075b885b753a7509787b5709595a485a475a4a56451645042703274617261a5216521a3218790849021407230))).map Grid.toRows)
private def box12906_2_gram11_run64 : Option (Grid 12) := box12906_2_gram11_run64Rows.map Grid.ofRows
private theorem box12906_2_gram11_run64_eq : (box12906_2_gram11_run32.bind (run row12906Orientation.signs 26 0x517071507130513075b885b753a7509787b5709595a485a475a4a56451645042703274617261a5216521a3218790849021407230)) = box12906_2_gram11_run64 := by decide +kernel

private theorem box12906_2_gram11_run : box12906_2_gram9_right.bind (run row12906Orientation.signs 90 0x517071507130513075b885b753a7509787b5709595a485a475a4a56451645042703274617261a5216521a32187908490214072302130421032107095516490644263514250426132703276a172a17561a261904163212140723021304320421032107095a194619491644263904365925142504261322140213043204210321091a6a26372634263613276a1324021402130612042103210a3649364926442636340324021402130639490644260324043104210) = box12906_2_gram11_run64 :=
  run_from_eq row12906Orientation.signs 32 58 0x517071507130513075b885b753a7509787b5709595a485a475a4a56451645042703274617261a5216521a32187908490214072302130421032107095516490644263514250426132703276a172a17561a261904163212140723021304320421032107095a194619491644263904365925142504261322140213043204210321091a6a26372634263613276a1324021402130612042103210a3649364926442636340324021402130639490644260324043104210 box12906_2_gram11_run0_eq (run_from_eq row12906Orientation.signs 32 26 0x517071507130513075b885b753a7509787b5709595a485a475a4a56451645042703274617261a5216521a32187908490214072302130421032107095516490644263514250426132703276a172a17561a261904163212140723021304320421032107095a1946194916442639043659251425042 box12906_2_gram11_run32_eq (box12906_2_gram11_run64_eq))

def box12906_2_gram11 : Tree 12 := .close 90 0x517071507130513075b885b753a7509787b5709595a485a475a4a56451645042703274617261a5216521a32187908490214072302130421032107095516490644263514250426132703276a172a17561a261904163212140723021304320421032107095a194619491644263904365925142504261322140213043204210321091a6a26372634263613276a1324021402130612042103210a3649364926442636340324021402130639490644260324043104210
private theorem box12906_2_gram11_checked : box12906_2_gram11.checkToFrom row12906Orientation.signs (fun _ => false) box12906_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box12906_2_gram11_run (by decide +kernel)

def box12906_2_gram9 : Tree 12 := .split 1 0x6320 0 4 (55087741612920) box12906_2_gram10 box12906_2_gram11
private theorem box12906_2_gram9_checked : box12906_2_gram9.checkToFrom row12906Orientation.signs (fun _ => false) box12906_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box12906_2_gram9_run box12906_2_gram9_left_eq box12906_2_gram9_right_eq box12906_2_gram10_checked box12906_2_gram11_checked

def box12906_2_gram5 : Tree 12 := .split 0 0x0 0 6 (157610525625455) box12906_2_gram6 box12906_2_gram9
private theorem box12906_2_gram5_checked : box12906_2_gram5.checkToFrom row12906Orientation.signs (fun _ => false) box12906_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box12906_2_gram5_run box12906_2_gram5_left_eq box12906_2_gram5_right_eq box12906_2_gram6_checked box12906_2_gram9_checked

private def box12906_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_2_gram4_right.bind (run row12906Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12906_2_gram12_run0 : Option (Grid 12) := box12906_2_gram12_run0Rows.map Grid.ofRows
private theorem box12906_2_gram12_run0_eq : (box12906_2_gram4_right.bind (run row12906Orientation.signs 1 0x3041)) = box12906_2_gram12_run0 := by decide +kernel

private theorem box12906_2_gram12_run : box12906_2_gram4_right.bind (run row12906Orientation.signs 1 0x3041) = box12906_2_gram12_run0 :=
  box12906_2_gram12_run0_eq

def box12906_2_gram12 : Tree 12 := .close 1 0x3041
private theorem box12906_2_gram12_checked : box12906_2_gram12.checkToFrom row12906Orientation.signs (fun _ => false) box12906_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box12906_2_gram12_run (by decide +kernel)

def box12906_2_gram4 : Tree 12 := .split 1 0x6320 0 4 (94421953301955) box12906_2_gram5 box12906_2_gram12
private theorem box12906_2_gram4_checked : box12906_2_gram4.checkToFrom row12906Orientation.signs (fun _ => false) box12906_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box12906_2_gram4_run box12906_2_gram4_left_eq box12906_2_gram4_right_eq box12906_2_gram5_checked box12906_2_gram12_checked

def box12906_2_gram0 : Tree 12 := .split 7 0x21303210213032102130321061a4 0 6 (110324860391599) box12906_2_gram1 box12906_2_gram4
private theorem box12906_2_gram0_checked : box12906_2_gram0.checkToFrom row12906Orientation.signs (fun _ => false) box12906_2_start = true :=
  Tree.checkToFrom_split_eq box12906_2_gram0_run box12906_2_gram0_left_eq box12906_2_gram0_right_eq box12906_2_gram1_checked box12906_2_gram4_checked

def box12906_2 : CoherenceTree 12 := .box box12906_2_gram0

theorem box12906_2_checked : box12906_2.withAngles row12906Pattern row12906Orientation.signs row12906Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12906Pattern) (s := row12906Orientation.signs) (cuts := row12906Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12906_2_gram0)
    box12906_2_start_eq box12906_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
