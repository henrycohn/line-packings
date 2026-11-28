module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27788 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27788_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27788Pattern row27788Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27788_7_start : Option (Grid 12) := box27788_7_startRows.map Grid.ofRows
private theorem box27788_7_start_eq : (some (angleStart row27788Pattern row27788Cuts (206373934487043, 206743370393976))) = box27788_7_start := by decide +kernel

private def box27788_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_7_start.bind (run row27788Orientation.signs 4 0x2130321043902130))).map Grid.toRows)
private def box27788_7_gram0_run0 : Option (Grid 12) := box27788_7_gram0_run0Rows.map Grid.ofRows
private theorem box27788_7_gram0_run0_eq : (box27788_7_start.bind (run row27788Orientation.signs 4 0x2130321043902130)) = box27788_7_gram0_run0 := by decide +kernel

private theorem box27788_7_gram0_run : box27788_7_start.bind (run row27788Orientation.signs 4 0x2130321043902130) = box27788_7_gram0_run0 :=
  box27788_7_gram0_run0_eq

private def box27788_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_7_gram0_run0 0 0 4 8 (-108161617548616) false).map Grid.toRows)
private def box27788_7_gram0_left : Option (Grid 12) := box27788_7_gram0_leftRows.map Grid.ofRows
private theorem box27788_7_gram0_left_eq : splitChild? row27788Orientation.signs box27788_7_gram0_run0 0 0 4 8 (-108161617548616) false = box27788_7_gram0_left := by decide +kernel

private def box27788_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_7_gram0_run0 0 0 4 8 (-108161617548616) true).map Grid.toRows)
private def box27788_7_gram0_right : Option (Grid 12) := box27788_7_gram0_rightRows.map Grid.ofRows
private theorem box27788_7_gram0_right_eq : splitChild? row27788Orientation.signs box27788_7_gram0_run0 0 0 4 8 (-108161617548616) true = box27788_7_gram0_right := by decide +kernel

private def box27788_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_7_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891434381))).map Grid.toRows)
private def box27788_7_gram1_run0 : Option (Grid 12) := box27788_7_gram1_run0Rows.map Grid.ofRows
private theorem box27788_7_gram1_run0_eq : (box27788_7_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891434381)) = box27788_7_gram1_run0 := by decide +kernel

private theorem box27788_7_gram1_run : box27788_7_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891434381) = box27788_7_gram1_run0 :=
  box27788_7_gram1_run0_eq

private def box27788_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_7_gram1_run0 0 0 3 4 (93093640033420) false).map Grid.toRows)
private def box27788_7_gram1_left : Option (Grid 12) := box27788_7_gram1_leftRows.map Grid.ofRows
private theorem box27788_7_gram1_left_eq : splitChild? row27788Orientation.signs box27788_7_gram1_run0 0 0 3 4 (93093640033420) false = box27788_7_gram1_left := by decide +kernel

private def box27788_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_7_gram1_run0 0 0 3 4 (93093640033420) true).map Grid.toRows)
private def box27788_7_gram1_right : Option (Grid 12) := box27788_7_gram1_rightRows.map Grid.ofRows
private theorem box27788_7_gram1_right_eq : splitChild? row27788Orientation.signs box27788_7_gram1_run0 0 0 3 4 (93093640033420) true = box27788_7_gram1_right := by decide +kernel

private def box27788_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_7_gram1_left.bind (run row27788Orientation.signs 32 0x9742b2818271213092b721949742b2818271924032408430213092b721949742b28182714031439092403240213092b790439742b2814031439092403240213092b790439742b28140314390924032402130b1949243524391439043923140313240))).map Grid.toRows)
private def box27788_7_gram2_run0 : Option (Grid 12) := box27788_7_gram2_run0Rows.map Grid.ofRows
private theorem box27788_7_gram2_run0_eq : (box27788_7_gram1_left.bind (run row27788Orientation.signs 32 0x9742b2818271213092b721949742b2818271924032408430213092b721949742b28182714031439092403240213092b790439742b2814031439092403240213092b790439742b28140314390924032402130b1949243524391439043923140313240)) = box27788_7_gram2_run0 := by decide +kernel

private def box27788_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_7_gram2_run0.bind (run row27788Orientation.signs 17 0x9742b2818271213092b721949742b2818271924032408430213092b721949742b281))).map Grid.toRows)
private def box27788_7_gram2_run32 : Option (Grid 12) := box27788_7_gram2_run32Rows.map Grid.ofRows
private theorem box27788_7_gram2_run32_eq : (box27788_7_gram2_run0.bind (run row27788Orientation.signs 17 0x9742b2818271213092b721949742b2818271924032408430213092b721949742b281)) = box27788_7_gram2_run32 := by decide +kernel

private theorem box27788_7_gram2_run : box27788_7_gram1_left.bind (run row27788Orientation.signs 49 0x9742b2818271213092b721949742b2818271924032408430213092b721949742b28182714031439092403240213092b790439742b2814031439092403240213092b790439742b28140314390924032402130b1949243524391439043923140313240) = box27788_7_gram2_run32 :=
  run_from_eq row27788Orientation.signs 32 17 0x9742b2818271213092b721949742b2818271924032408430213092b721949742b28182714031439092403240213092b790439742b2814031439092403240213092b790439742b28140314390924032402130b1949243524391439043923140313240 box27788_7_gram2_run0_eq (box27788_7_gram2_run32_eq)

private def box27788_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_7_gram2_run32 0 0 4 8 (-145304692972066) false).map Grid.toRows)
private def box27788_7_gram2_left : Option (Grid 12) := box27788_7_gram2_leftRows.map Grid.ofRows
private theorem box27788_7_gram2_left_eq : splitChild? row27788Orientation.signs box27788_7_gram2_run32 0 0 4 8 (-145304692972066) false = box27788_7_gram2_left := by decide +kernel

private def box27788_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_7_gram2_run32 0 0 4 8 (-145304692972066) true).map Grid.toRows)
private def box27788_7_gram2_right : Option (Grid 12) := box27788_7_gram2_rightRows.map Grid.ofRows
private theorem box27788_7_gram2_right_eq : splitChild? row27788Orientation.signs box27788_7_gram2_run32 0 0 4 8 (-145304692972066) true = box27788_7_gram2_right := by decide +kernel

private def box27788_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_7_gram2_left.bind (run row27788Orientation.signs 12 0x40b9b0727042b281903142b9b49892b78294709497849184))).map Grid.toRows)
private def box27788_7_gram3_run0 : Option (Grid 12) := box27788_7_gram3_run0Rows.map Grid.ofRows
private theorem box27788_7_gram3_run0_eq : (box27788_7_gram2_left.bind (run row27788Orientation.signs 12 0x40b9b0727042b281903142b9b49892b78294709497849184)) = box27788_7_gram3_run0 := by decide +kernel

private theorem box27788_7_gram3_run : box27788_7_gram2_left.bind (run row27788Orientation.signs 12 0x40b9b0727042b281903142b9b49892b78294709497849184) = box27788_7_gram3_run0 :=
  box27788_7_gram3_run0_eq

def box27788_7_gram3 : Tree 12 := .close 12 0x40b9b0727042b281903142b9b49892b78294709497849184
private theorem box27788_7_gram3_checked : box27788_7_gram3.checkToFrom row27788Orientation.signs (fun _ => false) box27788_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27788_7_gram3_run (by decide +kernel)

private def box27788_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_7_gram2_right.bind (run row27788Orientation.signs 32 0xb490b42040b9b072904270424290b42092b7b294b0947094974297a8b49892b79784985398b085a480939853b0729532543292b752b685a4b294709497425432954192b752b6b294b094b072b5629742543292b752b6b2947094b281827192b72194974292b7a7849784))).map Grid.toRows)
private def box27788_7_gram4_run0 : Option (Grid 12) := box27788_7_gram4_run0Rows.map Grid.ofRows
private theorem box27788_7_gram4_run0_eq : (box27788_7_gram2_right.bind (run row27788Orientation.signs 32 0xb490b42040b9b072904270424290b42092b7b294b0947094974297a8b49892b79784985398b085a480939853b0729532543292b752b685a4b294709497425432954192b752b6b294b094b072b5629742543292b752b6b2947094b281827192b72194974292b7a7849784)) = box27788_7_gram4_run0 := by decide +kernel

private def box27788_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_7_gram4_run0.bind (run row27788Orientation.signs 21 0xb490b42040b9b072904270424290b42092b7b294b0947094974297a8b49892b79784985398b085a48093))).map Grid.toRows)
private def box27788_7_gram4_run32 : Option (Grid 12) := box27788_7_gram4_run32Rows.map Grid.ofRows
private theorem box27788_7_gram4_run32_eq : (box27788_7_gram4_run0.bind (run row27788Orientation.signs 21 0xb490b42040b9b072904270424290b42092b7b294b0947094974297a8b49892b79784985398b085a48093)) = box27788_7_gram4_run32 := by decide +kernel

private theorem box27788_7_gram4_run : box27788_7_gram2_right.bind (run row27788Orientation.signs 53 0xb490b42040b9b072904270424290b42092b7b294b0947094974297a8b49892b79784985398b085a480939853b0729532543292b752b685a4b294709497425432954192b752b6b294b094b072b5629742543292b752b6b2947094b281827192b72194974292b7a7849784) = box27788_7_gram4_run32 :=
  run_from_eq row27788Orientation.signs 32 21 0xb490b42040b9b072904270424290b42092b7b294b0947094974297a8b49892b79784985398b085a480939853b0729532543292b752b685a4b294709497425432954192b752b6b294b094b072b5629742543292b752b6b2947094b281827192b72194974292b7a7849784 box27788_7_gram4_run0_eq (box27788_7_gram4_run32_eq)

def box27788_7_gram4 : Tree 12 := .close 53 0xb490b42040b9b072904270424290b42092b7b294b0947094974297a8b49892b79784985398b085a480939853b0729532543292b752b685a4b294709497425432954192b752b6b294b094b072b5629742543292b752b6b2947094b281827192b72194974292b7a7849784
private theorem box27788_7_gram4_checked : box27788_7_gram4.checkToFrom row27788Orientation.signs (fun _ => false) box27788_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box27788_7_gram4_run (by decide +kernel)

def box27788_7_gram2 : Tree 12 := .split 49 0x9742b2818271213092b721949742b2818271924032408430213092b721949742b28182714031439092403240213092b790439742b2814031439092403240213092b790439742b28140314390924032402130b1949243524391439043923140313240 4 8 (-145304692972066) box27788_7_gram3 box27788_7_gram4
private theorem box27788_7_gram2_checked : box27788_7_gram2.checkToFrom row27788Orientation.signs (fun _ => false) box27788_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27788_7_gram2_run box27788_7_gram2_left_eq box27788_7_gram2_right_eq box27788_7_gram3_checked box27788_7_gram4_checked

private def box27788_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_7_gram1_right.bind (run row27788Orientation.signs 30 0x43923241429092b7b2949742b28142319240213097a892b7a78497849742b28142319240324084302130b194b1739843914380437342923140313240))).map Grid.toRows)
private def box27788_7_gram5_run0 : Option (Grid 12) := box27788_7_gram5_run0Rows.map Grid.ofRows
private theorem box27788_7_gram5_run0_eq : (box27788_7_gram1_right.bind (run row27788Orientation.signs 30 0x43923241429092b7b2949742b28142319240213097a892b7a78497849742b28142319240324084302130b194b1739843914380437342923140313240)) = box27788_7_gram5_run0 := by decide +kernel

private theorem box27788_7_gram5_run : box27788_7_gram1_right.bind (run row27788Orientation.signs 30 0x43923241429092b7b2949742b28142319240213097a892b7a78497849742b28142319240324084302130b194b1739843914380437342923140313240) = box27788_7_gram5_run0 :=
  box27788_7_gram5_run0_eq

def box27788_7_gram5 : Tree 12 := .close 30 0x43923241429092b7b2949742b28142319240213097a892b7a78497849742b28142319240324084302130b194b1739843914380437342923140313240
private theorem box27788_7_gram5_checked : box27788_7_gram5.checkToFrom row27788Orientation.signs (fun _ => false) box27788_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box27788_7_gram5_run (by decide +kernel)

def box27788_7_gram1 : Tree 12 := .split 6 0x923021303240b49891434381 3 4 (93093640033420) box27788_7_gram2 box27788_7_gram5
private theorem box27788_7_gram1_checked : box27788_7_gram1.checkToFrom row27788Orientation.signs (fun _ => false) box27788_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27788_7_gram1_run box27788_7_gram1_left_eq box27788_7_gram1_right_eq box27788_7_gram2_checked box27788_7_gram5_checked

private def box27788_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_7_gram0_right.bind (run row27788Orientation.signs 3 0xba74b487a784))).map Grid.toRows)
private def box27788_7_gram6_run0 : Option (Grid 12) := box27788_7_gram6_run0Rows.map Grid.ofRows
private theorem box27788_7_gram6_run0_eq : (box27788_7_gram0_right.bind (run row27788Orientation.signs 3 0xba74b487a784)) = box27788_7_gram6_run0 := by decide +kernel

private theorem box27788_7_gram6_run : box27788_7_gram0_right.bind (run row27788Orientation.signs 3 0xba74b487a784) = box27788_7_gram6_run0 :=
  box27788_7_gram6_run0_eq

private def box27788_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_7_gram6_run0 0 0 3 4 (125622403647249) false).map Grid.toRows)
private def box27788_7_gram6_left : Option (Grid 12) := box27788_7_gram6_leftRows.map Grid.ofRows
private theorem box27788_7_gram6_left_eq : splitChild? row27788Orientation.signs box27788_7_gram6_run0 0 0 3 4 (125622403647249) false = box27788_7_gram6_left := by decide +kernel

private def box27788_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_7_gram6_run0 0 0 3 4 (125622403647249) true).map Grid.toRows)
private def box27788_7_gram6_right : Option (Grid 12) := box27788_7_gram6_rightRows.map Grid.ofRows
private theorem box27788_7_gram6_right_eq : splitChild? row27788Orientation.signs box27788_7_gram6_run0 0 0 3 4 (125622403647249) true = box27788_7_gram6_right := by decide +kernel

private def box27788_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_7_gram6_left.bind (run row27788Orientation.signs 7 0x9742924092319230213091433240))).map Grid.toRows)
private def box27788_7_gram7_run0 : Option (Grid 12) := box27788_7_gram7_run0Rows.map Grid.ofRows
private theorem box27788_7_gram7_run0_eq : (box27788_7_gram6_left.bind (run row27788Orientation.signs 7 0x9742924092319230213091433240)) = box27788_7_gram7_run0 := by decide +kernel

private theorem box27788_7_gram7_run : box27788_7_gram6_left.bind (run row27788Orientation.signs 7 0x9742924092319230213091433240) = box27788_7_gram7_run0 :=
  box27788_7_gram7_run0_eq

private def box27788_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_7_gram7_run0 0 0 4 8 (-66848916456314) false).map Grid.toRows)
private def box27788_7_gram7_left : Option (Grid 12) := box27788_7_gram7_leftRows.map Grid.ofRows
private theorem box27788_7_gram7_left_eq : splitChild? row27788Orientation.signs box27788_7_gram7_run0 0 0 4 8 (-66848916456314) false = box27788_7_gram7_left := by decide +kernel

private def box27788_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_7_gram7_run0 0 0 4 8 (-66848916456314) true).map Grid.toRows)
private def box27788_7_gram7_right : Option (Grid 12) := box27788_7_gram7_rightRows.map Grid.ofRows
private theorem box27788_7_gram7_right_eq : splitChild? row27788Orientation.signs box27788_7_gram7_run0 0 0 4 8 (-66848916456314) true = box27788_7_gram7_right := by decide +kernel

private def box27788_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_7_gram7_left.bind (run row27788Orientation.signs 3 0xba74a7848274))).map Grid.toRows)
private def box27788_7_gram8_run0 : Option (Grid 12) := box27788_7_gram8_run0Rows.map Grid.ofRows
private theorem box27788_7_gram8_run0_eq : (box27788_7_gram7_left.bind (run row27788Orientation.signs 3 0xba74a7848274)) = box27788_7_gram8_run0 := by decide +kernel

private theorem box27788_7_gram8_run : box27788_7_gram7_left.bind (run row27788Orientation.signs 3 0xba74a7848274) = box27788_7_gram8_run0 :=
  box27788_7_gram8_run0_eq

private def box27788_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_7_gram8_run0 0 0 3 4 (85818621624834) false).map Grid.toRows)
private def box27788_7_gram8_left : Option (Grid 12) := box27788_7_gram8_leftRows.map Grid.ofRows
private theorem box27788_7_gram8_left_eq : splitChild? row27788Orientation.signs box27788_7_gram8_run0 0 0 3 4 (85818621624834) false = box27788_7_gram8_left := by decide +kernel

private def box27788_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_7_gram8_run0 0 0 3 4 (85818621624834) true).map Grid.toRows)
private def box27788_7_gram8_right : Option (Grid 12) := box27788_7_gram8_rightRows.map Grid.ofRows
private theorem box27788_7_gram8_right_eq : splitChild? row27788Orientation.signs box27788_7_gram8_run0 0 0 3 4 (85818621624834) true = box27788_7_gram8_right := by decide +kernel

private def box27788_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_7_gram8_left.bind (run row27788Orientation.signs 24 0x40b9b072b420b294b0947094b072974240314390b2a992b7a2877094824390439742b28192402130b194b14340313240))).map Grid.toRows)
private def box27788_7_gram9_run0 : Option (Grid 12) := box27788_7_gram9_run0Rows.map Grid.ofRows
private theorem box27788_7_gram9_run0_eq : (box27788_7_gram8_left.bind (run row27788Orientation.signs 24 0x40b9b072b420b294b0947094b072974240314390b2a992b7a2877094824390439742b28192402130b194b14340313240)) = box27788_7_gram9_run0 := by decide +kernel

private theorem box27788_7_gram9_run : box27788_7_gram8_left.bind (run row27788Orientation.signs 24 0x40b9b072b420b294b0947094b072974240314390b2a992b7a2877094824390439742b28192402130b194b14340313240) = box27788_7_gram9_run0 :=
  box27788_7_gram9_run0_eq

def box27788_7_gram9 : Tree 12 := .close 24 0x40b9b072b420b294b0947094b072974240314390b2a992b7a2877094824390439742b28192402130b194b14340313240
private theorem box27788_7_gram9_checked : box27788_7_gram9.checkToFrom row27788Orientation.signs (fun _ => false) box27788_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box27788_7_gram9_run (by decide +kernel)

private def box27788_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_7_gram8_right.bind (run row27788Orientation.signs 21 0x40b9b072b420b2a992b7a287b0947094b0729742b281b07192402130b1947094b1739143734240313240))).map Grid.toRows)
private def box27788_7_gram10_run0 : Option (Grid 12) := box27788_7_gram10_run0Rows.map Grid.ofRows
private theorem box27788_7_gram10_run0_eq : (box27788_7_gram8_right.bind (run row27788Orientation.signs 21 0x40b9b072b420b2a992b7a287b0947094b0729742b281b07192402130b1947094b1739143734240313240)) = box27788_7_gram10_run0 := by decide +kernel

private theorem box27788_7_gram10_run : box27788_7_gram8_right.bind (run row27788Orientation.signs 21 0x40b9b072b420b2a992b7a287b0947094b0729742b281b07192402130b1947094b1739143734240313240) = box27788_7_gram10_run0 :=
  box27788_7_gram10_run0_eq

def box27788_7_gram10 : Tree 12 := .close 21 0x40b9b072b420b2a992b7a287b0947094b0729742b281b07192402130b1947094b1739143734240313240
private theorem box27788_7_gram10_checked : box27788_7_gram10.checkToFrom row27788Orientation.signs (fun _ => false) box27788_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box27788_7_gram10_run (by decide +kernel)

def box27788_7_gram8 : Tree 12 := .split 3 0xba74a7848274 3 4 (85818621624834) box27788_7_gram9 box27788_7_gram10
private theorem box27788_7_gram8_checked : box27788_7_gram8.checkToFrom row27788Orientation.signs (fun _ => false) box27788_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box27788_7_gram8_run box27788_7_gram8_left_eq box27788_7_gram8_right_eq box27788_7_gram9_checked box27788_7_gram10_checked

private def box27788_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_7_gram7_right.bind (run row27788Orientation.signs 15 0x4281824142902130321092bab2a992b784a7ba87a287a784b28421848274))).map Grid.toRows)
private def box27788_7_gram11_run0 : Option (Grid 12) := box27788_7_gram11_run0Rows.map Grid.ofRows
private theorem box27788_7_gram11_run0_eq : (box27788_7_gram7_right.bind (run row27788Orientation.signs 15 0x4281824142902130321092bab2a992b784a7ba87a287a784b28421848274)) = box27788_7_gram11_run0 := by decide +kernel

private theorem box27788_7_gram11_run : box27788_7_gram7_right.bind (run row27788Orientation.signs 15 0x4281824142902130321092bab2a992b784a7ba87a287a784b28421848274) = box27788_7_gram11_run0 :=
  box27788_7_gram11_run0_eq

def box27788_7_gram11 : Tree 12 := .close 15 0x4281824142902130321092bab2a992b784a7ba87a287a784b28421848274
private theorem box27788_7_gram11_checked : box27788_7_gram11.checkToFrom row27788Orientation.signs (fun _ => false) box27788_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box27788_7_gram11_run (by decide +kernel)

def box27788_7_gram7 : Tree 12 := .split 7 0x9742924092319230213091433240 4 8 (-66848916456314) box27788_7_gram8 box27788_7_gram11
private theorem box27788_7_gram7_checked : box27788_7_gram7.checkToFrom row27788Orientation.signs (fun _ => false) box27788_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box27788_7_gram7_run box27788_7_gram7_left_eq box27788_7_gram7_right_eq box27788_7_gram8_checked box27788_7_gram11_checked

private def box27788_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_7_gram6_right.bind (run row27788Orientation.signs 1 0xa394))).map Grid.toRows)
private def box27788_7_gram12_run0 : Option (Grid 12) := box27788_7_gram12_run0Rows.map Grid.ofRows
private theorem box27788_7_gram12_run0_eq : (box27788_7_gram6_right.bind (run row27788Orientation.signs 1 0xa394)) = box27788_7_gram12_run0 := by decide +kernel

private theorem box27788_7_gram12_run : box27788_7_gram6_right.bind (run row27788Orientation.signs 1 0xa394) = box27788_7_gram12_run0 :=
  box27788_7_gram12_run0_eq

private def box27788_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_7_gram12_run0 0 0 4 8 (-66848916456314) false).map Grid.toRows)
private def box27788_7_gram12_left : Option (Grid 12) := box27788_7_gram12_leftRows.map Grid.ofRows
private theorem box27788_7_gram12_left_eq : splitChild? row27788Orientation.signs box27788_7_gram12_run0 0 0 4 8 (-66848916456314) false = box27788_7_gram12_left := by decide +kernel

private def box27788_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_7_gram12_run0 0 0 4 8 (-66848916456314) true).map Grid.toRows)
private def box27788_7_gram12_right : Option (Grid 12) := box27788_7_gram12_rightRows.map Grid.ofRows
private theorem box27788_7_gram12_right_eq : splitChild? row27788Orientation.signs box27788_7_gram12_run0 0 0 4 8 (-66848916456314) true = box27788_7_gram12_right := by decide +kernel

private def box27788_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_7_gram12_left.bind (run row27788Orientation.signs 5 0xb08380434031b3944381))).map Grid.toRows)
private def box27788_7_gram13_run0 : Option (Grid 12) := box27788_7_gram13_run0Rows.map Grid.ofRows
private theorem box27788_7_gram13_run0_eq : (box27788_7_gram12_left.bind (run row27788Orientation.signs 5 0xb08380434031b3944381)) = box27788_7_gram13_run0 := by decide +kernel

private theorem box27788_7_gram13_run : box27788_7_gram12_left.bind (run row27788Orientation.signs 5 0xb08380434031b3944381) = box27788_7_gram13_run0 :=
  box27788_7_gram13_run0_eq

private def box27788_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_7_gram13_run0 0 0 3 4 (150303106243682) false).map Grid.toRows)
private def box27788_7_gram13_left : Option (Grid 12) := box27788_7_gram13_leftRows.map Grid.ofRows
private theorem box27788_7_gram13_left_eq : splitChild? row27788Orientation.signs box27788_7_gram13_run0 0 0 3 4 (150303106243682) false = box27788_7_gram13_left := by decide +kernel

private def box27788_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_7_gram13_run0 0 0 3 4 (150303106243682) true).map Grid.toRows)
private def box27788_7_gram13_right : Option (Grid 12) := box27788_7_gram13_rightRows.map Grid.ofRows
private theorem box27788_7_gram13_right_eq : splitChild? row27788Orientation.signs box27788_7_gram13_run0 0 0 3 4 (150303106243682) true = box27788_7_gram13_right := by decide +kernel

private def box27788_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_7_gram13_left.bind (run row27788Orientation.signs 13 0xb07270427032b281423132402130b194b0949143904340313240))).map Grid.toRows)
private def box27788_7_gram14_run0 : Option (Grid 12) := box27788_7_gram14_run0Rows.map Grid.ofRows
private theorem box27788_7_gram14_run0_eq : (box27788_7_gram13_left.bind (run row27788Orientation.signs 13 0xb07270427032b281423132402130b194b0949143904340313240)) = box27788_7_gram14_run0 := by decide +kernel

private theorem box27788_7_gram14_run : box27788_7_gram13_left.bind (run row27788Orientation.signs 13 0xb07270427032b281423132402130b194b0949143904340313240) = box27788_7_gram14_run0 :=
  box27788_7_gram14_run0_eq

def box27788_7_gram14 : Tree 12 := .close 13 0xb07270427032b281423132402130b194b0949143904340313240
private theorem box27788_7_gram14_checked : box27788_7_gram14.checkToFrom row27788Orientation.signs (fun _ => false) box27788_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box27788_7_gram14_run (by decide +kernel)

private def box27788_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_7_gram13_right.bind (run row27788Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27788_7_gram15_run0 : Option (Grid 12) := box27788_7_gram15_run0Rows.map Grid.ofRows
private theorem box27788_7_gram15_run0_eq : (box27788_7_gram13_right.bind (run row27788Orientation.signs 1 0x8043)) = box27788_7_gram15_run0 := by decide +kernel

private theorem box27788_7_gram15_run : box27788_7_gram13_right.bind (run row27788Orientation.signs 1 0x8043) = box27788_7_gram15_run0 :=
  box27788_7_gram15_run0_eq

def box27788_7_gram15 : Tree 12 := .close 1 0x8043
private theorem box27788_7_gram15_checked : box27788_7_gram15.checkToFrom row27788Orientation.signs (fun _ => false) box27788_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box27788_7_gram15_run (by decide +kernel)

def box27788_7_gram13 : Tree 12 := .split 5 0xb08380434031b3944381 3 4 (150303106243682) box27788_7_gram14 box27788_7_gram15
private theorem box27788_7_gram13_checked : box27788_7_gram13.checkToFrom row27788Orientation.signs (fun _ => false) box27788_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box27788_7_gram13_run box27788_7_gram13_left_eq box27788_7_gram13_right_eq box27788_7_gram14_checked box27788_7_gram15_checked

private def box27788_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_7_gram12_right.bind (run row27788Orientation.signs 15 0xb493b3727342324142312130321043b9b3a9ba87b487a784b28421848274))).map Grid.toRows)
private def box27788_7_gram16_run0 : Option (Grid 12) := box27788_7_gram16_run0Rows.map Grid.ofRows
private theorem box27788_7_gram16_run0_eq : (box27788_7_gram12_right.bind (run row27788Orientation.signs 15 0xb493b3727342324142312130321043b9b3a9ba87b487a784b28421848274)) = box27788_7_gram16_run0 := by decide +kernel

private theorem box27788_7_gram16_run : box27788_7_gram12_right.bind (run row27788Orientation.signs 15 0xb493b3727342324142312130321043b9b3a9ba87b487a784b28421848274) = box27788_7_gram16_run0 :=
  box27788_7_gram16_run0_eq

def box27788_7_gram16 : Tree 12 := .close 15 0xb493b3727342324142312130321043b9b3a9ba87b487a784b28421848274
private theorem box27788_7_gram16_checked : box27788_7_gram16.checkToFrom row27788Orientation.signs (fun _ => false) box27788_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box27788_7_gram16_run (by decide +kernel)

def box27788_7_gram12 : Tree 12 := .split 1 0xa394 4 8 (-66848916456314) box27788_7_gram13 box27788_7_gram16
private theorem box27788_7_gram12_checked : box27788_7_gram12.checkToFrom row27788Orientation.signs (fun _ => false) box27788_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box27788_7_gram12_run box27788_7_gram12_left_eq box27788_7_gram12_right_eq box27788_7_gram13_checked box27788_7_gram16_checked

def box27788_7_gram6 : Tree 12 := .split 3 0xba74b487a784 3 4 (125622403647249) box27788_7_gram7 box27788_7_gram12
private theorem box27788_7_gram6_checked : box27788_7_gram6.checkToFrom row27788Orientation.signs (fun _ => false) box27788_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27788_7_gram6_run box27788_7_gram6_left_eq box27788_7_gram6_right_eq box27788_7_gram7_checked box27788_7_gram12_checked

def box27788_7_gram0 : Tree 12 := .split 4 0x2130321043902130 4 8 (-108161617548616) box27788_7_gram1 box27788_7_gram6
private theorem box27788_7_gram0_checked : box27788_7_gram0.checkToFrom row27788Orientation.signs (fun _ => false) box27788_7_start = true :=
  Tree.checkToFrom_split_eq box27788_7_gram0_run box27788_7_gram0_left_eq box27788_7_gram0_right_eq box27788_7_gram1_checked box27788_7_gram6_checked

def box27788_7 : CoherenceTree 12 := .box box27788_7_gram0

theorem box27788_7_checked : box27788_7.withAngles row27788Pattern row27788Orientation.signs row27788Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27788Pattern) (s := row27788Orientation.signs) (cuts := row27788Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27788_7_gram0)
    box27788_7_start_eq box27788_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
