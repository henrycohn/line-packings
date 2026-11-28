module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1042_left.bind (run row27686Orientation.signs 4 0x9830807387a175a1))).map Grid.toRows)
private def box27686_22_gram1043_run0 : Option (Grid 12) := box27686_22_gram1043_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1043_run0_eq : (box27686_22_gram1042_left.bind (run row27686Orientation.signs 4 0x9830807387a175a1)) = box27686_22_gram1043_run0 := by decide +kernel

private theorem box27686_22_gram1043_run : box27686_22_gram1042_left.bind (run row27686Orientation.signs 4 0x9830807387a175a1) = box27686_22_gram1043_run0 :=
  box27686_22_gram1043_run0_eq

private def box27686_22_gram1043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1043_run0 0 0 3 7 (77677080496701) false).map Grid.toRows)
private def box27686_22_gram1043_left : Option (Grid 12) := box27686_22_gram1043_leftRows.map Grid.ofRows
private theorem box27686_22_gram1043_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1043_run0 0 0 3 7 (77677080496701) false = box27686_22_gram1043_left := by decide +kernel

private def box27686_22_gram1043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1043_run0 0 0 3 7 (77677080496701) true).map Grid.toRows)
private def box27686_22_gram1043_right : Option (Grid 12) := box27686_22_gram1043_rightRows.map Grid.ofRows
private theorem box27686_22_gram1043_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1043_run0 0 0 3 7 (77677080496701) true = box27686_22_gram1043_right := by decide +kernel

private def box27686_22_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1043_left.bind (run row27686Orientation.signs 9 0x978376536372327098309274978380737031))).map Grid.toRows)
private def box27686_22_gram1044_run0 : Option (Grid 12) := box27686_22_gram1044_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1044_run0_eq : (box27686_22_gram1043_left.bind (run row27686Orientation.signs 9 0x978376536372327098309274978380737031)) = box27686_22_gram1044_run0 := by decide +kernel

private theorem box27686_22_gram1044_run : box27686_22_gram1043_left.bind (run row27686Orientation.signs 9 0x978376536372327098309274978380737031) = box27686_22_gram1044_run0 :=
  box27686_22_gram1044_run0_eq

private def box27686_22_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1044_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram1044_left : Option (Grid 12) := box27686_22_gram1044_leftRows.map Grid.ofRows
private theorem box27686_22_gram1044_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1044_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram1044_left := by decide +kernel

private def box27686_22_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1044_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram1044_right : Option (Grid 12) := box27686_22_gram1044_rightRows.map Grid.ofRows
private theorem box27686_22_gram1044_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1044_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram1044_right := by decide +kernel

private def box27686_22_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1044_left.bind (run row27686Orientation.signs 14 0x87a18791974171949174819397839183817387a19810917491738173))).map Grid.toRows)
private def box27686_22_gram1045_run0 : Option (Grid 12) := box27686_22_gram1045_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1045_run0_eq : (box27686_22_gram1044_left.bind (run row27686Orientation.signs 14 0x87a18791974171949174819397839183817387a19810917491738173)) = box27686_22_gram1045_run0 := by decide +kernel

private theorem box27686_22_gram1045_run : box27686_22_gram1044_left.bind (run row27686Orientation.signs 14 0x87a18791974171949174819397839183817387a19810917491738173) = box27686_22_gram1045_run0 :=
  box27686_22_gram1045_run0_eq

def box27686_22_gram1045 : Tree 12 := .close 14 0x87a18791974171949174819397839183817387a19810917491738173
private theorem box27686_22_gram1045_checked : box27686_22_gram1045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1044_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1045_run (by decide +kernel)

private def box27686_22_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1044_right.bind (run row27686Orientation.signs 14 0x817321737653849032706320b3a860728471a3715371407175417031))).map Grid.toRows)
private def box27686_22_gram1046_run0 : Option (Grid 12) := box27686_22_gram1046_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1046_run0_eq : (box27686_22_gram1044_right.bind (run row27686Orientation.signs 14 0x817321737653849032706320b3a860728471a3715371407175417031)) = box27686_22_gram1046_run0 := by decide +kernel

private theorem box27686_22_gram1046_run : box27686_22_gram1044_right.bind (run row27686Orientation.signs 14 0x817321737653849032706320b3a860728471a3715371407175417031) = box27686_22_gram1046_run0 :=
  box27686_22_gram1046_run0_eq

private def box27686_22_gram1046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1046_run0 0 0 1 10 (36904747009044) false).map Grid.toRows)
private def box27686_22_gram1046_left : Option (Grid 12) := box27686_22_gram1046_leftRows.map Grid.ofRows
private theorem box27686_22_gram1046_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1046_run0 0 0 1 10 (36904747009044) false = box27686_22_gram1046_left := by decide +kernel

private def box27686_22_gram1046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1046_run0 0 0 1 10 (36904747009044) true).map Grid.toRows)
private def box27686_22_gram1046_right : Option (Grid 12) := box27686_22_gram1046_rightRows.map Grid.ofRows
private theorem box27686_22_gram1046_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1046_run0 0 0 1 10 (36904747009044) true = box27686_22_gram1046_right := by decide +kernel

private def box27686_22_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1046_left.bind (run row27686Orientation.signs 32 0x82b992b8b29898b682b6b28582739653b253925395a198408640321096b863876087b58664a59574917497839183867385735273817321738073a653763287a184a140815371a4518541754184909180637098403210638760876375a98386738173217380737653637287a175a184a154a1a471a3716371a4513210))).map Grid.toRows)
private def box27686_22_gram1047_run0 : Option (Grid 12) := box27686_22_gram1047_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1047_run0_eq : (box27686_22_gram1046_left.bind (run row27686Orientation.signs 32 0x82b992b8b29898b682b6b28582739653b253925395a198408640321096b863876087b58664a59574917497839183867385735273817321738073a653763287a184a140815371a4518541754184909180637098403210638760876375a98386738173217380737653637287a175a184a154a1a471a3716371a4513210)) = box27686_22_gram1047_run0 := by decide +kernel

private def box27686_22_gram1047_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1047_run0.bind (run row27686Orientation.signs 30 0x82b992b8b29898b682b6b28582739653b253925395a198408640321096b863876087b58664a59574917497839183867385735273817321738073a653))).map Grid.toRows)
private def box27686_22_gram1047_run32 : Option (Grid 12) := box27686_22_gram1047_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1047_run32_eq : (box27686_22_gram1047_run0.bind (run row27686Orientation.signs 30 0x82b992b8b29898b682b6b28582739653b253925395a198408640321096b863876087b58664a59574917497839183867385735273817321738073a653)) = box27686_22_gram1047_run32 := by decide +kernel

private theorem box27686_22_gram1047_run : box27686_22_gram1046_left.bind (run row27686Orientation.signs 62 0x82b992b8b29898b682b6b28582739653b253925395a198408640321096b863876087b58664a59574917497839183867385735273817321738073a653763287a184a140815371a4518541754184909180637098403210638760876375a98386738173217380737653637287a175a184a154a1a471a3716371a4513210) = box27686_22_gram1047_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x82b992b8b29898b682b6b28582739653b253925395a198408640321096b863876087b58664a59574917497839183867385735273817321738073a653763287a184a140815371a4518541754184909180637098403210638760876375a98386738173217380737653637287a175a184a154a1a471a3716371a4513210 box27686_22_gram1047_run0_eq (box27686_22_gram1047_run32_eq)

def box27686_22_gram1047 : Tree 12 := .close 62 0x82b992b8b29898b682b6b28582739653b253925395a198408640321096b863876087b58664a59574917497839183867385735273817321738073a653763287a184a140815371a4518541754184909180637098403210638760876375a98386738173217380737653637287a175a184a154a1a471a3716371a4513210
private theorem box27686_22_gram1047_checked : box27686_22_gram1047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1046_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1047_run (by decide +kernel)

private def box27686_22_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1046_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b2855263638782b6b2537632b5868640321064876387608764a585738273527321738073a6536372763287a185a14081849063709840321063a8a685857381732173a653765385a140818571547153718490637086403210608764a521738073a6537653637287a175a184a154a1a471a3713210))).map Grid.toRows)
private def box27686_22_gram1048_run0 : Option (Grid 12) := box27686_22_gram1048_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1048_run0_eq : (box27686_22_gram1046_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b2855263638782b6b2537632b5868640321064876387608764a585738273527321738073a6536372763287a185a14081849063709840321063a8a685857381732173a653765385a140818571547153718490637086403210608764a521738073a6537653637287a175a184a154a1a471a3713210)) = box27686_22_gram1048_run0 := by decide +kernel

private def box27686_22_gram1048_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1048_run0.bind (run row27686Orientation.signs 30 0x31203287218782b6b2855263638782b6b2537632b5868640321064876387608764a585738273527321738073a6536372763287a185a1408184906370))).map Grid.toRows)
private def box27686_22_gram1048_run32 : Option (Grid 12) := box27686_22_gram1048_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1048_run32_eq : (box27686_22_gram1048_run0.bind (run row27686Orientation.signs 30 0x31203287218782b6b2855263638782b6b2537632b5868640321064876387608764a585738273527321738073a6536372763287a185a1408184906370)) = box27686_22_gram1048_run32 := by decide +kernel

private theorem box27686_22_gram1048_run : box27686_22_gram1046_right.bind (run row27686Orientation.signs 62 0x31203287218782b6b2855263638782b6b2537632b5868640321064876387608764a585738273527321738073a6536372763287a185a14081849063709840321063a8a685857381732173a653765385a140818571547153718490637086403210608764a521738073a6537653637287a175a184a154a1a471a3713210) = box27686_22_gram1048_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x31203287218782b6b2855263638782b6b2537632b5868640321064876387608764a585738273527321738073a6536372763287a185a14081849063709840321063a8a685857381732173a653765385a140818571547153718490637086403210608764a521738073a6537653637287a175a184a154a1a471a3713210 box27686_22_gram1048_run0_eq (box27686_22_gram1048_run32_eq)

def box27686_22_gram1048 : Tree 12 := .close 62 0x31203287218782b6b2855263638782b6b2537632b5868640321064876387608764a585738273527321738073a6536372763287a185a14081849063709840321063a8a685857381732173a653765385a140818571547153718490637086403210608764a521738073a6537653637287a175a184a154a1a471a3713210
private theorem box27686_22_gram1048_checked : box27686_22_gram1048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1046_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1048_run (by decide +kernel)

def box27686_22_gram1046 : Tree 12 := .split 14 0x817321737653849032706320b3a860728471a3715371407175417031 1 10 (36904747009044) box27686_22_gram1047 box27686_22_gram1048
private theorem box27686_22_gram1046_checked : box27686_22_gram1046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1044_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1046_run box27686_22_gram1046_left_eq box27686_22_gram1046_right_eq box27686_22_gram1047_checked box27686_22_gram1048_checked

def box27686_22_gram1044 : Tree 12 := .split 9 0x978376536372327098309274978380737031 1 7 (-36904747009045) box27686_22_gram1045 box27686_22_gram1046
private theorem box27686_22_gram1044_checked : box27686_22_gram1044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1043_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1044_run box27686_22_gram1044_left_eq box27686_22_gram1044_right_eq box27686_22_gram1045_checked box27686_22_gram1046_checked

private def box27686_22_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1043_right.bind (run row27686Orientation.signs 9 0x817363729783765363723270983080737031))).map Grid.toRows)
private def box27686_22_gram1049_run0 : Option (Grid 12) := box27686_22_gram1049_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1049_run0_eq : (box27686_22_gram1043_right.bind (run row27686Orientation.signs 9 0x817363729783765363723270983080737031)) = box27686_22_gram1049_run0 := by decide +kernel

private theorem box27686_22_gram1049_run : box27686_22_gram1043_right.bind (run row27686Orientation.signs 9 0x817363729783765363723270983080737031) = box27686_22_gram1049_run0 :=
  box27686_22_gram1049_run0_eq

private def box27686_22_gram1049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1049_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram1049_left : Option (Grid 12) := box27686_22_gram1049_leftRows.map Grid.ofRows
private theorem box27686_22_gram1049_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1049_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram1049_left := by decide +kernel

private def box27686_22_gram1049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1049_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram1049_right : Option (Grid 12) := box27686_22_gram1049_rightRows.map Grid.ofRows
private theorem box27686_22_gram1049_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1049_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram1049_right := by decide +kernel

private def box27686_22_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1049_left.bind (run row27686Orientation.signs 16 0x9871974181977194917497839183817387a197419831917491839173817387a1))).map Grid.toRows)
private def box27686_22_gram1050_run0 : Option (Grid 12) := box27686_22_gram1050_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1050_run0_eq : (box27686_22_gram1049_left.bind (run row27686Orientation.signs 16 0x9871974181977194917497839183817387a197419831917491839173817387a1)) = box27686_22_gram1050_run0 := by decide +kernel

private theorem box27686_22_gram1050_run : box27686_22_gram1049_left.bind (run row27686Orientation.signs 16 0x9871974181977194917497839183817387a197419831917491839173817387a1) = box27686_22_gram1050_run0 :=
  box27686_22_gram1050_run0_eq

def box27686_22_gram1050 : Tree 12 := .close 16 0x9871974181977194917497839183817387a197419831917491839173817387a1
private theorem box27686_22_gram1050_checked : box27686_22_gram1050.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1049_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1050_run (by decide +kernel)

private def box27686_22_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1049_right.bind (run row27686Orientation.signs 14 0x7653849063703270b3a8847376536072a37153714371407175417031))).map Grid.toRows)
private def box27686_22_gram1051_run0 : Option (Grid 12) := box27686_22_gram1051_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1051_run0_eq : (box27686_22_gram1049_right.bind (run row27686Orientation.signs 14 0x7653849063703270b3a8847376536072a37153714371407175417031)) = box27686_22_gram1051_run0 := by decide +kernel

private theorem box27686_22_gram1051_run : box27686_22_gram1049_right.bind (run row27686Orientation.signs 14 0x7653849063703270b3a8847376536072a37153714371407175417031) = box27686_22_gram1051_run0 :=
  box27686_22_gram1051_run0_eq

private def box27686_22_gram1051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1051_run0 0 0 1 10 (36904747009044) false).map Grid.toRows)
private def box27686_22_gram1051_left : Option (Grid 12) := box27686_22_gram1051_leftRows.map Grid.ofRows
private theorem box27686_22_gram1051_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1051_run0 0 0 1 10 (36904747009044) false = box27686_22_gram1051_left := by decide +kernel

private def box27686_22_gram1051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1051_run0 0 0 1 10 (36904747009044) true).map Grid.toRows)
private def box27686_22_gram1051_right : Option (Grid 12) := box27686_22_gram1051_rightRows.map Grid.ofRows
private theorem box27686_22_gram1051_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1051_run0 0 0 1 10 (36904747009044) true = box27686_22_gram1051_right := by decide +kernel

private def box27686_22_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1051_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b2858573b25387a185418490b58685738273527384a1408153718541754184908640b3a8608764a581738073a653765387a175a184a154a1a471a371a4516370))).map Grid.toRows)
private def box27686_22_gram1052_run0 : Option (Grid 12) := box27686_22_gram1052_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1052_run0_eq : (box27686_22_gram1051_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b2858573b25387a185418490b58685738273527384a1408153718541754184908640b3a8608764a581738073a653765387a175a184a154a1a471a371a4516370)) = box27686_22_gram1052_run0 := by decide +kernel

private def box27686_22_gram1052_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1052_run0.bind (run row27686Orientation.signs 4 0x31203287218782b6))).map Grid.toRows)
private def box27686_22_gram1052_run32 : Option (Grid 12) := box27686_22_gram1052_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1052_run32_eq : (box27686_22_gram1052_run0.bind (run row27686Orientation.signs 4 0x31203287218782b6)) = box27686_22_gram1052_run32 := by decide +kernel

private theorem box27686_22_gram1052_run : box27686_22_gram1051_left.bind (run row27686Orientation.signs 36 0x31203287218782b6b2858573b25387a185418490b58685738273527384a1408153718541754184908640b3a8608764a581738073a653765387a175a184a154a1a471a371a4516370) = box27686_22_gram1052_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x31203287218782b6b2858573b25387a185418490b58685738273527384a1408153718541754184908640b3a8608764a581738073a653765387a175a184a154a1a471a371a4516370 box27686_22_gram1052_run0_eq (box27686_22_gram1052_run32_eq)

def box27686_22_gram1052 : Tree 12 := .close 36 0x31203287218782b6b2858573b25387a185418490b58685738273527384a1408153718541754184908640b3a8608764a581738073a653765387a175a184a154a1a471a371a4516370
private theorem box27686_22_gram1052_checked : box27686_22_gram1052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1051_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1052_run (by decide +kernel)

private def box27686_22_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1051_right.bind (run row27686Orientation.signs 32 0x312032a8218782b6b285a27182718640213032872187608782b6b2856453763286406387608782b66453b2537632864063876087b586763240818490649043909840864096b864876387608764a5a653763284a184906370984063876087763287a163a8a6534081a67163708640608764a5857382735273817361738073a653765387a185a184a140818571547153718490637098406087617581738073765387a175a184a1a471a3716370))).map Grid.toRows)
private def box27686_22_gram1053_run0 : Option (Grid 12) := box27686_22_gram1053_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1053_run0_eq : (box27686_22_gram1051_right.bind (run row27686Orientation.signs 32 0x312032a8218782b6b285a27182718640213032872187608782b6b2856453763286406387608782b66453b2537632864063876087b586763240818490649043909840864096b864876387608764a5a653763284a184906370984063876087763287a163a8a6534081a67163708640608764a5857382735273817361738073a653765387a185a184a140818571547153718490637098406087617581738073765387a175a184a1a471a3716370)) = box27686_22_gram1053_run0 := by decide +kernel

private def box27686_22_gram1053_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1053_run0.bind (run row27686Orientation.signs 32 0x312032a8218782b6b285a27182718640213032872187608782b6b2856453763286406387608782b66453b2537632864063876087b586763240818490649043909840864096b864876387608764a5a653763284a184906370984063876087763287a163a8a6534081a6716370))).map Grid.toRows)
private def box27686_22_gram1053_run32 : Option (Grid 12) := box27686_22_gram1053_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1053_run32_eq : (box27686_22_gram1053_run0.bind (run row27686Orientation.signs 32 0x312032a8218782b6b285a27182718640213032872187608782b6b2856453763286406387608782b66453b2537632864063876087b586763240818490649043909840864096b864876387608764a5a653763284a184906370984063876087763287a163a8a6534081a6716370)) = box27686_22_gram1053_run32 := by decide +kernel

private def box27686_22_gram1053_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1053_run32.bind (run row27686Orientation.signs 22 0x312032a8218782b6b285a27182718640213032872187608782b6b2856453763286406387608782b66453b253))).map Grid.toRows)
private def box27686_22_gram1053_run64 : Option (Grid 12) := box27686_22_gram1053_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1053_run64_eq : (box27686_22_gram1053_run32.bind (run row27686Orientation.signs 22 0x312032a8218782b6b285a27182718640213032872187608782b6b2856453763286406387608782b66453b253)) = box27686_22_gram1053_run64 := by decide +kernel

private theorem box27686_22_gram1053_run : box27686_22_gram1051_right.bind (run row27686Orientation.signs 86 0x312032a8218782b6b285a27182718640213032872187608782b6b2856453763286406387608782b66453b2537632864063876087b586763240818490649043909840864096b864876387608764a5a653763284a184906370984063876087763287a163a8a6534081a67163708640608764a5857382735273817361738073a653765387a185a184a140818571547153718490637098406087617581738073765387a175a184a1a471a3716370) = box27686_22_gram1053_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x312032a8218782b6b285a27182718640213032872187608782b6b2856453763286406387608782b66453b2537632864063876087b586763240818490649043909840864096b864876387608764a5a653763284a184906370984063876087763287a163a8a6534081a67163708640608764a5857382735273817361738073a653765387a185a184a140818571547153718490637098406087617581738073765387a175a184a1a471a3716370 box27686_22_gram1053_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x312032a8218782b6b285a27182718640213032872187608782b6b2856453763286406387608782b66453b2537632864063876087b586763240818490649043909840864096b864876387608764a5a653763284a184906370984063876087763287a163a8a6534081a6716370 box27686_22_gram1053_run32_eq (box27686_22_gram1053_run64_eq))

def box27686_22_gram1053 : Tree 12 := .close 86 0x312032a8218782b6b285a27182718640213032872187608782b6b2856453763286406387608782b66453b2537632864063876087b586763240818490649043909840864096b864876387608764a5a653763284a184906370984063876087763287a163a8a6534081a67163708640608764a5857382735273817361738073a653765387a185a184a140818571547153718490637098406087617581738073765387a175a184a1a471a3716370
private theorem box27686_22_gram1053_checked : box27686_22_gram1053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1051_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1053_run (by decide +kernel)

def box27686_22_gram1051 : Tree 12 := .split 14 0x7653849063703270b3a8847376536072a37153714371407175417031 1 10 (36904747009044) box27686_22_gram1052 box27686_22_gram1053
private theorem box27686_22_gram1051_checked : box27686_22_gram1051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1049_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1051_run box27686_22_gram1051_left_eq box27686_22_gram1051_right_eq box27686_22_gram1052_checked box27686_22_gram1053_checked

def box27686_22_gram1049 : Tree 12 := .split 9 0x817363729783765363723270983080737031 1 7 (-36904747009045) box27686_22_gram1050 box27686_22_gram1051
private theorem box27686_22_gram1049_checked : box27686_22_gram1049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1043_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1049_run box27686_22_gram1049_left_eq box27686_22_gram1049_right_eq box27686_22_gram1050_checked box27686_22_gram1051_checked

def box27686_22_gram1043 : Tree 12 := .split 4 0x9830807387a175a1 3 7 (77677080496701) box27686_22_gram1044 box27686_22_gram1049
theorem box27686_22_gram1043_checked : box27686_22_gram1043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1042_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1043_run box27686_22_gram1043_left_eq box27686_22_gram1043_right_eq box27686_22_gram1044_checked box27686_22_gram1049_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
