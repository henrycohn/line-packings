module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1110_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_23_gram1111_run0 : Option (Grid 12) := box27686_23_gram1111_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1111_run0_eq : (box27686_23_gram1110_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_23_gram1111_run0 := by decide +kernel

private theorem box27686_23_gram1111_run : box27686_23_gram1110_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_23_gram1111_run0 :=
  box27686_23_gram1111_run0_eq

private def box27686_23_gram1111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1111_run0 0 0 3 7 (78023174260863) false).map Grid.toRows)
private def box27686_23_gram1111_left : Option (Grid 12) := box27686_23_gram1111_leftRows.map Grid.ofRows
private theorem box27686_23_gram1111_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1111_run0 0 0 3 7 (78023174260863) false = box27686_23_gram1111_left := by decide +kernel

private def box27686_23_gram1111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1111_run0 0 0 3 7 (78023174260863) true).map Grid.toRows)
private def box27686_23_gram1111_right : Option (Grid 12) := box27686_23_gram1111_rightRows.map Grid.ofRows
private theorem box27686_23_gram1111_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1111_run0 0 0 3 7 (78023174260863) true = box27686_23_gram1111_right := by decide +kernel

private def box27686_23_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1111_left.bind (run row27686Orientation.signs 6 0x97839830807387a176537031))).map Grid.toRows)
private def box27686_23_gram1112_run0 : Option (Grid 12) := box27686_23_gram1112_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1112_run0_eq : (box27686_23_gram1111_left.bind (run row27686Orientation.signs 6 0x97839830807387a176537031)) = box27686_23_gram1112_run0 := by decide +kernel

private theorem box27686_23_gram1112_run : box27686_23_gram1111_left.bind (run row27686Orientation.signs 6 0x97839830807387a176537031) = box27686_23_gram1112_run0 :=
  box27686_23_gram1112_run0_eq

private def box27686_23_gram1112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1112_run0 0 0 1 7 (-37428029159915) false).map Grid.toRows)
private def box27686_23_gram1112_left : Option (Grid 12) := box27686_23_gram1112_leftRows.map Grid.ofRows
private theorem box27686_23_gram1112_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1112_run0 0 0 1 7 (-37428029159915) false = box27686_23_gram1112_left := by decide +kernel

private def box27686_23_gram1112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1112_run0 0 0 1 7 (-37428029159915) true).map Grid.toRows)
private def box27686_23_gram1112_right : Option (Grid 12) := box27686_23_gram1112_rightRows.map Grid.ofRows
private theorem box27686_23_gram1112_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1112_run0 0 0 1 7 (-37428029159915) true = box27686_23_gram1112_right := by decide +kernel

private def box27686_23_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1112_left.bind (run row27686Orientation.signs 14 0x87a18791974171949174819397839183817387a19871917491738173))).map Grid.toRows)
private def box27686_23_gram1113_run0 : Option (Grid 12) := box27686_23_gram1113_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1113_run0_eq : (box27686_23_gram1112_left.bind (run row27686Orientation.signs 14 0x87a18791974171949174819397839183817387a19871917491738173)) = box27686_23_gram1113_run0 := by decide +kernel

private theorem box27686_23_gram1113_run : box27686_23_gram1112_left.bind (run row27686Orientation.signs 14 0x87a18791974171949174819397839183817387a19871917491738173) = box27686_23_gram1113_run0 :=
  box27686_23_gram1113_run0_eq

def box27686_23_gram1113 : Tree 12 := .close 14 0x87a18791974171949174819397839183817387a19871917491738173
private theorem box27686_23_gram1113_checked : box27686_23_gram1113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1112_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1113_run (by decide +kernel)

private def box27686_23_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1112_right.bind (run row27686Orientation.signs 14 0x8473817321737653637287a184903270607263714371407175417031))).map Grid.toRows)
private def box27686_23_gram1114_run0 : Option (Grid 12) := box27686_23_gram1114_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1114_run0_eq : (box27686_23_gram1112_right.bind (run row27686Orientation.signs 14 0x8473817321737653637287a184903270607263714371407175417031)) = box27686_23_gram1114_run0 := by decide +kernel

private theorem box27686_23_gram1114_run : box27686_23_gram1112_right.bind (run row27686Orientation.signs 14 0x8473817321737653637287a184903270607263714371407175417031) = box27686_23_gram1114_run0 :=
  box27686_23_gram1114_run0_eq

private def box27686_23_gram1114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1114_run0 0 0 1 10 (37428029159914) false).map Grid.toRows)
private def box27686_23_gram1114_left : Option (Grid 12) := box27686_23_gram1114_leftRows.map Grid.ofRows
private theorem box27686_23_gram1114_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1114_run0 0 0 1 10 (37428029159914) false = box27686_23_gram1114_left := by decide +kernel

private def box27686_23_gram1114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1114_run0 0 0 1 10 (37428029159914) true).map Grid.toRows)
private def box27686_23_gram1114_right : Option (Grid 12) := box27686_23_gram1114_rightRows.map Grid.ofRows
private theorem box27686_23_gram1114_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1114_run0 0 0 1 10 (37428029159914) true = box27686_23_gram1114_right := by decide +kernel

private def box27686_23_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1114_left.bind (run row27686Orientation.signs 28 0x31203287218782b6b285b253b58686738573827352737632537185416370b3a863876087637586737653637287a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_23_gram1115_run0 : Option (Grid 12) := box27686_23_gram1115_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1115_run0_eq : (box27686_23_gram1114_left.bind (run row27686Orientation.signs 28 0x31203287218782b6b285b253b58686738573827352737632537185416370b3a863876087637586737653637287a175a184a154a1a471a371)) = box27686_23_gram1115_run0 := by decide +kernel

private theorem box27686_23_gram1115_run : box27686_23_gram1114_left.bind (run row27686Orientation.signs 28 0x31203287218782b6b285b253b58686738573827352737632537185416370b3a863876087637586737653637287a175a184a154a1a471a371) = box27686_23_gram1115_run0 :=
  box27686_23_gram1115_run0_eq

def box27686_23_gram1115 : Tree 12 := .close 28 0x31203287218782b6b285b253b58686738573827352737632537185416370b3a863876087637586737653637287a175a184a154a1a471a371
private theorem box27686_23_gram1115_checked : box27686_23_gram1115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1114_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1115_run (by decide +kernel)

private def box27686_23_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1114_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b2855263864064876387608782b6b276b785645376324081849098406387b5868673763240816387763287a184a184906370638760877632408163709840321063a86087a685857382735273817321738073a653765387a185a18571547153718640321043a7608764a5b783817321738073a6537653637287a175a184a154a1a471a3713210))).map Grid.toRows)
private def box27686_23_gram1116_run0 : Option (Grid 12) := box27686_23_gram1116_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1116_run0_eq : (box27686_23_gram1114_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b2855263864064876387608782b6b276b785645376324081849098406387b5868673763240816387763287a184a184906370638760877632408163709840321063a86087a685857382735273817321738073a653765387a185a18571547153718640321043a7608764a5b783817321738073a6537653637287a175a184a154a1a471a3713210)) = box27686_23_gram1116_run0 := by decide +kernel

private def box27686_23_gram1116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1116_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b2855263864064876387608782b6b276b785645376324081849098406387b5868673763240816387763287a184a184906370638760877632408163709840321063a86087a685))).map Grid.toRows)
private def box27686_23_gram1116_run32 : Option (Grid 12) := box27686_23_gram1116_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1116_run32_eq : (box27686_23_gram1116_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b2855263864064876387608782b6b276b785645376324081849098406387b5868673763240816387763287a184a184906370638760877632408163709840321063a86087a685)) = box27686_23_gram1116_run32 := by decide +kernel

private def box27686_23_gram1116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1116_run32.bind (run row27686Orientation.signs 7 0x31203287218782b6b28552638640))).map Grid.toRows)
private def box27686_23_gram1116_run64 : Option (Grid 12) := box27686_23_gram1116_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1116_run64_eq : (box27686_23_gram1116_run32.bind (run row27686Orientation.signs 7 0x31203287218782b6b28552638640)) = box27686_23_gram1116_run64 := by decide +kernel

private theorem box27686_23_gram1116_run : box27686_23_gram1114_right.bind (run row27686Orientation.signs 71 0x31203287218782b6b2855263864064876387608782b6b276b785645376324081849098406387b5868673763240816387763287a184a184906370638760877632408163709840321063a86087a685857382735273817321738073a653765387a185a18571547153718640321043a7608764a5b783817321738073a6537653637287a175a184a154a1a471a3713210) = box27686_23_gram1116_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x31203287218782b6b2855263864064876387608782b6b276b785645376324081849098406387b5868673763240816387763287a184a184906370638760877632408163709840321063a86087a685857382735273817321738073a653765387a185a18571547153718640321043a7608764a5b783817321738073a6537653637287a175a184a154a1a471a3713210 box27686_23_gram1116_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x31203287218782b6b2855263864064876387608782b6b276b785645376324081849098406387b5868673763240816387763287a184a184906370638760877632408163709840321063a86087a685 box27686_23_gram1116_run32_eq (box27686_23_gram1116_run64_eq))

def box27686_23_gram1116 : Tree 12 := .close 71 0x31203287218782b6b2855263864064876387608782b6b276b785645376324081849098406387b5868673763240816387763287a184a184906370638760877632408163709840321063a86087a685857382735273817321738073a653765387a185a18571547153718640321043a7608764a5b783817321738073a6537653637287a175a184a154a1a471a3713210
private theorem box27686_23_gram1116_checked : box27686_23_gram1116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1114_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1116_run (by decide +kernel)

def box27686_23_gram1114 : Tree 12 := .split 14 0x8473817321737653637287a184903270607263714371407175417031 1 10 (37428029159914) box27686_23_gram1115 box27686_23_gram1116
private theorem box27686_23_gram1114_checked : box27686_23_gram1114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1112_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1114_run box27686_23_gram1114_left_eq box27686_23_gram1114_right_eq box27686_23_gram1115_checked box27686_23_gram1116_checked

def box27686_23_gram1112 : Tree 12 := .split 6 0x97839830807387a176537031 1 7 (-37428029159915) box27686_23_gram1113 box27686_23_gram1114
private theorem box27686_23_gram1112_checked : box27686_23_gram1112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1111_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1112_run box27686_23_gram1112_left_eq box27686_23_gram1112_right_eq box27686_23_gram1113_checked box27686_23_gram1114_checked

private def box27686_23_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1111_right.bind (run row27686Orientation.signs 9 0x978398308073637287a17653637232707031))).map Grid.toRows)
private def box27686_23_gram1117_run0 : Option (Grid 12) := box27686_23_gram1117_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1117_run0_eq : (box27686_23_gram1111_right.bind (run row27686Orientation.signs 9 0x978398308073637287a17653637232707031)) = box27686_23_gram1117_run0 := by decide +kernel

private theorem box27686_23_gram1117_run : box27686_23_gram1111_right.bind (run row27686Orientation.signs 9 0x978398308073637287a17653637232707031) = box27686_23_gram1117_run0 :=
  box27686_23_gram1117_run0_eq

private def box27686_23_gram1117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1117_run0 0 0 1 7 (-37428029159915) false).map Grid.toRows)
private def box27686_23_gram1117_left : Option (Grid 12) := box27686_23_gram1117_leftRows.map Grid.ofRows
private theorem box27686_23_gram1117_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1117_run0 0 0 1 7 (-37428029159915) false = box27686_23_gram1117_left := by decide +kernel

private def box27686_23_gram1117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1117_run0 0 0 1 7 (-37428029159915) true).map Grid.toRows)
private def box27686_23_gram1117_right : Option (Grid 12) := box27686_23_gram1117_rightRows.map Grid.ofRows
private theorem box27686_23_gram1117_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1117_run0 0 0 1 7 (-37428029159915) true = box27686_23_gram1117_right := by decide +kernel

private def box27686_23_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1117_left.bind (run row27686Orientation.signs 26 0xa87187418490719491748193978391838173807387a184a14081987197419031849084a79174918391738173807387a1a4717031))).map Grid.toRows)
private def box27686_23_gram1118_run0 : Option (Grid 12) := box27686_23_gram1118_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1118_run0_eq : (box27686_23_gram1117_left.bind (run row27686Orientation.signs 26 0xa87187418490719491748193978391838173807387a184a14081987197419031849084a79174918391738173807387a1a4717031)) = box27686_23_gram1118_run0 := by decide +kernel

private theorem box27686_23_gram1118_run : box27686_23_gram1117_left.bind (run row27686Orientation.signs 26 0xa87187418490719491748193978391838173807387a184a14081987197419031849084a79174918391738173807387a1a4717031) = box27686_23_gram1118_run0 :=
  box27686_23_gram1118_run0_eq

def box27686_23_gram1118 : Tree 12 := .close 26 0xa87187418490719491748193978391838173807387a184a14081987197419031849084a79174918391738173807387a1a4717031
private theorem box27686_23_gram1118_checked : box27686_23_gram1118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1117_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1118_run (by decide +kernel)

private def box27686_23_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1117_right.bind (run row27686Orientation.signs 22 0x8473765384906370983060878073765387a163703270b3a881737653607275a1a37153714371407175417031))).map Grid.toRows)
private def box27686_23_gram1119_run0 : Option (Grid 12) := box27686_23_gram1119_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1119_run0_eq : (box27686_23_gram1117_right.bind (run row27686Orientation.signs 22 0x8473765384906370983060878073765387a163703270b3a881737653607275a1a37153714371407175417031)) = box27686_23_gram1119_run0 := by decide +kernel

private theorem box27686_23_gram1119_run : box27686_23_gram1117_right.bind (run row27686Orientation.signs 22 0x8473765384906370983060878073765387a163703270b3a881737653607275a1a37153714371407175417031) = box27686_23_gram1119_run0 :=
  box27686_23_gram1119_run0_eq

private def box27686_23_gram1119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1119_run0 0 0 1 10 (37428029159914) false).map Grid.toRows)
private def box27686_23_gram1119_left : Option (Grid 12) := box27686_23_gram1119_leftRows.map Grid.ofRows
private theorem box27686_23_gram1119_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1119_run0 0 0 1 10 (37428029159914) false = box27686_23_gram1119_left := by decide +kernel

private def box27686_23_gram1119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1119_run0 0 0 1 10 (37428029159914) true).map Grid.toRows)
private def box27686_23_gram1119_right : Option (Grid 12) := box27686_23_gram1119_rightRows.map Grid.ofRows
private theorem box27686_23_gram1119_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1119_run0 0 0 1 10 (37428029159914) true = box27686_23_gram1119_right := by decide +kernel

private def box27686_23_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1119_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b2858593b2539541b58695749783918385738273527387a15371854175418490918098408640b3a8608764a581738073a653765387a175a184a154a1a471a371a4516370))).map Grid.toRows)
private def box27686_23_gram1120_run0 : Option (Grid 12) := box27686_23_gram1120_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1120_run0_eq : (box27686_23_gram1119_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b2858593b2539541b58695749783918385738273527387a15371854175418490918098408640b3a8608764a581738073a653765387a175a184a154a1a471a371a4516370)) = box27686_23_gram1120_run0 := by decide +kernel

private def box27686_23_gram1120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1120_run0.bind (run row27686Orientation.signs 6 0x31203287218782b6b2858593))).map Grid.toRows)
private def box27686_23_gram1120_run32 : Option (Grid 12) := box27686_23_gram1120_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1120_run32_eq : (box27686_23_gram1120_run0.bind (run row27686Orientation.signs 6 0x31203287218782b6b2858593)) = box27686_23_gram1120_run32 := by decide +kernel

private theorem box27686_23_gram1120_run : box27686_23_gram1119_left.bind (run row27686Orientation.signs 38 0x31203287218782b6b2858593b2539541b58695749783918385738273527387a15371854175418490918098408640b3a8608764a581738073a653765387a175a184a154a1a471a371a4516370) = box27686_23_gram1120_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x31203287218782b6b2858593b2539541b58695749783918385738273527387a15371854175418490918098408640b3a8608764a581738073a653765387a175a184a154a1a471a371a4516370 box27686_23_gram1120_run0_eq (box27686_23_gram1120_run32_eq)

def box27686_23_gram1120 : Tree 12 := .close 38 0x31203287218782b6b2858593b2539541b58695749783918385738273527387a15371854175418490918098408640b3a8608764a581738073a653765387a175a184a154a1a471a371a4516370
private theorem box27686_23_gram1120_checked : box27686_23_gram1120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1119_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1120_run (by decide +kernel)

private def box27686_23_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1119_right.bind (run row27686Orientation.signs 32 0x82b6b285b09480737082b062b48082b6b285b253b06282b6b586b25386406087b586645376328640638760877632649096b8648763877632849098408640638764a5a65376324081849043906370638760877632637063876087857382738173807387a185a184a1408163a88173765387a184a1a671637098408640608764a5b0835273817361738073a653765387a140818571547153716370765375a184a1a471a371))).map Grid.toRows)
private def box27686_23_gram1121_run0 : Option (Grid 12) := box27686_23_gram1121_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1121_run0_eq : (box27686_23_gram1119_right.bind (run row27686Orientation.signs 32 0x82b6b285b09480737082b062b48082b6b285b253b06282b6b586b25386406087b586645376328640638760877632649096b8648763877632849098408640638764a5a65376324081849043906370638760877632637063876087857382738173807387a185a184a1408163a88173765387a184a1a671637098408640608764a5b0835273817361738073a653765387a140818571547153716370765375a184a1a471a371)) = box27686_23_gram1121_run0 := by decide +kernel

private def box27686_23_gram1121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1121_run0.bind (run row27686Orientation.signs 32 0x82b6b285b09480737082b062b48082b6b285b253b06282b6b586b25386406087b586645376328640638760877632649096b8648763877632849098408640638764a5a65376324081849043906370638760877632637063876087857382738173807387a1))).map Grid.toRows)
private def box27686_23_gram1121_run32 : Option (Grid 12) := box27686_23_gram1121_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1121_run32_eq : (box27686_23_gram1121_run0.bind (run row27686Orientation.signs 32 0x82b6b285b09480737082b062b48082b6b285b253b06282b6b586b25386406087b586645376328640638760877632649096b8648763877632849098408640638764a5a65376324081849043906370638760877632637063876087857382738173807387a1)) = box27686_23_gram1121_run32 := by decide +kernel

private def box27686_23_gram1121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1121_run32.bind (run row27686Orientation.signs 18 0x82b6b285b09480737082b062b48082b6b285b253b06282b6b586b25386406087b5866453))).map Grid.toRows)
private def box27686_23_gram1121_run64 : Option (Grid 12) := box27686_23_gram1121_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1121_run64_eq : (box27686_23_gram1121_run32.bind (run row27686Orientation.signs 18 0x82b6b285b09480737082b062b48082b6b285b253b06282b6b586b25386406087b5866453)) = box27686_23_gram1121_run64 := by decide +kernel

private theorem box27686_23_gram1121_run : box27686_23_gram1119_right.bind (run row27686Orientation.signs 82 0x82b6b285b09480737082b062b48082b6b285b253b06282b6b586b25386406087b586645376328640638760877632649096b8648763877632849098408640638764a5a65376324081849043906370638760877632637063876087857382738173807387a185a184a1408163a88173765387a184a1a671637098408640608764a5b0835273817361738073a653765387a140818571547153716370765375a184a1a471a371) = box27686_23_gram1121_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x82b6b285b09480737082b062b48082b6b285b253b06282b6b586b25386406087b586645376328640638760877632649096b8648763877632849098408640638764a5a65376324081849043906370638760877632637063876087857382738173807387a185a184a1408163a88173765387a184a1a671637098408640608764a5b0835273817361738073a653765387a140818571547153716370765375a184a1a471a371 box27686_23_gram1121_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x82b6b285b09480737082b062b48082b6b285b253b06282b6b586b25386406087b586645376328640638760877632649096b8648763877632849098408640638764a5a65376324081849043906370638760877632637063876087857382738173807387a1 box27686_23_gram1121_run32_eq (box27686_23_gram1121_run64_eq))

private def box27686_23_gram1121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1121_run64 0 0 3 7 (83941262431810) false).map Grid.toRows)
private def box27686_23_gram1121_left : Option (Grid 12) := box27686_23_gram1121_leftRows.map Grid.ofRows
private theorem box27686_23_gram1121_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1121_run64 0 0 3 7 (83941262431810) false = box27686_23_gram1121_left := by decide +kernel

private def box27686_23_gram1121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1121_run64 0 0 3 7 (83941262431810) true).map Grid.toRows)
private def box27686_23_gram1121_right : Option (Grid 12) := box27686_23_gram1121_rightRows.map Grid.ofRows
private theorem box27686_23_gram1121_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1121_run64 0 0 3 7 (83941262431810) true = box27686_23_gram1121_right := by decide +kernel

private def box27686_23_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1121_left.bind (run row27686Orientation.signs 4 0x90838073708298b0))).map Grid.toRows)
private def box27686_23_gram1122_run0 : Option (Grid 12) := box27686_23_gram1122_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1122_run0_eq : (box27686_23_gram1121_left.bind (run row27686Orientation.signs 4 0x90838073708298b0)) = box27686_23_gram1122_run0 := by decide +kernel

private theorem box27686_23_gram1122_run : box27686_23_gram1121_left.bind (run row27686Orientation.signs 4 0x90838073708298b0) = box27686_23_gram1122_run0 :=
  box27686_23_gram1122_run0_eq

def box27686_23_gram1122 : Tree 12 := .close 4 0x90838073708298b0
private theorem box27686_23_gram1122_checked : box27686_23_gram1122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1121_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1122_run (by decide +kernel)

private def box27686_23_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1121_right.bind (run row27686Orientation.signs 4 0x90838073708298b0))).map Grid.toRows)
private def box27686_23_gram1123_run0 : Option (Grid 12) := box27686_23_gram1123_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1123_run0_eq : (box27686_23_gram1121_right.bind (run row27686Orientation.signs 4 0x90838073708298b0)) = box27686_23_gram1123_run0 := by decide +kernel

private theorem box27686_23_gram1123_run : box27686_23_gram1121_right.bind (run row27686Orientation.signs 4 0x90838073708298b0) = box27686_23_gram1123_run0 :=
  box27686_23_gram1123_run0_eq

def box27686_23_gram1123 : Tree 12 := .close 4 0x90838073708298b0
private theorem box27686_23_gram1123_checked : box27686_23_gram1123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1121_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1123_run (by decide +kernel)

def box27686_23_gram1121 : Tree 12 := .split 82 0x82b6b285b09480737082b062b48082b6b285b253b06282b6b586b25386406087b586645376328640638760877632649096b8648763877632849098408640638764a5a65376324081849043906370638760877632637063876087857382738173807387a185a184a1408163a88173765387a184a1a671637098408640608764a5b0835273817361738073a653765387a140818571547153716370765375a184a1a471a371 3 7 (83941262431810) box27686_23_gram1122 box27686_23_gram1123
private theorem box27686_23_gram1121_checked : box27686_23_gram1121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1119_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1121_run box27686_23_gram1121_left_eq box27686_23_gram1121_right_eq box27686_23_gram1122_checked box27686_23_gram1123_checked

def box27686_23_gram1119 : Tree 12 := .split 22 0x8473765384906370983060878073765387a163703270b3a881737653607275a1a37153714371407175417031 1 10 (37428029159914) box27686_23_gram1120 box27686_23_gram1121
private theorem box27686_23_gram1119_checked : box27686_23_gram1119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1117_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1119_run box27686_23_gram1119_left_eq box27686_23_gram1119_right_eq box27686_23_gram1120_checked box27686_23_gram1121_checked

def box27686_23_gram1117 : Tree 12 := .split 9 0x978398308073637287a17653637232707031 1 7 (-37428029159915) box27686_23_gram1118 box27686_23_gram1119
private theorem box27686_23_gram1117_checked : box27686_23_gram1117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1111_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1117_run box27686_23_gram1117_left_eq box27686_23_gram1117_right_eq box27686_23_gram1118_checked box27686_23_gram1119_checked

def box27686_23_gram1111 : Tree 12 := .split 1 0x75a1 3 7 (78023174260863) box27686_23_gram1112 box27686_23_gram1117
theorem box27686_23_gram1111_checked : box27686_23_gram1111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1110_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1111_run box27686_23_gram1111_left_eq box27686_23_gram1111_right_eq box27686_23_gram1112_checked box27686_23_gram1117_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
