module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram92_right.bind (run row12112Orientation.signs 4 0x6130728360322130))).map Grid.toRows)
private def box12112_27_gram166_run0 : Option (Grid 12) := box12112_27_gram166_run0Rows.map Grid.ofRows
private theorem box12112_27_gram166_run0_eq : (box12112_27_gram92_right.bind (run row12112Orientation.signs 4 0x6130728360322130)) = box12112_27_gram166_run0 := by decide +kernel

private theorem box12112_27_gram166_run : box12112_27_gram92_right.bind (run row12112Orientation.signs 4 0x6130728360322130) = box12112_27_gram166_run0 :=
  box12112_27_gram166_run0_eq

private def box12112_27_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram166_run0 0 0 3 6 (-50130100256815) false).map Grid.toRows)
private def box12112_27_gram166_left : Option (Grid 12) := box12112_27_gram166_leftRows.map Grid.ofRows
private theorem box12112_27_gram166_left_eq : splitChild? row12112Orientation.signs box12112_27_gram166_run0 0 0 3 6 (-50130100256815) false = box12112_27_gram166_left := by decide +kernel

private def box12112_27_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram166_run0 0 0 3 6 (-50130100256815) true).map Grid.toRows)
private def box12112_27_gram166_right : Option (Grid 12) := box12112_27_gram166_rightRows.map Grid.ofRows
private theorem box12112_27_gram166_right_eq : splitChild? row12112Orientation.signs box12112_27_gram166_run0 0 0 3 6 (-50130100256815) true = box12112_27_gram166_right := by decide +kernel

private def box12112_27_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram166_left.bind (run row12112Orientation.signs 15 0x829692859562863265988296956292719172713292868673726386326532))).map Grid.toRows)
private def box12112_27_gram167_run0 : Option (Grid 12) := box12112_27_gram167_run0Rows.map Grid.ofRows
private theorem box12112_27_gram167_run0_eq : (box12112_27_gram166_left.bind (run row12112Orientation.signs 15 0x829692859562863265988296956292719172713292868673726386326532)) = box12112_27_gram167_run0 := by decide +kernel

private theorem box12112_27_gram167_run : box12112_27_gram166_left.bind (run row12112Orientation.signs 15 0x829692859562863265988296956292719172713292868673726386326532) = box12112_27_gram167_run0 :=
  box12112_27_gram167_run0_eq

def box12112_27_gram167 : Tree 12 := .close 15 0x829692859562863265988296956292719172713292868673726386326532
private theorem box12112_27_gram167_checked : box12112_27_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram166_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram167_run (by decide +kernel)

private def box12112_27_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram166_right.bind (run row12112Orientation.signs 4 0x9271917286737263))).map Grid.toRows)
private def box12112_27_gram168_run0 : Option (Grid 12) := box12112_27_gram168_run0Rows.map Grid.ofRows
private theorem box12112_27_gram168_run0_eq : (box12112_27_gram166_right.bind (run row12112Orientation.signs 4 0x9271917286737263)) = box12112_27_gram168_run0 := by decide +kernel

private theorem box12112_27_gram168_run : box12112_27_gram166_right.bind (run row12112Orientation.signs 4 0x9271917286737263) = box12112_27_gram168_run0 :=
  box12112_27_gram168_run0_eq

private def box12112_27_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram168_run0 0 0 2 8 (-139623965299868) false).map Grid.toRows)
private def box12112_27_gram168_left : Option (Grid 12) := box12112_27_gram168_leftRows.map Grid.ofRows
private theorem box12112_27_gram168_left_eq : splitChild? row12112Orientation.signs box12112_27_gram168_run0 0 0 2 8 (-139623965299868) false = box12112_27_gram168_left := by decide +kernel

private def box12112_27_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram168_run0 0 0 2 8 (-139623965299868) true).map Grid.toRows)
private def box12112_27_gram168_right : Option (Grid 12) := box12112_27_gram168_rightRows.map Grid.ofRows
private theorem box12112_27_gram168_right_eq : splitChild? row12112Orientation.signs box12112_27_gram168_run0 0 0 2 8 (-139623965299868) true = box12112_27_gram168_right := by decide +kernel

private def box12112_27_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram168_left.bind (run row12112Orientation.signs 3 0x803282968632))).map Grid.toRows)
private def box12112_27_gram169_run0 : Option (Grid 12) := box12112_27_gram169_run0Rows.map Grid.ofRows
private theorem box12112_27_gram169_run0_eq : (box12112_27_gram168_left.bind (run row12112Orientation.signs 3 0x803282968632)) = box12112_27_gram169_run0 := by decide +kernel

private theorem box12112_27_gram169_run : box12112_27_gram168_left.bind (run row12112Orientation.signs 3 0x803282968632) = box12112_27_gram169_run0 :=
  box12112_27_gram169_run0_eq

def box12112_27_gram169 : Tree 12 := .close 3 0x803282968632
private theorem box12112_27_gram169_checked : box12112_27_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram168_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram169_run (by decide +kernel)

private theorem box12112_27_gram170_run : box12112_27_gram168_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram168_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram168_right

private def box12112_27_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram168_right 0 0 2 3 (65374326170382) false).map Grid.toRows)
private def box12112_27_gram170_left : Option (Grid 12) := box12112_27_gram170_leftRows.map Grid.ofRows
private theorem box12112_27_gram170_left_eq : splitChild? row12112Orientation.signs box12112_27_gram168_right 0 0 2 3 (65374326170382) false = box12112_27_gram170_left := by decide +kernel

private def box12112_27_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram168_right 0 0 2 3 (65374326170382) true).map Grid.toRows)
private def box12112_27_gram170_right : Option (Grid 12) := box12112_27_gram170_rightRows.map Grid.ofRows
private theorem box12112_27_gram170_right_eq : splitChild? row12112Orientation.signs box12112_27_gram168_right 0 0 2 3 (65374326170382) true = box12112_27_gram170_right := by decide +kernel

private def box12112_27_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram170_left.bind (run row12112Orientation.signs 4 0x7283863281322130))).map Grid.toRows)
private def box12112_27_gram171_run0 : Option (Grid 12) := box12112_27_gram171_run0Rows.map Grid.ofRows
private theorem box12112_27_gram171_run0_eq : (box12112_27_gram170_left.bind (run row12112Orientation.signs 4 0x7283863281322130)) = box12112_27_gram171_run0 := by decide +kernel

private theorem box12112_27_gram171_run : box12112_27_gram170_left.bind (run row12112Orientation.signs 4 0x7283863281322130) = box12112_27_gram171_run0 :=
  box12112_27_gram171_run0_eq

private def box12112_27_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram171_run0 0 0 3 6 (-38353278161707) false).map Grid.toRows)
private def box12112_27_gram171_left : Option (Grid 12) := box12112_27_gram171_leftRows.map Grid.ofRows
private theorem box12112_27_gram171_left_eq : splitChild? row12112Orientation.signs box12112_27_gram171_run0 0 0 3 6 (-38353278161707) false = box12112_27_gram171_left := by decide +kernel

private def box12112_27_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram171_run0 0 0 3 6 (-38353278161707) true).map Grid.toRows)
private def box12112_27_gram171_right : Option (Grid 12) := box12112_27_gram171_rightRows.map Grid.ofRows
private theorem box12112_27_gram171_right_eq : splitChild? row12112Orientation.signs box12112_27_gram171_run0 0 0 3 6 (-38353278161707) true = box12112_27_gram171_right := by decide +kernel

private def box12112_27_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram171_left.bind (run row12112Orientation.signs 17 0x82969285956286326532927182967296918392639362713292719286768386738632))).map Grid.toRows)
private def box12112_27_gram172_run0 : Option (Grid 12) := box12112_27_gram172_run0Rows.map Grid.ofRows
private theorem box12112_27_gram172_run0_eq : (box12112_27_gram171_left.bind (run row12112Orientation.signs 17 0x82969285956286326532927182967296918392639362713292719286768386738632)) = box12112_27_gram172_run0 := by decide +kernel

private theorem box12112_27_gram172_run : box12112_27_gram171_left.bind (run row12112Orientation.signs 17 0x82969285956286326532927182967296918392639362713292719286768386738632) = box12112_27_gram172_run0 :=
  box12112_27_gram172_run0_eq

def box12112_27_gram172 : Tree 12 := .close 17 0x82969285956286326532927182967296918392639362713292719286768386738632
private theorem box12112_27_gram172_checked : box12112_27_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram171_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram172_run (by decide +kernel)

private def box12112_27_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram171_right.bind (run row12112Orientation.signs 6 0x927171329183936261326032))).map Grid.toRows)
private def box12112_27_gram173_run0 : Option (Grid 12) := box12112_27_gram173_run0Rows.map Grid.ofRows
private theorem box12112_27_gram173_run0_eq : (box12112_27_gram171_right.bind (run row12112Orientation.signs 6 0x927171329183936261326032)) = box12112_27_gram173_run0 := by decide +kernel

private theorem box12112_27_gram173_run : box12112_27_gram171_right.bind (run row12112Orientation.signs 6 0x927171329183936261326032) = box12112_27_gram173_run0 :=
  box12112_27_gram173_run0_eq

private def box12112_27_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram173_run0 0 0 2 8 (-129109500293379) false).map Grid.toRows)
private def box12112_27_gram173_left : Option (Grid 12) := box12112_27_gram173_leftRows.map Grid.ofRows
private theorem box12112_27_gram173_left_eq : splitChild? row12112Orientation.signs box12112_27_gram173_run0 0 0 2 8 (-129109500293379) false = box12112_27_gram173_left := by decide +kernel

private def box12112_27_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram173_run0 0 0 2 8 (-129109500293379) true).map Grid.toRows)
private def box12112_27_gram173_right : Option (Grid 12) := box12112_27_gram173_rightRows.map Grid.ofRows
private theorem box12112_27_gram173_right_eq : splitChild? row12112Orientation.signs box12112_27_gram173_run0 0 0 2 8 (-129109500293379) true = box12112_27_gram173_right := by decide +kernel

private def box12112_27_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram173_left.bind (run row12112Orientation.signs 10 0x9286869286329271829692867283918386328132))).map Grid.toRows)
private def box12112_27_gram174_run0 : Option (Grid 12) := box12112_27_gram174_run0Rows.map Grid.ofRows
private theorem box12112_27_gram174_run0_eq : (box12112_27_gram173_left.bind (run row12112Orientation.signs 10 0x9286869286329271829692867283918386328132)) = box12112_27_gram174_run0 := by decide +kernel

private theorem box12112_27_gram174_run : box12112_27_gram173_left.bind (run row12112Orientation.signs 10 0x9286869286329271829692867283918386328132) = box12112_27_gram174_run0 :=
  box12112_27_gram174_run0_eq

def box12112_27_gram174 : Tree 12 := .close 10 0x9286869286329271829692867283918386328132
private theorem box12112_27_gram174_checked : box12112_27_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram173_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram174_run (by decide +kernel)

private def box12112_27_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram173_right.bind (run row12112Orientation.signs 32 0x8421421042968196928691866483849143914081869061988196908690659183806395826582936284919271907186909286918390739362863281329271907192869183867381739362906276327132703250327283))).map Grid.toRows)
private def box12112_27_gram175_run0 : Option (Grid 12) := box12112_27_gram175_run0Rows.map Grid.ofRows
private theorem box12112_27_gram175_run0_eq : (box12112_27_gram173_right.bind (run row12112Orientation.signs 32 0x8421421042968196928691866483849143914081869061988196908690659183806395826582936284919271907186909286918390739362863281329271907192869183867381739362906276327132703250327283)) = box12112_27_gram175_run0 := by decide +kernel

private def box12112_27_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram175_run0.bind (run row12112Orientation.signs 11 0x84214210429681969286918664838491439140818690))).map Grid.toRows)
private def box12112_27_gram175_run32 : Option (Grid 12) := box12112_27_gram175_run32Rows.map Grid.ofRows
private theorem box12112_27_gram175_run32_eq : (box12112_27_gram175_run0.bind (run row12112Orientation.signs 11 0x84214210429681969286918664838491439140818690)) = box12112_27_gram175_run32 := by decide +kernel

private theorem box12112_27_gram175_run : box12112_27_gram173_right.bind (run row12112Orientation.signs 43 0x8421421042968196928691866483849143914081869061988196908690659183806395826582936284919271907186909286918390739362863281329271907192869183867381739362906276327132703250327283) = box12112_27_gram175_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x8421421042968196928691866483849143914081869061988196908690659183806395826582936284919271907186909286918390739362863281329271907192869183867381739362906276327132703250327283 box12112_27_gram175_run0_eq (box12112_27_gram175_run32_eq)

def box12112_27_gram175 : Tree 12 := .close 43 0x8421421042968196928691866483849143914081869061988196908690659183806395826582936284919271907186909286918390739362863281329271907192869183867381739362906276327132703250327283
private theorem box12112_27_gram175_checked : box12112_27_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram173_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram175_run (by decide +kernel)

def box12112_27_gram173 : Tree 12 := .split 6 0x927171329183936261326032 2 8 (-129109500293379) box12112_27_gram174 box12112_27_gram175
private theorem box12112_27_gram173_checked : box12112_27_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram171_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram173_run box12112_27_gram173_left_eq box12112_27_gram173_right_eq box12112_27_gram174_checked box12112_27_gram175_checked

def box12112_27_gram171 : Tree 12 := .split 4 0x7283863281322130 3 6 (-38353278161707) box12112_27_gram172 box12112_27_gram173
private theorem box12112_27_gram171_checked : box12112_27_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram170_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram171_run box12112_27_gram171_left_eq box12112_27_gram171_right_eq box12112_27_gram172_checked box12112_27_gram173_checked

private def box12112_27_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram170_right.bind (run row12112Orientation.signs 6 0x803282969286863292712130))).map Grid.toRows)
private def box12112_27_gram176_run0 : Option (Grid 12) := box12112_27_gram176_run0Rows.map Grid.ofRows
private theorem box12112_27_gram176_run0_eq : (box12112_27_gram170_right.bind (run row12112Orientation.signs 6 0x803282969286863292712130)) = box12112_27_gram176_run0 := by decide +kernel

private theorem box12112_27_gram176_run : box12112_27_gram170_right.bind (run row12112Orientation.signs 6 0x803282969286863292712130) = box12112_27_gram176_run0 :=
  box12112_27_gram176_run0_eq

def box12112_27_gram176 : Tree 12 := .close 6 0x803282969286863292712130
private theorem box12112_27_gram176_checked : box12112_27_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram170_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram176_run (by decide +kernel)

def box12112_27_gram170 : Tree 12 := .split 0 0x0 2 3 (65374326170382) box12112_27_gram171 box12112_27_gram176
private theorem box12112_27_gram170_checked : box12112_27_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram168_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram170_run box12112_27_gram170_left_eq box12112_27_gram170_right_eq box12112_27_gram171_checked box12112_27_gram176_checked

def box12112_27_gram168 : Tree 12 := .split 4 0x9271917286737263 2 8 (-139623965299868) box12112_27_gram169 box12112_27_gram170
private theorem box12112_27_gram168_checked : box12112_27_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram166_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram168_run box12112_27_gram168_left_eq box12112_27_gram168_right_eq box12112_27_gram169_checked box12112_27_gram170_checked

def box12112_27_gram166 : Tree 12 := .split 4 0x6130728360322130 3 6 (-50130100256815) box12112_27_gram167 box12112_27_gram168
theorem box12112_27_gram166_checked : box12112_27_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram92_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram166_run box12112_27_gram166_left_eq box12112_27_gram166_right_eq box12112_27_gram167_checked box12112_27_gram168_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
