module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram98_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130))).map Grid.toRows)
private def box12112_25_gram168_run0 : Option (Grid 12) := box12112_25_gram168_run0Rows.map Grid.ofRows
private theorem box12112_25_gram168_run0_eq : (box12112_25_gram98_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130)) = box12112_25_gram168_run0 := by decide +kernel

private theorem box12112_25_gram168_run : box12112_25_gram98_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130) = box12112_25_gram168_run0 :=
  box12112_25_gram168_run0_eq

private def box12112_25_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram168_run0 0 0 3 6 (-51155392891709) false).map Grid.toRows)
private def box12112_25_gram168_left : Option (Grid 12) := box12112_25_gram168_leftRows.map Grid.ofRows
private theorem box12112_25_gram168_left_eq : splitChild? row12112Orientation.signs box12112_25_gram168_run0 0 0 3 6 (-51155392891709) false = box12112_25_gram168_left := by decide +kernel

private def box12112_25_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram168_run0 0 0 3 6 (-51155392891709) true).map Grid.toRows)
private def box12112_25_gram168_right : Option (Grid 12) := box12112_25_gram168_rightRows.map Grid.ofRows
private theorem box12112_25_gram168_right_eq : splitChild? row12112Orientation.signs box12112_25_gram168_run0 0 0 3 6 (-51155392891709) true = box12112_25_gram168_right := by decide +kernel

private def box12112_25_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram168_left.bind (run row12112Orientation.signs 19 0x8296928595628632659882969562863292718296917286327132829692868673726386326532))).map Grid.toRows)
private def box12112_25_gram169_run0 : Option (Grid 12) := box12112_25_gram169_run0Rows.map Grid.ofRows
private theorem box12112_25_gram169_run0_eq : (box12112_25_gram168_left.bind (run row12112Orientation.signs 19 0x8296928595628632659882969562863292718296917286327132829692868673726386326532)) = box12112_25_gram169_run0 := by decide +kernel

private theorem box12112_25_gram169_run : box12112_25_gram168_left.bind (run row12112Orientation.signs 19 0x8296928595628632659882969562863292718296917286327132829692868673726386326532) = box12112_25_gram169_run0 :=
  box12112_25_gram169_run0_eq

def box12112_25_gram169 : Tree 12 := .close 19 0x8296928595628632659882969562863292718296917286327132829692868673726386326532
private theorem box12112_25_gram169_checked : box12112_25_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram168_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram169_run (by decide +kernel)

private def box12112_25_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram168_right.bind (run row12112Orientation.signs 2 0x86736130))).map Grid.toRows)
private def box12112_25_gram170_run0 : Option (Grid 12) := box12112_25_gram170_run0Rows.map Grid.ofRows
private theorem box12112_25_gram170_run0_eq : (box12112_25_gram168_right.bind (run row12112Orientation.signs 2 0x86736130)) = box12112_25_gram170_run0 := by decide +kernel

private theorem box12112_25_gram170_run : box12112_25_gram168_right.bind (run row12112Orientation.signs 2 0x86736130) = box12112_25_gram170_run0 :=
  box12112_25_gram170_run0_eq

private def box12112_25_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram170_run0 0 0 2 8 (-139604416164545) false).map Grid.toRows)
private def box12112_25_gram170_left : Option (Grid 12) := box12112_25_gram170_leftRows.map Grid.ofRows
private theorem box12112_25_gram170_left_eq : splitChild? row12112Orientation.signs box12112_25_gram170_run0 0 0 2 8 (-139604416164545) false = box12112_25_gram170_left := by decide +kernel

private def box12112_25_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram170_run0 0 0 2 8 (-139604416164545) true).map Grid.toRows)
private def box12112_25_gram170_right : Option (Grid 12) := box12112_25_gram170_rightRows.map Grid.ofRows
private theorem box12112_25_gram170_right_eq : splitChild? row12112Orientation.signs box12112_25_gram170_run0 0 0 2 8 (-139604416164545) true = box12112_25_gram170_right := by decide +kernel

private def box12112_25_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram170_left.bind (run row12112Orientation.signs 3 0x803282968632))).map Grid.toRows)
private def box12112_25_gram171_run0 : Option (Grid 12) := box12112_25_gram171_run0Rows.map Grid.ofRows
private theorem box12112_25_gram171_run0_eq : (box12112_25_gram170_left.bind (run row12112Orientation.signs 3 0x803282968632)) = box12112_25_gram171_run0 := by decide +kernel

private theorem box12112_25_gram171_run : box12112_25_gram170_left.bind (run row12112Orientation.signs 3 0x803282968632) = box12112_25_gram171_run0 :=
  box12112_25_gram171_run0_eq

def box12112_25_gram171 : Tree 12 := .close 3 0x803282968632
private theorem box12112_25_gram171_checked : box12112_25_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram170_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram171_run (by decide +kernel)

private theorem box12112_25_gram172_run : box12112_25_gram170_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram170_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram170_right

private def box12112_25_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram170_right 0 0 2 3 (65117759929233) false).map Grid.toRows)
private def box12112_25_gram172_left : Option (Grid 12) := box12112_25_gram172_leftRows.map Grid.ofRows
private theorem box12112_25_gram172_left_eq : splitChild? row12112Orientation.signs box12112_25_gram170_right 0 0 2 3 (65117759929233) false = box12112_25_gram172_left := by decide +kernel

private def box12112_25_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram170_right 0 0 2 3 (65117759929233) true).map Grid.toRows)
private def box12112_25_gram172_right : Option (Grid 12) := box12112_25_gram172_rightRows.map Grid.ofRows
private theorem box12112_25_gram172_right_eq : splitChild? row12112Orientation.signs box12112_25_gram170_right 0 0 2 3 (65117759929233) true = box12112_25_gram172_right := by decide +kernel

private def box12112_25_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram172_left.bind (run row12112Orientation.signs 6 0x927172838632813271322130))).map Grid.toRows)
private def box12112_25_gram173_run0 : Option (Grid 12) := box12112_25_gram173_run0Rows.map Grid.ofRows
private theorem box12112_25_gram173_run0_eq : (box12112_25_gram172_left.bind (run row12112Orientation.signs 6 0x927172838632813271322130)) = box12112_25_gram173_run0 := by decide +kernel

private theorem box12112_25_gram173_run : box12112_25_gram172_left.bind (run row12112Orientation.signs 6 0x927172838632813271322130) = box12112_25_gram173_run0 :=
  box12112_25_gram173_run0_eq

private def box12112_25_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram173_run0 0 0 3 6 (-39348759127148) false).map Grid.toRows)
private def box12112_25_gram173_left : Option (Grid 12) := box12112_25_gram173_leftRows.map Grid.ofRows
private theorem box12112_25_gram173_left_eq : splitChild? row12112Orientation.signs box12112_25_gram173_run0 0 0 3 6 (-39348759127148) false = box12112_25_gram173_left := by decide +kernel

private def box12112_25_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram173_run0 0 0 3 6 (-39348759127148) true).map Grid.toRows)
private def box12112_25_gram173_right : Option (Grid 12) := box12112_25_gram173_rightRows.map Grid.ofRows
private theorem box12112_25_gram173_right_eq : splitChild? row12112Orientation.signs box12112_25_gram173_run0 0 0 3 6 (-39348759127148) true = box12112_25_gram173_right := by decide +kernel

private def box12112_25_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram173_left.bind (run row12112Orientation.signs 7 0x8296863282969286926393628632))).map Grid.toRows)
private def box12112_25_gram174_run0 : Option (Grid 12) := box12112_25_gram174_run0Rows.map Grid.ofRows
private theorem box12112_25_gram174_run0_eq : (box12112_25_gram173_left.bind (run row12112Orientation.signs 7 0x8296863282969286926393628632)) = box12112_25_gram174_run0 := by decide +kernel

private theorem box12112_25_gram174_run : box12112_25_gram173_left.bind (run row12112Orientation.signs 7 0x8296863282969286926393628632) = box12112_25_gram174_run0 :=
  box12112_25_gram174_run0_eq

def box12112_25_gram174 : Tree 12 := .close 7 0x8296863282969286926393628632
private theorem box12112_25_gram174_checked : box12112_25_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram173_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram174_run (by decide +kernel)

private def box12112_25_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram173_right.bind (run row12112Orientation.signs 8 0x92717132918386739362906261326032))).map Grid.toRows)
private def box12112_25_gram175_run0 : Option (Grid 12) := box12112_25_gram175_run0Rows.map Grid.ofRows
private theorem box12112_25_gram175_run0_eq : (box12112_25_gram173_right.bind (run row12112Orientation.signs 8 0x92717132918386739362906261326032)) = box12112_25_gram175_run0 := by decide +kernel

private theorem box12112_25_gram175_run : box12112_25_gram173_right.bind (run row12112Orientation.signs 8 0x92717132918386739362906261326032) = box12112_25_gram175_run0 :=
  box12112_25_gram175_run0_eq

private def box12112_25_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram175_run0 0 0 2 8 (-128733591652202) false).map Grid.toRows)
private def box12112_25_gram175_left : Option (Grid 12) := box12112_25_gram175_leftRows.map Grid.ofRows
private theorem box12112_25_gram175_left_eq : splitChild? row12112Orientation.signs box12112_25_gram175_run0 0 0 2 8 (-128733591652202) false = box12112_25_gram175_left := by decide +kernel

private def box12112_25_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram175_run0 0 0 2 8 (-128733591652202) true).map Grid.toRows)
private def box12112_25_gram175_right : Option (Grid 12) := box12112_25_gram175_rightRows.map Grid.ofRows
private theorem box12112_25_gram175_right_eq : splitChild? row12112Orientation.signs box12112_25_gram175_run0 0 0 2 8 (-128733591652202) true = box12112_25_gram175_right := by decide +kernel

private def box12112_25_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram175_left.bind (run row12112Orientation.signs 10 0x9286869286329271829692867283918386328132))).map Grid.toRows)
private def box12112_25_gram176_run0 : Option (Grid 12) := box12112_25_gram176_run0Rows.map Grid.ofRows
private theorem box12112_25_gram176_run0_eq : (box12112_25_gram175_left.bind (run row12112Orientation.signs 10 0x9286869286329271829692867283918386328132)) = box12112_25_gram176_run0 := by decide +kernel

private theorem box12112_25_gram176_run : box12112_25_gram175_left.bind (run row12112Orientation.signs 10 0x9286869286329271829692867283918386328132) = box12112_25_gram176_run0 :=
  box12112_25_gram176_run0_eq

def box12112_25_gram176 : Tree 12 := .close 10 0x9286869286329271829692867283918386328132
private theorem box12112_25_gram176_checked : box12112_25_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram175_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram176_run (by decide +kernel)

private def box12112_25_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram175_right.bind (run row12112Orientation.signs 32 0x84214210429681966483918393628491439140818690619881969286908690659183806395826582936284919271907186909286918393629062863281329271907192868673817376327132703250327283))).map Grid.toRows)
private def box12112_25_gram177_run0 : Option (Grid 12) := box12112_25_gram177_run0Rows.map Grid.ofRows
private theorem box12112_25_gram177_run0_eq : (box12112_25_gram175_right.bind (run row12112Orientation.signs 32 0x84214210429681966483918393628491439140818690619881969286908690659183806395826582936284919271907186909286918393629062863281329271907192868673817376327132703250327283)) = box12112_25_gram177_run0 := by decide +kernel

private def box12112_25_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram177_run0.bind (run row12112Orientation.signs 9 0x842142104296819664839183936284914391))).map Grid.toRows)
private def box12112_25_gram177_run32 : Option (Grid 12) := box12112_25_gram177_run32Rows.map Grid.ofRows
private theorem box12112_25_gram177_run32_eq : (box12112_25_gram177_run0.bind (run row12112Orientation.signs 9 0x842142104296819664839183936284914391)) = box12112_25_gram177_run32 := by decide +kernel

private theorem box12112_25_gram177_run : box12112_25_gram175_right.bind (run row12112Orientation.signs 41 0x84214210429681966483918393628491439140818690619881969286908690659183806395826582936284919271907186909286918393629062863281329271907192868673817376327132703250327283) = box12112_25_gram177_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x84214210429681966483918393628491439140818690619881969286908690659183806395826582936284919271907186909286918393629062863281329271907192868673817376327132703250327283 box12112_25_gram177_run0_eq (box12112_25_gram177_run32_eq)

def box12112_25_gram177 : Tree 12 := .close 41 0x84214210429681966483918393628491439140818690619881969286908690659183806395826582936284919271907186909286918393629062863281329271907192868673817376327132703250327283
private theorem box12112_25_gram177_checked : box12112_25_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram175_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram177_run (by decide +kernel)

def box12112_25_gram175 : Tree 12 := .split 8 0x92717132918386739362906261326032 2 8 (-128733591652202) box12112_25_gram176 box12112_25_gram177
private theorem box12112_25_gram175_checked : box12112_25_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram173_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram175_run box12112_25_gram175_left_eq box12112_25_gram175_right_eq box12112_25_gram176_checked box12112_25_gram177_checked

def box12112_25_gram173 : Tree 12 := .split 6 0x927172838632813271322130 3 6 (-39348759127148) box12112_25_gram174 box12112_25_gram175
private theorem box12112_25_gram173_checked : box12112_25_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram172_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram173_run box12112_25_gram173_left_eq box12112_25_gram173_right_eq box12112_25_gram174_checked box12112_25_gram175_checked

private def box12112_25_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram172_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130))).map Grid.toRows)
private def box12112_25_gram178_run0 : Option (Grid 12) := box12112_25_gram178_run0Rows.map Grid.ofRows
private theorem box12112_25_gram178_run0_eq : (box12112_25_gram172_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130)) = box12112_25_gram178_run0 := by decide +kernel

private theorem box12112_25_gram178_run : box12112_25_gram172_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130) = box12112_25_gram178_run0 :=
  box12112_25_gram178_run0_eq

def box12112_25_gram178 : Tree 12 := .close 7 0x9862863282969286863292712130
private theorem box12112_25_gram178_checked : box12112_25_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram172_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram178_run (by decide +kernel)

def box12112_25_gram172 : Tree 12 := .split 0 0x0 2 3 (65117759929233) box12112_25_gram173 box12112_25_gram178
private theorem box12112_25_gram172_checked : box12112_25_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram170_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram172_run box12112_25_gram172_left_eq box12112_25_gram172_right_eq box12112_25_gram173_checked box12112_25_gram178_checked

def box12112_25_gram170 : Tree 12 := .split 2 0x86736130 2 8 (-139604416164545) box12112_25_gram171 box12112_25_gram172
private theorem box12112_25_gram170_checked : box12112_25_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram168_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram170_run box12112_25_gram170_left_eq box12112_25_gram170_right_eq box12112_25_gram171_checked box12112_25_gram172_checked

def box12112_25_gram168 : Tree 12 := .split 6 0x927191727283726360322130 3 6 (-51155392891709) box12112_25_gram169 box12112_25_gram170
theorem box12112_25_gram168_checked : box12112_25_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram98_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram168_run box12112_25_gram168_left_eq box12112_25_gram168_right_eq box12112_25_gram169_checked box12112_25_gram170_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
