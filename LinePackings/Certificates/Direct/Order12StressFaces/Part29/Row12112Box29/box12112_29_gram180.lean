module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram96_right.bind (run row12112Orientation.signs 7 0x9271917261307283726360322130))).map Grid.toRows)
private def box12112_29_gram180_run0 : Option (Grid 12) := box12112_29_gram180_run0Rows.map Grid.ofRows
private theorem box12112_29_gram180_run0_eq : (box12112_29_gram96_right.bind (run row12112Orientation.signs 7 0x9271917261307283726360322130)) = box12112_29_gram180_run0 := by decide +kernel

private theorem box12112_29_gram180_run : box12112_29_gram96_right.bind (run row12112Orientation.signs 7 0x9271917261307283726360322130) = box12112_29_gram180_run0 :=
  box12112_29_gram180_run0_eq

private def box12112_29_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram180_run0 0 0 3 6 (-49098877097051) false).map Grid.toRows)
private def box12112_29_gram180_left : Option (Grid 12) := box12112_29_gram180_leftRows.map Grid.ofRows
private theorem box12112_29_gram180_left_eq : splitChild? row12112Orientation.signs box12112_29_gram180_run0 0 0 3 6 (-49098877097051) false = box12112_29_gram180_left := by decide +kernel

private def box12112_29_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram180_run0 0 0 3 6 (-49098877097051) true).map Grid.toRows)
private def box12112_29_gram180_right : Option (Grid 12) := box12112_29_gram180_rightRows.map Grid.ofRows
private theorem box12112_29_gram180_right_eq : splitChild? row12112Orientation.signs box12112_29_gram180_run0 0 0 3 6 (-49098877097051) true = box12112_29_gram180_right := by decide +kernel

private def box12112_29_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram180_left.bind (run row12112Orientation.signs 24 0x928595636592958295629362927165988296729692769172956276327132927172969286768386738273726386326532))).map Grid.toRows)
private def box12112_29_gram181_run0 : Option (Grid 12) := box12112_29_gram181_run0Rows.map Grid.ofRows
private theorem box12112_29_gram181_run0_eq : (box12112_29_gram180_left.bind (run row12112Orientation.signs 24 0x928595636592958295629362927165988296729692769172956276327132927172969286768386738273726386326532)) = box12112_29_gram181_run0 := by decide +kernel

private theorem box12112_29_gram181_run : box12112_29_gram180_left.bind (run row12112Orientation.signs 24 0x928595636592958295629362927165988296729692769172956276327132927172969286768386738273726386326532) = box12112_29_gram181_run0 :=
  box12112_29_gram181_run0_eq

def box12112_29_gram181 : Tree 12 := .close 24 0x928595636592958295629362927165988296729692769172956276327132927172969286768386738273726386326532
private theorem box12112_29_gram181_checked : box12112_29_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram180_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram181_run (by decide +kernel)

private def box12112_29_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram180_right.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_29_gram182_run0 : Option (Grid 12) := box12112_29_gram182_run0Rows.map Grid.ofRows
private theorem box12112_29_gram182_run0_eq : (box12112_29_gram180_right.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_29_gram182_run0 := by decide +kernel

private theorem box12112_29_gram182_run : box12112_29_gram180_right.bind (run row12112Orientation.signs 2 0x86737263) = box12112_29_gram182_run0 :=
  box12112_29_gram182_run0_eq

private def box12112_29_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram182_run0 0 0 2 8 (-139641015824701) false).map Grid.toRows)
private def box12112_29_gram182_left : Option (Grid 12) := box12112_29_gram182_leftRows.map Grid.ofRows
private theorem box12112_29_gram182_left_eq : splitChild? row12112Orientation.signs box12112_29_gram182_run0 0 0 2 8 (-139641015824701) false = box12112_29_gram182_left := by decide +kernel

private def box12112_29_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram182_run0 0 0 2 8 (-139641015824701) true).map Grid.toRows)
private def box12112_29_gram182_right : Option (Grid 12) := box12112_29_gram182_rightRows.map Grid.ofRows
private theorem box12112_29_gram182_right_eq : splitChild? row12112Orientation.signs box12112_29_gram182_run0 0 0 2 8 (-139641015824701) true = box12112_29_gram182_right := by decide +kernel

private def box12112_29_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram182_left.bind (run row12112Orientation.signs 3 0x803282968632))).map Grid.toRows)
private def box12112_29_gram183_run0 : Option (Grid 12) := box12112_29_gram183_run0Rows.map Grid.ofRows
private theorem box12112_29_gram183_run0_eq : (box12112_29_gram182_left.bind (run row12112Orientation.signs 3 0x803282968632)) = box12112_29_gram183_run0 := by decide +kernel

private theorem box12112_29_gram183_run : box12112_29_gram182_left.bind (run row12112Orientation.signs 3 0x803282968632) = box12112_29_gram183_run0 :=
  box12112_29_gram183_run0_eq

def box12112_29_gram183 : Tree 12 := .close 3 0x803282968632
private theorem box12112_29_gram183_checked : box12112_29_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram182_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram183_run (by decide +kernel)

private theorem box12112_29_gram184_run : box12112_29_gram182_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram182_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram182_right

private def box12112_29_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram182_right 0 0 2 3 (65621689407878) false).map Grid.toRows)
private def box12112_29_gram184_left : Option (Grid 12) := box12112_29_gram184_leftRows.map Grid.ofRows
private theorem box12112_29_gram184_left_eq : splitChild? row12112Orientation.signs box12112_29_gram182_right 0 0 2 3 (65621689407878) false = box12112_29_gram184_left := by decide +kernel

private def box12112_29_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram182_right 0 0 2 3 (65621689407878) true).map Grid.toRows)
private def box12112_29_gram184_right : Option (Grid 12) := box12112_29_gram184_rightRows.map Grid.ofRows
private theorem box12112_29_gram184_right_eq : splitChild? row12112Orientation.signs box12112_29_gram182_right 0 0 2 3 (65621689407878) true = box12112_29_gram184_right := by decide +kernel

private def box12112_29_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram184_left.bind (run row12112Orientation.signs 9 0x927191839362713272838632813292712130))).map Grid.toRows)
private def box12112_29_gram185_run0 : Option (Grid 12) := box12112_29_gram185_run0Rows.map Grid.ofRows
private theorem box12112_29_gram185_run0_eq : (box12112_29_gram184_left.bind (run row12112Orientation.signs 9 0x927191839362713272838632813292712130)) = box12112_29_gram185_run0 := by decide +kernel

private theorem box12112_29_gram185_run : box12112_29_gram184_left.bind (run row12112Orientation.signs 9 0x927191839362713272838632813292712130) = box12112_29_gram185_run0 :=
  box12112_29_gram185_run0_eq

private def box12112_29_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram185_run0 0 0 3 6 (-37352136240708) false).map Grid.toRows)
private def box12112_29_gram185_left : Option (Grid 12) := box12112_29_gram185_leftRows.map Grid.ofRows
private theorem box12112_29_gram185_left_eq : splitChild? row12112Orientation.signs box12112_29_gram185_run0 0 0 3 6 (-37352136240708) false = box12112_29_gram185_left := by decide +kernel

private def box12112_29_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram185_run0 0 0 3 6 (-37352136240708) true).map Grid.toRows)
private def box12112_29_gram185_right : Option (Grid 12) := box12112_29_gram185_rightRows.map Grid.ofRows
private theorem box12112_29_gram185_right_eq : splitChild? row12112Orientation.signs box12112_29_gram185_run0 0 0 3 6 (-37352136240708) true = box12112_29_gram185_right := by decide +kernel

private def box12112_29_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram185_left.bind (run row12112Orientation.signs 22 0x8296928595628632653292718296729691839362863271329271829672969286768391838673726393628632))).map Grid.toRows)
private def box12112_29_gram186_run0 : Option (Grid 12) := box12112_29_gram186_run0Rows.map Grid.ofRows
private theorem box12112_29_gram186_run0_eq : (box12112_29_gram185_left.bind (run row12112Orientation.signs 22 0x8296928595628632653292718296729691839362863271329271829672969286768391838673726393628632)) = box12112_29_gram186_run0 := by decide +kernel

private theorem box12112_29_gram186_run : box12112_29_gram185_left.bind (run row12112Orientation.signs 22 0x8296928595628632653292718296729691839362863271329271829672969286768391838673726393628632) = box12112_29_gram186_run0 :=
  box12112_29_gram186_run0_eq

def box12112_29_gram186 : Tree 12 := .close 22 0x8296928595628632653292718296729691839362863271329271829672969286768391838673726393628632
private theorem box12112_29_gram186_checked : box12112_29_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram185_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram186_run (by decide +kernel)

private def box12112_29_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram185_right.bind (run row12112Orientation.signs 12 0x927191839362713292719286918386737263936261326032))).map Grid.toRows)
private def box12112_29_gram187_run0 : Option (Grid 12) := box12112_29_gram187_run0Rows.map Grid.ofRows
private theorem box12112_29_gram187_run0_eq : (box12112_29_gram185_right.bind (run row12112Orientation.signs 12 0x927191839362713292719286918386737263936261326032)) = box12112_29_gram187_run0 := by decide +kernel

private theorem box12112_29_gram187_run : box12112_29_gram185_right.bind (run row12112Orientation.signs 12 0x927191839362713292719286918386737263936261326032) = box12112_29_gram187_run0 :=
  box12112_29_gram187_run0_eq

private def box12112_29_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram187_run0 0 0 2 8 (-129484644513937) false).map Grid.toRows)
private def box12112_29_gram187_left : Option (Grid 12) := box12112_29_gram187_leftRows.map Grid.ofRows
private theorem box12112_29_gram187_left_eq : splitChild? row12112Orientation.signs box12112_29_gram187_run0 0 0 2 8 (-129484644513937) false = box12112_29_gram187_left := by decide +kernel

private def box12112_29_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram187_run0 0 0 2 8 (-129484644513937) true).map Grid.toRows)
private def box12112_29_gram187_right : Option (Grid 12) := box12112_29_gram187_rightRows.map Grid.ofRows
private theorem box12112_29_gram187_right_eq : splitChild? row12112Orientation.signs box12112_29_gram187_run0 0 0 2 8 (-129484644513937) true = box12112_29_gram187_right := by decide +kernel

private def box12112_29_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram187_left.bind (run row12112Orientation.signs 14 0x98638692938293628632927182969286917676837283918386328132))).map Grid.toRows)
private def box12112_29_gram188_run0 : Option (Grid 12) := box12112_29_gram188_run0Rows.map Grid.ofRows
private theorem box12112_29_gram188_run0_eq : (box12112_29_gram187_left.bind (run row12112Orientation.signs 14 0x98638692938293628632927182969286917676837283918386328132)) = box12112_29_gram188_run0 := by decide +kernel

private theorem box12112_29_gram188_run : box12112_29_gram187_left.bind (run row12112Orientation.signs 14 0x98638692938293628632927182969286917676837283918386328132) = box12112_29_gram188_run0 :=
  box12112_29_gram188_run0_eq

def box12112_29_gram188 : Tree 12 := .close 14 0x98638692938293628632927182969286917676837283918386328132
private theorem box12112_29_gram188_checked : box12112_29_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram187_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram188_run (by decide +kernel)

private def box12112_29_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram187_right.bind (run row12112Orientation.signs 32 0x842142104296819692866483849143914081403186906198819690869183806393628132849143919271907186909286906591838163806395826582956293628632927190719286918386739362906276326532713270329286728350828132))).map Grid.toRows)
private def box12112_29_gram189_run0 : Option (Grid 12) := box12112_29_gram189_run0Rows.map Grid.ofRows
private theorem box12112_29_gram189_run0_eq : (box12112_29_gram187_right.bind (run row12112Orientation.signs 32 0x842142104296819692866483849143914081403186906198819690869183806393628132849143919271907186909286906591838163806395826582956293628632927190719286918386739362906276326532713270329286728350828132)) = box12112_29_gram189_run0 := by decide +kernel

private def box12112_29_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram189_run0.bind (run row12112Orientation.signs 16 0x8421421042968196928664838491439140814031869061988196908691838063))).map Grid.toRows)
private def box12112_29_gram189_run32 : Option (Grid 12) := box12112_29_gram189_run32Rows.map Grid.ofRows
private theorem box12112_29_gram189_run32_eq : (box12112_29_gram189_run0.bind (run row12112Orientation.signs 16 0x8421421042968196928664838491439140814031869061988196908691838063)) = box12112_29_gram189_run32 := by decide +kernel

private theorem box12112_29_gram189_run : box12112_29_gram187_right.bind (run row12112Orientation.signs 48 0x842142104296819692866483849143914081403186906198819690869183806393628132849143919271907186909286906591838163806395826582956293628632927190719286918386739362906276326532713270329286728350828132) = box12112_29_gram189_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x842142104296819692866483849143914081403186906198819690869183806393628132849143919271907186909286906591838163806395826582956293628632927190719286918386739362906276326532713270329286728350828132 box12112_29_gram189_run0_eq (box12112_29_gram189_run32_eq)

def box12112_29_gram189 : Tree 12 := .close 48 0x842142104296819692866483849143914081403186906198819690869183806393628132849143919271907186909286906591838163806395826582956293628632927190719286918386739362906276326532713270329286728350828132
private theorem box12112_29_gram189_checked : box12112_29_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram187_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram189_run (by decide +kernel)

def box12112_29_gram187 : Tree 12 := .split 12 0x927191839362713292719286918386737263936261326032 2 8 (-129484644513937) box12112_29_gram188 box12112_29_gram189
private theorem box12112_29_gram187_checked : box12112_29_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram185_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram187_run box12112_29_gram187_left_eq box12112_29_gram187_right_eq box12112_29_gram188_checked box12112_29_gram189_checked

def box12112_29_gram185 : Tree 12 := .split 9 0x927191839362713272838632813292712130 3 6 (-37352136240708) box12112_29_gram186 box12112_29_gram187
private theorem box12112_29_gram185_checked : box12112_29_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram184_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram185_run box12112_29_gram185_left_eq box12112_29_gram185_right_eq box12112_29_gram186_checked box12112_29_gram187_checked

private def box12112_29_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram184_right.bind (run row12112Orientation.signs 5 0x80328296863292712130))).map Grid.toRows)
private def box12112_29_gram190_run0 : Option (Grid 12) := box12112_29_gram190_run0Rows.map Grid.ofRows
private theorem box12112_29_gram190_run0_eq : (box12112_29_gram184_right.bind (run row12112Orientation.signs 5 0x80328296863292712130)) = box12112_29_gram190_run0 := by decide +kernel

private theorem box12112_29_gram190_run : box12112_29_gram184_right.bind (run row12112Orientation.signs 5 0x80328296863292712130) = box12112_29_gram190_run0 :=
  box12112_29_gram190_run0_eq

def box12112_29_gram190 : Tree 12 := .close 5 0x80328296863292712130
private theorem box12112_29_gram190_checked : box12112_29_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram184_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram190_run (by decide +kernel)

def box12112_29_gram184 : Tree 12 := .split 0 0x0 2 3 (65621689407878) box12112_29_gram185 box12112_29_gram190
private theorem box12112_29_gram184_checked : box12112_29_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram182_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram184_run box12112_29_gram184_left_eq box12112_29_gram184_right_eq box12112_29_gram185_checked box12112_29_gram190_checked

def box12112_29_gram182 : Tree 12 := .split 2 0x86737263 2 8 (-139641015824701) box12112_29_gram183 box12112_29_gram184
private theorem box12112_29_gram182_checked : box12112_29_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram180_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram182_run box12112_29_gram182_left_eq box12112_29_gram182_right_eq box12112_29_gram183_checked box12112_29_gram184_checked

def box12112_29_gram180 : Tree 12 := .split 7 0x9271917261307283726360322130 3 6 (-49098877097051) box12112_29_gram181 box12112_29_gram182
theorem box12112_29_gram180_checked : box12112_29_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram96_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram180_run box12112_29_gram180_left_eq box12112_29_gram180_right_eq box12112_29_gram181_checked box12112_29_gram182_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
