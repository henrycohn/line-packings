module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram105_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_26_gram163_run0 : Option (Grid 12) := box30328_26_gram163_run0Rows.map Grid.ofRows
private theorem box30328_26_gram163_run0_eq : (box30328_26_gram105_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_26_gram163_run0 := by decide +kernel

private theorem box30328_26_gram163_run : box30328_26_gram105_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_26_gram163_run0 :=
  box30328_26_gram163_run0_eq

private def box30328_26_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram163_run0 0 0 0 5 (72955536047272) false).map Grid.toRows)
private def box30328_26_gram163_left : Option (Grid 12) := box30328_26_gram163_leftRows.map Grid.ofRows
private theorem box30328_26_gram163_left_eq : splitChild? row30328Orientation.signs box30328_26_gram163_run0 0 0 0 5 (72955536047272) false = box30328_26_gram163_left := by decide +kernel

private def box30328_26_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram163_run0 0 0 0 5 (72955536047272) true).map Grid.toRows)
private def box30328_26_gram163_right : Option (Grid 12) := box30328_26_gram163_rightRows.map Grid.ofRows
private theorem box30328_26_gram163_right_eq : splitChild? row30328Orientation.signs box30328_26_gram163_run0 0 0 0 5 (72955536047272) true = box30328_26_gram163_right := by decide +kernel

private def box30328_26_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram163_left.bind (run row30328Orientation.signs 7 0x2150502121505021215050212150))).map Grid.toRows)
private def box30328_26_gram164_run0 : Option (Grid 12) := box30328_26_gram164_run0Rows.map Grid.ofRows
private theorem box30328_26_gram164_run0_eq : (box30328_26_gram163_left.bind (run row30328Orientation.signs 7 0x2150502121505021215050212150)) = box30328_26_gram164_run0 := by decide +kernel

private theorem box30328_26_gram164_run : box30328_26_gram163_left.bind (run row30328Orientation.signs 7 0x2150502121505021215050212150) = box30328_26_gram164_run0 :=
  box30328_26_gram164_run0_eq

def box30328_26_gram164 : Tree 12 := .close 7 0x2150502121505021215050212150
private theorem box30328_26_gram164_checked : box30328_26_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram163_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram164_run (by decide +kernel)

private theorem box30328_26_gram165_run : box30328_26_gram163_right.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram163_right :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram163_right

private def box30328_26_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram163_right 0 0 0 7 (163502023937161) false).map Grid.toRows)
private def box30328_26_gram165_left : Option (Grid 12) := box30328_26_gram165_leftRows.map Grid.ofRows
private theorem box30328_26_gram165_left_eq : splitChild? row30328Orientation.signs box30328_26_gram163_right 0 0 0 7 (163502023937161) false = box30328_26_gram165_left := by decide +kernel

private def box30328_26_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram163_right 0 0 0 7 (163502023937161) true).map Grid.toRows)
private def box30328_26_gram165_right : Option (Grid 12) := box30328_26_gram165_rightRows.map Grid.ofRows
private theorem box30328_26_gram165_right_eq : splitChild? row30328Orientation.signs box30328_26_gram163_right 0 0 0 7 (163502023937161) true = box30328_26_gram165_right := by decide +kernel

private def box30328_26_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram165_left.bind (run row30328Orientation.signs 1 0xa072))).map Grid.toRows)
private def box30328_26_gram166_run0 : Option (Grid 12) := box30328_26_gram166_run0Rows.map Grid.ofRows
private theorem box30328_26_gram166_run0_eq : (box30328_26_gram165_left.bind (run row30328Orientation.signs 1 0xa072)) = box30328_26_gram166_run0 := by decide +kernel

private theorem box30328_26_gram166_run : box30328_26_gram165_left.bind (run row30328Orientation.signs 1 0xa072) = box30328_26_gram166_run0 :=
  box30328_26_gram166_run0_eq

private def box30328_26_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram166_run0 0 0 5 7 (-89617450408747) false).map Grid.toRows)
private def box30328_26_gram166_left : Option (Grid 12) := box30328_26_gram166_leftRows.map Grid.ofRows
private theorem box30328_26_gram166_left_eq : splitChild? row30328Orientation.signs box30328_26_gram166_run0 0 0 5 7 (-89617450408747) false = box30328_26_gram166_left := by decide +kernel

private def box30328_26_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram166_run0 0 0 5 7 (-89617450408747) true).map Grid.toRows)
private def box30328_26_gram166_right : Option (Grid 12) := box30328_26_gram166_rightRows.map Grid.ofRows
private theorem box30328_26_gram166_right_eq : splitChild? row30328Orientation.signs box30328_26_gram166_run0 0 0 5 7 (-89617450408747) true = box30328_26_gram166_right := by decide +kernel

private def box30328_26_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram166_left.bind (run row30328Orientation.signs 8 0x8073a8b78675876565b7b3a7b2a6ba75))).map Grid.toRows)
private def box30328_26_gram167_run0 : Option (Grid 12) := box30328_26_gram167_run0Rows.map Grid.ofRows
private theorem box30328_26_gram167_run0_eq : (box30328_26_gram166_left.bind (run row30328Orientation.signs 8 0x8073a8b78675876565b7b3a7b2a6ba75)) = box30328_26_gram167_run0 := by decide +kernel

private theorem box30328_26_gram167_run : box30328_26_gram166_left.bind (run row30328Orientation.signs 8 0x8073a8b78675876565b7b3a7b2a6ba75) = box30328_26_gram167_run0 :=
  box30328_26_gram167_run0_eq

private def box30328_26_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram167_run0 0 0 0 5 (95592158019744) false).map Grid.toRows)
private def box30328_26_gram167_left : Option (Grid 12) := box30328_26_gram167_leftRows.map Grid.ofRows
private theorem box30328_26_gram167_left_eq : splitChild? row30328Orientation.signs box30328_26_gram167_run0 0 0 0 5 (95592158019744) false = box30328_26_gram167_left := by decide +kernel

private def box30328_26_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram167_run0 0 0 0 5 (95592158019744) true).map Grid.toRows)
private def box30328_26_gram167_right : Option (Grid 12) := box30328_26_gram167_rightRows.map Grid.ofRows
private theorem box30328_26_gram167_right_eq : splitChild? row30328Orientation.signs box30328_26_gram167_run0 0 0 0 5 (95592158019744) true = box30328_26_gram167_right := by decide +kernel

private def box30328_26_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram167_left.bind (run row30328Orientation.signs 22 0x76327251713063203120321060b8b0a7a0858073718031808750865081503120a8b78073b052605287502150))).map Grid.toRows)
private def box30328_26_gram168_run0 : Option (Grid 12) := box30328_26_gram168_run0Rows.map Grid.ofRows
private theorem box30328_26_gram168_run0_eq : (box30328_26_gram167_left.bind (run row30328Orientation.signs 22 0x76327251713063203120321060b8b0a7a0858073718031808750865081503120a8b78073b052605287502150)) = box30328_26_gram168_run0 := by decide +kernel

private theorem box30328_26_gram168_run : box30328_26_gram167_left.bind (run row30328Orientation.signs 22 0x76327251713063203120321060b8b0a7a0858073718031808750865081503120a8b78073b052605287502150) = box30328_26_gram168_run0 :=
  box30328_26_gram168_run0_eq

def box30328_26_gram168 : Tree 12 := .close 22 0x76327251713063203120321060b8b0a7a0858073718031808750865081503120a8b78073b052605287502150
private theorem box30328_26_gram168_checked : box30328_26_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram167_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram168_run (by decide +kernel)

private def box30328_26_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram167_right.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_26_gram169_run0 : Option (Grid 12) := box30328_26_gram169_run0Rows.map Grid.ofRows
private theorem box30328_26_gram169_run0_eq : (box30328_26_gram167_right.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_26_gram169_run0 := by decide +kernel

private theorem box30328_26_gram169_run : box30328_26_gram167_right.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_26_gram169_run0 :=
  box30328_26_gram169_run0_eq

private def box30328_26_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram169_run0 0 0 0 7 (140865401964689) false).map Grid.toRows)
private def box30328_26_gram169_left : Option (Grid 12) := box30328_26_gram169_leftRows.map Grid.ofRows
private theorem box30328_26_gram169_left_eq : splitChild? row30328Orientation.signs box30328_26_gram169_run0 0 0 0 7 (140865401964689) false = box30328_26_gram169_left := by decide +kernel

private def box30328_26_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram169_run0 0 0 0 7 (140865401964689) true).map Grid.toRows)
private def box30328_26_gram169_right : Option (Grid 12) := box30328_26_gram169_rightRows.map Grid.ofRows
private theorem box30328_26_gram169_right_eq : splitChild? row30328Orientation.signs box30328_26_gram169_run0 0 0 0 7 (140865401964689) true = box30328_26_gram169_right := by decide +kernel

private def box30328_26_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram169_left.bind (run row30328Orientation.signs 15 0x765161b06580718065706520612060b8b0a7a085a8758073607287507120))).map Grid.toRows)
private def box30328_26_gram170_run0 : Option (Grid 12) := box30328_26_gram170_run0Rows.map Grid.ofRows
private theorem box30328_26_gram170_run0_eq : (box30328_26_gram169_left.bind (run row30328Orientation.signs 15 0x765161b06580718065706520612060b8b0a7a085a8758073607287507120)) = box30328_26_gram170_run0 := by decide +kernel

private theorem box30328_26_gram170_run : box30328_26_gram169_left.bind (run row30328Orientation.signs 15 0x765161b06580718065706520612060b8b0a7a085a8758073607287507120) = box30328_26_gram170_run0 :=
  box30328_26_gram170_run0_eq

def box30328_26_gram170 : Tree 12 := .close 15 0x765161b06580718065706520612060b8b0a7a085a8758073607287507120
private theorem box30328_26_gram170_checked : box30328_26_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram169_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram170_run (by decide +kernel)

private def box30328_26_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram169_right.bind (run row30328Orientation.signs 12 0x70636372605263b86587b3878753532053a7a37232707230))).map Grid.toRows)
private def box30328_26_gram171_run0 : Option (Grid 12) := box30328_26_gram171_run0Rows.map Grid.ofRows
private theorem box30328_26_gram171_run0_eq : (box30328_26_gram169_right.bind (run row30328Orientation.signs 12 0x70636372605263b86587b3878753532053a7a37232707230)) = box30328_26_gram171_run0 := by decide +kernel

private theorem box30328_26_gram171_run : box30328_26_gram169_right.bind (run row30328Orientation.signs 12 0x70636372605263b86587b3878753532053a7a37232707230) = box30328_26_gram171_run0 :=
  box30328_26_gram171_run0_eq

def box30328_26_gram171 : Tree 12 := .close 12 0x70636372605263b86587b3878753532053a7a37232707230
private theorem box30328_26_gram171_checked : box30328_26_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram169_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram171_run (by decide +kernel)

def box30328_26_gram169 : Tree 12 := .split 2 0xb0522150 0 7 (140865401964689) box30328_26_gram170 box30328_26_gram171
private theorem box30328_26_gram169_checked : box30328_26_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram167_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram169_run box30328_26_gram169_left_eq box30328_26_gram169_right_eq box30328_26_gram170_checked box30328_26_gram171_checked

def box30328_26_gram167 : Tree 12 := .split 8 0x8073a8b78675876565b7b3a7b2a6ba75 0 5 (95592158019744) box30328_26_gram168 box30328_26_gram169
private theorem box30328_26_gram167_checked : box30328_26_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram166_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram167_run box30328_26_gram167_left_eq box30328_26_gram167_right_eq box30328_26_gram168_checked box30328_26_gram169_checked

private def box30328_26_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram166_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_26_gram172_run0 : Option (Grid 12) := box30328_26_gram172_run0Rows.map Grid.ofRows
private theorem box30328_26_gram172_run0_eq : (box30328_26_gram166_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_26_gram172_run0 := by decide +kernel

private theorem box30328_26_gram172_run : box30328_26_gram166_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_26_gram172_run0 :=
  box30328_26_gram172_run0_eq

def box30328_26_gram172 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_26_gram172_checked : box30328_26_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram166_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram172_run (by decide +kernel)

def box30328_26_gram166 : Tree 12 := .split 1 0xa072 5 7 (-89617450408747) box30328_26_gram167 box30328_26_gram172
private theorem box30328_26_gram166_checked : box30328_26_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram165_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram166_run box30328_26_gram166_left_eq box30328_26_gram166_right_eq box30328_26_gram167_checked box30328_26_gram172_checked

private def box30328_26_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram165_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230))).map Grid.toRows)
private def box30328_26_gram173_run0 : Option (Grid 12) := box30328_26_gram173_run0Rows.map Grid.ofRows
private theorem box30328_26_gram173_run0_eq : (box30328_26_gram165_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230)) = box30328_26_gram173_run0 := by decide +kernel

private theorem box30328_26_gram173_run : box30328_26_gram165_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230) = box30328_26_gram173_run0 :=
  box30328_26_gram173_run0_eq

def box30328_26_gram173 : Tree 12 := .close 5 0x723032a7a37232707230
private theorem box30328_26_gram173_checked : box30328_26_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram165_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram173_run (by decide +kernel)

def box30328_26_gram165 : Tree 12 := .split 0 0x0 0 7 (163502023937161) box30328_26_gram166 box30328_26_gram173
private theorem box30328_26_gram165_checked : box30328_26_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram163_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram165_run box30328_26_gram165_left_eq box30328_26_gram165_right_eq box30328_26_gram166_checked box30328_26_gram173_checked

def box30328_26_gram163 : Tree 12 := .split 1 0x65a7 0 5 (72955536047272) box30328_26_gram164 box30328_26_gram165
theorem box30328_26_gram163_checked : box30328_26_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram105_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram163_run box30328_26_gram163_left_eq box30328_26_gram163_right_eq box30328_26_gram164_checked box30328_26_gram165_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
