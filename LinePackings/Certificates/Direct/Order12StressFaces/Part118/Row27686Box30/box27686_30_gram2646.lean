module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram2646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2645_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_30_gram2646_run0 : Option (Grid 12) := box27686_30_gram2646_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2646_run0_eq : (box27686_30_gram2645_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_30_gram2646_run0 := by decide +kernel

private theorem box27686_30_gram2646_run : box27686_30_gram2645_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_30_gram2646_run0 :=
  box27686_30_gram2646_run0_eq

private def box27686_30_gram2646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2646_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram2646_left : Option (Grid 12) := box27686_30_gram2646_leftRows.map Grid.ofRows
private theorem box27686_30_gram2646_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2646_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram2646_left := by decide +kernel

private def box27686_30_gram2646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2646_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram2646_right : Option (Grid 12) := box27686_30_gram2646_rightRows.map Grid.ofRows
private theorem box27686_30_gram2646_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2646_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram2646_right := by decide +kernel

private def box27686_30_gram2647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2646_left.bind (run row27686Orientation.signs 14 0x8073765363729731403184a787a3914375a1a471a371637143717031))).map Grid.toRows)
private def box27686_30_gram2647_run0 : Option (Grid 12) := box27686_30_gram2647_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2647_run0_eq : (box27686_30_gram2646_left.bind (run row27686Orientation.signs 14 0x8073765363729731403184a787a3914375a1a471a371637143717031)) = box27686_30_gram2647_run0 := by decide +kernel

private theorem box27686_30_gram2647_run : box27686_30_gram2646_left.bind (run row27686Orientation.signs 14 0x8073765363729731403184a787a3914375a1a471a371637143717031) = box27686_30_gram2647_run0 :=
  box27686_30_gram2647_run0_eq

private def box27686_30_gram2647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2647_run0 0 0 3 7 (62869152204140) false).map Grid.toRows)
private def box27686_30_gram2647_left : Option (Grid 12) := box27686_30_gram2647_leftRows.map Grid.ofRows
private theorem box27686_30_gram2647_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2647_run0 0 0 3 7 (62869152204140) false = box27686_30_gram2647_left := by decide +kernel

private def box27686_30_gram2647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2647_run0 0 0 3 7 (62869152204140) true).map Grid.toRows)
private def box27686_30_gram2647_right : Option (Grid 12) := box27686_30_gram2647_rightRows.map Grid.ofRows
private theorem box27686_30_gram2647_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2647_run0 0 0 3 7 (62869152204140) true = box27686_30_gram2647_right := by decide +kernel

private def box27686_30_gram2648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2647_left.bind (run row27686Orientation.signs 29 0x81939840807387a1847181936352984097405273217380739043847140313270a94084a787a38493a07391436372a37153714371703132709840))).map Grid.toRows)
private def box27686_30_gram2648_run0 : Option (Grid 12) := box27686_30_gram2648_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2648_run0_eq : (box27686_30_gram2647_left.bind (run row27686Orientation.signs 29 0x81939840807387a1847181936352984097405273217380739043847140313270a94084a787a38493a07391436372a37153714371703132709840)) = box27686_30_gram2648_run0 := by decide +kernel

private theorem box27686_30_gram2648_run : box27686_30_gram2647_left.bind (run row27686Orientation.signs 29 0x81939840807387a1847181936352984097405273217380739043847140313270a94084a787a38493a07391436372a37153714371703132709840) = box27686_30_gram2648_run0 :=
  box27686_30_gram2648_run0_eq

private def box27686_30_gram2648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2648_run0 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2648_left : Option (Grid 12) := box27686_30_gram2648_leftRows.map Grid.ofRows
private theorem box27686_30_gram2648_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2648_run0 0 0 1 10 (125308936066736) false = box27686_30_gram2648_left := by decide +kernel

private def box27686_30_gram2648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2648_run0 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2648_right : Option (Grid 12) := box27686_30_gram2648_rightRows.map Grid.ofRows
private theorem box27686_30_gram2648_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2648_run0 0 0 1 10 (125308936066736) true = box27686_30_gram2648_right := by decide +kernel

private def box27686_30_gram2649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2648_left.bind (run row27686Orientation.signs 32 0x8162826186b996b86175827387a196718621762186b996b861a598a396a381939173a6537653635253718621a94061a5a675a983978382735273a073a65387a175a1a471a371))).map Grid.toRows)
private def box27686_30_gram2649_run0 : Option (Grid 12) := box27686_30_gram2649_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2649_run0_eq : (box27686_30_gram2648_left.bind (run row27686Orientation.signs 32 0x8162826186b996b86175827387a196718621762186b996b861a598a396a381939173a6537653635253718621a94061a5a675a983978382735273a073a65387a175a1a471a371)) = box27686_30_gram2649_run0 := by decide +kernel

private def box27686_30_gram2649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2649_run0.bind (run row27686Orientation.signs 3 0x8162826186b9))).map Grid.toRows)
private def box27686_30_gram2649_run32 : Option (Grid 12) := box27686_30_gram2649_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2649_run32_eq : (box27686_30_gram2649_run0.bind (run row27686Orientation.signs 3 0x8162826186b9)) = box27686_30_gram2649_run32 := by decide +kernel

private theorem box27686_30_gram2649_run : box27686_30_gram2648_left.bind (run row27686Orientation.signs 35 0x8162826186b996b86175827387a196718621762186b996b861a598a396a381939173a6537653635253718621a94061a5a675a983978382735273a073a65387a175a1a471a371) = box27686_30_gram2649_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x8162826186b996b86175827387a196718621762186b996b861a598a396a381939173a6537653635253718621a94061a5a675a983978382735273a073a65387a175a1a471a371 box27686_30_gram2649_run0_eq (box27686_30_gram2649_run32_eq)

def box27686_30_gram2649 : Tree 12 := .close 35 0x8162826186b996b86175827387a196718621762186b996b861a598a396a381939173a6537653635253718621a94061a5a675a983978382735273a073a65387a175a1a471a371
private theorem box27686_30_gram2649_checked : box27686_30_gram2649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2648_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2649_run (by decide +kernel)

private def box27686_30_gram2650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2648_right.bind (run row27686Orientation.signs 32 0x21866175216582a3a2735273a382618276328261862132a086b963a996b8617598a3827387a19671a051503186217621a940974086b996b861a598a396a38193978382735073a6537653914390436352537140318621a94043a761a5a67598a387a3a983a27382735273a073a65387a175a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2650_run0 : Option (Grid 12) := box27686_30_gram2650_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2650_run0_eq : (box27686_30_gram2648_right.bind (run row27686Orientation.signs 32 0x21866175216582a3a2735273a382618276328261862132a086b963a996b8617598a3827387a19671a051503186217621a940974086b996b861a598a396a38193978382735073a6537653914390436352537140318621a94043a761a5a67598a387a3a983a27382735273a073a65387a175a182a1a471a371)) = box27686_30_gram2650_run0 := by decide +kernel

private def box27686_30_gram2650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2650_run0.bind (run row27686Orientation.signs 28 0x21866175216582a3a2735273a382618276328261862132a086b963a996b8617598a3827387a19671a051503186217621a940974086b996b8))).map Grid.toRows)
private def box27686_30_gram2650_run32 : Option (Grid 12) := box27686_30_gram2650_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2650_run32_eq : (box27686_30_gram2650_run0.bind (run row27686Orientation.signs 28 0x21866175216582a3a2735273a382618276328261862132a086b963a996b8617598a3827387a19671a051503186217621a940974086b996b8)) = box27686_30_gram2650_run32 := by decide +kernel

private theorem box27686_30_gram2650_run : box27686_30_gram2648_right.bind (run row27686Orientation.signs 60 0x21866175216582a3a2735273a382618276328261862132a086b963a996b8617598a3827387a19671a051503186217621a940974086b996b861a598a396a38193978382735073a6537653914390436352537140318621a94043a761a5a67598a387a3a983a27382735273a073a65387a175a182a1a471a371) = box27686_30_gram2650_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x21866175216582a3a2735273a382618276328261862132a086b963a996b8617598a3827387a19671a051503186217621a940974086b996b861a598a396a38193978382735073a6537653914390436352537140318621a94043a761a5a67598a387a3a983a27382735273a073a65387a175a182a1a471a371 box27686_30_gram2650_run0_eq (box27686_30_gram2650_run32_eq)

def box27686_30_gram2650 : Tree 12 := .close 60 0x21866175216582a3a2735273a382618276328261862132a086b963a996b8617598a3827387a19671a051503186217621a940974086b996b861a598a396a38193978382735073a6537653914390436352537140318621a94043a761a5a67598a387a3a983a27382735273a073a65387a175a182a1a471a371
private theorem box27686_30_gram2650_checked : box27686_30_gram2650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2648_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2650_run (by decide +kernel)

def box27686_30_gram2648 : Tree 12 := .split 29 0x81939840807387a1847181936352984097405273217380739043847140313270a94084a787a38493a07391436372a37153714371703132709840 1 10 (125308936066736) box27686_30_gram2649 box27686_30_gram2650
private theorem box27686_30_gram2648_checked : box27686_30_gram2648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2647_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2648_run box27686_30_gram2648_left_eq box27686_30_gram2648_right_eq box27686_30_gram2649_checked box27686_30_gram2650_checked

private def box27686_30_gram2651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2647_right.bind (run row27686Orientation.signs 22 0x9840819384719840819321738073984390436372847140313270984084a787a38493a3715371437170319840))).map Grid.toRows)
private def box27686_30_gram2651_run0 : Option (Grid 12) := box27686_30_gram2651_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2651_run0_eq : (box27686_30_gram2647_right.bind (run row27686Orientation.signs 22 0x9840819384719840819321738073984390436372847140313270984084a787a38493a3715371437170319840)) = box27686_30_gram2651_run0 := by decide +kernel

private theorem box27686_30_gram2651_run : box27686_30_gram2647_right.bind (run row27686Orientation.signs 22 0x9840819384719840819321738073984390436372847140313270984084a787a38493a3715371437170319840) = box27686_30_gram2651_run0 :=
  box27686_30_gram2651_run0_eq

private def box27686_30_gram2651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2651_run0 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2651_left : Option (Grid 12) := box27686_30_gram2651_leftRows.map Grid.ofRows
private theorem box27686_30_gram2651_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2651_run0 0 0 1 10 (125308936066736) false = box27686_30_gram2651_left := by decide +kernel

private def box27686_30_gram2651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2651_run0 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2651_right : Option (Grid 12) := box27686_30_gram2651_rightRows.map Grid.ofRows
private theorem box27686_30_gram2651_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2651_run0 0 0 1 10 (125308936066736) true = box27686_30_gram2651_right := by decide +kernel

private def box27686_30_gram2652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2651_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b86175917498a39783827387a1967186217621a940974061a58193a653765391436352537132a043a7978382735273a073984387a175a184a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2652_run0 : Option (Grid 12) := box27686_30_gram2652_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2652_run0_eq : (box27686_30_gram2651_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b86175917498a39783827387a1967186217621a940974061a58193a653765391436352537132a043a7978382735273a073984387a175a184a182a1a471a371)) = box27686_30_gram2652_run0 := by decide +kernel

private def box27686_30_gram2652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2652_run0.bind (run row27686Orientation.signs 5 0x98b696718621762186b9))).map Grid.toRows)
private def box27686_30_gram2652_run32 : Option (Grid 12) := box27686_30_gram2652_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2652_run32_eq : (box27686_30_gram2652_run0.bind (run row27686Orientation.signs 5 0x98b696718621762186b9)) = box27686_30_gram2652_run32 := by decide +kernel

private theorem box27686_30_gram2652_run : box27686_30_gram2651_left.bind (run row27686Orientation.signs 37 0x98b696718621762186b996b86175917498a39783827387a1967186217621a940974061a58193a653765391436352537132a043a7978382735273a073984387a175a184a182a1a471a371) = box27686_30_gram2652_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b696718621762186b996b86175917498a39783827387a1967186217621a940974061a58193a653765391436352537132a043a7978382735273a073984387a175a184a182a1a471a371 box27686_30_gram2652_run0_eq (box27686_30_gram2652_run32_eq)

def box27686_30_gram2652 : Tree 12 := .close 37 0x98b696718621762186b996b86175917498a39783827387a1967186217621a940974061a58193a653765391436352537132a043a7978382735273a073984387a175a184a182a1a471a371
private theorem box27686_30_gram2652_checked : box27686_30_gram2652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2651_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2652_run (by decide +kernel)

private def box27686_30_gram2653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2651_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375967195718621762186b996b861a598a396a3978382737653635287a1a6218621a940974061a58193a27382735273a653914390436352537143a7a67587a3a9835273a07375a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2653_run0 : Option (Grid 12) := box27686_30_gram2653_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2653_run0_eq : (box27686_30_gram2651_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375967195718621762186b996b861a598a396a3978382737653635287a1a6218621a940974061a58193a27382735273a653914390436352537143a7a67587a3a9835273a07375a182a1a471a371)) = box27686_30_gram2653_run0 := by decide +kernel

private def box27686_30_gram2653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2653_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696756375967195718621762186b996b8))).map Grid.toRows)
private def box27686_30_gram2653_run32 : Option (Grid 12) := box27686_30_gram2653_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2653_run32_eq : (box27686_30_gram2653_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696756375967195718621762186b996b8)) = box27686_30_gram2653_run32 := by decide +kernel

private theorem box27686_30_gram2653_run : box27686_30_gram2651_right.bind (run row27686Orientation.signs 44 0x63b996b8b39898b696756375967195718621762186b996b861a598a396a3978382737653635287a1a6218621a940974061a58193a27382735273a653914390436352537143a7a67587a3a9835273a07375a182a1a471a371) = box27686_30_gram2653_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b696756375967195718621762186b996b861a598a396a3978382737653635287a1a6218621a940974061a58193a27382735273a653914390436352537143a7a67587a3a9835273a07375a182a1a471a371 box27686_30_gram2653_run0_eq (box27686_30_gram2653_run32_eq)

def box27686_30_gram2653 : Tree 12 := .close 44 0x63b996b8b39898b696756375967195718621762186b996b861a598a396a3978382737653635287a1a6218621a940974061a58193a27382735273a653914390436352537143a7a67587a3a9835273a07375a182a1a471a371
private theorem box27686_30_gram2653_checked : box27686_30_gram2653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2651_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2653_run (by decide +kernel)

def box27686_30_gram2651 : Tree 12 := .split 22 0x9840819384719840819321738073984390436372847140313270984084a787a38493a3715371437170319840 1 10 (125308936066736) box27686_30_gram2652 box27686_30_gram2653
private theorem box27686_30_gram2651_checked : box27686_30_gram2651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2647_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2651_run box27686_30_gram2651_left_eq box27686_30_gram2651_right_eq box27686_30_gram2652_checked box27686_30_gram2653_checked

def box27686_30_gram2647 : Tree 12 := .split 14 0x8073765363729731403184a787a3914375a1a471a371637143717031 3 7 (62869152204140) box27686_30_gram2648 box27686_30_gram2651
private theorem box27686_30_gram2647_checked : box27686_30_gram2647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2646_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2647_run box27686_30_gram2647_left_eq box27686_30_gram2647_right_eq box27686_30_gram2648_checked box27686_30_gram2651_checked

private def box27686_30_gram2654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2646_right.bind (run row27686Orientation.signs 14 0x63727051503132705371403143a787a3507387a175a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram2654_run0 : Option (Grid 12) := box27686_30_gram2654_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2654_run0_eq : (box27686_30_gram2646_right.bind (run row27686Orientation.signs 14 0x63727051503132705371403143a787a3507387a175a1a471a3717031)) = box27686_30_gram2654_run0 := by decide +kernel

private theorem box27686_30_gram2654_run : box27686_30_gram2646_right.bind (run row27686Orientation.signs 14 0x63727051503132705371403143a787a3507387a175a1a471a3717031) = box27686_30_gram2654_run0 :=
  box27686_30_gram2654_run0_eq

private def box27686_30_gram2654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2654_run0 0 0 3 7 (62869152204140) false).map Grid.toRows)
private def box27686_30_gram2654_left : Option (Grid 12) := box27686_30_gram2654_leftRows.map Grid.ofRows
private theorem box27686_30_gram2654_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2654_run0 0 0 3 7 (62869152204140) false = box27686_30_gram2654_left := by decide +kernel

private def box27686_30_gram2654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2654_run0 0 0 3 7 (62869152204140) true).map Grid.toRows)
private def box27686_30_gram2654_right : Option (Grid 12) := box27686_30_gram2654_rightRows.map Grid.ofRows
private theorem box27686_30_gram2654_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2654_run0 0 0 3 7 (62869152204140) true = box27686_30_gram2654_right := by decide +kernel

private def box27686_30_gram2655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2654_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632186b996b861758193967186217621984061758471762184a061a581932173765387a19731a6213270984061a58493a273827381732173a0738073a6539143904363527051503140313270984084a743a787a352738073a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram2655_run0 : Option (Grid 12) := box27686_30_gram2655_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2655_run0_eq : (box27686_30_gram2654_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632186b996b861758193967186217621984061758471762184a061a581932173765387a19731a6213270984061a58493a273827381732173a0738073a6539143904363527051503140313270984084a743a787a352738073a3715371437170313270)) = box27686_30_gram2655_run0 := by decide +kernel

private def box27686_30_gram2655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2655_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b6967186217621632186b996b861758193967186217621984061758471762184a061a5819321737653))).map Grid.toRows)
private def box27686_30_gram2655_run32 : Option (Grid 12) := box27686_30_gram2655_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2655_run32_eq : (box27686_30_gram2655_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b6967186217621632186b996b861758193967186217621984061758471762184a061a5819321737653)) = box27686_30_gram2655_run32 := by decide +kernel

private theorem box27686_30_gram2655_run : box27686_30_gram2654_left.bind (run row27686Orientation.signs 56 0x63b996b8b39898b6967186217621632186b996b861758193967186217621984061758471762184a061a581932173765387a19731a6213270984061a58493a273827381732173a0738073a6539143904363527051503140313270984084a743a787a352738073a3715371437170313270) = box27686_30_gram2655_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b6967186217621632186b996b861758193967186217621984061758471762184a061a581932173765387a19731a6213270984061a58493a273827381732173a0738073a6539143904363527051503140313270984084a743a787a352738073a3715371437170313270 box27686_30_gram2655_run0_eq (box27686_30_gram2655_run32_eq)

def box27686_30_gram2655 : Tree 12 := .close 56 0x63b996b8b39898b6967186217621632186b996b861758193967186217621984061758471762184a061a581932173765387a19731a6213270984061a58493a273827381732173a0738073a6539143904363527051503140313270984084a743a787a352738073a3715371437170313270
private theorem box27686_30_gram2655_checked : box27686_30_gram2655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2654_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2655_run (by decide +kernel)

private def box27686_30_gram2656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2654_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b6617596718621762186b996b8617596718621762161a5a621984061a58471a62161a58273807387a1a62161a58193a621984061a5a653765363528471973184a084938193a273527321738073914387a140313270984084a743a787a38173a0738073a072a371537143717031))).map Grid.toRows)
private def box27686_30_gram2656_run0 : Option (Grid 12) := box27686_30_gram2656_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2656_run0_eq : (box27686_30_gram2654_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b6617596718621762186b996b8617596718621762161a5a621984061a58471a62161a58273807387a1a62161a58193a621984061a5a653765363528471973184a084938193a273527321738073914387a140313270984084a743a787a38173a0738073a072a371537143717031)) = box27686_30_gram2656_run0 := by decide +kernel

private def box27686_30_gram2656_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2656_run0.bind (run row27686Orientation.signs 31 0x60828072607276816081826186b996b898b6617596718621762186b996b8617596718621762161a5a621984061a58471a62161a58273807387a1a62161a5))).map Grid.toRows)
private def box27686_30_gram2656_run32 : Option (Grid 12) := box27686_30_gram2656_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2656_run32_eq : (box27686_30_gram2656_run0.bind (run row27686Orientation.signs 31 0x60828072607276816081826186b996b898b6617596718621762186b996b8617596718621762161a5a621984061a58471a62161a58273807387a1a62161a5)) = box27686_30_gram2656_run32 := by decide +kernel

private theorem box27686_30_gram2656_run : box27686_30_gram2654_right.bind (run row27686Orientation.signs 63 0x60828072607276816081826186b996b898b6617596718621762186b996b8617596718621762161a5a621984061a58471a62161a58273807387a1a62161a58193a621984061a5a653765363528471973184a084938193a273527321738073914387a140313270984084a743a787a38173a0738073a072a371537143717031) = box27686_30_gram2656_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x60828072607276816081826186b996b898b6617596718621762186b996b8617596718621762161a5a621984061a58471a62161a58273807387a1a62161a58193a621984061a5a653765363528471973184a084938193a273527321738073914387a140313270984084a743a787a38173a0738073a072a371537143717031 box27686_30_gram2656_run0_eq (box27686_30_gram2656_run32_eq)

def box27686_30_gram2656 : Tree 12 := .close 63 0x60828072607276816081826186b996b898b6617596718621762186b996b8617596718621762161a5a621984061a58471a62161a58273807387a1a62161a58193a621984061a5a653765363528471973184a084938193a273527321738073914387a140313270984084a743a787a38173a0738073a072a371537143717031
private theorem box27686_30_gram2656_checked : box27686_30_gram2656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2654_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2656_run (by decide +kernel)

def box27686_30_gram2654 : Tree 12 := .split 14 0x63727051503132705371403143a787a3507387a175a1a471a3717031 3 7 (62869152204140) box27686_30_gram2655 box27686_30_gram2656
private theorem box27686_30_gram2654_checked : box27686_30_gram2654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2646_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2654_run box27686_30_gram2654_left_eq box27686_30_gram2654_right_eq box27686_30_gram2655_checked box27686_30_gram2656_checked

def box27686_30_gram2646 : Tree 12 := .split 3 0x43a7a471a371 1 7 (-62734214503372) box27686_30_gram2647 box27686_30_gram2654
theorem box27686_30_gram2646_checked : box27686_30_gram2646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2645_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2646_run box27686_30_gram2646_left_eq box27686_30_gram2646_right_eq box27686_30_gram2647_checked box27686_30_gram2654_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
