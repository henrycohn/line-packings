module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_24_gram1082_run : box27686_24_gram1081_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1081_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1081_left

private def box27686_24_gram1082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1081_left 0 0 3 7 (54727129396237) false).map Grid.toRows)
private def box27686_24_gram1082_left : Option (Grid 12) := box27686_24_gram1082_leftRows.map Grid.ofRows
private theorem box27686_24_gram1082_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1081_left 0 0 3 7 (54727129396237) false = box27686_24_gram1082_left := by decide +kernel

private def box27686_24_gram1082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1081_left 0 0 3 7 (54727129396237) true).map Grid.toRows)
private def box27686_24_gram1082_right : Option (Grid 12) := box27686_24_gram1082_rightRows.map Grid.ofRows
private theorem box27686_24_gram1082_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1081_left 0 0 3 7 (54727129396237) true = box27686_24_gram1082_right := by decide +kernel

private def box27686_24_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1082_left.bind (run row27686Orientation.signs 3 0x8173217387a1))).map Grid.toRows)
private def box27686_24_gram1083_run0 : Option (Grid 12) := box27686_24_gram1083_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1083_run0_eq : (box27686_24_gram1082_left.bind (run row27686Orientation.signs 3 0x8173217387a1)) = box27686_24_gram1083_run0 := by decide +kernel

private theorem box27686_24_gram1083_run : box27686_24_gram1082_left.bind (run row27686Orientation.signs 3 0x8173217387a1) = box27686_24_gram1083_run0 :=
  box27686_24_gram1083_run0_eq

private def box27686_24_gram1083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1083_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram1083_left : Option (Grid 12) := box27686_24_gram1083_leftRows.map Grid.ofRows
private theorem box27686_24_gram1083_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1083_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram1083_left := by decide +kernel

private def box27686_24_gram1083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1083_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram1083_right : Option (Grid 12) := box27686_24_gram1083_rightRows.map Grid.ofRows
private theorem box27686_24_gram1083_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1083_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram1083_right := by decide +kernel

private def box27686_24_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1083_left.bind (run row27686Orientation.signs 32 0x91738173217387a1847184939783817387a140319840321081732173807387a184a153714371321084a743a781732173637287a175a1a471a371703121303210))).map Grid.toRows)
private def box27686_24_gram1084_run0 : Option (Grid 12) := box27686_24_gram1084_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1084_run0_eq : (box27686_24_gram1083_left.bind (run row27686Orientation.signs 32 0x91738173217387a1847184939783817387a140319840321081732173807387a184a153714371321084a743a781732173637287a175a1a471a371703121303210)) = box27686_24_gram1084_run0 := by decide +kernel

private theorem box27686_24_gram1084_run : box27686_24_gram1083_left.bind (run row27686Orientation.signs 32 0x91738173217387a1847184939783817387a140319840321081732173807387a184a153714371321084a743a781732173637287a175a1a471a371703121303210) = box27686_24_gram1084_run0 :=
  box27686_24_gram1084_run0_eq

private def box27686_24_gram1084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1084_run0 0 0 1 10 (83406183512805) false).map Grid.toRows)
private def box27686_24_gram1084_left : Option (Grid 12) := box27686_24_gram1084_leftRows.map Grid.ofRows
private theorem box27686_24_gram1084_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1084_run0 0 0 1 10 (83406183512805) false = box27686_24_gram1084_left := by decide +kernel

private def box27686_24_gram1084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1084_run0 0 0 1 10 (83406183512805) true).map Grid.toRows)
private def box27686_24_gram1084_right : Option (Grid 12) := box27686_24_gram1084_rightRows.map Grid.ofRows
private theorem box27686_24_gram1084_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1084_run0 0 0 1 10 (83406183512805) true = box27686_24_gram1084_right := by decide +kernel

private def box27686_24_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1084_left.bind (run row27686Orientation.signs 32 0x826186b961a996b896a586a561a5a685a9749573a653635285a1537195418541973198409174a9839783827352738173807387a175a184a154a1a471a3713210))).map Grid.toRows)
private def box27686_24_gram1085_run0 : Option (Grid 12) := box27686_24_gram1085_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1085_run0_eq : (box27686_24_gram1084_left.bind (run row27686Orientation.signs 32 0x826186b961a996b896a586a561a5a685a9749573a653635285a1537195418541973198409174a9839783827352738173807387a175a184a154a1a471a3713210)) = box27686_24_gram1085_run0 := by decide +kernel

private theorem box27686_24_gram1085_run : box27686_24_gram1084_left.bind (run row27686Orientation.signs 32 0x826186b961a996b896a586a561a5a685a9749573a653635285a1537195418541973198409174a9839783827352738173807387a175a184a154a1a471a3713210) = box27686_24_gram1085_run0 :=
  box27686_24_gram1085_run0_eq

def box27686_24_gram1085 : Tree 12 := .close 32 0x826186b961a996b896a586a561a5a685a9749573a653635285a1537195418541973198409174a9839783827352738173807387a175a184a154a1a471a3713210
private theorem box27686_24_gram1085_checked : box27686_24_gram1085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1084_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1085_run (by decide +kernel)

private def box27686_24_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1084_right.bind (run row27686Orientation.signs 32 0x2186617582658673827381736182763287a1321086b963b996b8b39896a586a5a97497839573857381732173a65376536352615287a15371954185419731984032109174a98397838273527381732173807387a175a154a1a471a3713210))).map Grid.toRows)
private def box27686_24_gram1086_run0 : Option (Grid 12) := box27686_24_gram1086_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1086_run0_eq : (box27686_24_gram1084_right.bind (run row27686Orientation.signs 32 0x2186617582658673827381736182763287a1321086b963b996b8b39896a586a5a97497839573857381732173a65376536352615287a15371954185419731984032109174a98397838273527381732173807387a175a154a1a471a3713210)) = box27686_24_gram1086_run0 := by decide +kernel

private def box27686_24_gram1086_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1086_run0.bind (run row27686Orientation.signs 15 0x2186617582658673827381736182763287a1321086b963b996b8b39896a5))).map Grid.toRows)
private def box27686_24_gram1086_run32 : Option (Grid 12) := box27686_24_gram1086_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1086_run32_eq : (box27686_24_gram1086_run0.bind (run row27686Orientation.signs 15 0x2186617582658673827381736182763287a1321086b963b996b8b39896a5)) = box27686_24_gram1086_run32 := by decide +kernel

private theorem box27686_24_gram1086_run : box27686_24_gram1084_right.bind (run row27686Orientation.signs 47 0x2186617582658673827381736182763287a1321086b963b996b8b39896a586a5a97497839573857381732173a65376536352615287a15371954185419731984032109174a98397838273527381732173807387a175a154a1a471a3713210) = box27686_24_gram1086_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x2186617582658673827381736182763287a1321086b963b996b8b39896a586a5a97497839573857381732173a65376536352615287a15371954185419731984032109174a98397838273527381732173807387a175a154a1a471a3713210 box27686_24_gram1086_run0_eq (box27686_24_gram1086_run32_eq)

def box27686_24_gram1086 : Tree 12 := .close 47 0x2186617582658673827381736182763287a1321086b963b996b8b39896a586a5a97497839573857381732173a65376536352615287a15371954185419731984032109174a98397838273527381732173807387a175a154a1a471a3713210
private theorem box27686_24_gram1086_checked : box27686_24_gram1086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1084_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1086_run (by decide +kernel)

def box27686_24_gram1084 : Tree 12 := .split 32 0x91738173217387a1847184939783817387a140319840321081732173807387a184a153714371321084a743a781732173637287a175a1a471a371703121303210 1 10 (83406183512805) box27686_24_gram1085 box27686_24_gram1086
private theorem box27686_24_gram1084_checked : box27686_24_gram1084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1083_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1084_run box27686_24_gram1084_left_eq box27686_24_gram1084_right_eq box27686_24_gram1085_checked box27686_24_gram1086_checked

private def box27686_24_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1083_right.bind (run row27686Orientation.signs 32 0x76212130321061a581732173a653635287a185712130321052732130321021732130321081732173765353712130632032102173607287a175a1a371703121303210))).map Grid.toRows)
private def box27686_24_gram1087_run0 : Option (Grid 12) := box27686_24_gram1087_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1087_run0_eq : (box27686_24_gram1083_right.bind (run row27686Orientation.signs 32 0x76212130321061a581732173a653635287a185712130321052732130321021732130321081732173765353712130632032102173607287a175a1a371703121303210)) = box27686_24_gram1087_run0 := by decide +kernel

private def box27686_24_gram1087_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1087_run0.bind (run row27686Orientation.signs 1 0x7621))).map Grid.toRows)
private def box27686_24_gram1087_run32 : Option (Grid 12) := box27686_24_gram1087_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1087_run32_eq : (box27686_24_gram1087_run0.bind (run row27686Orientation.signs 1 0x7621)) = box27686_24_gram1087_run32 := by decide +kernel

private theorem box27686_24_gram1087_run : box27686_24_gram1083_right.bind (run row27686Orientation.signs 33 0x76212130321061a581732173a653635287a185712130321052732130321021732130321081732173765353712130632032102173607287a175a1a371703121303210) = box27686_24_gram1087_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x76212130321061a581732173a653635287a185712130321052732130321021732130321081732173765353712130632032102173607287a175a1a371703121303210 box27686_24_gram1087_run0_eq (box27686_24_gram1087_run32_eq)

private def box27686_24_gram1087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1087_run32 0 0 1 10 (83406183512805) false).map Grid.toRows)
private def box27686_24_gram1087_left : Option (Grid 12) := box27686_24_gram1087_leftRows.map Grid.ofRows
private theorem box27686_24_gram1087_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1087_run32 0 0 1 10 (83406183512805) false = box27686_24_gram1087_left := by decide +kernel

private def box27686_24_gram1087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1087_run32 0 0 1 10 (83406183512805) true).map Grid.toRows)
private def box27686_24_gram1087_right : Option (Grid 12) := box27686_24_gram1087_rightRows.map Grid.ofRows
private theorem box27686_24_gram1087_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1087_run32 0 0 1 10 (83406183512805) true = box27686_24_gram1087_right := by decide +kernel

private def box27686_24_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1087_left.bind (run row27686Orientation.signs 14 0x8562865285a1528685738273527387a1537186218273817387a175a1))).map Grid.toRows)
private def box27686_24_gram1088_run0 : Option (Grid 12) := box27686_24_gram1088_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1088_run0_eq : (box27686_24_gram1087_left.bind (run row27686Orientation.signs 14 0x8562865285a1528685738273527387a1537186218273817387a175a1)) = box27686_24_gram1088_run0 := by decide +kernel

private theorem box27686_24_gram1088_run : box27686_24_gram1087_left.bind (run row27686Orientation.signs 14 0x8562865285a1528685738273527387a1537186218273817387a175a1) = box27686_24_gram1088_run0 :=
  box27686_24_gram1088_run0_eq

def box27686_24_gram1088 : Tree 12 := .close 14 0x8562865285a1528685738273527387a1537186218273817387a175a1
private theorem box27686_24_gram1088_checked : box27686_24_gram1088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1087_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1088_run (by decide +kernel)

private def box27686_24_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1087_right.bind (run row27686Orientation.signs 32 0x7352537175215286857685738273763287a18671762163a861a5a6856175857352738173635287a15371a6218621762161a5a68561758573a27382735273817387a185a175a1a371))).map Grid.toRows)
private def box27686_24_gram1089_run0 : Option (Grid 12) := box27686_24_gram1089_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1089_run0_eq : (box27686_24_gram1087_right.bind (run row27686Orientation.signs 32 0x7352537175215286857685738273763287a18671762163a861a5a6856175857352738173635287a15371a6218621762161a5a68561758573a27382735273817387a185a175a1a371)) = box27686_24_gram1089_run0 := by decide +kernel

private def box27686_24_gram1089_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1089_run0.bind (run row27686Orientation.signs 4 0x7352537175215286))).map Grid.toRows)
private def box27686_24_gram1089_run32 : Option (Grid 12) := box27686_24_gram1089_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1089_run32_eq : (box27686_24_gram1089_run0.bind (run row27686Orientation.signs 4 0x7352537175215286)) = box27686_24_gram1089_run32 := by decide +kernel

private theorem box27686_24_gram1089_run : box27686_24_gram1087_right.bind (run row27686Orientation.signs 36 0x7352537175215286857685738273763287a18671762163a861a5a6856175857352738173635287a15371a6218621762161a5a68561758573a27382735273817387a185a175a1a371) = box27686_24_gram1089_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x7352537175215286857685738273763287a18671762163a861a5a6856175857352738173635287a15371a6218621762161a5a68561758573a27382735273817387a185a175a1a371 box27686_24_gram1089_run0_eq (box27686_24_gram1089_run32_eq)

def box27686_24_gram1089 : Tree 12 := .close 36 0x7352537175215286857685738273763287a18671762163a861a5a6856175857352738173635287a15371a6218621762161a5a68561758573a27382735273817387a185a175a1a371
private theorem box27686_24_gram1089_checked : box27686_24_gram1089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1087_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1089_run (by decide +kernel)

def box27686_24_gram1087 : Tree 12 := .split 33 0x76212130321061a581732173a653635287a185712130321052732130321021732130321081732173765353712130632032102173607287a175a1a371703121303210 1 10 (83406183512805) box27686_24_gram1088 box27686_24_gram1089
private theorem box27686_24_gram1087_checked : box27686_24_gram1087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1083_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1087_run box27686_24_gram1087_left_eq box27686_24_gram1087_right_eq box27686_24_gram1088_checked box27686_24_gram1089_checked

def box27686_24_gram1083 : Tree 12 := .split 3 0x8173217387a1 1 7 (-37951765890128) box27686_24_gram1084 box27686_24_gram1087
private theorem box27686_24_gram1083_checked : box27686_24_gram1083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1082_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1083_run box27686_24_gram1083_left_eq box27686_24_gram1083_right_eq box27686_24_gram1084_checked box27686_24_gram1087_checked

private def box27686_24_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1082_right.bind (run row27686Orientation.signs 4 0x2173321021732130))).map Grid.toRows)
private def box27686_24_gram1090_run0 : Option (Grid 12) := box27686_24_gram1090_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1090_run0_eq : (box27686_24_gram1082_right.bind (run row27686Orientation.signs 4 0x2173321021732130)) = box27686_24_gram1090_run0 := by decide +kernel

private theorem box27686_24_gram1090_run : box27686_24_gram1082_right.bind (run row27686Orientation.signs 4 0x2173321021732130) = box27686_24_gram1090_run0 :=
  box27686_24_gram1090_run0_eq

private def box27686_24_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1090_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram1090_left : Option (Grid 12) := box27686_24_gram1090_leftRows.map Grid.ofRows
private theorem box27686_24_gram1090_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1090_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram1090_left := by decide +kernel

private def box27686_24_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1090_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram1090_right : Option (Grid 12) := box27686_24_gram1090_rightRows.map Grid.ofRows
private theorem box27686_24_gram1090_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1090_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram1090_right := by decide +kernel

private def box27686_24_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1090_left.bind (run row27686Orientation.signs 32 0x9174819397839173807387a1917481939783917387a1917481939783917387a181939174978387a18193917391749783637287a181939173984091748493978380737653637287a184a140319840849384738173217387a1537143713270983043a781738073607287a175a1a471a3717031))).map Grid.toRows)
private def box27686_24_gram1091_run0 : Option (Grid 12) := box27686_24_gram1091_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1091_run0_eq : (box27686_24_gram1090_left.bind (run row27686Orientation.signs 32 0x9174819397839173807387a1917481939783917387a1917481939783917387a181939174978387a18193917391749783637287a181939173984091748493978380737653637287a184a140319840849384738173217387a1537143713270983043a781738073607287a175a1a471a3717031)) = box27686_24_gram1091_run0 := by decide +kernel

private def box27686_24_gram1091_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1091_run0.bind (run row27686Orientation.signs 25 0x9174819397839173807387a1917481939783917387a1917481939783917387a181939174978387a181939173917497836372))).map Grid.toRows)
private def box27686_24_gram1091_run32 : Option (Grid 12) := box27686_24_gram1091_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1091_run32_eq : (box27686_24_gram1091_run0.bind (run row27686Orientation.signs 25 0x9174819397839173807387a1917481939783917387a1917481939783917387a181939174978387a181939173917497836372)) = box27686_24_gram1091_run32 := by decide +kernel

private theorem box27686_24_gram1091_run : box27686_24_gram1090_left.bind (run row27686Orientation.signs 57 0x9174819397839173807387a1917481939783917387a1917481939783917387a181939174978387a18193917391749783637287a181939173984091748493978380737653637287a184a140319840849384738173217387a1537143713270983043a781738073607287a175a1a471a3717031) = box27686_24_gram1091_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x9174819397839173807387a1917481939783917387a1917481939783917387a181939174978387a18193917391749783637287a181939173984091748493978380737653637287a184a140319840849384738173217387a1537143713270983043a781738073607287a175a1a471a3717031 box27686_24_gram1091_run0_eq (box27686_24_gram1091_run32_eq)

private def box27686_24_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1091_run32 0 0 1 10 (83406183512805) false).map Grid.toRows)
private def box27686_24_gram1091_left : Option (Grid 12) := box27686_24_gram1091_leftRows.map Grid.ofRows
private theorem box27686_24_gram1091_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1091_run32 0 0 1 10 (83406183512805) false = box27686_24_gram1091_left := by decide +kernel

private def box27686_24_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1091_run32 0 0 1 10 (83406183512805) true).map Grid.toRows)
private def box27686_24_gram1091_right : Option (Grid 12) := box27686_24_gram1091_rightRows.map Grid.ofRows
private theorem box27686_24_gram1091_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1091_run32 0 0 1 10 (83406183512805) true = box27686_24_gram1091_right := by decide +kernel

private def box27686_24_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1091_left.bind (run row27686Orientation.signs 32 0x64316480618086b961a960a996b896a5a695a685a974917497838673957381738073a6536352763287a185a1a481a0819541973190318490984086b963b996b8b39896a586a564a5a97491748193978395738573527391738073a6537653635287a185a18471547153719541973190318490984091748193a983978352739173a073807387a175a184a154a18571a471a37190319840))).map Grid.toRows)
private def box27686_24_gram1092_run0 : Option (Grid 12) := box27686_24_gram1092_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1092_run0_eq : (box27686_24_gram1091_left.bind (run row27686Orientation.signs 32 0x64316480618086b961a960a996b896a5a695a685a974917497838673957381738073a6536352763287a185a1a481a0819541973190318490984086b963b996b8b39896a586a564a5a97491748193978395738573527391738073a6537653635287a185a18471547153719541973190318490984091748193a983978352739173a073807387a175a184a154a18571a471a37190319840)) = box27686_24_gram1092_run0 := by decide +kernel

private def box27686_24_gram1092_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1092_run0.bind (run row27686Orientation.signs 32 0x64316480618086b961a960a996b896a5a695a685a974917497838673957381738073a6536352763287a185a1a481a0819541973190318490984086b963b996b8b39896a586a564a5a974917481939783957385735273))).map Grid.toRows)
private def box27686_24_gram1092_run32 : Option (Grid 12) := box27686_24_gram1092_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1092_run32_eq : (box27686_24_gram1092_run0.bind (run row27686Orientation.signs 32 0x64316480618086b961a960a996b896a5a695a685a974917497838673957381738073a6536352763287a185a1a481a0819541973190318490984086b963b996b8b39896a586a564a5a974917481939783957385735273)) = box27686_24_gram1092_run32 := by decide +kernel

private def box27686_24_gram1092_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1092_run32.bind (run row27686Orientation.signs 11 0x64316480618086b961a960a996b896a5a695a685a974))).map Grid.toRows)
private def box27686_24_gram1092_run64 : Option (Grid 12) := box27686_24_gram1092_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1092_run64_eq : (box27686_24_gram1092_run32.bind (run row27686Orientation.signs 11 0x64316480618086b961a960a996b896a5a695a685a974)) = box27686_24_gram1092_run64 := by decide +kernel

private theorem box27686_24_gram1092_run : box27686_24_gram1091_left.bind (run row27686Orientation.signs 75 0x64316480618086b961a960a996b896a5a695a685a974917497838673957381738073a6536352763287a185a1a481a0819541973190318490984086b963b996b8b39896a586a564a5a97491748193978395738573527391738073a6537653635287a185a18471547153719541973190318490984091748193a983978352739173a073807387a175a184a154a18571a471a37190319840) = box27686_24_gram1092_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x64316480618086b961a960a996b896a5a695a685a974917497838673957381738073a6536352763287a185a1a481a0819541973190318490984086b963b996b8b39896a586a564a5a97491748193978395738573527391738073a6537653635287a185a18471547153719541973190318490984091748193a983978352739173a073807387a175a184a154a18571a471a37190319840 box27686_24_gram1092_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x64316480618086b961a960a996b896a5a695a685a974917497838673957381738073a6536352763287a185a1a481a0819541973190318490984086b963b996b8b39896a586a564a5a974917481939783957385735273 box27686_24_gram1092_run32_eq (box27686_24_gram1092_run64_eq))

def box27686_24_gram1092 : Tree 12 := .close 75 0x64316480618086b961a960a996b896a5a695a685a974917497838673957381738073a6536352763287a185a1a481a0819541973190318490984086b963b996b8b39896a586a564a5a97491748193978395738573527391738073a6537653635287a185a18471547153719541973190318490984091748193a983978352739173a073807387a175a184a154a18571a471a37190319840
private theorem box27686_24_gram1092_checked : box27686_24_gram1092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1091_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1092_run (by decide +kernel)

private def box27686_24_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1091_right.bind (run row27686Orientation.signs 32 0x71966175917497837632967163b996b8b398619786756175763287a1984063b996b8b398857184718541973190318621984061a5917481939783827391738073a653635287a18471547153719174819397835273917387a175a1a37190319840))).map Grid.toRows)
private def box27686_24_gram1093_run0 : Option (Grid 12) := box27686_24_gram1093_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1093_run0_eq : (box27686_24_gram1091_right.bind (run row27686Orientation.signs 32 0x71966175917497837632967163b996b8b398619786756175763287a1984063b996b8b398857184718541973190318621984061a5917481939783827391738073a653635287a18471547153719174819397835273917387a175a1a37190319840)) = box27686_24_gram1093_run0 := by decide +kernel

private def box27686_24_gram1093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1093_run0.bind (run row27686Orientation.signs 16 0x71966175917497837632967163b996b8b398619786756175763287a1984063b9))).map Grid.toRows)
private def box27686_24_gram1093_run32 : Option (Grid 12) := box27686_24_gram1093_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1093_run32_eq : (box27686_24_gram1093_run0.bind (run row27686Orientation.signs 16 0x71966175917497837632967163b996b8b398619786756175763287a1984063b9)) = box27686_24_gram1093_run32 := by decide +kernel

private theorem box27686_24_gram1093_run : box27686_24_gram1091_right.bind (run row27686Orientation.signs 48 0x71966175917497837632967163b996b8b398619786756175763287a1984063b996b8b398857184718541973190318621984061a5917481939783827391738073a653635287a18471547153719174819397835273917387a175a1a37190319840) = box27686_24_gram1093_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x71966175917497837632967163b996b8b398619786756175763287a1984063b996b8b398857184718541973190318621984061a5917481939783827391738073a653635287a18471547153719174819397835273917387a175a1a37190319840 box27686_24_gram1093_run0_eq (box27686_24_gram1093_run32_eq)

def box27686_24_gram1093 : Tree 12 := .close 48 0x71966175917497837632967163b996b8b398619786756175763287a1984063b996b8b398857184718541973190318621984061a5917481939783827391738073a653635287a18471547153719174819397835273917387a175a1a37190319840
private theorem box27686_24_gram1093_checked : box27686_24_gram1093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1091_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1093_run (by decide +kernel)

def box27686_24_gram1091 : Tree 12 := .split 57 0x9174819397839173807387a1917481939783917387a1917481939783917387a181939174978387a18193917391749783637287a181939173984091748493978380737653637287a184a140319840849384738173217387a1537143713270983043a781738073607287a175a1a471a3717031 1 10 (83406183512805) box27686_24_gram1092 box27686_24_gram1093
private theorem box27686_24_gram1091_checked : box27686_24_gram1091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1090_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1091_run box27686_24_gram1091_left_eq box27686_24_gram1091_right_eq box27686_24_gram1092_checked box27686_24_gram1093_checked

private def box27686_24_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1090_right.bind (run row27686Orientation.signs 26 0x321021303210817387a12130321021303210817387a12130321081732173637287a15371213032108173217387a175a121303210))).map Grid.toRows)
private def box27686_24_gram1094_run0 : Option (Grid 12) := box27686_24_gram1094_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1094_run0_eq : (box27686_24_gram1090_right.bind (run row27686Orientation.signs 26 0x321021303210817387a12130321021303210817387a12130321081732173637287a15371213032108173217387a175a121303210)) = box27686_24_gram1094_run0 := by decide +kernel

private theorem box27686_24_gram1094_run : box27686_24_gram1090_right.bind (run row27686Orientation.signs 26 0x321021303210817387a12130321021303210817387a12130321081732173637287a15371213032108173217387a175a121303210) = box27686_24_gram1094_run0 :=
  box27686_24_gram1094_run0_eq

private def box27686_24_gram1094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1094_run0 0 0 1 10 (83406183512805) false).map Grid.toRows)
private def box27686_24_gram1094_left : Option (Grid 12) := box27686_24_gram1094_leftRows.map Grid.ofRows
private theorem box27686_24_gram1094_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1094_run0 0 0 1 10 (83406183512805) false = box27686_24_gram1094_left := by decide +kernel

private def box27686_24_gram1094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1094_run0 0 0 1 10 (83406183512805) true).map Grid.toRows)
private def box27686_24_gram1094_right : Option (Grid 12) := box27686_24_gram1094_rightRows.map Grid.ofRows
private theorem box27686_24_gram1094_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1094_run0 0 0 1 10 (83406183512805) true = box27686_24_gram1094_right := by decide +kernel

private def box27686_24_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1094_left.bind (run row27686Orientation.signs 32 0x826582738753856282616187528685766175867363527632638752868673857382736352763287a163a886a5a685857352738173a6537653635287a185a1857153715273817387a175a1a371))).map Grid.toRows)
private def box27686_24_gram1095_run0 : Option (Grid 12) := box27686_24_gram1095_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1095_run0_eq : (box27686_24_gram1094_left.bind (run row27686Orientation.signs 32 0x826582738753856282616187528685766175867363527632638752868673857382736352763287a163a886a5a685857352738173a6537653635287a185a1857153715273817387a175a1a371)) = box27686_24_gram1095_run0 := by decide +kernel

private def box27686_24_gram1095_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1095_run0.bind (run row27686Orientation.signs 6 0x826582738753856282616187))).map Grid.toRows)
private def box27686_24_gram1095_run32 : Option (Grid 12) := box27686_24_gram1095_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1095_run32_eq : (box27686_24_gram1095_run0.bind (run row27686Orientation.signs 6 0x826582738753856282616187)) = box27686_24_gram1095_run32 := by decide +kernel

private theorem box27686_24_gram1095_run : box27686_24_gram1094_left.bind (run row27686Orientation.signs 38 0x826582738753856282616187528685766175867363527632638752868673857382736352763287a163a886a5a685857352738173a6537653635287a185a1857153715273817387a175a1a371) = box27686_24_gram1095_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x826582738753856282616187528685766175867363527632638752868673857382736352763287a163a886a5a685857352738173a6537653635287a185a1857153715273817387a175a1a371 box27686_24_gram1095_run0_eq (box27686_24_gram1095_run32_eq)

def box27686_24_gram1095 : Tree 12 := .close 38 0x826582738753856282616187528685766175867363527632638752868673857382736352763287a163a886a5a685857352738173a6537653635287a185a1857153715273817387a175a1a371
private theorem box27686_24_gram1095_checked : box27686_24_gram1095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1094_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1095_run (by decide +kernel)

private def box27686_24_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1094_right.bind (run row27686Orientation.signs 32 0x63a861757632a62163a861757632a62163a861757632a62163a861757632a62163a86175a621762161a5a6856175857387a18671762161a5a68561758573817387a1762161758173762161a5a6856175857376216175635287a1762161a5a685857352738173a6537653635287a15371a2735273817387a175a1a371))).map Grid.toRows)
private def box27686_24_gram1096_run0 : Option (Grid 12) := box27686_24_gram1096_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1096_run0_eq : (box27686_24_gram1094_right.bind (run row27686Orientation.signs 32 0x63a861757632a62163a861757632a62163a861757632a62163a861757632a62163a86175a621762161a5a6856175857387a18671762161a5a68561758573817387a1762161758173762161a5a6856175857376216175635287a1762161a5a685857352738173a6537653635287a15371a2735273817387a175a1a371)) = box27686_24_gram1096_run0 := by decide +kernel

private def box27686_24_gram1096_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1096_run0.bind (run row27686Orientation.signs 30 0x63a861757632a62163a861757632a62163a861757632a62163a861757632a62163a86175a621762161a5a6856175857387a18671762161a5a6856175))).map Grid.toRows)
private def box27686_24_gram1096_run32 : Option (Grid 12) := box27686_24_gram1096_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1096_run32_eq : (box27686_24_gram1096_run0.bind (run row27686Orientation.signs 30 0x63a861757632a62163a861757632a62163a861757632a62163a861757632a62163a86175a621762161a5a6856175857387a18671762161a5a6856175)) = box27686_24_gram1096_run32 := by decide +kernel

private theorem box27686_24_gram1096_run : box27686_24_gram1094_right.bind (run row27686Orientation.signs 62 0x63a861757632a62163a861757632a62163a861757632a62163a861757632a62163a86175a621762161a5a6856175857387a18671762161a5a68561758573817387a1762161758173762161a5a6856175857376216175635287a1762161a5a685857352738173a6537653635287a15371a2735273817387a175a1a371) = box27686_24_gram1096_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x63a861757632a62163a861757632a62163a861757632a62163a861757632a62163a86175a621762161a5a6856175857387a18671762161a5a68561758573817387a1762161758173762161a5a6856175857376216175635287a1762161a5a685857352738173a6537653635287a15371a2735273817387a175a1a371 box27686_24_gram1096_run0_eq (box27686_24_gram1096_run32_eq)

private def box27686_24_gram1096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1096_run32 0 0 3 7 (60637848726196) false).map Grid.toRows)
private def box27686_24_gram1096_left : Option (Grid 12) := box27686_24_gram1096_leftRows.map Grid.ofRows
private theorem box27686_24_gram1096_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1096_run32 0 0 3 7 (60637848726196) false = box27686_24_gram1096_left := by decide +kernel

private def box27686_24_gram1096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1096_run32 0 0 3 7 (60637848726196) true).map Grid.toRows)
private def box27686_24_gram1096_right : Option (Grid 12) := box27686_24_gram1096_rightRows.map Grid.ofRows
private theorem box27686_24_gram1096_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1096_run32 0 0 3 7 (60637848726196) true = box27686_24_gram1096_right := by decide +kernel

private def box27686_24_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1096_left.bind (run row27686Orientation.signs 20 0x85628652826152866175857382735273763287a1867176212130321061a5a6858573817321735371))).map Grid.toRows)
private def box27686_24_gram1097_run0 : Option (Grid 12) := box27686_24_gram1097_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1097_run0_eq : (box27686_24_gram1096_left.bind (run row27686Orientation.signs 20 0x85628652826152866175857382735273763287a1867176212130321061a5a6858573817321735371)) = box27686_24_gram1097_run0 := by decide +kernel

private theorem box27686_24_gram1097_run : box27686_24_gram1096_left.bind (run row27686Orientation.signs 20 0x85628652826152866175857382735273763287a1867176212130321061a5a6858573817321735371) = box27686_24_gram1097_run0 :=
  box27686_24_gram1097_run0_eq

def box27686_24_gram1097 : Tree 12 := .close 20 0x85628652826152866175857382735273763287a1867176212130321061a5a6858573817321735371
private theorem box27686_24_gram1097_checked : box27686_24_gram1097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1096_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1097_run (by decide +kernel)

private def box27686_24_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1096_right.bind (run row27686Orientation.signs 32 0x756276527532768132105286857661758573827381732173763287a186717621321063a861a5a68561758573817321736352763287a1a621321063a861a5a68561758573a27352738173217363527632a3715371a621))).map Grid.toRows)
private def box27686_24_gram1098_run0 : Option (Grid 12) := box27686_24_gram1098_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1098_run0_eq : (box27686_24_gram1096_right.bind (run row27686Orientation.signs 32 0x756276527532768132105286857661758573827381732173763287a186717621321063a861a5a68561758573817321736352763287a1a621321063a861a5a68561758573a27352738173217363527632a3715371a621)) = box27686_24_gram1098_run0 := by decide +kernel

private def box27686_24_gram1098_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1098_run0.bind (run row27686Orientation.signs 11 0x75627652753276813210528685766175857382738173))).map Grid.toRows)
private def box27686_24_gram1098_run32 : Option (Grid 12) := box27686_24_gram1098_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1098_run32_eq : (box27686_24_gram1098_run0.bind (run row27686Orientation.signs 11 0x75627652753276813210528685766175857382738173)) = box27686_24_gram1098_run32 := by decide +kernel

private theorem box27686_24_gram1098_run : box27686_24_gram1096_right.bind (run row27686Orientation.signs 43 0x756276527532768132105286857661758573827381732173763287a186717621321063a861a5a68561758573817321736352763287a1a621321063a861a5a68561758573a27352738173217363527632a3715371a621) = box27686_24_gram1098_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x756276527532768132105286857661758573827381732173763287a186717621321063a861a5a68561758573817321736352763287a1a621321063a861a5a68561758573a27352738173217363527632a3715371a621 box27686_24_gram1098_run0_eq (box27686_24_gram1098_run32_eq)

def box27686_24_gram1098 : Tree 12 := .close 43 0x756276527532768132105286857661758573827381732173763287a186717621321063a861a5a68561758573817321736352763287a1a621321063a861a5a68561758573a27352738173217363527632a3715371a621
private theorem box27686_24_gram1098_checked : box27686_24_gram1098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1096_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1098_run (by decide +kernel)

def box27686_24_gram1096 : Tree 12 := .split 62 0x63a861757632a62163a861757632a62163a861757632a62163a861757632a62163a86175a621762161a5a6856175857387a18671762161a5a68561758573817387a1762161758173762161a5a6856175857376216175635287a1762161a5a685857352738173a6537653635287a15371a2735273817387a175a1a371 3 7 (60637848726196) box27686_24_gram1097 box27686_24_gram1098
private theorem box27686_24_gram1096_checked : box27686_24_gram1096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1094_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1096_run box27686_24_gram1096_left_eq box27686_24_gram1096_right_eq box27686_24_gram1097_checked box27686_24_gram1098_checked

def box27686_24_gram1094 : Tree 12 := .split 26 0x321021303210817387a12130321021303210817387a12130321081732173637287a15371213032108173217387a175a121303210 1 10 (83406183512805) box27686_24_gram1095 box27686_24_gram1096
private theorem box27686_24_gram1094_checked : box27686_24_gram1094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1090_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1094_run box27686_24_gram1094_left_eq box27686_24_gram1094_right_eq box27686_24_gram1095_checked box27686_24_gram1096_checked

def box27686_24_gram1090 : Tree 12 := .split 4 0x2173321021732130 1 7 (-37951765890128) box27686_24_gram1091 box27686_24_gram1094
private theorem box27686_24_gram1090_checked : box27686_24_gram1090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1082_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1090_run box27686_24_gram1090_left_eq box27686_24_gram1090_right_eq box27686_24_gram1091_checked box27686_24_gram1094_checked

def box27686_24_gram1082 : Tree 12 := .split 0 0x0 3 7 (54727129396237) box27686_24_gram1083 box27686_24_gram1090
theorem box27686_24_gram1082_checked : box27686_24_gram1082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1081_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1082_run box27686_24_gram1082_left_eq box27686_24_gram1082_right_eq box27686_24_gram1083_checked box27686_24_gram1090_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
