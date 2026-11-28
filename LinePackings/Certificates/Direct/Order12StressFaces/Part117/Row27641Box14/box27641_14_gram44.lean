module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box14.Bounds

/-! # Gram checks for row 27641 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27641_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram8_right.bind (run row27641Orientation.signs 2 0x853196b1))).map Grid.toRows)
private def box27641_14_gram44_run0 : Option (Grid 12) := box27641_14_gram44_run0Rows.map Grid.ofRows
private theorem box27641_14_gram44_run0_eq : (box27641_14_gram8_right.bind (run row27641Orientation.signs 2 0x853196b1)) = box27641_14_gram44_run0 := by decide +kernel

private theorem box27641_14_gram44_run : box27641_14_gram8_right.bind (run row27641Orientation.signs 2 0x853196b1) = box27641_14_gram44_run0 :=
  box27641_14_gram44_run0_eq

private def box27641_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram44_run0 0 0 5 9 (-66839662210110) false).map Grid.toRows)
private def box27641_14_gram44_left : Option (Grid 12) := box27641_14_gram44_leftRows.map Grid.ofRows
private theorem box27641_14_gram44_left_eq : splitChild? row27641Orientation.signs box27641_14_gram44_run0 0 0 5 9 (-66839662210110) false = box27641_14_gram44_left := by decide +kernel

private def box27641_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram44_run0 0 0 5 9 (-66839662210110) true).map Grid.toRows)
private def box27641_14_gram44_right : Option (Grid 12) := box27641_14_gram44_rightRows.map Grid.ofRows
private theorem box27641_14_gram44_right_eq : splitChild? row27641Orientation.signs box27641_14_gram44_run0 0 0 5 9 (-66839662210110) true = box27641_14_gram44_right := by decide +kernel

private def box27641_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram44_left.bind (run row27641Orientation.signs 15 0x762171937398a89797a8a89797a8a897a84171a5b195a195619481939153))).map Grid.toRows)
private def box27641_14_gram45_run0 : Option (Grid 12) := box27641_14_gram45_run0Rows.map Grid.ofRows
private theorem box27641_14_gram45_run0_eq : (box27641_14_gram44_left.bind (run row27641Orientation.signs 15 0x762171937398a89797a8a89797a8a897a84171a5b195a195619481939153)) = box27641_14_gram45_run0 := by decide +kernel

private theorem box27641_14_gram45_run : box27641_14_gram44_left.bind (run row27641Orientation.signs 15 0x762171937398a89797a8a89797a8a897a84171a5b195a195619481939153) = box27641_14_gram45_run0 :=
  box27641_14_gram45_run0_eq

private def box27641_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram45_run0 0 0 1 9 (151305120545396) false).map Grid.toRows)
private def box27641_14_gram45_left : Option (Grid 12) := box27641_14_gram45_leftRows.map Grid.ofRows
private theorem box27641_14_gram45_left_eq : splitChild? row27641Orientation.signs box27641_14_gram45_run0 0 0 1 9 (151305120545396) false = box27641_14_gram45_left := by decide +kernel

private def box27641_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram45_run0 0 0 1 9 (151305120545396) true).map Grid.toRows)
private def box27641_14_gram45_right : Option (Grid 12) := box27641_14_gram45_rightRows.map Grid.ofRows
private theorem box27641_14_gram45_right_eq : splitChild? row27641Orientation.signs box27641_14_gram45_run0 0 0 1 9 (151305120545396) true = box27641_14_gram45_right := by decide +kernel

private def box27641_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram45_left.bind (run row27641Orientation.signs 32 0x51a7a18771b6b795b17597a375a3a8937193a973b76176206120b7a975a971a970a997a873a8a3987398a897a987ba956094719397837062a841a34153415431403160212160612073a997a8a398a987609484934381a051a841a3414031602121606094849381935491439150919031))).map Grid.toRows)
private def box27641_14_gram46_run0 : Option (Grid 12) := box27641_14_gram46_run0Rows.map Grid.ofRows
private theorem box27641_14_gram46_run0_eq : (box27641_14_gram45_left.bind (run row27641Orientation.signs 32 0x51a7a18771b6b795b17597a375a3a8937193a973b76176206120b7a975a971a970a997a873a8a3987398a897a987ba956094719397837062a841a34153415431403160212160612073a997a8a398a987609484934381a051a841a3414031602121606094849381935491439150919031)) = box27641_14_gram46_run0 := by decide +kernel

private def box27641_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram46_run0.bind (run row27641Orientation.signs 24 0x51a7a18771b6b795b17597a375a3a8937193a973b76176206120b7a975a971a970a997a873a8a3987398a897a987ba95))).map Grid.toRows)
private def box27641_14_gram46_run32 : Option (Grid 12) := box27641_14_gram46_run32Rows.map Grid.ofRows
private theorem box27641_14_gram46_run32_eq : (box27641_14_gram46_run0.bind (run row27641Orientation.signs 24 0x51a7a18771b6b795b17597a375a3a8937193a973b76176206120b7a975a971a970a997a873a8a3987398a897a987ba95)) = box27641_14_gram46_run32 := by decide +kernel

private theorem box27641_14_gram46_run : box27641_14_gram45_left.bind (run row27641Orientation.signs 56 0x51a7a18771b6b795b17597a375a3a8937193a973b76176206120b7a975a971a970a997a873a8a3987398a897a987ba956094719397837062a841a34153415431403160212160612073a997a8a398a987609484934381a051a841a3414031602121606094849381935491439150919031) = box27641_14_gram46_run32 :=
  run_from_eq row27641Orientation.signs 32 24 0x51a7a18771b6b795b17597a375a3a8937193a973b76176206120b7a975a971a970a997a873a8a3987398a897a987ba956094719397837062a841a34153415431403160212160612073a997a8a398a987609484934381a051a841a3414031602121606094849381935491439150919031 box27641_14_gram46_run0_eq (box27641_14_gram46_run32_eq)

def box27641_14_gram46 : Tree 12 := .close 56 0x51a7a18771b6b795b17597a375a3a8937193a973b76176206120b7a975a971a970a997a873a8a3987398a897a987ba956094719397837062a841a34153415431403160212160612073a997a8a398a987609484934381a051a841a3414031602121606094849381935491439150919031
private theorem box27641_14_gram46_checked : box27641_14_gram46.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box27641_14_gram46_run (by decide +kernel)

private def box27641_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram45_right.bind (run row27641Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27641_14_gram47_run0 : Option (Grid 12) := box27641_14_gram47_run0Rows.map Grid.ofRows
private theorem box27641_14_gram47_run0_eq : (box27641_14_gram45_right.bind (run row27641Orientation.signs 1 0x9051)) = box27641_14_gram47_run0 := by decide +kernel

private theorem box27641_14_gram47_run : box27641_14_gram45_right.bind (run row27641Orientation.signs 1 0x9051) = box27641_14_gram47_run0 :=
  box27641_14_gram47_run0_eq

def box27641_14_gram47 : Tree 12 := .close 1 0x9051
private theorem box27641_14_gram47_checked : box27641_14_gram47.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box27641_14_gram47_run (by decide +kernel)

def box27641_14_gram45 : Tree 12 := .split 15 0x762171937398a89797a8a89797a8a897a84171a5b195a195619481939153 1 9 (151305120545396) box27641_14_gram46 box27641_14_gram47
private theorem box27641_14_gram45_checked : box27641_14_gram45.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box27641_14_gram45_run box27641_14_gram45_left_eq box27641_14_gram45_right_eq box27641_14_gram46_checked box27641_14_gram47_checked

private def box27641_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram44_right.bind (run row27641Orientation.signs 1 0xa195))).map Grid.toRows)
private def box27641_14_gram48_run0 : Option (Grid 12) := box27641_14_gram48_run0Rows.map Grid.ofRows
private theorem box27641_14_gram48_run0_eq : (box27641_14_gram44_right.bind (run row27641Orientation.signs 1 0xa195)) = box27641_14_gram48_run0 := by decide +kernel

private theorem box27641_14_gram48_run : box27641_14_gram44_right.bind (run row27641Orientation.signs 1 0xa195) = box27641_14_gram48_run0 :=
  box27641_14_gram48_run0_eq

private def box27641_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram48_run0 0 0 1 9 (165605201441165) false).map Grid.toRows)
private def box27641_14_gram48_left : Option (Grid 12) := box27641_14_gram48_leftRows.map Grid.ofRows
private theorem box27641_14_gram48_left_eq : splitChild? row27641Orientation.signs box27641_14_gram48_run0 0 0 1 9 (165605201441165) false = box27641_14_gram48_left := by decide +kernel

private def box27641_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram48_run0 0 0 1 9 (165605201441165) true).map Grid.toRows)
private def box27641_14_gram48_right : Option (Grid 12) := box27641_14_gram48_rightRows.map Grid.ofRows
private theorem box27641_14_gram48_right_eq : splitChild? row27641Orientation.signs box27641_14_gram48_run0 0 0 1 9 (165605201441165) true = box27641_14_gram48_right := by decide +kernel

private def box27641_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram48_left.bind (run row27641Orientation.signs 10 0xa897609440314381a05161948193439150919031))).map Grid.toRows)
private def box27641_14_gram49_run0 : Option (Grid 12) := box27641_14_gram49_run0Rows.map Grid.ofRows
private theorem box27641_14_gram49_run0_eq : (box27641_14_gram48_left.bind (run row27641Orientation.signs 10 0xa897609440314381a05161948193439150919031)) = box27641_14_gram49_run0 := by decide +kernel

private theorem box27641_14_gram49_run : box27641_14_gram48_left.bind (run row27641Orientation.signs 10 0xa897609440314381a05161948193439150919031) = box27641_14_gram49_run0 :=
  box27641_14_gram49_run0_eq

private def box27641_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram49_run0 0 0 5 9 (-47809012234410) false).map Grid.toRows)
private def box27641_14_gram49_left : Option (Grid 12) := box27641_14_gram49_leftRows.map Grid.ofRows
private theorem box27641_14_gram49_left_eq : splitChild? row27641Orientation.signs box27641_14_gram49_run0 0 0 5 9 (-47809012234410) false = box27641_14_gram49_left := by decide +kernel

private def box27641_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram49_run0 0 0 5 9 (-47809012234410) true).map Grid.toRows)
private def box27641_14_gram49_right : Option (Grid 12) := box27641_14_gram49_rightRows.map Grid.ofRows
private theorem box27641_14_gram49_right_eq : splitChild? row27641Orientation.signs box27641_14_gram49_run0 0 0 5 9 (-47809012234410) true = box27641_14_gram49_right := by decide +kernel

private def box27641_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram49_left.bind (run row27641Orientation.signs 16 0x71a57398a89797a87598a897321097a8a84160212160b195a195859360212160))).map Grid.toRows)
private def box27641_14_gram50_run0 : Option (Grid 12) := box27641_14_gram50_run0Rows.map Grid.ofRows
private theorem box27641_14_gram50_run0_eq : (box27641_14_gram49_left.bind (run row27641Orientation.signs 16 0x71a57398a89797a87598a897321097a8a84160212160b195a195859360212160)) = box27641_14_gram50_run0 := by decide +kernel

private theorem box27641_14_gram50_run : box27641_14_gram49_left.bind (run row27641Orientation.signs 16 0x71a57398a89797a87598a897321097a8a84160212160b195a195859360212160) = box27641_14_gram50_run0 :=
  box27641_14_gram50_run0_eq

private def box27641_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram50_run0 0 0 1 9 (147516778932305) false).map Grid.toRows)
private def box27641_14_gram50_left : Option (Grid 12) := box27641_14_gram50_leftRows.map Grid.ofRows
private theorem box27641_14_gram50_left_eq : splitChild? row27641Orientation.signs box27641_14_gram50_run0 0 0 1 9 (147516778932305) false = box27641_14_gram50_left := by decide +kernel

private def box27641_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram50_run0 0 0 1 9 (147516778932305) true).map Grid.toRows)
private def box27641_14_gram50_right : Option (Grid 12) := box27641_14_gram50_rightRows.map Grid.ofRows
private theorem box27641_14_gram50_right_eq : splitChild? row27641Orientation.signs box27641_14_gram50_run0 0 0 1 9 (147516778932305) true = box27641_14_gram50_right := by decide +kernel

private def box27641_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram50_left.bind (run row27641Orientation.signs 32 0x329882a732a792b67395a2b375a3b2a3b2618261a841a3412130321075a932a97398a387a28792b6ba957395a1849781b26182619231a2902190321075a997a87398a89792b671a571938691b2618641923121606120321075a997a8a9876094a051a841a34140316021216092306120609484938193439150919031))).map Grid.toRows)
private def box27641_14_gram51_run0 : Option (Grid 12) := box27641_14_gram51_run0Rows.map Grid.ofRows
private theorem box27641_14_gram51_run0_eq : (box27641_14_gram50_left.bind (run row27641Orientation.signs 32 0x329882a732a792b67395a2b375a3b2a3b2618261a841a3412130321075a932a97398a387a28792b6ba957395a1849781b26182619231a2902190321075a997a87398a89792b671a571938691b2618641923121606120321075a997a8a9876094a051a841a34140316021216092306120609484938193439150919031)) = box27641_14_gram51_run0 := by decide +kernel

private def box27641_14_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram51_run0.bind (run row27641Orientation.signs 30 0x329882a732a792b67395a2b375a3b2a3b2618261a841a3412130321075a932a97398a387a28792b6ba957395a1849781b26182619231a29021903210))).map Grid.toRows)
private def box27641_14_gram51_run32 : Option (Grid 12) := box27641_14_gram51_run32Rows.map Grid.ofRows
private theorem box27641_14_gram51_run32_eq : (box27641_14_gram51_run0.bind (run row27641Orientation.signs 30 0x329882a732a792b67395a2b375a3b2a3b2618261a841a3412130321075a932a97398a387a28792b6ba957395a1849781b26182619231a29021903210)) = box27641_14_gram51_run32 := by decide +kernel

private theorem box27641_14_gram51_run : box27641_14_gram50_left.bind (run row27641Orientation.signs 62 0x329882a732a792b67395a2b375a3b2a3b2618261a841a3412130321075a932a97398a387a28792b6ba957395a1849781b26182619231a2902190321075a997a87398a89792b671a571938691b2618641923121606120321075a997a8a9876094a051a841a34140316021216092306120609484938193439150919031) = box27641_14_gram51_run32 :=
  run_from_eq row27641Orientation.signs 32 30 0x329882a732a792b67395a2b375a3b2a3b2618261a841a3412130321075a932a97398a387a28792b6ba957395a1849781b26182619231a2902190321075a997a87398a89792b671a571938691b2618641923121606120321075a997a8a9876094a051a841a34140316021216092306120609484938193439150919031 box27641_14_gram51_run0_eq (box27641_14_gram51_run32_eq)

def box27641_14_gram51 : Tree 12 := .close 62 0x329882a732a792b67395a2b375a3b2a3b2618261a841a3412130321075a932a97398a387a28792b6ba957395a1849781b26182619231a2902190321075a997a87398a89792b671a571938691b2618641923121606120321075a997a8a9876094a051a841a34140316021216092306120609484938193439150919031
private theorem box27641_14_gram51_checked : box27641_14_gram51.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box27641_14_gram51_run (by decide +kernel)

private def box27641_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram50_right.bind (run row27641Orientation.signs 21 0x30616341632160212130632061203210609432b14081b261803121808230b19584938193804343919031))).map Grid.toRows)
private def box27641_14_gram52_run0 : Option (Grid 12) := box27641_14_gram52_run0Rows.map Grid.ofRows
private theorem box27641_14_gram52_run0_eq : (box27641_14_gram50_right.bind (run row27641Orientation.signs 21 0x30616341632160212130632061203210609432b14081b261803121808230b19584938193804343919031)) = box27641_14_gram52_run0 := by decide +kernel

private theorem box27641_14_gram52_run : box27641_14_gram50_right.bind (run row27641Orientation.signs 21 0x30616341632160212130632061203210609432b14081b261803121808230b19584938193804343919031) = box27641_14_gram52_run0 :=
  box27641_14_gram52_run0_eq

def box27641_14_gram52 : Tree 12 := .close 21 0x30616341632160212130632061203210609432b14081b261803121808230b19584938193804343919031
private theorem box27641_14_gram52_checked : box27641_14_gram52.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box27641_14_gram52_run (by decide +kernel)

def box27641_14_gram50 : Tree 12 := .split 16 0x71a57398a89797a87598a897321097a8a84160212160b195a195859360212160 1 9 (147516778932305) box27641_14_gram51 box27641_14_gram52
private theorem box27641_14_gram50_checked : box27641_14_gram50.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box27641_14_gram50_run box27641_14_gram50_left_eq box27641_14_gram50_right_eq box27641_14_gram51_checked box27641_14_gram52_checked

private def box27641_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram49_right.bind (run row27641Orientation.signs 19 0x76217193739871a597a87598a89797a8a897321097a8a8416021216086b9b895b195a1958593))).map Grid.toRows)
private def box27641_14_gram53_run0 : Option (Grid 12) := box27641_14_gram53_run0Rows.map Grid.ofRows
private theorem box27641_14_gram53_run0_eq : (box27641_14_gram49_right.bind (run row27641Orientation.signs 19 0x76217193739871a597a87598a89797a8a897321097a8a8416021216086b9b895b195a1958593)) = box27641_14_gram53_run0 := by decide +kernel

private theorem box27641_14_gram53_run : box27641_14_gram49_right.bind (run row27641Orientation.signs 19 0x76217193739871a597a87598a89797a8a897321097a8a8416021216086b9b895b195a1958593) = box27641_14_gram53_run0 :=
  box27641_14_gram53_run0_eq

private def box27641_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram53_run0 0 0 1 9 (147516778932305) false).map Grid.toRows)
private def box27641_14_gram53_left : Option (Grid 12) := box27641_14_gram53_leftRows.map Grid.ofRows
private theorem box27641_14_gram53_left_eq : splitChild? row27641Orientation.signs box27641_14_gram53_run0 0 0 1 9 (147516778932305) false = box27641_14_gram53_left := by decide +kernel

private def box27641_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram53_run0 0 0 1 9 (147516778932305) true).map Grid.toRows)
private def box27641_14_gram53_right : Option (Grid 12) := box27641_14_gram53_rightRows.map Grid.ofRows
private theorem box27641_14_gram53_right_eq : splitChild? row27641Orientation.signs box27641_14_gram53_run0 0 0 1 9 (147516778932305) true = box27641_14_gram53_right := by decide +kernel

private def box27641_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram53_left.bind (run row27641Orientation.signs 32 0x60316321602121306120321032a9a387a2877395a2b375a32163ba539753b261926182613261a841a34196319231603163212160a9406310321075a97398a387a18771a5ba957395a0957193978160212190a94075a975987398a897a08792b671a57395a0957193706286916391b26192312160a9406120321075a997a8a987a08760947062a841803140316021216092306120639460948493819380434391a0919031))).map Grid.toRows)
private def box27641_14_gram54_run0 : Option (Grid 12) := box27641_14_gram54_run0Rows.map Grid.ofRows
private theorem box27641_14_gram54_run0_eq : (box27641_14_gram53_left.bind (run row27641Orientation.signs 32 0x60316321602121306120321032a9a387a2877395a2b375a32163ba539753b261926182613261a841a34196319231603163212160a9406310321075a97398a387a18771a5ba957395a0957193978160212190a94075a975987398a897a08792b671a57395a0957193706286916391b26192312160a9406120321075a997a8a987a08760947062a841803140316021216092306120639460948493819380434391a0919031)) = box27641_14_gram54_run0 := by decide +kernel

private def box27641_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram54_run0.bind (run row27641Orientation.signs 32 0x60316321602121306120321032a9a387a2877395a2b375a32163ba539753b261926182613261a841a34196319231603163212160a9406310321075a97398a387a18771a5ba957395a0957193978160212190a94075a975987398a897a08792b671a57395))).map Grid.toRows)
private def box27641_14_gram54_run32 : Option (Grid 12) := box27641_14_gram54_run32Rows.map Grid.ofRows
private theorem box27641_14_gram54_run32_eq : (box27641_14_gram54_run0.bind (run row27641Orientation.signs 32 0x60316321602121306120321032a9a387a2877395a2b375a32163ba539753b261926182613261a841a34196319231603163212160a9406310321075a97398a387a18771a5ba957395a0957193978160212190a94075a975987398a897a08792b671a57395)) = box27641_14_gram54_run32 := by decide +kernel

private def box27641_14_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram54_run32.bind (run row27641Orientation.signs 18 0x60316321602121306120321032a9a387a2877395a2b375a32163ba539753b26192618261))).map Grid.toRows)
private def box27641_14_gram54_run64 : Option (Grid 12) := box27641_14_gram54_run64Rows.map Grid.ofRows
private theorem box27641_14_gram54_run64_eq : (box27641_14_gram54_run32.bind (run row27641Orientation.signs 18 0x60316321602121306120321032a9a387a2877395a2b375a32163ba539753b26192618261)) = box27641_14_gram54_run64 := by decide +kernel

private theorem box27641_14_gram54_run : box27641_14_gram53_left.bind (run row27641Orientation.signs 82 0x60316321602121306120321032a9a387a2877395a2b375a32163ba539753b261926182613261a841a34196319231603163212160a9406310321075a97398a387a18771a5ba957395a0957193978160212190a94075a975987398a897a08792b671a57395a0957193706286916391b26192312160a9406120321075a997a8a987a08760947062a841803140316021216092306120639460948493819380434391a0919031) = box27641_14_gram54_run64 :=
  run_from_eq row27641Orientation.signs 32 50 0x60316321602121306120321032a9a387a2877395a2b375a32163ba539753b261926182613261a841a34196319231603163212160a9406310321075a97398a387a18771a5ba957395a0957193978160212190a94075a975987398a897a08792b671a57395a0957193706286916391b26192312160a9406120321075a997a8a987a08760947062a841803140316021216092306120639460948493819380434391a0919031 box27641_14_gram54_run0_eq (run_from_eq row27641Orientation.signs 32 18 0x60316321602121306120321032a9a387a2877395a2b375a32163ba539753b261926182613261a841a34196319231603163212160a9406310321075a97398a387a18771a5ba957395a0957193978160212190a94075a975987398a897a08792b671a57395 box27641_14_gram54_run32_eq (box27641_14_gram54_run64_eq))

def box27641_14_gram54 : Tree 12 := .close 82 0x60316321602121306120321032a9a387a2877395a2b375a32163ba539753b261926182613261a841a34196319231603163212160a9406310321075a97398a387a18771a5ba957395a0957193978160212190a94075a975987398a897a08792b671a57395a0957193706286916391b26192312160a9406120321075a997a8a987a08760947062a841803140316021216092306120639460948493819380434391a0919031
private theorem box27641_14_gram54_checked : box27641_14_gram54.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram53_left = true :=
  Tree.checkToFrom_close_eq box27641_14_gram54_run (by decide +kernel)

private def box27641_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram53_right.bind (run row27641Orientation.signs 21 0x306163416321602132802180823061203210609463b14081803121808230849381938093804343919031))).map Grid.toRows)
private def box27641_14_gram55_run0 : Option (Grid 12) := box27641_14_gram55_run0Rows.map Grid.ofRows
private theorem box27641_14_gram55_run0_eq : (box27641_14_gram53_right.bind (run row27641Orientation.signs 21 0x306163416321602132802180823061203210609463b14081803121808230849381938093804343919031)) = box27641_14_gram55_run0 := by decide +kernel

private theorem box27641_14_gram55_run : box27641_14_gram53_right.bind (run row27641Orientation.signs 21 0x306163416321602132802180823061203210609463b14081803121808230849381938093804343919031) = box27641_14_gram55_run0 :=
  box27641_14_gram55_run0_eq

def box27641_14_gram55 : Tree 12 := .close 21 0x306163416321602132802180823061203210609463b14081803121808230849381938093804343919031
private theorem box27641_14_gram55_checked : box27641_14_gram55.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box27641_14_gram55_run (by decide +kernel)

def box27641_14_gram53 : Tree 12 := .split 19 0x76217193739871a597a87598a89797a8a897321097a8a8416021216086b9b895b195a1958593 1 9 (147516778932305) box27641_14_gram54 box27641_14_gram55
private theorem box27641_14_gram53_checked : box27641_14_gram53.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box27641_14_gram53_run box27641_14_gram53_left_eq box27641_14_gram53_right_eq box27641_14_gram54_checked box27641_14_gram55_checked

def box27641_14_gram49 : Tree 12 := .split 10 0xa897609440314381a05161948193439150919031 5 9 (-47809012234410) box27641_14_gram50 box27641_14_gram53
private theorem box27641_14_gram49_checked : box27641_14_gram49.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram48_left = true :=
  Tree.checkToFrom_split_eq box27641_14_gram49_run box27641_14_gram49_left_eq box27641_14_gram49_right_eq box27641_14_gram50_checked box27641_14_gram53_checked

private def box27641_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram48_right.bind (run row27641Orientation.signs 32 0x321021b6b195618495b132b1b261849021808230b2103210b1956184819391539531b03180312160531086b9b1958193804396b1b8914391b0918091509195319031))).map Grid.toRows)
private def box27641_14_gram56_run0 : Option (Grid 12) := box27641_14_gram56_run0Rows.map Grid.ofRows
private theorem box27641_14_gram56_run0_eq : (box27641_14_gram48_right.bind (run row27641Orientation.signs 32 0x321021b6b195618495b132b1b261849021808230b2103210b1956184819391539531b03180312160531086b9b1958193804396b1b8914391b0918091509195319031)) = box27641_14_gram56_run0 := by decide +kernel

private def box27641_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram56_run0.bind (run row27641Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27641_14_gram56_run32 : Option (Grid 12) := box27641_14_gram56_run32Rows.map Grid.ofRows
private theorem box27641_14_gram56_run32_eq : (box27641_14_gram56_run0.bind (run row27641Orientation.signs 1 0x3210)) = box27641_14_gram56_run32 := by decide +kernel

private theorem box27641_14_gram56_run : box27641_14_gram48_right.bind (run row27641Orientation.signs 33 0x321021b6b195618495b132b1b261849021808230b2103210b1956184819391539531b03180312160531086b9b1958193804396b1b8914391b0918091509195319031) = box27641_14_gram56_run32 :=
  run_from_eq row27641Orientation.signs 32 1 0x321021b6b195618495b132b1b261849021808230b2103210b1956184819391539531b03180312160531086b9b1958193804396b1b8914391b0918091509195319031 box27641_14_gram56_run0_eq (box27641_14_gram56_run32_eq)

def box27641_14_gram56 : Tree 12 := .close 33 0x321021b6b195618495b132b1b261849021808230b2103210b1956184819391539531b03180312160531086b9b1958193804396b1b8914391b0918091509195319031
private theorem box27641_14_gram56_checked : box27641_14_gram56.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram48_right = true :=
  Tree.checkToFrom_close_eq box27641_14_gram56_run (by decide +kernel)

def box27641_14_gram48 : Tree 12 := .split 1 0xa195 1 9 (165605201441165) box27641_14_gram49 box27641_14_gram56
private theorem box27641_14_gram48_checked : box27641_14_gram48.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box27641_14_gram48_run box27641_14_gram48_left_eq box27641_14_gram48_right_eq box27641_14_gram49_checked box27641_14_gram56_checked

def box27641_14_gram44 : Tree 12 := .split 2 0x853196b1 5 9 (-66839662210110) box27641_14_gram45 box27641_14_gram48
theorem box27641_14_gram44_checked : box27641_14_gram44.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box27641_14_gram44_run box27641_14_gram44_left_eq box27641_14_gram44_right_eq box27641_14_gram45_checked box27641_14_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
