module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box13.Bounds

/-! # Gram checks for row 27641 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27641_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram8_right.bind (run row27641Orientation.signs 2 0x853196b1))).map Grid.toRows)
private def box27641_13_gram44_run0 : Option (Grid 12) := box27641_13_gram44_run0Rows.map Grid.ofRows
private theorem box27641_13_gram44_run0_eq : (box27641_13_gram8_right.bind (run row27641Orientation.signs 2 0x853196b1)) = box27641_13_gram44_run0 := by decide +kernel

private theorem box27641_13_gram44_run : box27641_13_gram8_right.bind (run row27641Orientation.signs 2 0x853196b1) = box27641_13_gram44_run0 :=
  box27641_13_gram44_run0_eq

private def box27641_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram44_run0 0 0 5 9 (-66263431973854) false).map Grid.toRows)
private def box27641_13_gram44_left : Option (Grid 12) := box27641_13_gram44_leftRows.map Grid.ofRows
private theorem box27641_13_gram44_left_eq : splitChild? row27641Orientation.signs box27641_13_gram44_run0 0 0 5 9 (-66263431973854) false = box27641_13_gram44_left := by decide +kernel

private def box27641_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram44_run0 0 0 5 9 (-66263431973854) true).map Grid.toRows)
private def box27641_13_gram44_right : Option (Grid 12) := box27641_13_gram44_rightRows.map Grid.ofRows
private theorem box27641_13_gram44_right_eq : splitChild? row27641Orientation.signs box27641_13_gram44_run0 0 0 5 9 (-66263431973854) true = box27641_13_gram44_right := by decide +kernel

private def box27641_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram44_left.bind (run row27641Orientation.signs 25 0x6021216076216021216071937398a89797a8a89797a8a8976094403197a871a543914381a8419031b195a195619481939153))).map Grid.toRows)
private def box27641_13_gram45_run0 : Option (Grid 12) := box27641_13_gram45_run0Rows.map Grid.ofRows
private theorem box27641_13_gram45_run0_eq : (box27641_13_gram44_left.bind (run row27641Orientation.signs 25 0x6021216076216021216071937398a89797a8a89797a8a8976094403197a871a543914381a8419031b195a195619481939153)) = box27641_13_gram45_run0 := by decide +kernel

private theorem box27641_13_gram45_run : box27641_13_gram44_left.bind (run row27641Orientation.signs 25 0x6021216076216021216071937398a89797a8a89797a8a8976094403197a871a543914381a8419031b195a195619481939153) = box27641_13_gram45_run0 :=
  box27641_13_gram45_run0_eq

private def box27641_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram45_run0 0 0 1 9 (151687488537507) false).map Grid.toRows)
private def box27641_13_gram45_left : Option (Grid 12) := box27641_13_gram45_leftRows.map Grid.ofRows
private theorem box27641_13_gram45_left_eq : splitChild? row27641Orientation.signs box27641_13_gram45_run0 0 0 1 9 (151687488537507) false = box27641_13_gram45_left := by decide +kernel

private def box27641_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram45_run0 0 0 1 9 (151687488537507) true).map Grid.toRows)
private def box27641_13_gram45_right : Option (Grid 12) := box27641_13_gram45_rightRows.map Grid.ofRows
private theorem box27641_13_gram45_right_eq : splitChild? row27641Orientation.signs box27641_13_gram45_run0 0 0 1 9 (151687488537507) true = box27641_13_gram45_right := by decide +kernel

private def box27641_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram45_left.bind (run row27641Orientation.signs 32 0x97b597a375a3a973b761762176206120b7a975a971a970a997a873a8a3987398a897a987ba956094719397837062a841a34153415431403160212160612073a997a8a398a987609484934381a051a841a341403160212160609484938193549143915091903160212160))).map Grid.toRows)
private def box27641_13_gram46_run0 : Option (Grid 12) := box27641_13_gram46_run0Rows.map Grid.ofRows
private theorem box27641_13_gram46_run0_eq : (box27641_13_gram45_left.bind (run row27641Orientation.signs 32 0x97b597a375a3a973b761762176206120b7a975a971a970a997a873a8a3987398a897a987ba956094719397837062a841a34153415431403160212160612073a997a8a398a987609484934381a051a841a341403160212160609484938193549143915091903160212160)) = box27641_13_gram46_run0 := by decide +kernel

private def box27641_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram46_run0.bind (run row27641Orientation.signs 21 0x97b597a375a3a973b761762176206120b7a975a971a970a997a873a8a3987398a897a987ba9560947193))).map Grid.toRows)
private def box27641_13_gram46_run32 : Option (Grid 12) := box27641_13_gram46_run32Rows.map Grid.ofRows
private theorem box27641_13_gram46_run32_eq : (box27641_13_gram46_run0.bind (run row27641Orientation.signs 21 0x97b597a375a3a973b761762176206120b7a975a971a970a997a873a8a3987398a897a987ba9560947193)) = box27641_13_gram46_run32 := by decide +kernel

private theorem box27641_13_gram46_run : box27641_13_gram45_left.bind (run row27641Orientation.signs 53 0x97b597a375a3a973b761762176206120b7a975a971a970a997a873a8a3987398a897a987ba956094719397837062a841a34153415431403160212160612073a997a8a398a987609484934381a051a841a341403160212160609484938193549143915091903160212160) = box27641_13_gram46_run32 :=
  run_from_eq row27641Orientation.signs 32 21 0x97b597a375a3a973b761762176206120b7a975a971a970a997a873a8a3987398a897a987ba956094719397837062a841a34153415431403160212160612073a997a8a398a987609484934381a051a841a341403160212160609484938193549143915091903160212160 box27641_13_gram46_run0_eq (box27641_13_gram46_run32_eq)

def box27641_13_gram46 : Tree 12 := .close 53 0x97b597a375a3a973b761762176206120b7a975a971a970a997a873a8a3987398a897a987ba956094719397837062a841a34153415431403160212160612073a997a8a398a987609484934381a051a841a341403160212160609484938193549143915091903160212160
private theorem box27641_13_gram46_checked : box27641_13_gram46.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box27641_13_gram46_run (by decide +kernel)

private def box27641_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram45_right.bind (run row27641Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27641_13_gram47_run0 : Option (Grid 12) := box27641_13_gram47_run0Rows.map Grid.ofRows
private theorem box27641_13_gram47_run0_eq : (box27641_13_gram45_right.bind (run row27641Orientation.signs 1 0x9051)) = box27641_13_gram47_run0 := by decide +kernel

private theorem box27641_13_gram47_run : box27641_13_gram45_right.bind (run row27641Orientation.signs 1 0x9051) = box27641_13_gram47_run0 :=
  box27641_13_gram47_run0_eq

def box27641_13_gram47 : Tree 12 := .close 1 0x9051
private theorem box27641_13_gram47_checked : box27641_13_gram47.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box27641_13_gram47_run (by decide +kernel)

def box27641_13_gram45 : Tree 12 := .split 25 0x6021216076216021216071937398a89797a8a89797a8a8976094403197a871a543914381a8419031b195a195619481939153 1 9 (151687488537507) box27641_13_gram46 box27641_13_gram47
private theorem box27641_13_gram45_checked : box27641_13_gram45.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram44_left = true :=
  Tree.checkToFrom_split_eq box27641_13_gram45_run box27641_13_gram45_left_eq box27641_13_gram45_right_eq box27641_13_gram46_checked box27641_13_gram47_checked

private def box27641_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram44_right.bind (run row27641Orientation.signs 3 0x739897a8a195))).map Grid.toRows)
private def box27641_13_gram48_run0 : Option (Grid 12) := box27641_13_gram48_run0Rows.map Grid.ofRows
private theorem box27641_13_gram48_run0_eq : (box27641_13_gram44_right.bind (run row27641Orientation.signs 3 0x739897a8a195)) = box27641_13_gram48_run0 := by decide +kernel

private theorem box27641_13_gram48_run : box27641_13_gram44_right.bind (run row27641Orientation.signs 3 0x739897a8a195) = box27641_13_gram48_run0 :=
  box27641_13_gram48_run0_eq

private def box27641_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram48_run0 0 0 1 9 (166093831398258) false).map Grid.toRows)
private def box27641_13_gram48_left : Option (Grid 12) := box27641_13_gram48_leftRows.map Grid.ofRows
private theorem box27641_13_gram48_left_eq : splitChild? row27641Orientation.signs box27641_13_gram48_run0 0 0 1 9 (166093831398258) false = box27641_13_gram48_left := by decide +kernel

private def box27641_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram48_run0 0 0 1 9 (166093831398258) true).map Grid.toRows)
private def box27641_13_gram48_right : Option (Grid 12) := box27641_13_gram48_rightRows.map Grid.ofRows
private theorem box27641_13_gram48_right_eq : splitChild? row27641Orientation.signs box27641_13_gram48_run0 0 0 1 9 (166093831398258) true = box27641_13_gram48_right := by decide +kernel

private def box27641_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram48_left.bind (run row27641Orientation.signs 10 0x6094403171834381a05161948193439150919031))).map Grid.toRows)
private def box27641_13_gram49_run0 : Option (Grid 12) := box27641_13_gram49_run0Rows.map Grid.ofRows
private theorem box27641_13_gram49_run0_eq : (box27641_13_gram48_left.bind (run row27641Orientation.signs 10 0x6094403171834381a05161948193439150919031)) = box27641_13_gram49_run0 := by decide +kernel

private theorem box27641_13_gram49_run : box27641_13_gram48_left.bind (run row27641Orientation.signs 10 0x6094403171834381a05161948193439150919031) = box27641_13_gram49_run0 :=
  box27641_13_gram49_run0_eq

private def box27641_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram49_run0 0 0 5 9 (-46972862038091) false).map Grid.toRows)
private def box27641_13_gram49_left : Option (Grid 12) := box27641_13_gram49_leftRows.map Grid.ofRows
private theorem box27641_13_gram49_left_eq : splitChild? row27641Orientation.signs box27641_13_gram49_run0 0 0 5 9 (-46972862038091) false = box27641_13_gram49_left := by decide +kernel

private def box27641_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram49_run0 0 0 5 9 (-46972862038091) true).map Grid.toRows)
private def box27641_13_gram49_right : Option (Grid 12) := box27641_13_gram49_rightRows.map Grid.ofRows
private theorem box27641_13_gram49_right_eq : splitChild? row27641Orientation.signs box27641_13_gram49_run0 0 0 5 9 (-46972862038091) true = box27641_13_gram49_right := by decide +kernel

private def box27641_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram49_left.bind (run row27641Orientation.signs 17 0x7398a897b79597a87598a897321097a8a84160212160ba95b195a195859360212160))).map Grid.toRows)
private def box27641_13_gram50_run0 : Option (Grid 12) := box27641_13_gram50_run0Rows.map Grid.ofRows
private theorem box27641_13_gram50_run0_eq : (box27641_13_gram49_left.bind (run row27641Orientation.signs 17 0x7398a897b79597a87598a897321097a8a84160212160ba95b195a195859360212160)) = box27641_13_gram50_run0 := by decide +kernel

private theorem box27641_13_gram50_run : box27641_13_gram49_left.bind (run row27641Orientation.signs 17 0x7398a897b79597a87598a897321097a8a84160212160ba95b195a195859360212160) = box27641_13_gram50_run0 :=
  box27641_13_gram50_run0_eq

private def box27641_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram50_run0 0 0 1 9 (147771709491201) false).map Grid.toRows)
private def box27641_13_gram50_left : Option (Grid 12) := box27641_13_gram50_leftRows.map Grid.ofRows
private theorem box27641_13_gram50_left_eq : splitChild? row27641Orientation.signs box27641_13_gram50_run0 0 0 1 9 (147771709491201) false = box27641_13_gram50_left := by decide +kernel

private def box27641_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram50_run0 0 0 1 9 (147771709491201) true).map Grid.toRows)
private def box27641_13_gram50_right : Option (Grid 12) := box27641_13_gram50_rightRows.map Grid.ofRows
private theorem box27641_13_gram50_right_eq : splitChild? row27641Orientation.signs box27641_13_gram50_run0 0 0 1 9 (147771709491201) true = box27641_13_gram50_right := by decide +kernel

private def box27641_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram50_left.bind (run row27641Orientation.signs 32 0xb763b753b3a2a2818271b2618261a841762163212130321032a973a871a87398a897a987a387a287a18771a5ba95739575a37193978392618261a8419631923121606310321075a973a997a87598a3987398a897a18792b671a57395a2b3719386916391b2618641602121606120321073bab7a975a997a8a9876094a841a34140316021216092306120639460948493819343919031))).map Grid.toRows)
private def box27641_13_gram51_run0 : Option (Grid 12) := box27641_13_gram51_run0Rows.map Grid.ofRows
private theorem box27641_13_gram51_run0_eq : (box27641_13_gram50_left.bind (run row27641Orientation.signs 32 0xb763b753b3a2a2818271b2618261a841762163212130321032a973a871a87398a897a987a387a287a18771a5ba95739575a37193978392618261a8419631923121606310321075a973a997a87598a3987398a897a18792b671a57395a2b3719386916391b2618641602121606120321073bab7a975a997a8a9876094a841a34140316021216092306120639460948493819343919031)) = box27641_13_gram51_run0 := by decide +kernel

private def box27641_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram51_run0.bind (run row27641Orientation.signs 32 0xb763b753b3a2a2818271b2618261a841762163212130321032a973a871a87398a897a987a387a287a18771a5ba95739575a37193978392618261a8419631923121606310321075a973a997a87598a3987398a897a187))).map Grid.toRows)
private def box27641_13_gram51_run32 : Option (Grid 12) := box27641_13_gram51_run32Rows.map Grid.ofRows
private theorem box27641_13_gram51_run32_eq : (box27641_13_gram51_run0.bind (run row27641Orientation.signs 32 0xb763b753b3a2a2818271b2618261a841762163212130321032a973a871a87398a897a987a387a287a18771a5ba95739575a37193978392618261a8419631923121606310321075a973a997a87598a3987398a897a187)) = box27641_13_gram51_run32 := by decide +kernel

private def box27641_13_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram51_run32.bind (run row27641Orientation.signs 11 0xb763b753b3a2a2818271b2618261a841762163212130))).map Grid.toRows)
private def box27641_13_gram51_run64 : Option (Grid 12) := box27641_13_gram51_run64Rows.map Grid.ofRows
private theorem box27641_13_gram51_run64_eq : (box27641_13_gram51_run32.bind (run row27641Orientation.signs 11 0xb763b753b3a2a2818271b2618261a841762163212130)) = box27641_13_gram51_run64 := by decide +kernel

private theorem box27641_13_gram51_run : box27641_13_gram50_left.bind (run row27641Orientation.signs 75 0xb763b753b3a2a2818271b2618261a841762163212130321032a973a871a87398a897a987a387a287a18771a5ba95739575a37193978392618261a8419631923121606310321075a973a997a87598a3987398a897a18792b671a57395a2b3719386916391b2618641602121606120321073bab7a975a997a8a9876094a841a34140316021216092306120639460948493819343919031) = box27641_13_gram51_run64 :=
  run_from_eq row27641Orientation.signs 32 43 0xb763b753b3a2a2818271b2618261a841762163212130321032a973a871a87398a897a987a387a287a18771a5ba95739575a37193978392618261a8419631923121606310321075a973a997a87598a3987398a897a18792b671a57395a2b3719386916391b2618641602121606120321073bab7a975a997a8a9876094a841a34140316021216092306120639460948493819343919031 box27641_13_gram51_run0_eq (run_from_eq row27641Orientation.signs 32 11 0xb763b753b3a2a2818271b2618261a841762163212130321032a973a871a87398a897a987a387a287a18771a5ba95739575a37193978392618261a8419631923121606310321075a973a997a87598a3987398a897a187 box27641_13_gram51_run32_eq (box27641_13_gram51_run64_eq))

def box27641_13_gram51 : Tree 12 := .close 75 0xb763b753b3a2a2818271b2618261a841762163212130321032a973a871a87398a897a987a387a287a18771a5ba95739575a37193978392618261a8419631923121606310321075a973a997a87598a3987398a897a18792b671a57395a2b3719386916391b2618641602121606120321073bab7a975a997a8a9876094a841a34140316021216092306120639460948493819343919031
private theorem box27641_13_gram51_checked : box27641_13_gram51.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box27641_13_gram51_run (by decide +kernel)

private def box27641_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram50_right.bind (run row27641Orientation.signs 23 0x603163216021213061203210609421b363b132b14081b261803121808230b1956394619484938193804343919031))).map Grid.toRows)
private def box27641_13_gram52_run0 : Option (Grid 12) := box27641_13_gram52_run0Rows.map Grid.ofRows
private theorem box27641_13_gram52_run0_eq : (box27641_13_gram50_right.bind (run row27641Orientation.signs 23 0x603163216021213061203210609421b363b132b14081b261803121808230b1956394619484938193804343919031)) = box27641_13_gram52_run0 := by decide +kernel

private theorem box27641_13_gram52_run : box27641_13_gram50_right.bind (run row27641Orientation.signs 23 0x603163216021213061203210609421b363b132b14081b261803121808230b1956394619484938193804343919031) = box27641_13_gram52_run0 :=
  box27641_13_gram52_run0_eq

def box27641_13_gram52 : Tree 12 := .close 23 0x603163216021213061203210609421b363b132b14081b261803121808230b1956394619484938193804343919031
private theorem box27641_13_gram52_checked : box27641_13_gram52.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box27641_13_gram52_run (by decide +kernel)

def box27641_13_gram50 : Tree 12 := .split 17 0x7398a897b79597a87598a897321097a8a84160212160ba95b195a195859360212160 1 9 (147771709491201) box27641_13_gram51 box27641_13_gram52
private theorem box27641_13_gram50_checked : box27641_13_gram50.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram49_left = true :=
  Tree.checkToFrom_split_eq box27641_13_gram50_run box27641_13_gram50_left_eq box27641_13_gram50_right_eq box27641_13_gram51_checked box27641_13_gram52_checked

private def box27641_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram49_right.bind (run row27641Orientation.signs 15 0x762171a5719375a997a875987398a89797a8a897a8413210a19585932160))).map Grid.toRows)
private def box27641_13_gram53_run0 : Option (Grid 12) := box27641_13_gram53_run0Rows.map Grid.ofRows
private theorem box27641_13_gram53_run0_eq : (box27641_13_gram49_right.bind (run row27641Orientation.signs 15 0x762171a5719375a997a875987398a89797a8a897a8413210a19585932160)) = box27641_13_gram53_run0 := by decide +kernel

private theorem box27641_13_gram53_run : box27641_13_gram49_right.bind (run row27641Orientation.signs 15 0x762171a5719375a997a875987398a89797a8a897a8413210a19585932160) = box27641_13_gram53_run0 :=
  box27641_13_gram53_run0_eq

private def box27641_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram53_run0 0 0 1 9 (147771709491201) false).map Grid.toRows)
private def box27641_13_gram53_left : Option (Grid 12) := box27641_13_gram53_leftRows.map Grid.ofRows
private theorem box27641_13_gram53_left_eq : splitChild? row27641Orientation.signs box27641_13_gram53_run0 0 0 1 9 (147771709491201) false = box27641_13_gram53_left := by decide +kernel

private def box27641_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram53_run0 0 0 1 9 (147771709491201) true).map Grid.toRows)
private def box27641_13_gram53_right : Option (Grid 12) := box27641_13_gram53_rightRows.map Grid.ofRows
private theorem box27641_13_gram53_right_eq : splitChild? row27641Orientation.signs box27641_13_gram53_run0 0 0 1 9 (147771709491201) true = box27641_13_gram53_right := by decide +kernel

private def box27641_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram53_left.bind (run row27641Orientation.signs 32 0x938797a5739575a39781a94075a975987398a387a08771a57395a0957193706297817621a94075a975987398a897a08760947193706280919781a841a34180314031a09560948493819343919031))).map Grid.toRows)
private def box27641_13_gram54_run0 : Option (Grid 12) := box27641_13_gram54_run0Rows.map Grid.ofRows
private theorem box27641_13_gram54_run0_eq : (box27641_13_gram53_left.bind (run row27641Orientation.signs 32 0x938797a5739575a39781a94075a975987398a387a08771a57395a0957193706297817621a94075a975987398a897a08760947193706280919781a841a34180314031a09560948493819343919031)) = box27641_13_gram54_run0 := by decide +kernel

private def box27641_13_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram54_run0.bind (run row27641Orientation.signs 7 0x938797a5739575a39781a94075a9))).map Grid.toRows)
private def box27641_13_gram54_run32 : Option (Grid 12) := box27641_13_gram54_run32Rows.map Grid.ofRows
private theorem box27641_13_gram54_run32_eq : (box27641_13_gram54_run0.bind (run row27641Orientation.signs 7 0x938797a5739575a39781a94075a9)) = box27641_13_gram54_run32 := by decide +kernel

private theorem box27641_13_gram54_run : box27641_13_gram53_left.bind (run row27641Orientation.signs 39 0x938797a5739575a39781a94075a975987398a387a08771a57395a0957193706297817621a94075a975987398a897a08760947193706280919781a841a34180314031a09560948493819343919031) = box27641_13_gram54_run32 :=
  run_from_eq row27641Orientation.signs 32 7 0x938797a5739575a39781a94075a975987398a387a08771a57395a0957193706297817621a94075a975987398a897a08760947193706280919781a841a34180314031a09560948493819343919031 box27641_13_gram54_run0_eq (box27641_13_gram54_run32_eq)

def box27641_13_gram54 : Tree 12 := .close 39 0x938797a5739575a39781a94075a975987398a387a08771a57395a0957193706297817621a94075a975987398a897a08760947193706280919781a841a34180314031a09560948493819343919031
private theorem box27641_13_gram54_checked : box27641_13_gram54.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box27641_13_gram54_run (by decide +kernel)

private def box27641_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram53_right.bind (run row27641Orientation.signs 21 0x306163416321602132802180823061203210609463b140818031218082308493b1938193804343919031))).map Grid.toRows)
private def box27641_13_gram55_run0 : Option (Grid 12) := box27641_13_gram55_run0Rows.map Grid.ofRows
private theorem box27641_13_gram55_run0_eq : (box27641_13_gram53_right.bind (run row27641Orientation.signs 21 0x306163416321602132802180823061203210609463b140818031218082308493b1938193804343919031)) = box27641_13_gram55_run0 := by decide +kernel

private theorem box27641_13_gram55_run : box27641_13_gram53_right.bind (run row27641Orientation.signs 21 0x306163416321602132802180823061203210609463b140818031218082308493b1938193804343919031) = box27641_13_gram55_run0 :=
  box27641_13_gram55_run0_eq

def box27641_13_gram55 : Tree 12 := .close 21 0x306163416321602132802180823061203210609463b140818031218082308493b1938193804343919031
private theorem box27641_13_gram55_checked : box27641_13_gram55.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box27641_13_gram55_run (by decide +kernel)

def box27641_13_gram53 : Tree 12 := .split 15 0x762171a5719375a997a875987398a89797a8a897a8413210a19585932160 1 9 (147771709491201) box27641_13_gram54 box27641_13_gram55
private theorem box27641_13_gram53_checked : box27641_13_gram53.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram49_right = true :=
  Tree.checkToFrom_split_eq box27641_13_gram53_run box27641_13_gram53_left_eq box27641_13_gram53_right_eq box27641_13_gram54_checked box27641_13_gram55_checked

def box27641_13_gram49 : Tree 12 := .split 10 0x6094403171834381a05161948193439150919031 5 9 (-46972862038091) box27641_13_gram50 box27641_13_gram53
private theorem box27641_13_gram49_checked : box27641_13_gram49.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram48_left = true :=
  Tree.checkToFrom_split_eq box27641_13_gram49_run box27641_13_gram49_left_eq box27641_13_gram49_right_eq box27641_13_gram50_checked box27641_13_gram53_checked

private def box27641_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram48_right.bind (run row27641Orientation.signs 26 0x321021b632b1b261218082306120b2103210b195609440819531b031803121605310b19560948193804396b14391b09150919531))).map Grid.toRows)
private def box27641_13_gram56_run0 : Option (Grid 12) := box27641_13_gram56_run0Rows.map Grid.ofRows
private theorem box27641_13_gram56_run0_eq : (box27641_13_gram48_right.bind (run row27641Orientation.signs 26 0x321021b632b1b261218082306120b2103210b195609440819531b031803121605310b19560948193804396b14391b09150919531)) = box27641_13_gram56_run0 := by decide +kernel

private theorem box27641_13_gram56_run : box27641_13_gram48_right.bind (run row27641Orientation.signs 26 0x321021b632b1b261218082306120b2103210b195609440819531b031803121605310b19560948193804396b14391b09150919531) = box27641_13_gram56_run0 :=
  box27641_13_gram56_run0_eq

def box27641_13_gram56 : Tree 12 := .close 26 0x321021b632b1b261218082306120b2103210b195609440819531b031803121605310b19560948193804396b14391b09150919531
private theorem box27641_13_gram56_checked : box27641_13_gram56.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box27641_13_gram56_run (by decide +kernel)

def box27641_13_gram48 : Tree 12 := .split 3 0x739897a8a195 1 9 (166093831398258) box27641_13_gram49 box27641_13_gram56
private theorem box27641_13_gram48_checked : box27641_13_gram48.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram44_right = true :=
  Tree.checkToFrom_split_eq box27641_13_gram48_run box27641_13_gram48_left_eq box27641_13_gram48_right_eq box27641_13_gram49_checked box27641_13_gram56_checked

def box27641_13_gram44 : Tree 12 := .split 2 0x853196b1 5 9 (-66263431973854) box27641_13_gram45 box27641_13_gram48
theorem box27641_13_gram44_checked : box27641_13_gram44.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box27641_13_gram44_run box27641_13_gram44_left_eq box27641_13_gram44_right_eq box27641_13_gram45_checked box27641_13_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
