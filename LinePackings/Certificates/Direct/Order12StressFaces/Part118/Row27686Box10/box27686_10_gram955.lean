module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram925_right.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_10_gram955_run0 : Option (Grid 12) := box27686_10_gram955_run0Rows.map Grid.ofRows
private theorem box27686_10_gram955_run0_eq : (box27686_10_gram925_right.bind (run row27686Orientation.signs 1 0x7531)) = box27686_10_gram955_run0 := by decide +kernel

private theorem box27686_10_gram955_run : box27686_10_gram925_right.bind (run row27686Orientation.signs 1 0x7531) = box27686_10_gram955_run0 :=
  box27686_10_gram955_run0_eq

private def box27686_10_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram955_run0 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram955_left : Option (Grid 12) := box27686_10_gram955_leftRows.map Grid.ofRows
private theorem box27686_10_gram955_left_eq : splitChild? row27686Orientation.signs box27686_10_gram955_run0 0 0 1 7 (-89047139133546) false = box27686_10_gram955_left := by decide +kernel

private def box27686_10_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram955_run0 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram955_right : Option (Grid 12) := box27686_10_gram955_rightRows.map Grid.ofRows
private theorem box27686_10_gram955_right_eq : splitChild? row27686Orientation.signs box27686_10_gram955_run0 0 0 1 7 (-89047139133546) true = box27686_10_gram955_right := by decide +kernel

private def box27686_10_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram955_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_10_gram956_run0 : Option (Grid 12) := box27686_10_gram956_run0Rows.map Grid.ofRows
private theorem box27686_10_gram956_run0_eq : (box27686_10_gram955_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_10_gram956_run0 := by decide +kernel

private theorem box27686_10_gram956_run : box27686_10_gram955_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_10_gram956_run0 :=
  box27686_10_gram956_run0_eq

def box27686_10_gram956 : Tree 12 := .close 2 0x71a57531
private theorem box27686_10_gram956_checked : box27686_10_gram956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram955_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram956_run (by decide +kernel)

private def box27686_10_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram955_right.bind (run row27686Orientation.signs 2 0x43718731))).map Grid.toRows)
private def box27686_10_gram957_run0 : Option (Grid 12) := box27686_10_gram957_run0Rows.map Grid.ofRows
private theorem box27686_10_gram957_run0_eq : (box27686_10_gram955_right.bind (run row27686Orientation.signs 2 0x43718731)) = box27686_10_gram957_run0 := by decide +kernel

private theorem box27686_10_gram957_run : box27686_10_gram955_right.bind (run row27686Orientation.signs 2 0x43718731) = box27686_10_gram957_run0 :=
  box27686_10_gram957_run0_eq

private def box27686_10_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram957_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram957_left : Option (Grid 12) := box27686_10_gram957_leftRows.map Grid.ofRows
private theorem box27686_10_gram957_left_eq : splitChild? row27686Orientation.signs box27686_10_gram957_run0 0 0 1 10 (135756195730783) false = box27686_10_gram957_left := by decide +kernel

private def box27686_10_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram957_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram957_right : Option (Grid 12) := box27686_10_gram957_rightRows.map Grid.ofRows
private theorem box27686_10_gram957_right_eq : splitChild? row27686Orientation.signs box27686_10_gram957_run0 0 0 1 10 (135756195730783) true = box27686_10_gram957_right := by decide +kernel

private def box27686_10_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram957_left.bind (run row27686Orientation.signs 11 0x403184934351a051507354715371705184a775a1a471))).map Grid.toRows)
private def box27686_10_gram958_run0 : Option (Grid 12) := box27686_10_gram958_run0Rows.map Grid.ofRows
private theorem box27686_10_gram958_run0_eq : (box27686_10_gram957_left.bind (run row27686Orientation.signs 11 0x403184934351a051507354715371705184a775a1a471)) = box27686_10_gram958_run0 := by decide +kernel

private theorem box27686_10_gram958_run : box27686_10_gram957_left.bind (run row27686Orientation.signs 11 0x403184934351a051507354715371705184a775a1a471) = box27686_10_gram958_run0 :=
  box27686_10_gram958_run0_eq

private def box27686_10_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram958_run0 0 0 3 7 (97624688250760) false).map Grid.toRows)
private def box27686_10_gram958_left : Option (Grid 12) := box27686_10_gram958_leftRows.map Grid.ofRows
private theorem box27686_10_gram958_left_eq : splitChild? row27686Orientation.signs box27686_10_gram958_run0 0 0 3 7 (97624688250760) false = box27686_10_gram958_left := by decide +kernel

private def box27686_10_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram958_run0 0 0 3 7 (97624688250760) true).map Grid.toRows)
private def box27686_10_gram958_right : Option (Grid 12) := box27686_10_gram958_rightRows.map Grid.ofRows
private theorem box27686_10_gram958_right_eq : splitChild? row27686Orientation.signs box27686_10_gram958_run0 0 0 3 7 (97624688250760) true = box27686_10_gram958_right := by decide +kernel

private def box27686_10_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram958_left.bind (run row27686Orientation.signs 6 0x984084a0a0738073a3717031))).map Grid.toRows)
private def box27686_10_gram959_run0 : Option (Grid 12) := box27686_10_gram959_run0Rows.map Grid.ofRows
private theorem box27686_10_gram959_run0_eq : (box27686_10_gram958_left.bind (run row27686Orientation.signs 6 0x984084a0a0738073a3717031)) = box27686_10_gram959_run0 := by decide +kernel

private theorem box27686_10_gram959_run : box27686_10_gram958_left.bind (run row27686Orientation.signs 6 0x984084a0a0738073a3717031) = box27686_10_gram959_run0 :=
  box27686_10_gram959_run0_eq

private def box27686_10_gram959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram959_run0 0 0 1 7 (-77369874984236) false).map Grid.toRows)
private def box27686_10_gram959_left : Option (Grid 12) := box27686_10_gram959_leftRows.map Grid.ofRows
private theorem box27686_10_gram959_left_eq : splitChild? row27686Orientation.signs box27686_10_gram959_run0 0 0 1 7 (-77369874984236) false = box27686_10_gram959_left := by decide +kernel

private def box27686_10_gram959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram959_run0 0 0 1 7 (-77369874984236) true).map Grid.toRows)
private def box27686_10_gram959_right : Option (Grid 12) := box27686_10_gram959_rightRows.map Grid.ofRows
private theorem box27686_10_gram959_right_eq : splitChild? row27686Orientation.signs box27686_10_gram959_run0 0 0 1 7 (-77369874984236) true = box27686_10_gram959_right := by decide +kernel

private def box27686_10_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram959_left.bind (run row27686Orientation.signs 18 0x708387a1703187a0873071a5a17580a484938193a073914375a1a471a371437175317031))).map Grid.toRows)
private def box27686_10_gram960_run0 : Option (Grid 12) := box27686_10_gram960_run0Rows.map Grid.ofRows
private theorem box27686_10_gram960_run0_eq : (box27686_10_gram959_left.bind (run row27686Orientation.signs 18 0x708387a1703187a0873071a5a17580a484938193a073914375a1a471a371437175317031)) = box27686_10_gram960_run0 := by decide +kernel

private theorem box27686_10_gram960_run : box27686_10_gram959_left.bind (run row27686Orientation.signs 18 0x708387a1703187a0873071a5a17580a484938193a073914375a1a471a371437175317031) = box27686_10_gram960_run0 :=
  box27686_10_gram960_run0_eq

def box27686_10_gram960 : Tree 12 := .close 18 0x708387a1703187a0873071a5a17580a484938193a073914375a1a471a371437175317031
private theorem box27686_10_gram960_checked : box27686_10_gram960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram959_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram960_run (by decide +kernel)

private def box27686_10_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram959_right.bind (run row27686Orientation.signs 29 0x41a8a174819384a0a4908490a980984090a8a084917497838073984387a187a084a0a9408073403187a384938193a0739143a471a37143717031))).map Grid.toRows)
private def box27686_10_gram961_run0 : Option (Grid 12) := box27686_10_gram961_run0Rows.map Grid.ofRows
private theorem box27686_10_gram961_run0_eq : (box27686_10_gram959_right.bind (run row27686Orientation.signs 29 0x41a8a174819384a0a4908490a980984090a8a084917497838073984387a187a084a0a9408073403187a384938193a0739143a471a37143717031)) = box27686_10_gram961_run0 := by decide +kernel

private theorem box27686_10_gram961_run : box27686_10_gram959_right.bind (run row27686Orientation.signs 29 0x41a8a174819384a0a4908490a980984090a8a084917497838073984387a187a084a0a9408073403187a384938193a0739143a471a37143717031) = box27686_10_gram961_run0 :=
  box27686_10_gram961_run0_eq

def box27686_10_gram961 : Tree 12 := .close 29 0x41a8a174819384a0a4908490a980984090a8a084917497838073984387a187a084a0a9408073403187a384938193a0739143a471a37143717031
private theorem box27686_10_gram961_checked : box27686_10_gram961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram959_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram961_run (by decide +kernel)

def box27686_10_gram959 : Tree 12 := .split 6 0x984084a0a0738073a3717031 1 7 (-77369874984236) box27686_10_gram960 box27686_10_gram961
private theorem box27686_10_gram959_checked : box27686_10_gram959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram958_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram959_run box27686_10_gram959_left_eq box27686_10_gram959_right_eq box27686_10_gram960_checked box27686_10_gram961_checked

private def box27686_10_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram958_right.bind (run row27686Orientation.signs 5 0x753171a5753171a57531))).map Grid.toRows)
private def box27686_10_gram962_run0 : Option (Grid 12) := box27686_10_gram962_run0Rows.map Grid.ofRows
private theorem box27686_10_gram962_run0_eq : (box27686_10_gram958_right.bind (run row27686Orientation.signs 5 0x753171a5753171a57531)) = box27686_10_gram962_run0 := by decide +kernel

private theorem box27686_10_gram962_run : box27686_10_gram958_right.bind (run row27686Orientation.signs 5 0x753171a5753171a57531) = box27686_10_gram962_run0 :=
  box27686_10_gram962_run0_eq

def box27686_10_gram962 : Tree 12 := .close 5 0x753171a5753171a57531
private theorem box27686_10_gram962_checked : box27686_10_gram962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram958_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram962_run (by decide +kernel)

def box27686_10_gram958 : Tree 12 := .split 11 0x403184934351a051507354715371705184a775a1a471 3 7 (97624688250760) box27686_10_gram959 box27686_10_gram962
private theorem box27686_10_gram958_checked : box27686_10_gram958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram957_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram958_run box27686_10_gram958_left_eq box27686_10_gram958_right_eq box27686_10_gram959_checked box27686_10_gram962_checked

private def box27686_10_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram957_right.bind (run row27686Orientation.signs 3 0x61a5507375a1))).map Grid.toRows)
private def box27686_10_gram963_run0 : Option (Grid 12) := box27686_10_gram963_run0Rows.map Grid.ofRows
private theorem box27686_10_gram963_run0_eq : (box27686_10_gram957_right.bind (run row27686Orientation.signs 3 0x61a5507375a1)) = box27686_10_gram963_run0 := by decide +kernel

private theorem box27686_10_gram963_run : box27686_10_gram957_right.bind (run row27686Orientation.signs 3 0x61a5507375a1) = box27686_10_gram963_run0 :=
  box27686_10_gram963_run0_eq

private def box27686_10_gram963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram963_run0 0 0 3 7 (97624688250760) false).map Grid.toRows)
private def box27686_10_gram963_left : Option (Grid 12) := box27686_10_gram963_leftRows.map Grid.ofRows
private theorem box27686_10_gram963_left_eq : splitChild? row27686Orientation.signs box27686_10_gram963_run0 0 0 3 7 (97624688250760) false = box27686_10_gram963_left := by decide +kernel

private def box27686_10_gram963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram963_run0 0 0 3 7 (97624688250760) true).map Grid.toRows)
private def box27686_10_gram963_right : Option (Grid 12) := box27686_10_gram963_rightRows.map Grid.ofRows
private theorem box27686_10_gram963_right_eq : splitChild? row27686Orientation.signs box27686_10_gram963_run0 0 0 3 7 (97624688250760) true = box27686_10_gram963_right := by decide +kernel

private def box27686_10_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram963_left.bind (run row27686Orientation.signs 2 0x50315371))).map Grid.toRows)
private def box27686_10_gram964_run0 : Option (Grid 12) := box27686_10_gram964_run0Rows.map Grid.ofRows
private theorem box27686_10_gram964_run0_eq : (box27686_10_gram963_left.bind (run row27686Orientation.signs 2 0x50315371)) = box27686_10_gram964_run0 := by decide +kernel

private theorem box27686_10_gram964_run : box27686_10_gram963_left.bind (run row27686Orientation.signs 2 0x50315371) = box27686_10_gram964_run0 :=
  box27686_10_gram964_run0_eq

private def box27686_10_gram964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram964_run0 0 0 1 7 (-77369874984236) false).map Grid.toRows)
private def box27686_10_gram964_left : Option (Grid 12) := box27686_10_gram964_leftRows.map Grid.ofRows
private theorem box27686_10_gram964_left_eq : splitChild? row27686Orientation.signs box27686_10_gram964_run0 0 0 1 7 (-77369874984236) false = box27686_10_gram964_left := by decide +kernel

private def box27686_10_gram964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram964_run0 0 0 1 7 (-77369874984236) true).map Grid.toRows)
private def box27686_10_gram964_right : Option (Grid 12) := box27686_10_gram964_rightRows.map Grid.ofRows
private theorem box27686_10_gram964_right_eq : splitChild? row27686Orientation.signs box27686_10_gram964_run0 0 0 1 7 (-77369874984236) true = box27686_10_gram964_right := by decide +kernel

private def box27686_10_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram964_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_10_gram965_run0 : Option (Grid 12) := box27686_10_gram965_run0Rows.map Grid.ofRows
private theorem box27686_10_gram965_run0_eq : (box27686_10_gram964_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_10_gram965_run0 := by decide +kernel

private theorem box27686_10_gram965_run : box27686_10_gram964_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_10_gram965_run0 :=
  box27686_10_gram965_run0_eq

def box27686_10_gram965 : Tree 12 := .close 2 0xa7517531
private theorem box27686_10_gram965_checked : box27686_10_gram965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram964_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram965_run (by decide +kernel)

private def box27686_10_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram964_right.bind (run row27686Orientation.signs 32 0x862182a0213086b996b882a732a796a561a598a3a983a273807398439543957154715371a351a0518741a621862184a082a0a9409740213061a5a375a17587a3849381939783a273a07380739143904375a1a4714031a62132709840213084a743a7a375a17587a3a273807375a15371a451a051705154314031327043a732a7a375a17575a1a471a371537170517031))).map Grid.toRows)
private def box27686_10_gram966_run0 : Option (Grid 12) := box27686_10_gram966_run0Rows.map Grid.ofRows
private theorem box27686_10_gram966_run0_eq : (box27686_10_gram964_right.bind (run row27686Orientation.signs 32 0x862182a0213086b996b882a732a796a561a598a3a983a273807398439543957154715371a351a0518741a621862184a082a0a9409740213061a5a375a17587a3849381939783a273a07380739143904375a1a4714031a62132709840213084a743a7a375a17587a3a273807375a15371a451a051705154314031327043a732a7a375a17575a1a471a371537170517031)) = box27686_10_gram966_run0 := by decide +kernel

private def box27686_10_gram966_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram966_run0.bind (run row27686Orientation.signs 32 0x862182a0213086b996b882a732a796a561a598a3a983a273807398439543957154715371a351a0518741a621862184a082a0a9409740213061a5a375a17587a3849381939783a273a073807391439043))).map Grid.toRows)
private def box27686_10_gram966_run32 : Option (Grid 12) := box27686_10_gram966_run32Rows.map Grid.ofRows
private theorem box27686_10_gram966_run32_eq : (box27686_10_gram966_run0.bind (run row27686Orientation.signs 32 0x862182a0213086b996b882a732a796a561a598a3a983a273807398439543957154715371a351a0518741a621862184a082a0a9409740213061a5a375a17587a3849381939783a273a073807391439043)) = box27686_10_gram966_run32 := by decide +kernel

private def box27686_10_gram966_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram966_run32.bind (run row27686Orientation.signs 8 0x862182a0213086b996b882a732a796a5))).map Grid.toRows)
private def box27686_10_gram966_run64 : Option (Grid 12) := box27686_10_gram966_run64Rows.map Grid.ofRows
private theorem box27686_10_gram966_run64_eq : (box27686_10_gram966_run32.bind (run row27686Orientation.signs 8 0x862182a0213086b996b882a732a796a5)) = box27686_10_gram966_run64 := by decide +kernel

private theorem box27686_10_gram966_run : box27686_10_gram964_right.bind (run row27686Orientation.signs 72 0x862182a0213086b996b882a732a796a561a598a3a983a273807398439543957154715371a351a0518741a621862184a082a0a9409740213061a5a375a17587a3849381939783a273a07380739143904375a1a4714031a62132709840213084a743a7a375a17587a3a273807375a15371a451a051705154314031327043a732a7a375a17575a1a471a371537170517031) = box27686_10_gram966_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x862182a0213086b996b882a732a796a561a598a3a983a273807398439543957154715371a351a0518741a621862184a082a0a9409740213061a5a375a17587a3849381939783a273a07380739143904375a1a4714031a62132709840213084a743a7a375a17587a3a273807375a15371a451a051705154314031327043a732a7a375a17575a1a471a371537170517031 box27686_10_gram966_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x862182a0213086b996b882a732a796a561a598a3a983a273807398439543957154715371a351a0518741a621862184a082a0a9409740213061a5a375a17587a3849381939783a273a073807391439043 box27686_10_gram966_run32_eq (box27686_10_gram966_run64_eq))

def box27686_10_gram966 : Tree 12 := .close 72 0x862182a0213086b996b882a732a796a561a598a3a983a273807398439543957154715371a351a0518741a621862184a082a0a9409740213061a5a375a17587a3849381939783a273a07380739143904375a1a4714031a62132709840213084a743a7a375a17587a3a273807375a15371a451a051705154314031327043a732a7a375a17575a1a471a371537170517031
private theorem box27686_10_gram966_checked : box27686_10_gram966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram964_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram966_run (by decide +kernel)

def box27686_10_gram964 : Tree 12 := .split 2 0x50315371 1 7 (-77369874984236) box27686_10_gram965 box27686_10_gram966
private theorem box27686_10_gram964_checked : box27686_10_gram964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram963_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram964_run box27686_10_gram964_left_eq box27686_10_gram964_right_eq box27686_10_gram965_checked box27686_10_gram966_checked

private def box27686_10_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram963_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_10_gram967_run0 : Option (Grid 12) := box27686_10_gram967_run0Rows.map Grid.ofRows
private theorem box27686_10_gram967_run0_eq : (box27686_10_gram963_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_10_gram967_run0 := by decide +kernel

private theorem box27686_10_gram967_run : box27686_10_gram963_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_10_gram967_run0 :=
  box27686_10_gram967_run0_eq

def box27686_10_gram967 : Tree 12 := .close 2 0xa1757531
private theorem box27686_10_gram967_checked : box27686_10_gram967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram963_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram967_run (by decide +kernel)

def box27686_10_gram963 : Tree 12 := .split 3 0x61a5507375a1 3 7 (97624688250760) box27686_10_gram964 box27686_10_gram967
private theorem box27686_10_gram963_checked : box27686_10_gram963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram957_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram963_run box27686_10_gram963_left_eq box27686_10_gram963_right_eq box27686_10_gram964_checked box27686_10_gram967_checked

def box27686_10_gram957 : Tree 12 := .split 2 0x43718731 1 10 (135756195730783) box27686_10_gram958 box27686_10_gram963
private theorem box27686_10_gram957_checked : box27686_10_gram957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram955_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram957_run box27686_10_gram957_left_eq box27686_10_gram957_right_eq box27686_10_gram958_checked box27686_10_gram963_checked

def box27686_10_gram955 : Tree 12 := .split 1 0x7531 1 7 (-89047139133546) box27686_10_gram956 box27686_10_gram957
theorem box27686_10_gram955_checked : box27686_10_gram955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram925_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram955_run box27686_10_gram955_left_eq box27686_10_gram955_right_eq box27686_10_gram956_checked box27686_10_gram957_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
