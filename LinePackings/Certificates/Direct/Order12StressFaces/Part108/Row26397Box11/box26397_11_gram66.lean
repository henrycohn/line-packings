module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box11.Bounds

/-! # Gram checks for row 26397 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26397_11_gram66_run : box26397_11_gram22_right.bind (run row26397Orientation.signs 0 0x0) = box26397_11_gram22_right :=
  run_from_zero row26397Orientation.signs 0 box26397_11_gram22_right

private def box26397_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram22_right 0 0 4 7 (-71177256309251) false).map Grid.toRows)
private def box26397_11_gram66_left : Option (Grid 12) := box26397_11_gram66_leftRows.map Grid.ofRows
private theorem box26397_11_gram66_left_eq : splitChild? row26397Orientation.signs box26397_11_gram22_right 0 0 4 7 (-71177256309251) false = box26397_11_gram66_left := by decide +kernel

private def box26397_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram22_right 0 0 4 7 (-71177256309251) true).map Grid.toRows)
private def box26397_11_gram66_right : Option (Grid 12) := box26397_11_gram66_rightRows.map Grid.ofRows
private theorem box26397_11_gram66_right_eq : splitChild? row26397Orientation.signs box26397_11_gram22_right 0 0 4 7 (-71177256309251) true = box26397_11_gram66_right := by decide +kernel

private theorem box26397_11_gram67_run : box26397_11_gram66_left.bind (run row26397Orientation.signs 0 0x0) = box26397_11_gram66_left :=
  run_from_zero row26397Orientation.signs 0 box26397_11_gram66_left

private def box26397_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram66_left 0 0 2 4 (-65875216623003) false).map Grid.toRows)
private def box26397_11_gram67_left : Option (Grid 12) := box26397_11_gram67_leftRows.map Grid.ofRows
private theorem box26397_11_gram67_left_eq : splitChild? row26397Orientation.signs box26397_11_gram66_left 0 0 2 4 (-65875216623003) false = box26397_11_gram67_left := by decide +kernel

private def box26397_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram66_left 0 0 2 4 (-65875216623003) true).map Grid.toRows)
private def box26397_11_gram67_right : Option (Grid 12) := box26397_11_gram67_rightRows.map Grid.ofRows
private theorem box26397_11_gram67_right_eq : splitChild? row26397Orientation.signs box26397_11_gram66_left 0 0 2 4 (-65875216623003) true = box26397_11_gram67_right := by decide +kernel

private theorem box26397_11_gram68_run : box26397_11_gram67_left.bind (run row26397Orientation.signs 0 0x0) = box26397_11_gram67_left :=
  run_from_zero row26397Orientation.signs 0 box26397_11_gram67_left

private def box26397_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram67_left 0 0 4 7 (-94017899261327) false).map Grid.toRows)
private def box26397_11_gram68_left : Option (Grid 12) := box26397_11_gram68_leftRows.map Grid.ofRows
private theorem box26397_11_gram68_left_eq : splitChild? row26397Orientation.signs box26397_11_gram67_left 0 0 4 7 (-94017899261327) false = box26397_11_gram68_left := by decide +kernel

private def box26397_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram67_left 0 0 4 7 (-94017899261327) true).map Grid.toRows)
private def box26397_11_gram68_right : Option (Grid 12) := box26397_11_gram68_rightRows.map Grid.ofRows
private theorem box26397_11_gram68_right_eq : splitChild? row26397Orientation.signs box26397_11_gram67_left 0 0 4 7 (-94017899261327) true = box26397_11_gram68_right := by decide +kernel

private def box26397_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram68_left.bind (run row26397Orientation.signs 5 0x9164a784967492747642))).map Grid.toRows)
private def box26397_11_gram69_run0 : Option (Grid 12) := box26397_11_gram69_run0Rows.map Grid.ofRows
private theorem box26397_11_gram69_run0_eq : (box26397_11_gram68_left.bind (run row26397Orientation.signs 5 0x9164a784967492747642)) = box26397_11_gram69_run0 := by decide +kernel

private theorem box26397_11_gram69_run : box26397_11_gram68_left.bind (run row26397Orientation.signs 5 0x9164a784967492747642) = box26397_11_gram69_run0 :=
  box26397_11_gram69_run0_eq

private def box26397_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram69_run0 0 0 2 4 (-86064839731955) false).map Grid.toRows)
private def box26397_11_gram69_left : Option (Grid 12) := box26397_11_gram69_leftRows.map Grid.ofRows
private theorem box26397_11_gram69_left_eq : splitChild? row26397Orientation.signs box26397_11_gram69_run0 0 0 2 4 (-86064839731955) false = box26397_11_gram69_left := by decide +kernel

private def box26397_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram69_run0 0 0 2 4 (-86064839731955) true).map Grid.toRows)
private def box26397_11_gram69_right : Option (Grid 12) := box26397_11_gram69_rightRows.map Grid.ofRows
private theorem box26397_11_gram69_right_eq : splitChild? row26397Orientation.signs box26397_11_gram69_run0 0 0 2 4 (-86064839731955) true = box26397_11_gram69_right := by decide +kernel

private def box26397_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram69_left.bind (run row26397Orientation.signs 32 0x609790a6a076a6b5a065a794967476429042604265b150b16571b061a69061407120421075a9a4b8b497a497b476a6b5b9a5b1a5a794a094a784967492749074a0437642a04290427042604295327532a4328432a13265b1213042103210a4b8ba97b497b476b9a5b1a5b97492747364a29352937642a73295328432a132827142316521b460213071203210ba97b9a5b084b9747364a293ba73a253804395328432b061b960b460634061402130321075a9b387b0847364a29352938043b962604295328432b4718471b261b0618231716063403240714061402140631032102194916460727042a697709496749274764290422140))).map Grid.toRows)
private def box26397_11_gram70_run0 : Option (Grid 12) := box26397_11_gram70_run0Rows.map Grid.ofRows
private theorem box26397_11_gram70_run0_eq : (box26397_11_gram69_left.bind (run row26397Orientation.signs 32 0x609790a6a076a6b5a065a794967476429042604265b150b16571b061a69061407120421075a9a4b8b497a497b476a6b5b9a5b1a5a794a094a784967492749074a0437642a04290427042604295327532a4328432a13265b1213042103210a4b8ba97b497b476b9a5b1a5b97492747364a29352937642a73295328432a132827142316521b460213071203210ba97b9a5b084b9747364a293ba73a253804395328432b061b960b460634061402130321075a9b387b0847364a29352938043b962604295328432b4718471b261b0618231716063403240714061402140631032102194916460727042a697709496749274764290422140)) = box26397_11_gram70_run0 := by decide +kernel

private def box26397_11_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram70_run0.bind (run row26397Orientation.signs 32 0x609790a6a076a6b5a065a794967476429042604265b150b16571b061a69061407120421075a9a4b8b497a497b476a6b5b9a5b1a5a794a094a784967492749074a0437642a04290427042604295327532a4328432a13265b1213042103210a4b8ba97b497b476b9a5b1a5b97492747364a29352937642a73295328432a132827142316521b460213071203210ba97b9a5b084b9747364a293ba73a253804395328432b061b960b460634061402130321075a9b387b084))).map Grid.toRows)
private def box26397_11_gram70_run32 : Option (Grid 12) := box26397_11_gram70_run32Rows.map Grid.ofRows
private theorem box26397_11_gram70_run32_eq : (box26397_11_gram70_run0.bind (run row26397Orientation.signs 32 0x609790a6a076a6b5a065a794967476429042604265b150b16571b061a69061407120421075a9a4b8b497a497b476a6b5b9a5b1a5a794a094a784967492749074a0437642a04290427042604295327532a4328432a13265b1213042103210a4b8ba97b497b476b9a5b1a5b97492747364a29352937642a73295328432a132827142316521b460213071203210ba97b9a5b084b9747364a293ba73a253804395328432b061b960b460634061402130321075a9b387b084)) = box26397_11_gram70_run32 := by decide +kernel

private def box26397_11_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram70_run32.bind (run row26397Orientation.signs 32 0x609790a6a076a6b5a065a794967476429042604265b150b16571b061a69061407120421075a9a4b8b497a497b476a6b5b9a5b1a5a794a094a784967492749074a0437642a04290427042604295327532a4328432a13265b1213042103210a4b8ba97b497b476b9a5b1a5b97492747364a29352937642))).map Grid.toRows)
private def box26397_11_gram70_run64 : Option (Grid 12) := box26397_11_gram70_run64Rows.map Grid.ofRows
private theorem box26397_11_gram70_run64_eq : (box26397_11_gram70_run32.bind (run row26397Orientation.signs 32 0x609790a6a076a6b5a065a794967476429042604265b150b16571b061a69061407120421075a9a4b8b497a497b476a6b5b9a5b1a5a794a094a784967492749074a0437642a04290427042604295327532a4328432a13265b1213042103210a4b8ba97b497b476b9a5b1a5b97492747364a29352937642)) = box26397_11_gram70_run64 := by decide +kernel

private def box26397_11_gram70_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram70_run64.bind (run row26397Orientation.signs 27 0x609790a6a076a6b5a065a794967476429042604265b150b16571b061a69061407120421075a9a4b8b497a497b476a6b5b9a5b1a5a794))).map Grid.toRows)
private def box26397_11_gram70_run96 : Option (Grid 12) := box26397_11_gram70_run96Rows.map Grid.ofRows
private theorem box26397_11_gram70_run96_eq : (box26397_11_gram70_run64.bind (run row26397Orientation.signs 27 0x609790a6a076a6b5a065a794967476429042604265b150b16571b061a69061407120421075a9a4b8b497a497b476a6b5b9a5b1a5a794)) = box26397_11_gram70_run96 := by decide +kernel

private theorem box26397_11_gram70_run : box26397_11_gram69_left.bind (run row26397Orientation.signs 123 0x609790a6a076a6b5a065a794967476429042604265b150b16571b061a69061407120421075a9a4b8b497a497b476a6b5b9a5b1a5a794a094a784967492749074a0437642a04290427042604295327532a4328432a13265b1213042103210a4b8ba97b497b476b9a5b1a5b97492747364a29352937642a73295328432a132827142316521b460213071203210ba97b9a5b084b9747364a293ba73a253804395328432b061b960b460634061402130321075a9b387b0847364a29352938043b962604295328432b4718471b261b0618231716063403240714061402140631032102194916460727042a697709496749274764290422140) = box26397_11_gram70_run96 :=
  run_from_eq row26397Orientation.signs 32 91 0x609790a6a076a6b5a065a794967476429042604265b150b16571b061a69061407120421075a9a4b8b497a497b476a6b5b9a5b1a5a794a094a784967492749074a0437642a04290427042604295327532a4328432a13265b1213042103210a4b8ba97b497b476b9a5b1a5b97492747364a29352937642a73295328432a132827142316521b460213071203210ba97b9a5b084b9747364a293ba73a253804395328432b061b960b460634061402130321075a9b387b0847364a29352938043b962604295328432b4718471b261b0618231716063403240714061402140631032102194916460727042a697709496749274764290422140 box26397_11_gram70_run0_eq (run_from_eq row26397Orientation.signs 32 59 0x609790a6a076a6b5a065a794967476429042604265b150b16571b061a69061407120421075a9a4b8b497a497b476a6b5b9a5b1a5a794a094a784967492749074a0437642a04290427042604295327532a4328432a13265b1213042103210a4b8ba97b497b476b9a5b1a5b97492747364a29352937642a73295328432a132827142316521b460213071203210ba97b9a5b084b9747364a293ba73a253804395328432b061b960b460634061402130321075a9b387b084 box26397_11_gram70_run32_eq (run_from_eq row26397Orientation.signs 32 27 0x609790a6a076a6b5a065a794967476429042604265b150b16571b061a69061407120421075a9a4b8b497a497b476a6b5b9a5b1a5a794a094a784967492749074a0437642a04290427042604295327532a4328432a13265b1213042103210a4b8ba97b497b476b9a5b1a5b97492747364a29352937642 box26397_11_gram70_run64_eq (box26397_11_gram70_run96_eq)))

def box26397_11_gram70 : Tree 12 := .close 123 0x609790a6a076a6b5a065a794967476429042604265b150b16571b061a69061407120421075a9a4b8b497a497b476a6b5b9a5b1a5a794a094a784967492749074a0437642a04290427042604295327532a4328432a13265b1213042103210a4b8ba97b497b476b9a5b1a5b97492747364a29352937642a73295328432a132827142316521b460213071203210ba97b9a5b084b9747364a293ba73a253804395328432b061b960b460634061402130321075a9b387b0847364a29352938043b962604295328432b4718471b261b0618231716063403240714061402140631032102194916460727042a697709496749274764290422140
private theorem box26397_11_gram70_checked : box26397_11_gram70.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram69_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram70_run (by decide +kernel)

private def box26397_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram69_right.bind (run row26397Orientation.signs 6 0x312021433240321021949274))).map Grid.toRows)
private def box26397_11_gram71_run0 : Option (Grid 12) := box26397_11_gram71_run0Rows.map Grid.ofRows
private theorem box26397_11_gram71_run0_eq : (box26397_11_gram69_right.bind (run row26397Orientation.signs 6 0x312021433240321021949274)) = box26397_11_gram71_run0 := by decide +kernel

private theorem box26397_11_gram71_run : box26397_11_gram69_right.bind (run row26397Orientation.signs 6 0x312021433240321021949274) = box26397_11_gram71_run0 :=
  box26397_11_gram71_run0_eq

def box26397_11_gram71 : Tree 12 := .close 6 0x312021433240321021949274
private theorem box26397_11_gram71_checked : box26397_11_gram71.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram69_right = true :=
  Tree.checkToFrom_close_eq box26397_11_gram71_run (by decide +kernel)

def box26397_11_gram69 : Tree 12 := .split 5 0x9164a784967492747642 2 4 (-86064839731955) box26397_11_gram70 box26397_11_gram71
private theorem box26397_11_gram69_checked : box26397_11_gram69.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram68_left = true :=
  Tree.checkToFrom_split_eq box26397_11_gram69_run box26397_11_gram69_left_eq box26397_11_gram69_right_eq box26397_11_gram70_checked box26397_11_gram71_checked

private def box26397_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram68_right.bind (run row26397Orientation.signs 4 0x9064967492747642))).map Grid.toRows)
private def box26397_11_gram72_run0 : Option (Grid 12) := box26397_11_gram72_run0Rows.map Grid.ofRows
private theorem box26397_11_gram72_run0_eq : (box26397_11_gram68_right.bind (run row26397Orientation.signs 4 0x9064967492747642)) = box26397_11_gram72_run0 := by decide +kernel

private theorem box26397_11_gram72_run : box26397_11_gram68_right.bind (run row26397Orientation.signs 4 0x9064967492747642) = box26397_11_gram72_run0 :=
  box26397_11_gram72_run0_eq

private def box26397_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram72_run0 0 0 2 4 (-86064839731955) false).map Grid.toRows)
private def box26397_11_gram72_left : Option (Grid 12) := box26397_11_gram72_leftRows.map Grid.ofRows
private theorem box26397_11_gram72_left_eq : splitChild? row26397Orientation.signs box26397_11_gram72_run0 0 0 2 4 (-86064839731955) false = box26397_11_gram72_left := by decide +kernel

private def box26397_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram72_run0 0 0 2 4 (-86064839731955) true).map Grid.toRows)
private def box26397_11_gram72_right : Option (Grid 12) := box26397_11_gram72_rightRows.map Grid.ofRows
private theorem box26397_11_gram72_right_eq : splitChild? row26397Orientation.signs box26397_11_gram72_run0 0 0 2 4 (-86064839731955) true = box26397_11_gram72_right := by decide +kernel

private def box26397_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram72_left.bind (run row26397Orientation.signs 10 0x7240704270949064706460929042967492747642))).map Grid.toRows)
private def box26397_11_gram73_run0 : Option (Grid 12) := box26397_11_gram73_run0Rows.map Grid.ofRows
private theorem box26397_11_gram73_run0_eq : (box26397_11_gram72_left.bind (run row26397Orientation.signs 10 0x7240704270949064706460929042967492747642)) = box26397_11_gram73_run0 := by decide +kernel

private theorem box26397_11_gram73_run : box26397_11_gram72_left.bind (run row26397Orientation.signs 10 0x7240704270949064706460929042967492747642) = box26397_11_gram73_run0 :=
  box26397_11_gram73_run0_eq

def box26397_11_gram73 : Tree 12 := .close 10 0x7240704270949064706460929042967492747642
private theorem box26397_11_gram73_checked : box26397_11_gram73.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram72_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram73_run (by decide +kernel)

private def box26397_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram72_right.bind (run row26397Orientation.signs 7 0x4072704270966094967476429042))).map Grid.toRows)
private def box26397_11_gram74_run0 : Option (Grid 12) := box26397_11_gram74_run0Rows.map Grid.ofRows
private theorem box26397_11_gram74_run0_eq : (box26397_11_gram72_right.bind (run row26397Orientation.signs 7 0x4072704270966094967476429042)) = box26397_11_gram74_run0 := by decide +kernel

private theorem box26397_11_gram74_run : box26397_11_gram72_right.bind (run row26397Orientation.signs 7 0x4072704270966094967476429042) = box26397_11_gram74_run0 :=
  box26397_11_gram74_run0_eq

def box26397_11_gram74 : Tree 12 := .close 7 0x4072704270966094967476429042
private theorem box26397_11_gram74_checked : box26397_11_gram74.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram72_right = true :=
  Tree.checkToFrom_close_eq box26397_11_gram74_run (by decide +kernel)

def box26397_11_gram72 : Tree 12 := .split 4 0x9064967492747642 2 4 (-86064839731955) box26397_11_gram73 box26397_11_gram74
private theorem box26397_11_gram72_checked : box26397_11_gram72.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram68_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram72_run box26397_11_gram72_left_eq box26397_11_gram72_right_eq box26397_11_gram73_checked box26397_11_gram74_checked

def box26397_11_gram68 : Tree 12 := .split 0 0x0 4 7 (-94017899261327) box26397_11_gram69 box26397_11_gram72
private theorem box26397_11_gram68_checked : box26397_11_gram68.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram67_left = true :=
  Tree.checkToFrom_split_eq box26397_11_gram68_run box26397_11_gram68_left_eq box26397_11_gram68_right_eq box26397_11_gram69_checked box26397_11_gram72_checked

private theorem box26397_11_gram75_run : box26397_11_gram67_right.bind (run row26397Orientation.signs 0 0x0) = box26397_11_gram67_right :=
  run_from_zero row26397Orientation.signs 0 box26397_11_gram67_right

private def box26397_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram67_right 0 0 4 7 (-94017899261327) false).map Grid.toRows)
private def box26397_11_gram75_left : Option (Grid 12) := box26397_11_gram75_leftRows.map Grid.ofRows
private theorem box26397_11_gram75_left_eq : splitChild? row26397Orientation.signs box26397_11_gram67_right 0 0 4 7 (-94017899261327) false = box26397_11_gram75_left := by decide +kernel

private def box26397_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram67_right 0 0 4 7 (-94017899261327) true).map Grid.toRows)
private def box26397_11_gram75_right : Option (Grid 12) := box26397_11_gram75_rightRows.map Grid.ofRows
private theorem box26397_11_gram75_right_eq : splitChild? row26397Orientation.signs box26397_11_gram67_right 0 0 4 7 (-94017899261327) true = box26397_11_gram75_right := by decide +kernel

private def box26397_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram75_left.bind (run row26397Orientation.signs 11 0x70627642704274207094906290429674927470627642))).map Grid.toRows)
private def box26397_11_gram76_run0 : Option (Grid 12) := box26397_11_gram76_run0Rows.map Grid.ofRows
private theorem box26397_11_gram76_run0_eq : (box26397_11_gram75_left.bind (run row26397Orientation.signs 11 0x70627642704274207094906290429674927470627642)) = box26397_11_gram76_run0 := by decide +kernel

private theorem box26397_11_gram76_run : box26397_11_gram75_left.bind (run row26397Orientation.signs 11 0x70627642704274207094906290429674927470627642) = box26397_11_gram76_run0 :=
  box26397_11_gram76_run0_eq

def box26397_11_gram76 : Tree 12 := .close 11 0x70627642704274207094906290429674927470627642
private theorem box26397_11_gram76_checked : box26397_11_gram76.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram75_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram76_run (by decide +kernel)

private def box26397_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram75_right.bind (run row26397Orientation.signs 10 0x4072704270323240329090629042967492747642))).map Grid.toRows)
private def box26397_11_gram77_run0 : Option (Grid 12) := box26397_11_gram77_run0Rows.map Grid.ofRows
private theorem box26397_11_gram77_run0_eq : (box26397_11_gram75_right.bind (run row26397Orientation.signs 10 0x4072704270323240329090629042967492747642)) = box26397_11_gram77_run0 := by decide +kernel

private theorem box26397_11_gram77_run : box26397_11_gram75_right.bind (run row26397Orientation.signs 10 0x4072704270323240329090629042967492747642) = box26397_11_gram77_run0 :=
  box26397_11_gram77_run0_eq

def box26397_11_gram77 : Tree 12 := .close 10 0x4072704270323240329090629042967492747642
private theorem box26397_11_gram77_checked : box26397_11_gram77.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram75_right = true :=
  Tree.checkToFrom_close_eq box26397_11_gram77_run (by decide +kernel)

def box26397_11_gram75 : Tree 12 := .split 0 0x0 4 7 (-94017899261327) box26397_11_gram76 box26397_11_gram77
private theorem box26397_11_gram75_checked : box26397_11_gram75.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram67_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram75_run box26397_11_gram75_left_eq box26397_11_gram75_right_eq box26397_11_gram76_checked box26397_11_gram77_checked

def box26397_11_gram67 : Tree 12 := .split 0 0x0 2 4 (-65875216623003) box26397_11_gram68 box26397_11_gram75
private theorem box26397_11_gram67_checked : box26397_11_gram67.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram66_left = true :=
  Tree.checkToFrom_split_eq box26397_11_gram67_run box26397_11_gram67_left_eq box26397_11_gram67_right_eq box26397_11_gram68_checked box26397_11_gram75_checked

private theorem box26397_11_gram78_run : box26397_11_gram66_right.bind (run row26397Orientation.signs 0 0x0) = box26397_11_gram66_right :=
  run_from_zero row26397Orientation.signs 0 box26397_11_gram66_right

private def box26397_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram66_right 0 0 2 4 (-65875216623003) false).map Grid.toRows)
private def box26397_11_gram78_left : Option (Grid 12) := box26397_11_gram78_leftRows.map Grid.ofRows
private theorem box26397_11_gram78_left_eq : splitChild? row26397Orientation.signs box26397_11_gram66_right 0 0 2 4 (-65875216623003) false = box26397_11_gram78_left := by decide +kernel

private def box26397_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram66_right 0 0 2 4 (-65875216623003) true).map Grid.toRows)
private def box26397_11_gram78_right : Option (Grid 12) := box26397_11_gram78_rightRows.map Grid.ofRows
private theorem box26397_11_gram78_right_eq : splitChild? row26397Orientation.signs box26397_11_gram66_right 0 0 2 4 (-65875216623003) true = box26397_11_gram78_right := by decide +kernel

private theorem box26397_11_gram79_run : box26397_11_gram78_left.bind (run row26397Orientation.signs 0 0x0) = box26397_11_gram78_left :=
  run_from_zero row26397Orientation.signs 0 box26397_11_gram78_left

private def box26397_11_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram78_left 0 0 4 7 (-48336613357175) false).map Grid.toRows)
private def box26397_11_gram79_left : Option (Grid 12) := box26397_11_gram79_leftRows.map Grid.ofRows
private theorem box26397_11_gram79_left_eq : splitChild? row26397Orientation.signs box26397_11_gram78_left 0 0 4 7 (-48336613357175) false = box26397_11_gram79_left := by decide +kernel

private def box26397_11_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram78_left 0 0 4 7 (-48336613357175) true).map Grid.toRows)
private def box26397_11_gram79_right : Option (Grid 12) := box26397_11_gram79_rightRows.map Grid.ofRows
private theorem box26397_11_gram79_right_eq : splitChild? row26397Orientation.signs box26397_11_gram78_left 0 0 4 7 (-48336613357175) true = box26397_11_gram79_right := by decide +kernel

private def box26397_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram79_left.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_11_gram80_run0 : Option (Grid 12) := box26397_11_gram80_run0Rows.map Grid.ofRows
private theorem box26397_11_gram80_run0_eq : (box26397_11_gram79_left.bind (run row26397Orientation.signs 1 0x9274)) = box26397_11_gram80_run0 := by decide +kernel

private theorem box26397_11_gram80_run : box26397_11_gram79_left.bind (run row26397Orientation.signs 1 0x9274) = box26397_11_gram80_run0 :=
  box26397_11_gram80_run0_eq

private def box26397_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram80_run0 0 0 2 4 (-86064839731955) false).map Grid.toRows)
private def box26397_11_gram80_left : Option (Grid 12) := box26397_11_gram80_leftRows.map Grid.ofRows
private theorem box26397_11_gram80_left_eq : splitChild? row26397Orientation.signs box26397_11_gram80_run0 0 0 2 4 (-86064839731955) false = box26397_11_gram80_left := by decide +kernel

private def box26397_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram80_run0 0 0 2 4 (-86064839731955) true).map Grid.toRows)
private def box26397_11_gram80_right : Option (Grid 12) := box26397_11_gram80_rightRows.map Grid.ofRows
private theorem box26397_11_gram80_right_eq : splitChild? row26397Orientation.signs box26397_11_gram80_run0 0 0 2 4 (-86064839731955) true = box26397_11_gram80_right := by decide +kernel

private def box26397_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram80_left.bind (run row26397Orientation.signs 4 0x4097709490727042))).map Grid.toRows)
private def box26397_11_gram81_run0 : Option (Grid 12) := box26397_11_gram81_run0Rows.map Grid.ofRows
private theorem box26397_11_gram81_run0_eq : (box26397_11_gram80_left.bind (run row26397Orientation.signs 4 0x4097709490727042)) = box26397_11_gram81_run0 := by decide +kernel

private theorem box26397_11_gram81_run : box26397_11_gram80_left.bind (run row26397Orientation.signs 4 0x4097709490727042) = box26397_11_gram81_run0 :=
  box26397_11_gram81_run0_eq

def box26397_11_gram81 : Tree 12 := .close 4 0x4097709490727042
private theorem box26397_11_gram81_checked : box26397_11_gram81.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram80_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram81_run (by decide +kernel)

private def box26397_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram80_right.bind (run row26397Orientation.signs 3 0x709490727042))).map Grid.toRows)
private def box26397_11_gram82_run0 : Option (Grid 12) := box26397_11_gram82_run0Rows.map Grid.ofRows
private theorem box26397_11_gram82_run0_eq : (box26397_11_gram80_right.bind (run row26397Orientation.signs 3 0x709490727042)) = box26397_11_gram82_run0 := by decide +kernel

private theorem box26397_11_gram82_run : box26397_11_gram80_right.bind (run row26397Orientation.signs 3 0x709490727042) = box26397_11_gram82_run0 :=
  box26397_11_gram82_run0_eq

def box26397_11_gram82 : Tree 12 := .close 3 0x709490727042
private theorem box26397_11_gram82_checked : box26397_11_gram82.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram80_right = true :=
  Tree.checkToFrom_close_eq box26397_11_gram82_run (by decide +kernel)

def box26397_11_gram80 : Tree 12 := .split 1 0x9274 2 4 (-86064839731955) box26397_11_gram81 box26397_11_gram82
private theorem box26397_11_gram80_checked : box26397_11_gram80.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram79_left = true :=
  Tree.checkToFrom_split_eq box26397_11_gram80_run box26397_11_gram80_left_eq box26397_11_gram80_right_eq box26397_11_gram81_checked box26397_11_gram82_checked

private def box26397_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram79_right.bind (run row26397Orientation.signs 10 0x217476217140713075a9a7937340607476427042))).map Grid.toRows)
private def box26397_11_gram83_run0 : Option (Grid 12) := box26397_11_gram83_run0Rows.map Grid.ofRows
private theorem box26397_11_gram83_run0_eq : (box26397_11_gram79_right.bind (run row26397Orientation.signs 10 0x217476217140713075a9a7937340607476427042)) = box26397_11_gram83_run0 := by decide +kernel

private theorem box26397_11_gram83_run : box26397_11_gram79_right.bind (run row26397Orientation.signs 10 0x217476217140713075a9a7937340607476427042) = box26397_11_gram83_run0 :=
  box26397_11_gram83_run0_eq

private def box26397_11_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram83_run0 0 0 2 4 (-86064839731955) false).map Grid.toRows)
private def box26397_11_gram83_left : Option (Grid 12) := box26397_11_gram83_leftRows.map Grid.ofRows
private theorem box26397_11_gram83_left_eq : splitChild? row26397Orientation.signs box26397_11_gram83_run0 0 0 2 4 (-86064839731955) false = box26397_11_gram83_left := by decide +kernel

private def box26397_11_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram83_run0 0 0 2 4 (-86064839731955) true).map Grid.toRows)
private def box26397_11_gram83_right : Option (Grid 12) := box26397_11_gram83_rightRows.map Grid.ofRows
private theorem box26397_11_gram83_right_eq : splitChild? row26397Orientation.signs box26397_11_gram83_run0 0 0 2 4 (-86064839731955) true = box26397_11_gram83_right := by decide +kernel

private def box26397_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram83_left.bind (run row26397Orientation.signs 26 0xba7575b4a7b375b3ba737563ba5365b1b78154717531b34073406340714071b8b187b476b176b0766174b0747642714270426042))).map Grid.toRows)
private def box26397_11_gram84_run0 : Option (Grid 12) := box26397_11_gram84_run0Rows.map Grid.ofRows
private theorem box26397_11_gram84_run0_eq : (box26397_11_gram83_left.bind (run row26397Orientation.signs 26 0xba7575b4a7b375b3ba737563ba5365b1b78154717531b34073406340714071b8b187b476b176b0766174b0747642714270426042)) = box26397_11_gram84_run0 := by decide +kernel

private theorem box26397_11_gram84_run : box26397_11_gram83_left.bind (run row26397Orientation.signs 26 0xba7575b4a7b375b3ba737563ba5365b1b78154717531b34073406340714071b8b187b476b176b0766174b0747642714270426042) = box26397_11_gram84_run0 :=
  box26397_11_gram84_run0_eq

def box26397_11_gram84 : Tree 12 := .close 26 0xba7575b4a7b375b3ba737563ba5365b1b78154717531b34073406340714071b8b187b476b176b0766174b0747642714270426042
private theorem box26397_11_gram84_checked : box26397_11_gram84.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram83_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram84_run (by decide +kernel)

private def box26397_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram83_right.bind (run row26397Orientation.signs 3 0x312032412140))).map Grid.toRows)
private def box26397_11_gram85_run0 : Option (Grid 12) := box26397_11_gram85_run0Rows.map Grid.ofRows
private theorem box26397_11_gram85_run0_eq : (box26397_11_gram83_right.bind (run row26397Orientation.signs 3 0x312032412140)) = box26397_11_gram85_run0 := by decide +kernel

private theorem box26397_11_gram85_run : box26397_11_gram83_right.bind (run row26397Orientation.signs 3 0x312032412140) = box26397_11_gram85_run0 :=
  box26397_11_gram85_run0_eq

def box26397_11_gram85 : Tree 12 := .close 3 0x312032412140
private theorem box26397_11_gram85_checked : box26397_11_gram85.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram83_right = true :=
  Tree.checkToFrom_close_eq box26397_11_gram85_run (by decide +kernel)

def box26397_11_gram83 : Tree 12 := .split 10 0x217476217140713075a9a7937340607476427042 2 4 (-86064839731955) box26397_11_gram84 box26397_11_gram85
private theorem box26397_11_gram83_checked : box26397_11_gram83.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram79_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram83_run box26397_11_gram83_left_eq box26397_11_gram83_right_eq box26397_11_gram84_checked box26397_11_gram85_checked

def box26397_11_gram79 : Tree 12 := .split 0 0x0 4 7 (-48336613357175) box26397_11_gram80 box26397_11_gram83
private theorem box26397_11_gram79_checked : box26397_11_gram79.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram78_left = true :=
  Tree.checkToFrom_split_eq box26397_11_gram79_run box26397_11_gram79_left_eq box26397_11_gram79_right_eq box26397_11_gram80_checked box26397_11_gram83_checked

private def box26397_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram78_right.bind (run row26397Orientation.signs 32 0xa097a087a7b5ba73a04390727042703292414231b321a470a7407540324021404230321075a9a087a7849174217450748073a453847154717341704175313270734071407130732092747042))).map Grid.toRows)
private def box26397_11_gram86_run0 : Option (Grid 12) := box26397_11_gram86_run0Rows.map Grid.ofRows
private theorem box26397_11_gram86_run0_eq : (box26397_11_gram78_right.bind (run row26397Orientation.signs 32 0xa097a087a7b5ba73a04390727042703292414231b321a470a7407540324021404230321075a9a087a7849174217450748073a453847154717341704175313270734071407130732092747042)) = box26397_11_gram86_run0 := by decide +kernel

private def box26397_11_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram86_run0.bind (run row26397Orientation.signs 6 0xa097a087a7b5ba73a0439072))).map Grid.toRows)
private def box26397_11_gram86_run32 : Option (Grid 12) := box26397_11_gram86_run32Rows.map Grid.ofRows
private theorem box26397_11_gram86_run32_eq : (box26397_11_gram86_run0.bind (run row26397Orientation.signs 6 0xa097a087a7b5ba73a0439072)) = box26397_11_gram86_run32 := by decide +kernel

private theorem box26397_11_gram86_run : box26397_11_gram78_right.bind (run row26397Orientation.signs 38 0xa097a087a7b5ba73a04390727042703292414231b321a470a7407540324021404230321075a9a087a7849174217450748073a453847154717341704175313270734071407130732092747042) = box26397_11_gram86_run32 :=
  run_from_eq row26397Orientation.signs 32 6 0xa097a087a7b5ba73a04390727042703292414231b321a470a7407540324021404230321075a9a087a7849174217450748073a453847154717341704175313270734071407130732092747042 box26397_11_gram86_run0_eq (box26397_11_gram86_run32_eq)

def box26397_11_gram86 : Tree 12 := .close 38 0xa097a087a7b5ba73a04390727042703292414231b321a470a7407540324021404230321075a9a087a7849174217450748073a453847154717341704175313270734071407130732092747042
private theorem box26397_11_gram86_checked : box26397_11_gram86.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram78_right = true :=
  Tree.checkToFrom_close_eq box26397_11_gram86_run (by decide +kernel)

def box26397_11_gram78 : Tree 12 := .split 0 0x0 2 4 (-65875216623003) box26397_11_gram79 box26397_11_gram86
private theorem box26397_11_gram78_checked : box26397_11_gram78.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram66_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram78_run box26397_11_gram78_left_eq box26397_11_gram78_right_eq box26397_11_gram79_checked box26397_11_gram86_checked

def box26397_11_gram66 : Tree 12 := .split 0 0x0 4 7 (-71177256309251) box26397_11_gram67 box26397_11_gram78
theorem box26397_11_gram66_checked : box26397_11_gram66.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram66_run box26397_11_gram66_left_eq box26397_11_gram66_right_eq box26397_11_gram67_checked box26397_11_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
