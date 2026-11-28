module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_14_gram26_run : box27686_14_gram25_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram25_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram25_left

private def box27686_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram25_left 0 0 1 7 (-160205639698577) false).map Grid.toRows)
private def box27686_14_gram26_left : Option (Grid 12) := box27686_14_gram26_leftRows.map Grid.ofRows
private theorem box27686_14_gram26_left_eq : splitChild? row27686Orientation.signs box27686_14_gram25_left 0 0 1 7 (-160205639698577) false = box27686_14_gram26_left := by decide +kernel

private def box27686_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram25_left 0 0 1 7 (-160205639698577) true).map Grid.toRows)
private def box27686_14_gram26_right : Option (Grid 12) := box27686_14_gram26_rightRows.map Grid.ofRows
private theorem box27686_14_gram26_right_eq : splitChild? row27686Orientation.signs box27686_14_gram25_left 0 0 1 7 (-160205639698577) true = box27686_14_gram26_right := by decide +kernel

private def box27686_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram26_left.bind (run row27686Orientation.signs 8 0x43519541974091745471974175417031))).map Grid.toRows)
private def box27686_14_gram27_run0 : Option (Grid 12) := box27686_14_gram27_run0Rows.map Grid.ofRows
private theorem box27686_14_gram27_run0_eq : (box27686_14_gram26_left.bind (run row27686Orientation.signs 8 0x43519541974091745471974175417031)) = box27686_14_gram27_run0 := by decide +kernel

private theorem box27686_14_gram27_run : box27686_14_gram26_left.bind (run row27686Orientation.signs 8 0x43519541974091745471974175417031) = box27686_14_gram27_run0 :=
  box27686_14_gram27_run0_eq

private def box27686_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram27_run0 0 0 1 10 (67499614214712) false).map Grid.toRows)
private def box27686_14_gram27_left : Option (Grid 12) := box27686_14_gram27_leftRows.map Grid.ofRows
private theorem box27686_14_gram27_left_eq : splitChild? row27686Orientation.signs box27686_14_gram27_run0 0 0 1 10 (67499614214712) false = box27686_14_gram27_left := by decide +kernel

private def box27686_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram27_run0 0 0 1 10 (67499614214712) true).map Grid.toRows)
private def box27686_14_gram27_right : Option (Grid 12) := box27686_14_gram27_rightRows.map Grid.ofRows
private theorem box27686_14_gram27_right_eq : splitChild? row27686Orientation.signs box27686_14_gram27_run0 0 0 1 10 (67499614214712) true = box27686_14_gram27_right := by decide +kernel

private def box27686_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram27_left.bind (run row27686Orientation.signs 32 0x82a721a79573a25173415321321052a721a7a25121a771a4a1744371a271a25121a7a25121a7a2514370927021a74391a471a2517341703121a771a4917375a14391a471a2517341974021a771a4a974a17491734391a471a251703121a771a4a1749173a471a251974021a771a4a174a471a251703121a771a4a174a47171a4a174a451))).map Grid.toRows)
private def box27686_14_gram28_run0 : Option (Grid 12) := box27686_14_gram28_run0Rows.map Grid.ofRows
private theorem box27686_14_gram28_run0_eq : (box27686_14_gram27_left.bind (run row27686Orientation.signs 32 0x82a721a79573a25173415321321052a721a7a25121a771a4a1744371a271a25121a7a25121a7a2514370927021a74391a471a2517341703121a771a4917375a14391a471a2517341974021a771a4a974a17491734391a471a251703121a771a4a1749173a471a251974021a771a4a174a471a251703121a771a4a174a47171a4a174a451)) = box27686_14_gram28_run0 := by decide +kernel

private def box27686_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram28_run0.bind (run row27686Orientation.signs 32 0x82a721a79573a25173415321321052a721a7a25121a771a4a1744371a271a25121a7a25121a7a2514370927021a74391a471a2517341703121a771a4917375a14391a471))).map Grid.toRows)
private def box27686_14_gram28_run32 : Option (Grid 12) := box27686_14_gram28_run32Rows.map Grid.ofRows
private theorem box27686_14_gram28_run32_eq : (box27686_14_gram28_run0.bind (run row27686Orientation.signs 32 0x82a721a79573a25173415321321052a721a7a25121a771a4a1744371a271a25121a7a25121a7a2514370927021a74391a471a2517341703121a771a4917375a14391a471)) = box27686_14_gram28_run32 := by decide +kernel

private def box27686_14_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram28_run32.bind (run row27686Orientation.signs 2 0x82a721a7))).map Grid.toRows)
private def box27686_14_gram28_run64 : Option (Grid 12) := box27686_14_gram28_run64Rows.map Grid.ofRows
private theorem box27686_14_gram28_run64_eq : (box27686_14_gram28_run32.bind (run row27686Orientation.signs 2 0x82a721a7)) = box27686_14_gram28_run64 := by decide +kernel

private theorem box27686_14_gram28_run : box27686_14_gram27_left.bind (run row27686Orientation.signs 66 0x82a721a79573a25173415321321052a721a7a25121a771a4a1744371a271a25121a7a25121a7a2514370927021a74391a471a2517341703121a771a4917375a14391a471a2517341974021a771a4a974a17491734391a471a251703121a771a4a1749173a471a251974021a771a4a174a471a251703121a771a4a174a47171a4a174a451) = box27686_14_gram28_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x82a721a79573a25173415321321052a721a7a25121a771a4a1744371a271a25121a7a25121a7a2514370927021a74391a471a2517341703121a771a4917375a14391a471a2517341974021a771a4a974a17491734391a471a251703121a771a4a1749173a471a251974021a771a4a174a471a251703121a771a4a174a47171a4a174a451 box27686_14_gram28_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x82a721a79573a25173415321321052a721a7a25121a771a4a1744371a271a25121a7a25121a7a2514370927021a74391a471a2517341703121a771a4917375a14391a471 box27686_14_gram28_run32_eq (box27686_14_gram28_run64_eq))

private def box27686_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram28_run64 0 0 1 10 (46639170094253) false).map Grid.toRows)
private def box27686_14_gram28_left : Option (Grid 12) := box27686_14_gram28_leftRows.map Grid.ofRows
private theorem box27686_14_gram28_left_eq : splitChild? row27686Orientation.signs box27686_14_gram28_run64 0 0 1 10 (46639170094253) false = box27686_14_gram28_left := by decide +kernel

private def box27686_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram28_run64 0 0 1 10 (46639170094253) true).map Grid.toRows)
private def box27686_14_gram28_right : Option (Grid 12) := box27686_14_gram28_rightRows.map Grid.ofRows
private theorem box27686_14_gram28_right_eq : splitChild? row27686Orientation.signs box27686_14_gram28_run64 0 0 1 10 (46639170094253) true = box27686_14_gram28_right := by decide +kernel

private def box27686_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram28_left.bind (run row27686Orientation.signs 2 0xa271a251))).map Grid.toRows)
private def box27686_14_gram29_run0 : Option (Grid 12) := box27686_14_gram29_run0Rows.map Grid.ofRows
private theorem box27686_14_gram29_run0_eq : (box27686_14_gram28_left.bind (run row27686Orientation.signs 2 0xa271a251)) = box27686_14_gram29_run0 := by decide +kernel

private theorem box27686_14_gram29_run : box27686_14_gram28_left.bind (run row27686Orientation.signs 2 0xa271a251) = box27686_14_gram29_run0 :=
  box27686_14_gram29_run0_eq

def box27686_14_gram29 : Tree 12 := .close 2 0xa271a251
private theorem box27686_14_gram29_checked : box27686_14_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram29_run (by decide +kernel)

private def box27686_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram28_right.bind (run row27686Orientation.signs 32 0x10a5a094a983985292a182a1a471a271a251a34185215021a9709740954082a752a721a771a4a98392739173985375a154a1a471a271a071a251a051a341703140318521532150213210))).map Grid.toRows)
private def box27686_14_gram30_run0 : Option (Grid 12) := box27686_14_gram30_run0Rows.map Grid.ofRows
private theorem box27686_14_gram30_run0_eq : (box27686_14_gram28_right.bind (run row27686Orientation.signs 32 0x10a5a094a983985292a182a1a471a271a251a34185215021a9709740954082a752a721a771a4a98392739173985375a154a1a471a271a071a251a051a341703140318521532150213210)) = box27686_14_gram30_run0 := by decide +kernel

private def box27686_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram30_run0.bind (run row27686Orientation.signs 5 0x10a5a094a983985292a1))).map Grid.toRows)
private def box27686_14_gram30_run32 : Option (Grid 12) := box27686_14_gram30_run32Rows.map Grid.ofRows
private theorem box27686_14_gram30_run32_eq : (box27686_14_gram30_run0.bind (run row27686Orientation.signs 5 0x10a5a094a983985292a1)) = box27686_14_gram30_run32 := by decide +kernel

private theorem box27686_14_gram30_run : box27686_14_gram28_right.bind (run row27686Orientation.signs 37 0x10a5a094a983985292a182a1a471a271a251a34185215021a9709740954082a752a721a771a4a98392739173985375a154a1a471a271a071a251a051a341703140318521532150213210) = box27686_14_gram30_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x10a5a094a983985292a182a1a471a271a251a34185215021a9709740954082a752a721a771a4a98392739173985375a154a1a471a271a071a251a051a341703140318521532150213210 box27686_14_gram30_run0_eq (box27686_14_gram30_run32_eq)

def box27686_14_gram30 : Tree 12 := .close 37 0x10a5a094a983985292a182a1a471a271a251a34185215021a9709740954082a752a721a771a4a98392739173985375a154a1a471a271a071a251a051a341703140318521532150213210
private theorem box27686_14_gram30_checked : box27686_14_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram30_run (by decide +kernel)

def box27686_14_gram28 : Tree 12 := .split 66 0x82a721a79573a25173415321321052a721a7a25121a771a4a1744371a271a25121a7a25121a7a2514370927021a74391a471a2517341703121a771a4917375a14391a471a2517341974021a771a4a974a17491734391a471a251703121a771a4a1749173a471a251974021a771a4a174a471a251703121a771a4a174a47171a4a174a451 1 10 (46639170094253) box27686_14_gram29 box27686_14_gram30
private theorem box27686_14_gram28_checked : box27686_14_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram28_run box27686_14_gram28_left_eq box27686_14_gram28_right_eq box27686_14_gram29_checked box27686_14_gram30_checked

private def box27686_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram27_right.bind (run row27686Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27686_14_gram31_run0 : Option (Grid 12) := box27686_14_gram31_run0Rows.map Grid.ofRows
private theorem box27686_14_gram31_run0_eq : (box27686_14_gram27_right.bind (run row27686Orientation.signs 1 0xa974)) = box27686_14_gram31_run0 := by decide +kernel

private theorem box27686_14_gram31_run : box27686_14_gram27_right.bind (run row27686Orientation.signs 1 0xa974) = box27686_14_gram31_run0 :=
  box27686_14_gram31_run0_eq

private def box27686_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram31_run0 0 0 3 7 (-56688963394325) false).map Grid.toRows)
private def box27686_14_gram31_left : Option (Grid 12) := box27686_14_gram31_leftRows.map Grid.ofRows
private theorem box27686_14_gram31_left_eq : splitChild? row27686Orientation.signs box27686_14_gram31_run0 0 0 3 7 (-56688963394325) false = box27686_14_gram31_left := by decide +kernel

private def box27686_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram31_run0 0 0 3 7 (-56688963394325) true).map Grid.toRows)
private def box27686_14_gram31_right : Option (Grid 12) := box27686_14_gram31_rightRows.map Grid.ofRows
private theorem box27686_14_gram31_right_eq : splitChild? row27686Orientation.signs box27686_14_gram31_run0 0 0 3 7 (-56688963394325) true = box27686_14_gram31_right := by decide +kernel

private def box27686_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram31_left.bind (run row27686Orientation.signs 13 0x73a88793a3417341983191734391a47197407130917370317130))).map Grid.toRows)
private def box27686_14_gram32_run0 : Option (Grid 12) := box27686_14_gram32_run0Rows.map Grid.ofRows
private theorem box27686_14_gram32_run0_eq : (box27686_14_gram31_left.bind (run row27686Orientation.signs 13 0x73a88793a3417341983191734391a47197407130917370317130)) = box27686_14_gram32_run0 := by decide +kernel

private theorem box27686_14_gram32_run : box27686_14_gram31_left.bind (run row27686Orientation.signs 13 0x73a88793a3417341983191734391a47197407130917370317130) = box27686_14_gram32_run0 :=
  box27686_14_gram32_run0_eq

def box27686_14_gram32 : Tree 12 := .close 13 0x73a88793a3417341983191734391a47197407130917370317130
private theorem box27686_14_gram32_checked : box27686_14_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram32_run (by decide +kernel)

private def box27686_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram31_right.bind (run row27686Orientation.signs 16 0x9740713090738091703140319740917390734371403143709740713070317130))).map Grid.toRows)
private def box27686_14_gram33_run0 : Option (Grid 12) := box27686_14_gram33_run0Rows.map Grid.ofRows
private theorem box27686_14_gram33_run0_eq : (box27686_14_gram31_right.bind (run row27686Orientation.signs 16 0x9740713090738091703140319740917390734371403143709740713070317130)) = box27686_14_gram33_run0 := by decide +kernel

private theorem box27686_14_gram33_run : box27686_14_gram31_right.bind (run row27686Orientation.signs 16 0x9740713090738091703140319740917390734371403143709740713070317130) = box27686_14_gram33_run0 :=
  box27686_14_gram33_run0_eq

private def box27686_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram33_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram33_left : Option (Grid 12) := box27686_14_gram33_leftRows.map Grid.ofRows
private theorem box27686_14_gram33_left_eq : splitChild? row27686Orientation.signs box27686_14_gram33_run0 0 0 1 10 (90676120585678) false = box27686_14_gram33_left := by decide +kernel

private def box27686_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram33_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram33_right : Option (Grid 12) := box27686_14_gram33_rightRows.map Grid.ofRows
private theorem box27686_14_gram33_right_eq : splitChild? row27686Orientation.signs box27686_14_gram33_run0 0 0 1 10 (90676120585678) true = box27686_14_gram33_right := by decide +kernel

private def box27686_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram33_left.bind (run row27686Orientation.signs 10 0xa097a983a970987087a380a3a341a041a471a071))).map Grid.toRows)
private def box27686_14_gram34_run0 : Option (Grid 12) := box27686_14_gram34_run0Rows.map Grid.ofRows
private theorem box27686_14_gram34_run0_eq : (box27686_14_gram33_left.bind (run row27686Orientation.signs 10 0xa097a983a970987087a380a3a341a041a471a071)) = box27686_14_gram34_run0 := by decide +kernel

private theorem box27686_14_gram34_run : box27686_14_gram33_left.bind (run row27686Orientation.signs 10 0xa097a983a970987087a380a3a341a041a471a071) = box27686_14_gram34_run0 :=
  box27686_14_gram34_run0_eq

def box27686_14_gram34 : Tree 12 := .close 10 0xa097a983a970987087a380a3a341a041a471a071
private theorem box27686_14_gram34_checked : box27686_14_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram34_run (by decide +kernel)

private def box27686_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram33_right.bind (run row27686Orientation.signs 13 0xa097a094a983a970987087a380a3a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_14_gram35_run0 : Option (Grid 12) := box27686_14_gram35_run0Rows.map Grid.ofRows
private theorem box27686_14_gram35_run0_eq : (box27686_14_gram33_right.bind (run row27686Orientation.signs 13 0xa097a094a983a970987087a380a3a051a341a041504154a1a471)) = box27686_14_gram35_run0 := by decide +kernel

private theorem box27686_14_gram35_run : box27686_14_gram33_right.bind (run row27686Orientation.signs 13 0xa097a094a983a970987087a380a3a051a341a041504154a1a471) = box27686_14_gram35_run0 :=
  box27686_14_gram35_run0_eq

def box27686_14_gram35 : Tree 12 := .close 13 0xa097a094a983a970987087a380a3a051a341a041504154a1a471
private theorem box27686_14_gram35_checked : box27686_14_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram35_run (by decide +kernel)

def box27686_14_gram33 : Tree 12 := .split 16 0x9740713090738091703140319740917390734371403143709740713070317130 1 10 (90676120585678) box27686_14_gram34 box27686_14_gram35
private theorem box27686_14_gram33_checked : box27686_14_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram33_run box27686_14_gram33_left_eq box27686_14_gram33_right_eq box27686_14_gram34_checked box27686_14_gram35_checked

def box27686_14_gram31 : Tree 12 := .split 1 0xa974 3 7 (-56688963394325) box27686_14_gram32 box27686_14_gram33
private theorem box27686_14_gram31_checked : box27686_14_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram31_run box27686_14_gram31_left_eq box27686_14_gram31_right_eq box27686_14_gram32_checked box27686_14_gram33_checked

def box27686_14_gram27 : Tree 12 := .split 8 0x43519541974091745471974175417031 1 10 (67499614214712) box27686_14_gram28 box27686_14_gram31
private theorem box27686_14_gram27_checked : box27686_14_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram27_run box27686_14_gram27_left_eq box27686_14_gram27_right_eq box27686_14_gram28_checked box27686_14_gram31_checked

private theorem box27686_14_gram36_run : box27686_14_gram26_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram26_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram26_right

private def box27686_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram26_right 0 0 1 10 (67499614214712) false).map Grid.toRows)
private def box27686_14_gram36_left : Option (Grid 12) := box27686_14_gram36_leftRows.map Grid.ofRows
private theorem box27686_14_gram36_left_eq : splitChild? row27686Orientation.signs box27686_14_gram26_right 0 0 1 10 (67499614214712) false = box27686_14_gram36_left := by decide +kernel

private def box27686_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram26_right 0 0 1 10 (67499614214712) true).map Grid.toRows)
private def box27686_14_gram36_right : Option (Grid 12) := box27686_14_gram36_rightRows.map Grid.ofRows
private theorem box27686_14_gram36_right_eq : splitChild? row27686Orientation.signs box27686_14_gram26_right 0 0 1 10 (67499614214712) true = box27686_14_gram36_right := by decide +kernel

private theorem box27686_14_gram37_run : box27686_14_gram36_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram36_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram36_left

private def box27686_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram36_left 0 0 3 7 (-56688963394325) false).map Grid.toRows)
private def box27686_14_gram37_left : Option (Grid 12) := box27686_14_gram37_leftRows.map Grid.ofRows
private theorem box27686_14_gram37_left_eq : splitChild? row27686Orientation.signs box27686_14_gram36_left 0 0 3 7 (-56688963394325) false = box27686_14_gram37_left := by decide +kernel

private def box27686_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram36_left 0 0 3 7 (-56688963394325) true).map Grid.toRows)
private def box27686_14_gram37_right : Option (Grid 12) := box27686_14_gram37_rightRows.map Grid.ofRows
private theorem box27686_14_gram37_right_eq : splitChild? row27686Orientation.signs box27686_14_gram36_left 0 0 3 7 (-56688963394325) true = box27686_14_gram37_right := by decide +kernel

private def box27686_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram37_left.bind (run row27686Orientation.signs 9 0x734171434391917397409741917497317031))).map Grid.toRows)
private def box27686_14_gram38_run0 : Option (Grid 12) := box27686_14_gram38_run0Rows.map Grid.ofRows
private theorem box27686_14_gram38_run0_eq : (box27686_14_gram37_left.bind (run row27686Orientation.signs 9 0x734171434391917397409741917497317031)) = box27686_14_gram38_run0 := by decide +kernel

private theorem box27686_14_gram38_run : box27686_14_gram37_left.bind (run row27686Orientation.signs 9 0x734171434391917397409741917497317031) = box27686_14_gram38_run0 :=
  box27686_14_gram38_run0_eq

def box27686_14_gram38 : Tree 12 := .close 9 0x734171434391917397409741917497317031
private theorem box27686_14_gram38_checked : box27686_14_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram38_run (by decide +kernel)

private theorem box27686_14_gram39_run : box27686_14_gram37_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram37_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram37_right

private def box27686_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram37_right 0 0 1 7 (-137029133327611) false).map Grid.toRows)
private def box27686_14_gram39_left : Option (Grid 12) := box27686_14_gram39_leftRows.map Grid.ofRows
private theorem box27686_14_gram39_left_eq : splitChild? row27686Orientation.signs box27686_14_gram37_right 0 0 1 7 (-137029133327611) false = box27686_14_gram39_left := by decide +kernel

private def box27686_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram37_right 0 0 1 7 (-137029133327611) true).map Grid.toRows)
private def box27686_14_gram39_right : Option (Grid 12) := box27686_14_gram39_rightRows.map Grid.ofRows
private theorem box27686_14_gram39_right_eq : splitChild? row27686Orientation.signs box27686_14_gram37_right 0 0 1 7 (-137029133327611) true = box27686_14_gram39_right := by decide +kernel

private def box27686_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram39_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_14_gram40_run0 : Option (Grid 12) := box27686_14_gram40_run0Rows.map Grid.ofRows
private theorem box27686_14_gram40_run0_eq : (box27686_14_gram39_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_14_gram40_run0 := by decide +kernel

private theorem box27686_14_gram40_run : box27686_14_gram39_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_14_gram40_run0 :=
  box27686_14_gram40_run0_eq

def box27686_14_gram40 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_14_gram40_checked : box27686_14_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram40_run (by decide +kernel)

private def box27686_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram39_right.bind (run row27686Orientation.signs 6 0x41737143437143a7a471a371))).map Grid.toRows)
private def box27686_14_gram41_run0 : Option (Grid 12) := box27686_14_gram41_run0Rows.map Grid.ofRows
private theorem box27686_14_gram41_run0_eq : (box27686_14_gram39_right.bind (run row27686Orientation.signs 6 0x41737143437143a7a471a371)) = box27686_14_gram41_run0 := by decide +kernel

private theorem box27686_14_gram41_run : box27686_14_gram39_right.bind (run row27686Orientation.signs 6 0x41737143437143a7a471a371) = box27686_14_gram41_run0 :=
  box27686_14_gram41_run0_eq

def box27686_14_gram41 : Tree 12 := .close 6 0x41737143437143a7a471a371
private theorem box27686_14_gram41_checked : box27686_14_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram41_run (by decide +kernel)

def box27686_14_gram39 : Tree 12 := .split 0 0x0 1 7 (-137029133327611) box27686_14_gram40 box27686_14_gram41
private theorem box27686_14_gram39_checked : box27686_14_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram39_run box27686_14_gram39_left_eq box27686_14_gram39_right_eq box27686_14_gram40_checked box27686_14_gram41_checked

def box27686_14_gram37 : Tree 12 := .split 0 0x0 3 7 (-56688963394325) box27686_14_gram38 box27686_14_gram39
private theorem box27686_14_gram37_checked : box27686_14_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram37_run box27686_14_gram37_left_eq box27686_14_gram37_right_eq box27686_14_gram38_checked box27686_14_gram39_checked

private theorem box27686_14_gram42_run : box27686_14_gram36_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram36_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram36_right

private def box27686_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram36_right 0 0 3 7 (-56688963394325) false).map Grid.toRows)
private def box27686_14_gram42_left : Option (Grid 12) := box27686_14_gram42_leftRows.map Grid.ofRows
private theorem box27686_14_gram42_left_eq : splitChild? row27686Orientation.signs box27686_14_gram36_right 0 0 3 7 (-56688963394325) false = box27686_14_gram42_left := by decide +kernel

private def box27686_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram36_right 0 0 3 7 (-56688963394325) true).map Grid.toRows)
private def box27686_14_gram42_right : Option (Grid 12) := box27686_14_gram42_rightRows.map Grid.ofRows
private theorem box27686_14_gram42_right_eq : splitChild? row27686Orientation.signs box27686_14_gram36_right 0 0 3 7 (-56688963394325) true = box27686_14_gram42_right := by decide +kernel

private def box27686_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram42_left.bind (run row27686Orientation.signs 9 0x734171434391917397409741917497317031))).map Grid.toRows)
private def box27686_14_gram43_run0 : Option (Grid 12) := box27686_14_gram43_run0Rows.map Grid.ofRows
private theorem box27686_14_gram43_run0_eq : (box27686_14_gram42_left.bind (run row27686Orientation.signs 9 0x734171434391917397409741917497317031)) = box27686_14_gram43_run0 := by decide +kernel

private theorem box27686_14_gram43_run : box27686_14_gram42_left.bind (run row27686Orientation.signs 9 0x734171434391917397409741917497317031) = box27686_14_gram43_run0 :=
  box27686_14_gram43_run0_eq

def box27686_14_gram43 : Tree 12 := .close 9 0x734171434391917397409741917497317031
private theorem box27686_14_gram43_checked : box27686_14_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram43_run (by decide +kernel)

private theorem box27686_14_gram44_run : box27686_14_gram42_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram42_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram42_right

private def box27686_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram42_right 0 0 1 7 (-137029133327611) false).map Grid.toRows)
private def box27686_14_gram44_left : Option (Grid 12) := box27686_14_gram44_leftRows.map Grid.ofRows
private theorem box27686_14_gram44_left_eq : splitChild? row27686Orientation.signs box27686_14_gram42_right 0 0 1 7 (-137029133327611) false = box27686_14_gram44_left := by decide +kernel

private def box27686_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram42_right 0 0 1 7 (-137029133327611) true).map Grid.toRows)
private def box27686_14_gram44_right : Option (Grid 12) := box27686_14_gram44_rightRows.map Grid.ofRows
private theorem box27686_14_gram44_right_eq : splitChild? row27686Orientation.signs box27686_14_gram42_right 0 0 1 7 (-137029133327611) true = box27686_14_gram44_right := by decide +kernel

private def box27686_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram44_left.bind (run row27686Orientation.signs 12 0x73a88793a3419831917343714351974054a1a47197417031))).map Grid.toRows)
private def box27686_14_gram45_run0 : Option (Grid 12) := box27686_14_gram45_run0Rows.map Grid.ofRows
private theorem box27686_14_gram45_run0_eq : (box27686_14_gram44_left.bind (run row27686Orientation.signs 12 0x73a88793a3419831917343714351974054a1a47197417031)) = box27686_14_gram45_run0 := by decide +kernel

private theorem box27686_14_gram45_run : box27686_14_gram44_left.bind (run row27686Orientation.signs 12 0x73a88793a3419831917343714351974054a1a47197417031) = box27686_14_gram45_run0 :=
  box27686_14_gram45_run0_eq

def box27686_14_gram45 : Tree 12 := .close 12 0x73a88793a3419831917343714351974054a1a47197417031
private theorem box27686_14_gram45_checked : box27686_14_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram45_run (by decide +kernel)

private def box27686_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram44_right.bind (run row27686Orientation.signs 7 0x417371434371437575a154a1a471))).map Grid.toRows)
private def box27686_14_gram46_run0 : Option (Grid 12) := box27686_14_gram46_run0Rows.map Grid.ofRows
private theorem box27686_14_gram46_run0_eq : (box27686_14_gram44_right.bind (run row27686Orientation.signs 7 0x417371434371437575a154a1a471)) = box27686_14_gram46_run0 := by decide +kernel

private theorem box27686_14_gram46_run : box27686_14_gram44_right.bind (run row27686Orientation.signs 7 0x417371434371437575a154a1a471) = box27686_14_gram46_run0 :=
  box27686_14_gram46_run0_eq

def box27686_14_gram46 : Tree 12 := .close 7 0x417371434371437575a154a1a471
private theorem box27686_14_gram46_checked : box27686_14_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram46_run (by decide +kernel)

def box27686_14_gram44 : Tree 12 := .split 0 0x0 1 7 (-137029133327611) box27686_14_gram45 box27686_14_gram46
private theorem box27686_14_gram44_checked : box27686_14_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram44_run box27686_14_gram44_left_eq box27686_14_gram44_right_eq box27686_14_gram45_checked box27686_14_gram46_checked

def box27686_14_gram42 : Tree 12 := .split 0 0x0 3 7 (-56688963394325) box27686_14_gram43 box27686_14_gram44
private theorem box27686_14_gram42_checked : box27686_14_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram42_run box27686_14_gram42_left_eq box27686_14_gram42_right_eq box27686_14_gram43_checked box27686_14_gram44_checked

def box27686_14_gram36 : Tree 12 := .split 0 0x0 1 10 (67499614214712) box27686_14_gram37 box27686_14_gram42
private theorem box27686_14_gram36_checked : box27686_14_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram36_run box27686_14_gram36_left_eq box27686_14_gram36_right_eq box27686_14_gram37_checked box27686_14_gram42_checked

def box27686_14_gram26 : Tree 12 := .split 0 0x0 1 7 (-160205639698577) box27686_14_gram27 box27686_14_gram36
theorem box27686_14_gram26_checked : box27686_14_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram26_run box27686_14_gram26_left_eq box27686_14_gram26_right_eq box27686_14_gram27_checked box27686_14_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
