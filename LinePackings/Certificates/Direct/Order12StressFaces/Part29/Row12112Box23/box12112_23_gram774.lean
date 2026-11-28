module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram773_left.bind (run row12112Orientation.signs 6 0x768350635162653261326032))).map Grid.toRows)
private def box12112_23_gram774_run0 : Option (Grid 12) := box12112_23_gram774_run0Rows.map Grid.ofRows
private theorem box12112_23_gram774_run0_eq : (box12112_23_gram773_left.bind (run row12112Orientation.signs 6 0x768350635162653261326032)) = box12112_23_gram774_run0 := by decide +kernel

private theorem box12112_23_gram774_run : box12112_23_gram773_left.bind (run row12112Orientation.signs 6 0x768350635162653261326032) = box12112_23_gram774_run0 :=
  box12112_23_gram774_run0_eq

private def box12112_23_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram774_run0 0 0 2 8 (-139903880076991) false).map Grid.toRows)
private def box12112_23_gram774_left : Option (Grid 12) := box12112_23_gram774_leftRows.map Grid.ofRows
private theorem box12112_23_gram774_left_eq : splitChild? row12112Orientation.signs box12112_23_gram774_run0 0 0 2 8 (-139903880076991) false = box12112_23_gram774_left := by decide +kernel

private def box12112_23_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram774_run0 0 0 2 8 (-139903880076991) true).map Grid.toRows)
private def box12112_23_gram774_right : Option (Grid 12) := box12112_23_gram774_rightRows.map Grid.ofRows
private theorem box12112_23_gram774_right_eq : splitChild? row12112Orientation.signs box12112_23_gram774_run0 0 0 2 8 (-139903880076991) true = box12112_23_gram774_right := by decide +kernel

private def box12112_23_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram774_left.bind (run row12112Orientation.signs 2 0xb120b063))).map Grid.toRows)
private def box12112_23_gram775_run0 : Option (Grid 12) := box12112_23_gram775_run0Rows.map Grid.ofRows
private theorem box12112_23_gram775_run0_eq : (box12112_23_gram774_left.bind (run row12112Orientation.signs 2 0xb120b063)) = box12112_23_gram775_run0 := by decide +kernel

private theorem box12112_23_gram775_run : box12112_23_gram774_left.bind (run row12112Orientation.signs 2 0xb120b063) = box12112_23_gram775_run0 :=
  box12112_23_gram775_run0_eq

private def box12112_23_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram775_run0 0 0 2 3 (64852635595347) false).map Grid.toRows)
private def box12112_23_gram775_left : Option (Grid 12) := box12112_23_gram775_leftRows.map Grid.ofRows
private theorem box12112_23_gram775_left_eq : splitChild? row12112Orientation.signs box12112_23_gram775_run0 0 0 2 3 (64852635595347) false = box12112_23_gram775_left := by decide +kernel

private def box12112_23_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram775_run0 0 0 2 3 (64852635595347) true).map Grid.toRows)
private def box12112_23_gram775_right : Option (Grid 12) := box12112_23_gram775_rightRows.map Grid.ofRows
private theorem box12112_23_gram775_right_eq : splitChild? row12112Orientation.signs box12112_23_gram775_run0 0 0 2 3 (64852635595347) true = box12112_23_gram775_right := by decide +kernel

private def box12112_23_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram775_left.bind (run row12112Orientation.signs 25 0xb263b372b362b263b372b263b372b263b3727285b263b372927175217285752172837183b263815280528132513250322130))).map Grid.toRows)
private def box12112_23_gram776_run0 : Option (Grid 12) := box12112_23_gram776_run0Rows.map Grid.ofRows
private theorem box12112_23_gram776_run0_eq : (box12112_23_gram775_left.bind (run row12112Orientation.signs 25 0xb263b372b362b263b372b263b372b263b3727285b263b372927175217285752172837183b263815280528132513250322130)) = box12112_23_gram776_run0 := by decide +kernel

private theorem box12112_23_gram776_run : box12112_23_gram775_left.bind (run row12112Orientation.signs 25 0xb263b372b362b263b372b263b372b263b3727285b263b372927175217285752172837183b263815280528132513250322130) = box12112_23_gram776_run0 :=
  box12112_23_gram776_run0_eq

private def box12112_23_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram776_run0 0 0 3 6 (78023174260863) false).map Grid.toRows)
private def box12112_23_gram776_left : Option (Grid 12) := box12112_23_gram776_leftRows.map Grid.ofRows
private theorem box12112_23_gram776_left_eq : splitChild? row12112Orientation.signs box12112_23_gram776_run0 0 0 3 6 (78023174260863) false = box12112_23_gram776_left := by decide +kernel

private def box12112_23_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram776_run0 0 0 3 6 (78023174260863) true).map Grid.toRows)
private def box12112_23_gram776_right : Option (Grid 12) := box12112_23_gram776_rightRows.map Grid.ofRows
private theorem box12112_23_gram776_right_eq : splitChild? row12112Orientation.signs box12112_23_gram776_run0 0 0 3 6 (78023174260863) true = box12112_23_gram776_right := by decide +kernel

private def box12112_23_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram776_left.bind (run row12112Orientation.signs 5 0xb263b372b362b2636532))).map Grid.toRows)
private def box12112_23_gram777_run0 : Option (Grid 12) := box12112_23_gram777_run0Rows.map Grid.ofRows
private theorem box12112_23_gram777_run0_eq : (box12112_23_gram776_left.bind (run row12112Orientation.signs 5 0xb263b372b362b2636532)) = box12112_23_gram777_run0 := by decide +kernel

private theorem box12112_23_gram777_run : box12112_23_gram776_left.bind (run row12112Orientation.signs 5 0xb263b372b362b2636532) = box12112_23_gram777_run0 :=
  box12112_23_gram777_run0_eq

private def box12112_23_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram777_run0 0 0 2 8 (-151290085734444) false).map Grid.toRows)
private def box12112_23_gram777_left : Option (Grid 12) := box12112_23_gram777_leftRows.map Grid.ofRows
private theorem box12112_23_gram777_left_eq : splitChild? row12112Orientation.signs box12112_23_gram777_run0 0 0 2 8 (-151290085734444) false = box12112_23_gram777_left := by decide +kernel

private def box12112_23_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram777_run0 0 0 2 8 (-151290085734444) true).map Grid.toRows)
private def box12112_23_gram777_right : Option (Grid 12) := box12112_23_gram777_rightRows.map Grid.ofRows
private theorem box12112_23_gram777_right_eq : splitChild? row12112Orientation.signs box12112_23_gram777_run0 0 0 2 8 (-151290085734444) true = box12112_23_gram777_right := by decide +kernel

private def box12112_23_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram777_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram778_run0 : Option (Grid 12) := box12112_23_gram778_run0Rows.map Grid.ofRows
private theorem box12112_23_gram778_run0_eq : (box12112_23_gram777_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram778_run0 := by decide +kernel

private theorem box12112_23_gram778_run : box12112_23_gram777_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram778_run0 :=
  box12112_23_gram778_run0_eq

def box12112_23_gram778 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram778_checked : box12112_23_gram778.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram777_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram778_run (by decide +kernel)

private def box12112_23_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram777_right.bind (run row12112Orientation.signs 32 0x54b1b451b52154ba51bab1a5b5636532b432b13243914251532154ba51bab1a5b563b263b372b3629362a152b132a2b19271b1a5a194b563b263b372b172917271327285))).map Grid.toRows)
private def box12112_23_gram779_run0 : Option (Grid 12) := box12112_23_gram779_run0Rows.map Grid.ofRows
private theorem box12112_23_gram779_run0_eq : (box12112_23_gram777_right.bind (run row12112Orientation.signs 32 0x54b1b451b52154ba51bab1a5b5636532b432b13243914251532154ba51bab1a5b563b263b372b3629362a152b132a2b19271b1a5a194b563b263b372b172917271327285)) = box12112_23_gram779_run0 := by decide +kernel

private def box12112_23_gram779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram779_run0.bind (run row12112Orientation.signs 2 0x54b1b451))).map Grid.toRows)
private def box12112_23_gram779_run32 : Option (Grid 12) := box12112_23_gram779_run32Rows.map Grid.ofRows
private theorem box12112_23_gram779_run32_eq : (box12112_23_gram779_run0.bind (run row12112Orientation.signs 2 0x54b1b451)) = box12112_23_gram779_run32 := by decide +kernel

private theorem box12112_23_gram779_run : box12112_23_gram777_right.bind (run row12112Orientation.signs 34 0x54b1b451b52154ba51bab1a5b5636532b432b13243914251532154ba51bab1a5b563b263b372b3629362a152b132a2b19271b1a5a194b563b263b372b172917271327285) = box12112_23_gram779_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x54b1b451b52154ba51bab1a5b5636532b432b13243914251532154ba51bab1a5b563b263b372b3629362a152b132a2b19271b1a5a194b563b263b372b172917271327285 box12112_23_gram779_run0_eq (box12112_23_gram779_run32_eq)

def box12112_23_gram779 : Tree 12 := .close 34 0x54b1b451b52154ba51bab1a5b5636532b432b13243914251532154ba51bab1a5b563b263b372b3629362a152b132a2b19271b1a5a194b563b263b372b172917271327285
private theorem box12112_23_gram779_checked : box12112_23_gram779.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram777_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram779_run (by decide +kernel)

def box12112_23_gram777 : Tree 12 := .split 5 0xb263b372b362b2636532 2 8 (-151290085734444) box12112_23_gram778 box12112_23_gram779
private theorem box12112_23_gram777_checked : box12112_23_gram777.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram776_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram777_run box12112_23_gram777_left_eq box12112_23_gram777_right_eq box12112_23_gram778_checked box12112_23_gram779_checked

private def box12112_23_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram776_right.bind (run row12112Orientation.signs 32 0xa143a3b243b2a1b2b372a352b432a2b142b14351a2514251a32154ba51bab1a57285b563b372a1526532b432b1324391a251425175215321421051baa3b8a2b893b6a8b5b873b563b263b372b3629362a152b13292714031b980a2b8a8b57285b873b5637563b263b06376b2b372b36243917285a1947563b26376b2b372b36293629162b0629062653261326032))).map Grid.toRows)
private def box12112_23_gram780_run0 : Option (Grid 12) := box12112_23_gram780_run0Rows.map Grid.ofRows
private theorem box12112_23_gram780_run0_eq : (box12112_23_gram776_right.bind (run row12112Orientation.signs 32 0xa143a3b243b2a1b2b372a352b432a2b142b14351a2514251a32154ba51bab1a57285b563b372a1526532b432b1324391a251425175215321421051baa3b8a2b893b6a8b5b873b563b263b372b3629362a152b13292714031b980a2b8a8b57285b873b5637563b263b06376b2b372b36243917285a1947563b26376b2b372b36293629162b0629062653261326032)) = box12112_23_gram780_run0 := by decide +kernel

private def box12112_23_gram780_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram780_run0.bind (run row12112Orientation.signs 32 0xa143a3b243b2a1b2b372a352b432a2b142b14351a2514251a32154ba51bab1a57285b563b372a1526532b432b1324391a251425175215321421051baa3b8a2b893b6a8b5b873b563b263b372b362))).map Grid.toRows)
private def box12112_23_gram780_run32 : Option (Grid 12) := box12112_23_gram780_run32Rows.map Grid.ofRows
private theorem box12112_23_gram780_run32_eq : (box12112_23_gram780_run0.bind (run row12112Orientation.signs 32 0xa143a3b243b2a1b2b372a352b432a2b142b14351a2514251a32154ba51bab1a57285b563b372a1526532b432b1324391a251425175215321421051baa3b8a2b893b6a8b5b873b563b263b372b362)) = box12112_23_gram780_run32 := by decide +kernel

private def box12112_23_gram780_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram780_run32.bind (run row12112Orientation.signs 7 0xa143a3b243b2a1b2b372a352b432))).map Grid.toRows)
private def box12112_23_gram780_run64 : Option (Grid 12) := box12112_23_gram780_run64Rows.map Grid.ofRows
private theorem box12112_23_gram780_run64_eq : (box12112_23_gram780_run32.bind (run row12112Orientation.signs 7 0xa143a3b243b2a1b2b372a352b432)) = box12112_23_gram780_run64 := by decide +kernel

private theorem box12112_23_gram780_run : box12112_23_gram776_right.bind (run row12112Orientation.signs 71 0xa143a3b243b2a1b2b372a352b432a2b142b14351a2514251a32154ba51bab1a57285b563b372a1526532b432b1324391a251425175215321421051baa3b8a2b893b6a8b5b873b563b263b372b3629362a152b13292714031b980a2b8a8b57285b873b5637563b263b06376b2b372b36243917285a1947563b26376b2b372b36293629162b0629062653261326032) = box12112_23_gram780_run64 :=
  run_from_eq row12112Orientation.signs 32 39 0xa143a3b243b2a1b2b372a352b432a2b142b14351a2514251a32154ba51bab1a57285b563b372a1526532b432b1324391a251425175215321421051baa3b8a2b893b6a8b5b873b563b263b372b3629362a152b13292714031b980a2b8a8b57285b873b5637563b263b06376b2b372b36243917285a1947563b26376b2b372b36293629162b0629062653261326032 box12112_23_gram780_run0_eq (run_from_eq row12112Orientation.signs 32 7 0xa143a3b243b2a1b2b372a352b432a2b142b14351a2514251a32154ba51bab1a57285b563b372a1526532b432b1324391a251425175215321421051baa3b8a2b893b6a8b5b873b563b263b372b362 box12112_23_gram780_run32_eq (box12112_23_gram780_run64_eq))

def box12112_23_gram780 : Tree 12 := .close 71 0xa143a3b243b2a1b2b372a352b432a2b142b14351a2514251a32154ba51bab1a57285b563b372a1526532b432b1324391a251425175215321421051baa3b8a2b893b6a8b5b873b563b263b372b3629362a152b13292714031b980a2b8a8b57285b873b5637563b263b06376b2b372b36243917285a1947563b26376b2b372b36293629162b0629062653261326032
private theorem box12112_23_gram780_checked : box12112_23_gram780.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram776_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram780_run (by decide +kernel)

def box12112_23_gram776 : Tree 12 := .split 25 0xb263b372b362b263b372b263b372b263b3727285b263b372927175217285752172837183b263815280528132513250322130 3 6 (78023174260863) box12112_23_gram777 box12112_23_gram780
private theorem box12112_23_gram776_checked : box12112_23_gram776.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram775_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram776_run box12112_23_gram776_left_eq box12112_23_gram776_right_eq box12112_23_gram777_checked box12112_23_gram780_checked

private def box12112_23_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram775_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram781_run0 : Option (Grid 12) := box12112_23_gram781_run0Rows.map Grid.ofRows
private theorem box12112_23_gram781_run0_eq : (box12112_23_gram775_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram781_run0 := by decide +kernel

private theorem box12112_23_gram781_run : box12112_23_gram775_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram781_run0 :=
  box12112_23_gram781_run0_eq

def box12112_23_gram781 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram781_checked : box12112_23_gram781.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram775_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram781_run (by decide +kernel)

def box12112_23_gram775 : Tree 12 := .split 2 0xb120b063 2 3 (64852635595347) box12112_23_gram776 box12112_23_gram781
private theorem box12112_23_gram775_checked : box12112_23_gram775.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram774_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram775_run box12112_23_gram775_left_eq box12112_23_gram775_right_eq box12112_23_gram776_checked box12112_23_gram781_checked

private theorem box12112_23_gram782_run : box12112_23_gram774_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram774_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram774_right

private def box12112_23_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram774_right 0 0 2 3 (64852635595347) false).map Grid.toRows)
private def box12112_23_gram782_left : Option (Grid 12) := box12112_23_gram782_leftRows.map Grid.ofRows
private theorem box12112_23_gram782_left_eq : splitChild? row12112Orientation.signs box12112_23_gram774_right 0 0 2 3 (64852635595347) false = box12112_23_gram782_left := by decide +kernel

private def box12112_23_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram774_right 0 0 2 3 (64852635595347) true).map Grid.toRows)
private def box12112_23_gram782_right : Option (Grid 12) := box12112_23_gram782_rightRows.map Grid.ofRows
private theorem box12112_23_gram782_right_eq : splitChild? row12112Orientation.signs box12112_23_gram774_right 0 0 2 3 (64852635595347) true = box12112_23_gram782_right := by decide +kernel

private def box12112_23_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram782_left.bind (run row12112Orientation.signs 16 0xb263b372b263b3729271b263b372b16072857563b2637263b063653251322130))).map Grid.toRows)
private def box12112_23_gram783_run0 : Option (Grid 12) := box12112_23_gram783_run0Rows.map Grid.ofRows
private theorem box12112_23_gram783_run0_eq : (box12112_23_gram782_left.bind (run row12112Orientation.signs 16 0xb263b372b263b3729271b263b372b16072857563b2637263b063653251322130)) = box12112_23_gram783_run0 := by decide +kernel

private theorem box12112_23_gram783_run : box12112_23_gram782_left.bind (run row12112Orientation.signs 16 0xb263b372b263b3729271b263b372b16072857563b2637263b063653251322130) = box12112_23_gram783_run0 :=
  box12112_23_gram783_run0_eq

private def box12112_23_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram783_run0 0 0 3 6 (78023174260863) false).map Grid.toRows)
private def box12112_23_gram783_left : Option (Grid 12) := box12112_23_gram783_leftRows.map Grid.ofRows
private theorem box12112_23_gram783_left_eq : splitChild? row12112Orientation.signs box12112_23_gram783_run0 0 0 3 6 (78023174260863) false = box12112_23_gram783_left := by decide +kernel

private def box12112_23_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram783_run0 0 0 3 6 (78023174260863) true).map Grid.toRows)
private def box12112_23_gram783_right : Option (Grid 12) := box12112_23_gram783_rightRows.map Grid.ofRows
private theorem box12112_23_gram783_right_eq : splitChild? row12112Orientation.signs box12112_23_gram783_run0 0 0 3 6 (78023174260863) true = box12112_23_gram783_right := by decide +kernel

private def box12112_23_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram783_left.bind (run row12112Orientation.signs 6 0x75637263a194768391626132))).map Grid.toRows)
private def box12112_23_gram784_run0 : Option (Grid 12) := box12112_23_gram784_run0Rows.map Grid.ofRows
private theorem box12112_23_gram784_run0_eq : (box12112_23_gram783_left.bind (run row12112Orientation.signs 6 0x75637263a194768391626132)) = box12112_23_gram784_run0 := by decide +kernel

private theorem box12112_23_gram784_run : box12112_23_gram783_left.bind (run row12112Orientation.signs 6 0x75637263a194768391626132) = box12112_23_gram784_run0 :=
  box12112_23_gram784_run0_eq

private def box12112_23_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram784_run0 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram784_left : Option (Grid 12) := box12112_23_gram784_leftRows.map Grid.ofRows
private theorem box12112_23_gram784_left_eq : splitChild? row12112Orientation.signs box12112_23_gram784_run0 0 0 2 8 (-128517674419538) false = box12112_23_gram784_left := by decide +kernel

private def box12112_23_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram784_run0 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram784_right : Option (Grid 12) := box12112_23_gram784_rightRows.map Grid.ofRows
private theorem box12112_23_gram784_right_eq : splitChild? row12112Orientation.signs box12112_23_gram784_run0 0 0 2 8 (-128517674419538) true = box12112_23_gram784_right := by decide +kernel

private def box12112_23_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram784_left.bind (run row12112Orientation.signs 5 0xb372b263b37272857283))).map Grid.toRows)
private def box12112_23_gram785_run0 : Option (Grid 12) := box12112_23_gram785_run0Rows.map Grid.ofRows
private theorem box12112_23_gram785_run0_eq : (box12112_23_gram784_left.bind (run row12112Orientation.signs 5 0xb372b263b37272857283)) = box12112_23_gram785_run0 := by decide +kernel

private theorem box12112_23_gram785_run : box12112_23_gram784_left.bind (run row12112Orientation.signs 5 0xb372b263b37272857283) = box12112_23_gram785_run0 :=
  box12112_23_gram785_run0_eq

private def box12112_23_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram785_run0 0 0 2 3 (58384166913199) false).map Grid.toRows)
private def box12112_23_gram785_left : Option (Grid 12) := box12112_23_gram785_leftRows.map Grid.ofRows
private theorem box12112_23_gram785_left_eq : splitChild? row12112Orientation.signs box12112_23_gram785_run0 0 0 2 3 (58384166913199) false = box12112_23_gram785_left := by decide +kernel

private def box12112_23_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram785_run0 0 0 2 3 (58384166913199) true).map Grid.toRows)
private def box12112_23_gram785_right : Option (Grid 12) := box12112_23_gram785_rightRows.map Grid.ofRows
private theorem box12112_23_gram785_right_eq : splitChild? row12112Orientation.signs box12112_23_gram785_run0 0 0 2 3 (58384166913199) true = box12112_23_gram785_right := by decide +kernel

private def box12112_23_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram785_left.bind (run row12112Orientation.signs 9 0xb1a5a194b56391626532b132613251322130))).map Grid.toRows)
private def box12112_23_gram786_run0 : Option (Grid 12) := box12112_23_gram786_run0Rows.map Grid.ofRows
private theorem box12112_23_gram786_run0_eq : (box12112_23_gram785_left.bind (run row12112Orientation.signs 9 0xb1a5a194b56391626532b132613251322130)) = box12112_23_gram786_run0 := by decide +kernel

private theorem box12112_23_gram786_run : box12112_23_gram785_left.bind (run row12112Orientation.signs 9 0xb1a5a194b56391626532b132613251322130) = box12112_23_gram786_run0 :=
  box12112_23_gram786_run0_eq

def box12112_23_gram786 : Tree 12 := .close 9 0xb1a5a194b56391626532b132613251322130
private theorem box12112_23_gram786_checked : box12112_23_gram786.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram785_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram786_run (by decide +kernel)

private def box12112_23_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram785_right.bind (run row12112Orientation.signs 11 0x51bab1a5a194b563b36291626532b132613251322130))).map Grid.toRows)
private def box12112_23_gram787_run0 : Option (Grid 12) := box12112_23_gram787_run0Rows.map Grid.ofRows
private theorem box12112_23_gram787_run0_eq : (box12112_23_gram785_right.bind (run row12112Orientation.signs 11 0x51bab1a5a194b563b36291626532b132613251322130)) = box12112_23_gram787_run0 := by decide +kernel

private theorem box12112_23_gram787_run : box12112_23_gram785_right.bind (run row12112Orientation.signs 11 0x51bab1a5a194b563b36291626532b132613251322130) = box12112_23_gram787_run0 :=
  box12112_23_gram787_run0_eq

def box12112_23_gram787 : Tree 12 := .close 11 0x51bab1a5a194b563b36291626532b132613251322130
private theorem box12112_23_gram787_checked : box12112_23_gram787.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram785_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram787_run (by decide +kernel)

def box12112_23_gram785 : Tree 12 := .split 5 0xb372b263b37272857283 2 3 (58384166913199) box12112_23_gram786 box12112_23_gram787
private theorem box12112_23_gram785_checked : box12112_23_gram785.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram784_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram785_run box12112_23_gram785_left_eq box12112_23_gram785_right_eq box12112_23_gram786_checked box12112_23_gram787_checked

private def box12112_23_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram784_right.bind (run row12112Orientation.signs 10 0x21b7b1a5b563b263b37265327132513272835382))).map Grid.toRows)
private def box12112_23_gram788_run0 : Option (Grid 12) := box12112_23_gram788_run0Rows.map Grid.ofRows
private theorem box12112_23_gram788_run0_eq : (box12112_23_gram784_right.bind (run row12112Orientation.signs 10 0x21b7b1a5b563b263b37265327132513272835382)) = box12112_23_gram788_run0 := by decide +kernel

private theorem box12112_23_gram788_run : box12112_23_gram784_right.bind (run row12112Orientation.signs 10 0x21b7b1a5b563b263b37265327132513272835382) = box12112_23_gram788_run0 :=
  box12112_23_gram788_run0_eq

def box12112_23_gram788 : Tree 12 := .close 10 0x21b7b1a5b563b263b37265327132513272835382
private theorem box12112_23_gram788_checked : box12112_23_gram788.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram784_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram788_run (by decide +kernel)

def box12112_23_gram784 : Tree 12 := .split 6 0x75637263a194768391626132 2 8 (-128517674419538) box12112_23_gram785 box12112_23_gram788
private theorem box12112_23_gram784_checked : box12112_23_gram784.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram783_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram784_run box12112_23_gram784_left_eq box12112_23_gram784_right_eq box12112_23_gram785_checked box12112_23_gram788_checked

private def box12112_23_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram783_right.bind (run row12112Orientation.signs 32 0xb194b4a3a3b2b372b432b132a251a3214321b980421051baa3b8a2b8a3b6a8b542a5b873b563b263b063b372b362a152b13290714031a2b8a8b5728572b3b873b5637563b263b372b3624391a2517285a19476837563b26372637063b372b362936291629062653261326032))).map Grid.toRows)
private def box12112_23_gram789_run0 : Option (Grid 12) := box12112_23_gram789_run0Rows.map Grid.ofRows
private theorem box12112_23_gram789_run0_eq : (box12112_23_gram783_right.bind (run row12112Orientation.signs 32 0xb194b4a3a3b2b372b432b132a251a3214321b980421051baa3b8a2b8a3b6a8b542a5b873b563b263b063b372b362a152b13290714031a2b8a8b5728572b3b873b5637563b263b372b3624391a2517285a19476837563b26372637063b372b362936291629062653261326032)) = box12112_23_gram789_run0 := by decide +kernel

private def box12112_23_gram789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram789_run0.bind (run row12112Orientation.signs 22 0xb194b4a3a3b2b372b432b132a251a3214321b980421051baa3b8a2b8a3b6a8b542a5b873b563b263b063b372))).map Grid.toRows)
private def box12112_23_gram789_run32 : Option (Grid 12) := box12112_23_gram789_run32Rows.map Grid.ofRows
private theorem box12112_23_gram789_run32_eq : (box12112_23_gram789_run0.bind (run row12112Orientation.signs 22 0xb194b4a3a3b2b372b432b132a251a3214321b980421051baa3b8a2b8a3b6a8b542a5b873b563b263b063b372)) = box12112_23_gram789_run32 := by decide +kernel

private theorem box12112_23_gram789_run : box12112_23_gram783_right.bind (run row12112Orientation.signs 54 0xb194b4a3a3b2b372b432b132a251a3214321b980421051baa3b8a2b8a3b6a8b542a5b873b563b263b063b372b362a152b13290714031a2b8a8b5728572b3b873b5637563b263b372b3624391a2517285a19476837563b26372637063b372b362936291629062653261326032) = box12112_23_gram789_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xb194b4a3a3b2b372b432b132a251a3214321b980421051baa3b8a2b8a3b6a8b542a5b873b563b263b063b372b362a152b13290714031a2b8a8b5728572b3b873b5637563b263b372b3624391a2517285a19476837563b26372637063b372b362936291629062653261326032 box12112_23_gram789_run0_eq (box12112_23_gram789_run32_eq)

def box12112_23_gram789 : Tree 12 := .close 54 0xb194b4a3a3b2b372b432b132a251a3214321b980421051baa3b8a2b8a3b6a8b542a5b873b563b263b063b372b362a152b13290714031a2b8a8b5728572b3b873b5637563b263b372b3624391a2517285a19476837563b26372637063b372b362936291629062653261326032
private theorem box12112_23_gram789_checked : box12112_23_gram789.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram783_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram789_run (by decide +kernel)

def box12112_23_gram783 : Tree 12 := .split 16 0xb263b372b263b3729271b263b372b16072857563b2637263b063653251322130 3 6 (78023174260863) box12112_23_gram784 box12112_23_gram789
private theorem box12112_23_gram783_checked : box12112_23_gram783.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram782_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram783_run box12112_23_gram783_left_eq box12112_23_gram783_right_eq box12112_23_gram784_checked box12112_23_gram789_checked

private def box12112_23_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram782_right.bind (run row12112Orientation.signs 7 0x9271b1607283b063425351322130))).map Grid.toRows)
private def box12112_23_gram790_run0 : Option (Grid 12) := box12112_23_gram790_run0Rows.map Grid.ofRows
private theorem box12112_23_gram790_run0_eq : (box12112_23_gram782_right.bind (run row12112Orientation.signs 7 0x9271b1607283b063425351322130)) = box12112_23_gram790_run0 := by decide +kernel

private theorem box12112_23_gram790_run : box12112_23_gram782_right.bind (run row12112Orientation.signs 7 0x9271b1607283b063425351322130) = box12112_23_gram790_run0 :=
  box12112_23_gram790_run0_eq

private def box12112_23_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram790_run0 0 0 3 6 (78023174260863) false).map Grid.toRows)
private def box12112_23_gram790_left : Option (Grid 12) := box12112_23_gram790_leftRows.map Grid.ofRows
private theorem box12112_23_gram790_left_eq : splitChild? row12112Orientation.signs box12112_23_gram790_run0 0 0 3 6 (78023174260863) false = box12112_23_gram790_left := by decide +kernel

private def box12112_23_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram790_run0 0 0 3 6 (78023174260863) true).map Grid.toRows)
private def box12112_23_gram790_right : Option (Grid 12) := box12112_23_gram790_rightRows.map Grid.ofRows
private theorem box12112_23_gram790_right_eq : splitChild? row12112Orientation.signs box12112_23_gram790_run0 0 0 3 6 (78023174260863) true = box12112_23_gram790_right := by decide +kernel

private def box12112_23_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram790_left.bind (run row12112Orientation.signs 5 0x75637683916265326132))).map Grid.toRows)
private def box12112_23_gram791_run0 : Option (Grid 12) := box12112_23_gram791_run0Rows.map Grid.ofRows
private theorem box12112_23_gram791_run0_eq : (box12112_23_gram790_left.bind (run row12112Orientation.signs 5 0x75637683916265326132)) = box12112_23_gram791_run0 := by decide +kernel

private theorem box12112_23_gram791_run : box12112_23_gram790_left.bind (run row12112Orientation.signs 5 0x75637683916265326132) = box12112_23_gram791_run0 :=
  box12112_23_gram791_run0_eq

private def box12112_23_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram791_run0 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram791_left : Option (Grid 12) := box12112_23_gram791_leftRows.map Grid.ofRows
private theorem box12112_23_gram791_left_eq : splitChild? row12112Orientation.signs box12112_23_gram791_run0 0 0 2 8 (-128517674419538) false = box12112_23_gram791_left := by decide +kernel

private def box12112_23_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram791_run0 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram791_right : Option (Grid 12) := box12112_23_gram791_rightRows.map Grid.ofRows
private theorem box12112_23_gram791_right_eq : splitChild? row12112Orientation.signs box12112_23_gram791_run0 0 0 2 8 (-128517674419538) true = box12112_23_gram791_right := by decide +kernel

private def box12112_23_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram791_left.bind (run row12112Orientation.signs 20 0xb3724210b263b3724031b263b37243917285b263b372936292717521728572837183b26381528132))).map Grid.toRows)
private def box12112_23_gram792_run0 : Option (Grid 12) := box12112_23_gram792_run0Rows.map Grid.ofRows
private theorem box12112_23_gram792_run0_eq : (box12112_23_gram791_left.bind (run row12112Orientation.signs 20 0xb3724210b263b3724031b263b37243917285b263b372936292717521728572837183b26381528132)) = box12112_23_gram792_run0 := by decide +kernel

private theorem box12112_23_gram792_run : box12112_23_gram791_left.bind (run row12112Orientation.signs 20 0xb3724210b263b3724031b263b37243917285b263b372936292717521728572837183b26381528132) = box12112_23_gram792_run0 :=
  box12112_23_gram792_run0_eq

private def box12112_23_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram792_run0 0 0 2 3 (71321104277495) false).map Grid.toRows)
private def box12112_23_gram792_left : Option (Grid 12) := box12112_23_gram792_leftRows.map Grid.ofRows
private theorem box12112_23_gram792_left_eq : splitChild? row12112Orientation.signs box12112_23_gram792_run0 0 0 2 3 (71321104277495) false = box12112_23_gram792_left := by decide +kernel

private def box12112_23_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram792_run0 0 0 2 3 (71321104277495) true).map Grid.toRows)
private def box12112_23_gram792_right : Option (Grid 12) := box12112_23_gram792_rightRows.map Grid.ofRows
private theorem box12112_23_gram792_right_eq : splitChild? row12112Orientation.signs box12112_23_gram792_run0 0 0 2 3 (71321104277495) true = box12112_23_gram792_right := by decide +kernel

private def box12112_23_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram792_left.bind (run row12112Orientation.signs 22 0xb142b432b13242b14251432154ba51bab1a5a194b563b26342535382b372b17291626532b432713251322130))).map Grid.toRows)
private def box12112_23_gram793_run0 : Option (Grid 12) := box12112_23_gram793_run0Rows.map Grid.ofRows
private theorem box12112_23_gram793_run0_eq : (box12112_23_gram792_left.bind (run row12112Orientation.signs 22 0xb142b432b13242b14251432154ba51bab1a5a194b563b26342535382b372b17291626532b432713251322130)) = box12112_23_gram793_run0 := by decide +kernel

private theorem box12112_23_gram793_run : box12112_23_gram792_left.bind (run row12112Orientation.signs 22 0xb142b432b13242b14251432154ba51bab1a5a194b563b26342535382b372b17291626532b432713251322130) = box12112_23_gram793_run0 :=
  box12112_23_gram793_run0_eq

def box12112_23_gram793 : Tree 12 := .close 22 0xb142b432b13242b14251432154ba51bab1a5a194b563b26342535382b372b17291626532b432713251322130
private theorem box12112_23_gram793_checked : box12112_23_gram793.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram792_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram793_run (by decide +kernel)

private def box12112_23_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram792_right.bind (run row12112Orientation.signs 32 0xb194b982b872b172b962b832b43292714251b3214321421051ba9286b1a5a1947283918371838673b563b26342535382518293628152863276326532b1328132513292712130))).map Grid.toRows)
private def box12112_23_gram794_run0 : Option (Grid 12) := box12112_23_gram794_run0Rows.map Grid.ofRows
private theorem box12112_23_gram794_run0_eq : (box12112_23_gram792_right.bind (run row12112Orientation.signs 32 0xb194b982b872b172b962b832b43292714251b3214321421051ba9286b1a5a1947283918371838673b563b26342535382518293628152863276326532b1328132513292712130)) = box12112_23_gram794_run0 := by decide +kernel

private def box12112_23_gram794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram794_run0.bind (run row12112Orientation.signs 3 0xb194b982b872))).map Grid.toRows)
private def box12112_23_gram794_run32 : Option (Grid 12) := box12112_23_gram794_run32Rows.map Grid.ofRows
private theorem box12112_23_gram794_run32_eq : (box12112_23_gram794_run0.bind (run row12112Orientation.signs 3 0xb194b982b872)) = box12112_23_gram794_run32 := by decide +kernel

private theorem box12112_23_gram794_run : box12112_23_gram792_right.bind (run row12112Orientation.signs 35 0xb194b982b872b172b962b832b43292714251b3214321421051ba9286b1a5a1947283918371838673b563b26342535382518293628152863276326532b1328132513292712130) = box12112_23_gram794_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb194b982b872b172b962b832b43292714251b3214321421051ba9286b1a5a1947283918371838673b563b26342535382518293628152863276326532b1328132513292712130 box12112_23_gram794_run0_eq (box12112_23_gram794_run32_eq)

def box12112_23_gram794 : Tree 12 := .close 35 0xb194b982b872b172b962b832b43292714251b3214321421051ba9286b1a5a1947283918371838673b563b26342535382518293628152863276326532b1328132513292712130
private theorem box12112_23_gram794_checked : box12112_23_gram794.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram792_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram794_run (by decide +kernel)

def box12112_23_gram792 : Tree 12 := .split 20 0xb3724210b263b3724031b263b37243917285b263b372936292717521728572837183b26381528132 2 3 (71321104277495) box12112_23_gram793 box12112_23_gram794
private theorem box12112_23_gram792_checked : box12112_23_gram792.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram791_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram792_run box12112_23_gram792_left_eq box12112_23_gram792_right_eq box12112_23_gram793_checked box12112_23_gram794_checked

private def box12112_23_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram791_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b3724031b263b3724391b263b372936292717285b263))).map Grid.toRows)
private def box12112_23_gram795_run0 : Option (Grid 12) := box12112_23_gram795_run0Rows.map Grid.ofRows
private theorem box12112_23_gram795_run0_eq : (box12112_23_gram791_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b3724031b263b3724391b263b372936292717285b263)) = box12112_23_gram795_run0 := by decide +kernel

private theorem box12112_23_gram795_run : box12112_23_gram791_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b3724031b263b3724391b263b372936292717285b263) = box12112_23_gram795_run0 :=
  box12112_23_gram795_run0_eq

private def box12112_23_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram795_run0 0 0 2 3 (71321104277495) false).map Grid.toRows)
private def box12112_23_gram795_left : Option (Grid 12) := box12112_23_gram795_leftRows.map Grid.ofRows
private theorem box12112_23_gram795_left_eq : splitChild? row12112Orientation.signs box12112_23_gram795_run0 0 0 2 3 (71321104277495) false = box12112_23_gram795_left := by decide +kernel

private def box12112_23_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram795_run0 0 0 2 3 (71321104277495) true).map Grid.toRows)
private def box12112_23_gram795_right : Option (Grid 12) := box12112_23_gram795_rightRows.map Grid.ofRows
private theorem box12112_23_gram795_right_eq : splitChild? row12112Orientation.signs box12112_23_gram795_run0 0 0 2 3 (71321104277495) true = box12112_23_gram795_right := by decide +kernel

private def box12112_23_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram795_left.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a194b563b2635382b37291626532b132613251322130))).map Grid.toRows)
private def box12112_23_gram796_run0 : Option (Grid 12) := box12112_23_gram796_run0Rows.map Grid.ofRows
private theorem box12112_23_gram796_run0_eq : (box12112_23_gram795_left.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a194b563b2635382b37291626532b132613251322130)) = box12112_23_gram796_run0 := by decide +kernel

private theorem box12112_23_gram796_run : box12112_23_gram795_left.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a194b563b2635382b37291626532b132613251322130) = box12112_23_gram796_run0 :=
  box12112_23_gram796_run0_eq

def box12112_23_gram796 : Tree 12 := .close 17 0xb1a2a152a2b1a25151bab1a5a194b563b2635382b37291626532b132613251322130
private theorem box12112_23_gram796_checked : box12112_23_gram796.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram795_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram796_run (by decide +kernel)

private def box12112_23_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram795_right.bind (run row12112Orientation.signs 32 0xb541b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b192715461a25143214210b1a5a19472837183b563b2634253b372916281526532b1328132613251322130))).map Grid.toRows)
private def box12112_23_gram797_run0 : Option (Grid 12) := box12112_23_gram797_run0Rows.map Grid.ofRows
private theorem box12112_23_gram797_run0_eq : (box12112_23_gram795_right.bind (run row12112Orientation.signs 32 0xb541b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b192715461a25143214210b1a5a19472837183b563b2634253b372916281526532b1328132613251322130)) = box12112_23_gram797_run0 := by decide +kernel

private def box12112_23_gram797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram797_run0.bind (run row12112Orientation.signs 4 0xb541b521b42154ba))).map Grid.toRows)
private def box12112_23_gram797_run32 : Option (Grid 12) := box12112_23_gram797_run32Rows.map Grid.ofRows
private theorem box12112_23_gram797_run32_eq : (box12112_23_gram797_run0.bind (run row12112Orientation.signs 4 0xb541b521b42154ba)) = box12112_23_gram797_run32 := by decide +kernel

private theorem box12112_23_gram797_run : box12112_23_gram795_right.bind (run row12112Orientation.signs 36 0xb541b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b192715461a25143214210b1a5a19472837183b563b2634253b372916281526532b1328132613251322130) = box12112_23_gram797_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb541b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b192715461a25143214210b1a5a19472837183b563b2634253b372916281526532b1328132613251322130 box12112_23_gram797_run0_eq (box12112_23_gram797_run32_eq)

def box12112_23_gram797 : Tree 12 := .close 36 0xb541b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b192715461a25143214210b1a5a19472837183b563b2634253b372916281526532b1328132613251322130
private theorem box12112_23_gram797_checked : box12112_23_gram797.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram795_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram797_run (by decide +kernel)

def box12112_23_gram795 : Tree 12 := .split 16 0xb263b372b263b372b263b3724031b263b3724391b263b372936292717285b263 2 3 (71321104277495) box12112_23_gram796 box12112_23_gram797
private theorem box12112_23_gram795_checked : box12112_23_gram795.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram791_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram795_run box12112_23_gram795_left_eq box12112_23_gram795_right_eq box12112_23_gram796_checked box12112_23_gram797_checked

def box12112_23_gram791 : Tree 12 := .split 5 0x75637683916265326132 2 8 (-128517674419538) box12112_23_gram792 box12112_23_gram795
private theorem box12112_23_gram791_checked : box12112_23_gram791.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram790_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram791_run box12112_23_gram791_left_eq box12112_23_gram791_right_eq box12112_23_gram792_checked box12112_23_gram795_checked

private def box12112_23_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram790_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b372b3624391b263b3729362927172857563b2637263a19476838163916265326132))).map Grid.toRows)
private def box12112_23_gram798_run0 : Option (Grid 12) := box12112_23_gram798_run0Rows.map Grid.ofRows
private theorem box12112_23_gram798_run0_eq : (box12112_23_gram790_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b372b3624391b263b3729362927172857563b2637263a19476838163916265326132)) = box12112_23_gram798_run0 := by decide +kernel

private def box12112_23_gram798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram798_run0.bind (run row12112Orientation.signs 6 0xb263b372b362b263b372b362))).map Grid.toRows)
private def box12112_23_gram798_run32 : Option (Grid 12) := box12112_23_gram798_run32Rows.map Grid.ofRows
private theorem box12112_23_gram798_run32_eq : (box12112_23_gram798_run0.bind (run row12112Orientation.signs 6 0xb263b372b362b263b372b362)) = box12112_23_gram798_run32 := by decide +kernel

private theorem box12112_23_gram798_run : box12112_23_gram790_right.bind (run row12112Orientation.signs 38 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b372b3624391b263b3729362927172857563b2637263a19476838163916265326132) = box12112_23_gram798_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b372b3624391b263b3729362927172857563b2637263a19476838163916265326132 box12112_23_gram798_run0_eq (box12112_23_gram798_run32_eq)

private def box12112_23_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram798_run32 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram798_left : Option (Grid 12) := box12112_23_gram798_leftRows.map Grid.ofRows
private theorem box12112_23_gram798_left_eq : splitChild? row12112Orientation.signs box12112_23_gram798_run32 0 0 2 8 (-128517674419538) false = box12112_23_gram798_left := by decide +kernel

private def box12112_23_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram798_run32 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram798_right : Option (Grid 12) := box12112_23_gram798_rightRows.map Grid.ofRows
private theorem box12112_23_gram798_right_eq : splitChild? row12112Orientation.signs box12112_23_gram798_run32 0 0 2 8 (-128517674419538) true = box12112_23_gram798_right := by decide +kernel

private def box12112_23_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram798_left.bind (run row12112Orientation.signs 32 0x6194917474b2b432743242b142517431432154ba4296b1a4b453a152a2b16451425154bab563b263b372b172b362a152b432a2b14391b263b372b1729362927172857283718381528132))).map Grid.toRows)
private def box12112_23_gram799_run0 : Option (Grid 12) := box12112_23_gram799_run0Rows.map Grid.ofRows
private theorem box12112_23_gram799_run0_eq : (box12112_23_gram798_left.bind (run row12112Orientation.signs 32 0x6194917474b2b432743242b142517431432154ba4296b1a4b453a152a2b16451425154bab563b263b372b172b362a152b432a2b14391b263b372b1729362927172857283718381528132)) = box12112_23_gram799_run0 := by decide +kernel

private def box12112_23_gram799_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram799_run0.bind (run row12112Orientation.signs 5 0x6194917474b2b4327432))).map Grid.toRows)
private def box12112_23_gram799_run32 : Option (Grid 12) := box12112_23_gram799_run32Rows.map Grid.ofRows
private theorem box12112_23_gram799_run32_eq : (box12112_23_gram799_run0.bind (run row12112Orientation.signs 5 0x6194917474b2b4327432)) = box12112_23_gram799_run32 := by decide +kernel

private theorem box12112_23_gram799_run : box12112_23_gram798_left.bind (run row12112Orientation.signs 37 0x6194917474b2b432743242b142517431432154ba4296b1a4b453a152a2b16451425154bab563b263b372b172b362a152b432a2b14391b263b372b1729362927172857283718381528132) = box12112_23_gram799_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x6194917474b2b432743242b142517431432154ba4296b1a4b453a152a2b16451425154bab563b263b372b172b362a152b432a2b14391b263b372b1729362927172857283718381528132 box12112_23_gram799_run0_eq (box12112_23_gram799_run32_eq)

def box12112_23_gram799 : Tree 12 := .close 37 0x6194917474b2b432743242b142517431432154ba4296b1a4b453a152a2b16451425154bab563b263b372b172b362a152b432a2b14391b263b372b1729362927172857283718381528132
private theorem box12112_23_gram799_checked : box12112_23_gram799.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram798_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram799_run (by decide +kernel)

private def box12112_23_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram798_right.bind (run row12112Orientation.signs 32 0xb4214296b1a4a1949164a954a154b432b132645142514321421054ba4296b563b263b372b362b432645140314321421054ba4296b563b263b372b362b4326451403154bab563b263b372b362b4324391b2639582b3729362927172857183b263b372b3628152))).map Grid.toRows)
private def box12112_23_gram800_run0 : Option (Grid 12) := box12112_23_gram800_run0Rows.map Grid.ofRows
private theorem box12112_23_gram800_run0_eq : (box12112_23_gram798_right.bind (run row12112Orientation.signs 32 0xb4214296b1a4a1949164a954a154b432b132645142514321421054ba4296b563b263b372b362b432645140314321421054ba4296b563b263b372b362b4326451403154bab563b263b372b362b4324391b2639582b3729362927172857183b263b372b3628152)) = box12112_23_gram800_run0 := by decide +kernel

private def box12112_23_gram800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram800_run0.bind (run row12112Orientation.signs 19 0xb4214296b1a4a1949164a954a154b432b132645142514321421054ba4296b563b263b372b362))).map Grid.toRows)
private def box12112_23_gram800_run32 : Option (Grid 12) := box12112_23_gram800_run32Rows.map Grid.ofRows
private theorem box12112_23_gram800_run32_eq : (box12112_23_gram800_run0.bind (run row12112Orientation.signs 19 0xb4214296b1a4a1949164a954a154b432b132645142514321421054ba4296b563b263b372b362)) = box12112_23_gram800_run32 := by decide +kernel

private theorem box12112_23_gram800_run : box12112_23_gram798_right.bind (run row12112Orientation.signs 51 0xb4214296b1a4a1949164a954a154b432b132645142514321421054ba4296b563b263b372b362b432645140314321421054ba4296b563b263b372b362b4326451403154bab563b263b372b362b4324391b2639582b3729362927172857183b263b372b3628152) = box12112_23_gram800_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb4214296b1a4a1949164a954a154b432b132645142514321421054ba4296b563b263b372b362b432645140314321421054ba4296b563b263b372b362b4326451403154bab563b263b372b362b4324391b2639582b3729362927172857183b263b372b3628152 box12112_23_gram800_run0_eq (box12112_23_gram800_run32_eq)

def box12112_23_gram800 : Tree 12 := .close 51 0xb4214296b1a4a1949164a954a154b432b132645142514321421054ba4296b563b263b372b362b432645140314321421054ba4296b563b263b372b362b4326451403154bab563b263b372b362b4324391b2639582b3729362927172857183b263b372b3628152
private theorem box12112_23_gram800_checked : box12112_23_gram800.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram798_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram800_run (by decide +kernel)

def box12112_23_gram798 : Tree 12 := .split 38 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b372b3624391b263b3729362927172857563b2637263a19476838163916265326132 2 8 (-128517674419538) box12112_23_gram799 box12112_23_gram800
private theorem box12112_23_gram798_checked : box12112_23_gram798.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram790_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram798_run box12112_23_gram798_left_eq box12112_23_gram798_right_eq box12112_23_gram799_checked box12112_23_gram800_checked

def box12112_23_gram790 : Tree 12 := .split 7 0x9271b1607283b063425351322130 3 6 (78023174260863) box12112_23_gram791 box12112_23_gram798
private theorem box12112_23_gram790_checked : box12112_23_gram790.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram782_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram790_run box12112_23_gram790_left_eq box12112_23_gram790_right_eq box12112_23_gram791_checked box12112_23_gram798_checked

def box12112_23_gram782 : Tree 12 := .split 0 0x0 2 3 (64852635595347) box12112_23_gram783 box12112_23_gram790
private theorem box12112_23_gram782_checked : box12112_23_gram782.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram774_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram782_run box12112_23_gram782_left_eq box12112_23_gram782_right_eq box12112_23_gram783_checked box12112_23_gram790_checked

def box12112_23_gram774 : Tree 12 := .split 6 0x768350635162653261326032 2 8 (-139903880076991) box12112_23_gram775 box12112_23_gram782
theorem box12112_23_gram774_checked : box12112_23_gram774.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram773_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram774_run box12112_23_gram774_left_eq box12112_23_gram774_right_eq box12112_23_gram775_checked box12112_23_gram782_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
