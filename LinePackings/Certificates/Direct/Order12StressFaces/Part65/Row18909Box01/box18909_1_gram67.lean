module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds

/-! # Gram checks for row 18909 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram66_left.bind (run row18909Orientation.signs 2 0x63979083))).map Grid.toRows)
private def box18909_1_gram67_run0 : Option (Grid 12) := box18909_1_gram67_run0Rows.map Grid.ofRows
private theorem box18909_1_gram67_run0_eq : (box18909_1_gram66_left.bind (run row18909Orientation.signs 2 0x63979083)) = box18909_1_gram67_run0 := by decide +kernel

private theorem box18909_1_gram67_run : box18909_1_gram66_left.bind (run row18909Orientation.signs 2 0x63979083) = box18909_1_gram67_run0 :=
  box18909_1_gram67_run0_eq

private def box18909_1_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram67_run0 0 0 5 9 (124618991809986) false).map Grid.toRows)
private def box18909_1_gram67_left : Option (Grid 12) := box18909_1_gram67_leftRows.map Grid.ofRows
private theorem box18909_1_gram67_left_eq : splitChild? row18909Orientation.signs box18909_1_gram67_run0 0 0 5 9 (124618991809986) false = box18909_1_gram67_left := by decide +kernel

private def box18909_1_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram67_run0 0 0 5 9 (124618991809986) true).map Grid.toRows)
private def box18909_1_gram67_right : Option (Grid 12) := box18909_1_gram67_rightRows.map Grid.ofRows
private theorem box18909_1_gram67_right_eq : splitChild? row18909Orientation.signs box18909_1_gram67_run0 0 0 5 9 (124618991809986) true = box18909_1_gram67_right := by decide +kernel

private theorem box18909_1_gram68_run : box18909_1_gram67_left.bind (run row18909Orientation.signs 0 0x0) = box18909_1_gram67_left :=
  run_from_zero row18909Orientation.signs 0 box18909_1_gram67_left

private def box18909_1_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram67_left 0 0 1 9 (77714803307679) false).map Grid.toRows)
private def box18909_1_gram68_left : Option (Grid 12) := box18909_1_gram68_leftRows.map Grid.ofRows
private theorem box18909_1_gram68_left_eq : splitChild? row18909Orientation.signs box18909_1_gram67_left 0 0 1 9 (77714803307679) false = box18909_1_gram68_left := by decide +kernel

private def box18909_1_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram67_left 0 0 1 9 (77714803307679) true).map Grid.toRows)
private def box18909_1_gram68_right : Option (Grid 12) := box18909_1_gram68_rightRows.map Grid.ofRows
private theorem box18909_1_gram68_right_eq : splitChild? row18909Orientation.signs box18909_1_gram67_left 0 0 1 9 (77714803307679) true = box18909_1_gram68_right := by decide +kernel

private theorem box18909_1_gram69_run : box18909_1_gram68_left.bind (run row18909Orientation.signs 0 0x0) = box18909_1_gram68_left :=
  run_from_zero row18909Orientation.signs 0 box18909_1_gram68_left

private def box18909_1_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram68_left 0 0 3 9 (-157065249771695) false).map Grid.toRows)
private def box18909_1_gram69_left : Option (Grid 12) := box18909_1_gram69_leftRows.map Grid.ofRows
private theorem box18909_1_gram69_left_eq : splitChild? row18909Orientation.signs box18909_1_gram68_left 0 0 3 9 (-157065249771695) false = box18909_1_gram69_left := by decide +kernel

private def box18909_1_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram68_left 0 0 3 9 (-157065249771695) true).map Grid.toRows)
private def box18909_1_gram69_right : Option (Grid 12) := box18909_1_gram69_rightRows.map Grid.ofRows
private theorem box18909_1_gram69_right_eq : splitChild? row18909Orientation.signs box18909_1_gram68_left 0 0 3 9 (-157065249771695) true = box18909_1_gram69_right := by decide +kernel

private def box18909_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram69_left.bind (run row18909Orientation.signs 9 0x904343804031438043918031913081939083))).map Grid.toRows)
private def box18909_1_gram70_run0 : Option (Grid 12) := box18909_1_gram70_run0Rows.map Grid.ofRows
private theorem box18909_1_gram70_run0_eq : (box18909_1_gram69_left.bind (run row18909Orientation.signs 9 0x904343804031438043918031913081939083)) = box18909_1_gram70_run0 := by decide +kernel

private theorem box18909_1_gram70_run : box18909_1_gram69_left.bind (run row18909Orientation.signs 9 0x904343804031438043918031913081939083) = box18909_1_gram70_run0 :=
  box18909_1_gram70_run0_eq

def box18909_1_gram70 : Tree 12 := .close 9 0x904343804031438043918031913081939083
private theorem box18909_1_gram70_checked : box18909_1_gram70.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram69_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram70_run (by decide +kernel)

private def box18909_1_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram69_right.bind (run row18909Orientation.signs 1 0xa397))).map Grid.toRows)
private def box18909_1_gram71_run0 : Option (Grid 12) := box18909_1_gram71_run0Rows.map Grid.ofRows
private theorem box18909_1_gram71_run0_eq : (box18909_1_gram69_right.bind (run row18909Orientation.signs 1 0xa397)) = box18909_1_gram71_run0 := by decide +kernel

private theorem box18909_1_gram71_run : box18909_1_gram69_right.bind (run row18909Orientation.signs 1 0xa397) = box18909_1_gram71_run0 :=
  box18909_1_gram71_run0_eq

private def box18909_1_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram71_run0 0 0 5 9 (86552933037818) false).map Grid.toRows)
private def box18909_1_gram71_left : Option (Grid 12) := box18909_1_gram71_leftRows.map Grid.ofRows
private theorem box18909_1_gram71_left_eq : splitChild? row18909Orientation.signs box18909_1_gram71_run0 0 0 5 9 (86552933037818) false = box18909_1_gram71_left := by decide +kernel

private def box18909_1_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram71_run0 0 0 5 9 (86552933037818) true).map Grid.toRows)
private def box18909_1_gram71_right : Option (Grid 12) := box18909_1_gram71_rightRows.map Grid.ofRows
private theorem box18909_1_gram71_right_eq : splitChild? row18909Orientation.signs box18909_1_gram71_run0 0 0 5 9 (86552933037818) true = box18909_1_gram71_right := by decide +kernel

private def box18909_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram71_left.bind (run row18909Orientation.signs 32 0x5397215375a1213032105397a1957253215375a1a971213032105397a195215375a1a97121303210539772a5a195215375a1a971a2515397a195605275a1a97150315397a19575a1a971a195a971a195a971a195a971a1957593))).map Grid.toRows)
private def box18909_1_gram72_run0 : Option (Grid 12) := box18909_1_gram72_run0Rows.map Grid.ofRows
private theorem box18909_1_gram72_run0_eq : (box18909_1_gram71_left.bind (run row18909Orientation.signs 32 0x5397215375a1213032105397a1957253215375a1a971213032105397a195215375a1a97121303210539772a5a195215375a1a971a2515397a195605275a1a97150315397a19575a1a971a195a971a195a971a195a971a1957593)) = box18909_1_gram72_run0 := by decide +kernel

private def box18909_1_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram72_run0.bind (run row18909Orientation.signs 13 0x5397215375a1213032105397a1957253215375a1a97121303210))).map Grid.toRows)
private def box18909_1_gram72_run32 : Option (Grid 12) := box18909_1_gram72_run32Rows.map Grid.ofRows
private theorem box18909_1_gram72_run32_eq : (box18909_1_gram72_run0.bind (run row18909Orientation.signs 13 0x5397215375a1213032105397a1957253215375a1a97121303210)) = box18909_1_gram72_run32 := by decide +kernel

private theorem box18909_1_gram72_run : box18909_1_gram71_left.bind (run row18909Orientation.signs 45 0x5397215375a1213032105397a1957253215375a1a971213032105397a195215375a1a97121303210539772a5a195215375a1a971a2515397a195605275a1a97150315397a19575a1a971a195a971a195a971a195a971a1957593) = box18909_1_gram72_run32 :=
  run_from_eq row18909Orientation.signs 32 13 0x5397215375a1213032105397a1957253215375a1a971213032105397a195215375a1a97121303210539772a5a195215375a1a971a2515397a195605275a1a97150315397a19575a1a971a195a971a195a971a195a971a1957593 box18909_1_gram72_run0_eq (box18909_1_gram72_run32_eq)

private def box18909_1_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram72_run32 0 0 1 9 (46197768768659) false).map Grid.toRows)
private def box18909_1_gram72_left : Option (Grid 12) := box18909_1_gram72_leftRows.map Grid.ofRows
private theorem box18909_1_gram72_left_eq : splitChild? row18909Orientation.signs box18909_1_gram72_run32 0 0 1 9 (46197768768659) false = box18909_1_gram72_left := by decide +kernel

private def box18909_1_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram72_run32 0 0 1 9 (46197768768659) true).map Grid.toRows)
private def box18909_1_gram72_right : Option (Grid 12) := box18909_1_gram72_rightRows.map Grid.ofRows
private theorem box18909_1_gram72_right_eq : splitChild? row18909Orientation.signs box18909_1_gram72_run32 0 0 1 9 (46197768768659) true = box18909_1_gram72_right := by decide +kernel

private def box18909_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram72_left.bind (run row18909Orientation.signs 32 0xa680a86086baa6b8a8b6865385436372a05260526532a891a6917691a2714351605185415431a03150314380321086baa397549672a5a1957563726398536453215363726172a3526532a891a6917691a971a95140518541543132105397985321536372617275a172a17691854154315397a19572936152a052653275a16591a291a971a951639061203210a19561942153814360526591549143917291a971a951925190515031213061203210))).map Grid.toRows)
private def box18909_1_gram73_run0 : Option (Grid 12) := box18909_1_gram73_run0Rows.map Grid.ofRows
private theorem box18909_1_gram73_run0_eq : (box18909_1_gram72_left.bind (run row18909Orientation.signs 32 0xa680a86086baa6b8a8b6865385436372a05260526532a891a6917691a2714351605185415431a03150314380321086baa397549672a5a1957563726398536453215363726172a3526532a891a6917691a971a95140518541543132105397985321536372617275a172a17691854154315397a19572936152a052653275a16591a291a971a951639061203210a19561942153814360526591549143917291a971a951925190515031213061203210)) = box18909_1_gram73_run0 := by decide +kernel

private def box18909_1_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram73_run0.bind (run row18909Orientation.signs 32 0xa680a86086baa6b8a8b6865385436372a05260526532a891a6917691a2714351605185415431a03150314380321086baa397549672a5a1957563726398536453215363726172a3526532a891a6917691a971a95140518541543132105397985321536372617275a172a176918541))).map Grid.toRows)
private def box18909_1_gram73_run32 : Option (Grid 12) := box18909_1_gram73_run32Rows.map Grid.ofRows
private theorem box18909_1_gram73_run32_eq : (box18909_1_gram73_run0.bind (run row18909Orientation.signs 32 0xa680a86086baa6b8a8b6865385436372a05260526532a891a6917691a2714351605185415431a03150314380321086baa397549672a5a1957563726398536453215363726172a3526532a891a6917691a971a95140518541543132105397985321536372617275a172a176918541)) = box18909_1_gram73_run32 := by decide +kernel

private def box18909_1_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram73_run32.bind (run row18909Orientation.signs 23 0xa680a86086baa6b8a8b6865385436372a05260526532a891a6917691a2714351605185415431a031503143803210))).map Grid.toRows)
private def box18909_1_gram73_run64 : Option (Grid 12) := box18909_1_gram73_run64Rows.map Grid.ofRows
private theorem box18909_1_gram73_run64_eq : (box18909_1_gram73_run32.bind (run row18909Orientation.signs 23 0xa680a86086baa6b8a8b6865385436372a05260526532a891a6917691a2714351605185415431a031503143803210)) = box18909_1_gram73_run64 := by decide +kernel

private theorem box18909_1_gram73_run : box18909_1_gram72_left.bind (run row18909Orientation.signs 87 0xa680a86086baa6b8a8b6865385436372a05260526532a891a6917691a2714351605185415431a03150314380321086baa397549672a5a1957563726398536453215363726172a3526532a891a6917691a971a95140518541543132105397985321536372617275a172a17691854154315397a19572936152a052653275a16591a291a971a951639061203210a19561942153814360526591549143917291a971a951925190515031213061203210) = box18909_1_gram73_run64 :=
  run_from_eq row18909Orientation.signs 32 55 0xa680a86086baa6b8a8b6865385436372a05260526532a891a6917691a2714351605185415431a03150314380321086baa397549672a5a1957563726398536453215363726172a3526532a891a6917691a971a95140518541543132105397985321536372617275a172a17691854154315397a19572936152a052653275a16591a291a971a951639061203210a19561942153814360526591549143917291a971a951925190515031213061203210 box18909_1_gram73_run0_eq (run_from_eq row18909Orientation.signs 32 23 0xa680a86086baa6b8a8b6865385436372a05260526532a891a6917691a2714351605185415431a03150314380321086baa397549672a5a1957563726398536453215363726172a3526532a891a6917691a971a95140518541543132105397985321536372617275a172a176918541 box18909_1_gram73_run32_eq (box18909_1_gram73_run64_eq))

def box18909_1_gram73 : Tree 12 := .close 87 0xa680a86086baa6b8a8b6865385436372a05260526532a891a6917691a2714351605185415431a03150314380321086baa397549672a5a1957563726398536453215363726172a3526532a891a6917691a971a95140518541543132105397985321536372617275a172a17691854154315397a19572936152a052653275a16591a291a971a951639061203210a19561942153814360526591549143917291a971a951925190515031213061203210
private theorem box18909_1_gram73_checked : box18909_1_gram73.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram72_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram73_run (by decide +kernel)

private def box18909_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram72_right.bind (run row18909Orientation.signs 32 0x3120219692a561959165619464539253637265327691a9716390a210321053972196a195619561949273645392536152a0526052653275a172a1a97143515431a231a031639021303210a397a195a0932153a05254914391a9719051503121303210))).map Grid.toRows)
private def box18909_1_gram74_run0 : Option (Grid 12) := box18909_1_gram74_run0Rows.map Grid.ofRows
private theorem box18909_1_gram74_run0_eq : (box18909_1_gram72_right.bind (run row18909Orientation.signs 32 0x3120219692a561959165619464539253637265327691a9716390a210321053972196a195619561949273645392536152a0526052653275a172a1a97143515431a231a031639021303210a397a195a0932153a05254914391a9719051503121303210)) = box18909_1_gram74_run0 := by decide +kernel

private def box18909_1_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram74_run0.bind (run row18909Orientation.signs 17 0x3120219692a561959165619464539253637265327691a9716390a210321053972196))).map Grid.toRows)
private def box18909_1_gram74_run32 : Option (Grid 12) := box18909_1_gram74_run32Rows.map Grid.ofRows
private theorem box18909_1_gram74_run32_eq : (box18909_1_gram74_run0.bind (run row18909Orientation.signs 17 0x3120219692a561959165619464539253637265327691a9716390a210321053972196)) = box18909_1_gram74_run32 := by decide +kernel

private theorem box18909_1_gram74_run : box18909_1_gram72_right.bind (run row18909Orientation.signs 49 0x3120219692a561959165619464539253637265327691a9716390a210321053972196a195619561949273645392536152a0526052653275a172a1a97143515431a231a031639021303210a397a195a0932153a05254914391a9719051503121303210) = box18909_1_gram74_run32 :=
  run_from_eq row18909Orientation.signs 32 17 0x3120219692a561959165619464539253637265327691a9716390a210321053972196a195619561949273645392536152a0526052653275a172a1a97143515431a231a031639021303210a397a195a0932153a05254914391a9719051503121303210 box18909_1_gram74_run0_eq (box18909_1_gram74_run32_eq)

def box18909_1_gram74 : Tree 12 := .close 49 0x3120219692a561959165619464539253637265327691a9716390a210321053972196a195619561949273645392536152a0526052653275a172a1a97143515431a231a031639021303210a397a195a0932153a05254914391a9719051503121303210
private theorem box18909_1_gram74_checked : box18909_1_gram74.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram72_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram74_run (by decide +kernel)

def box18909_1_gram72 : Tree 12 := .split 45 0x5397215375a1213032105397a1957253215375a1a971213032105397a195215375a1a97121303210539772a5a195215375a1a971a2515397a195605275a1a97150315397a19575a1a971a195a971a195a971a195a971a1957593 1 9 (46197768768659) box18909_1_gram73 box18909_1_gram74
private theorem box18909_1_gram72_checked : box18909_1_gram72.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram71_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram72_run box18909_1_gram72_left_eq box18909_1_gram72_right_eq box18909_1_gram73_checked box18909_1_gram74_checked

private def box18909_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram71_right.bind (run row18909Orientation.signs 32 0x312032a5a2717293729121303210927392537253215372a1539772a57593215375a1a2313210a3975397a19575a1a971a951a195a971a951a195a971a1957593))).map Grid.toRows)
private def box18909_1_gram75_run0 : Option (Grid 12) := box18909_1_gram75_run0Rows.map Grid.ofRows
private theorem box18909_1_gram75_run0_eq : (box18909_1_gram71_right.bind (run row18909Orientation.signs 32 0x312032a5a2717293729121303210927392537253215372a1539772a57593215375a1a2313210a3975397a19575a1a971a951a195a971a951a195a971a1957593)) = box18909_1_gram75_run0 := by decide +kernel

private theorem box18909_1_gram75_run : box18909_1_gram71_right.bind (run row18909Orientation.signs 32 0x312032a5a2717293729121303210927392537253215372a1539772a57593215375a1a2313210a3975397a19575a1a971a951a195a971a951a195a971a1957593) = box18909_1_gram75_run0 :=
  box18909_1_gram75_run0_eq

def box18909_1_gram75 : Tree 12 := .close 32 0x312032a5a2717293729121303210927392537253215372a1539772a57593215375a1a2313210a3975397a19575a1a971a951a195a971a951a195a971a1957593
private theorem box18909_1_gram75_checked : box18909_1_gram75.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram71_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram75_run (by decide +kernel)

def box18909_1_gram71 : Tree 12 := .split 1 0xa397 5 9 (86552933037818) box18909_1_gram72 box18909_1_gram75
private theorem box18909_1_gram71_checked : box18909_1_gram71.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram69_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram71_run box18909_1_gram71_left_eq box18909_1_gram71_right_eq box18909_1_gram72_checked box18909_1_gram75_checked

def box18909_1_gram69 : Tree 12 := .split 0 0x0 3 9 (-157065249771695) box18909_1_gram70 box18909_1_gram71
private theorem box18909_1_gram69_checked : box18909_1_gram69.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram68_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram69_run box18909_1_gram69_left_eq box18909_1_gram69_right_eq box18909_1_gram70_checked box18909_1_gram71_checked

private def box18909_1_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram68_right.bind (run row18909Orientation.signs 7 0x5491a397a1959153a97193519531))).map Grid.toRows)
private def box18909_1_gram76_run0 : Option (Grid 12) := box18909_1_gram76_run0Rows.map Grid.ofRows
private theorem box18909_1_gram76_run0_eq : (box18909_1_gram68_right.bind (run row18909Orientation.signs 7 0x5491a397a1959153a97193519531)) = box18909_1_gram76_run0 := by decide +kernel

private theorem box18909_1_gram76_run : box18909_1_gram68_right.bind (run row18909Orientation.signs 7 0x5491a397a1959153a97193519531) = box18909_1_gram76_run0 :=
  box18909_1_gram76_run0_eq

private def box18909_1_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram76_run0 0 0 1 9 (104550896825700) false).map Grid.toRows)
private def box18909_1_gram76_left : Option (Grid 12) := box18909_1_gram76_leftRows.map Grid.ofRows
private theorem box18909_1_gram76_left_eq : splitChild? row18909Orientation.signs box18909_1_gram76_run0 0 0 1 9 (104550896825700) false = box18909_1_gram76_left := by decide +kernel

private def box18909_1_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram76_run0 0 0 1 9 (104550896825700) true).map Grid.toRows)
private def box18909_1_gram76_right : Option (Grid 12) := box18909_1_gram76_rightRows.map Grid.ofRows
private theorem box18909_1_gram76_right_eq : splitChild? row18909Orientation.signs box18909_1_gram76_run0 0 0 1 9 (104550896825700) true = box18909_1_gram76_right := by decide +kernel

private def box18909_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram76_left.bind (run row18909Orientation.signs 32 0x3210219692a532a56194a973a253a35261526532a2316390647021303210a19521536052a9719351534140317690a195709350437491549153914391a971435190519031))).map Grid.toRows)
private def box18909_1_gram77_run0 : Option (Grid 12) := box18909_1_gram77_run0Rows.map Grid.ofRows
private theorem box18909_1_gram77_run0_eq : (box18909_1_gram76_left.bind (run row18909Orientation.signs 32 0x3210219692a532a56194a973a253a35261526532a2316390647021303210a19521536052a9719351534140317690a195709350437491549153914391a971435190519031)) = box18909_1_gram77_run0 := by decide +kernel

private def box18909_1_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram77_run0.bind (run row18909Orientation.signs 2 0x32102196))).map Grid.toRows)
private def box18909_1_gram77_run32 : Option (Grid 12) := box18909_1_gram77_run32Rows.map Grid.ofRows
private theorem box18909_1_gram77_run32_eq : (box18909_1_gram77_run0.bind (run row18909Orientation.signs 2 0x32102196)) = box18909_1_gram77_run32 := by decide +kernel

private theorem box18909_1_gram77_run : box18909_1_gram76_left.bind (run row18909Orientation.signs 34 0x3210219692a532a56194a973a253a35261526532a2316390647021303210a19521536052a9719351534140317690a195709350437491549153914391a971435190519031) = box18909_1_gram77_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x3210219692a532a56194a973a253a35261526532a2316390647021303210a19521536052a9719351534140317690a195709350437491549153914391a971435190519031 box18909_1_gram77_run0_eq (box18909_1_gram77_run32_eq)

def box18909_1_gram77 : Tree 12 := .close 34 0x3210219692a532a56194a973a253a35261526532a2316390647021303210a19521536052a9719351534140317690a195709350437491549153914391a971435190519031
private theorem box18909_1_gram77_checked : box18909_1_gram77.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram76_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram77_run (by decide +kernel)

private def box18909_1_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram76_right.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_1_gram78_run0 : Option (Grid 12) := box18909_1_gram78_run0Rows.map Grid.ofRows
private theorem box18909_1_gram78_run0_eq : (box18909_1_gram76_right.bind (run row18909Orientation.signs 1 0x9031)) = box18909_1_gram78_run0 := by decide +kernel

private theorem box18909_1_gram78_run : box18909_1_gram76_right.bind (run row18909Orientation.signs 1 0x9031) = box18909_1_gram78_run0 :=
  box18909_1_gram78_run0_eq

def box18909_1_gram78 : Tree 12 := .close 1 0x9031
private theorem box18909_1_gram78_checked : box18909_1_gram78.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram76_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram78_run (by decide +kernel)

def box18909_1_gram76 : Tree 12 := .split 7 0x5491a397a1959153a97193519531 1 9 (104550896825700) box18909_1_gram77 box18909_1_gram78
private theorem box18909_1_gram76_checked : box18909_1_gram76.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram68_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram76_run box18909_1_gram76_left_eq box18909_1_gram76_right_eq box18909_1_gram77_checked box18909_1_gram78_checked

def box18909_1_gram68 : Tree 12 := .split 0 0x0 1 9 (77714803307679) box18909_1_gram69 box18909_1_gram76
private theorem box18909_1_gram68_checked : box18909_1_gram68.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram67_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram68_run box18909_1_gram68_left_eq box18909_1_gram68_right_eq box18909_1_gram69_checked box18909_1_gram76_checked

private theorem box18909_1_gram79_run : box18909_1_gram67_right.bind (run row18909Orientation.signs 0 0x0) = box18909_1_gram67_right :=
  run_from_zero row18909Orientation.signs 0 box18909_1_gram67_right

private def box18909_1_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram67_right 0 0 1 9 (72041554074382) false).map Grid.toRows)
private def box18909_1_gram79_left : Option (Grid 12) := box18909_1_gram79_leftRows.map Grid.ofRows
private theorem box18909_1_gram79_left_eq : splitChild? row18909Orientation.signs box18909_1_gram67_right 0 0 1 9 (72041554074382) false = box18909_1_gram79_left := by decide +kernel

private def box18909_1_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram67_right 0 0 1 9 (72041554074382) true).map Grid.toRows)
private def box18909_1_gram79_right : Option (Grid 12) := box18909_1_gram79_rightRows.map Grid.ofRows
private theorem box18909_1_gram79_right_eq : splitChild? row18909Orientation.signs box18909_1_gram67_right 0 0 1 9 (72041554074382) true = box18909_1_gram79_right := by decide +kernel

private def box18909_1_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram79_left.bind (run row18909Orientation.signs 1 0xa951))).map Grid.toRows)
private def box18909_1_gram80_run0 : Option (Grid 12) := box18909_1_gram80_run0Rows.map Grid.ofRows
private theorem box18909_1_gram80_run0_eq : (box18909_1_gram79_left.bind (run row18909Orientation.signs 1 0xa951)) = box18909_1_gram80_run0 := by decide +kernel

private theorem box18909_1_gram80_run : box18909_1_gram79_left.bind (run row18909Orientation.signs 1 0xa951) = box18909_1_gram80_run0 :=
  box18909_1_gram80_run0_eq

private def box18909_1_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram80_run0 0 0 3 9 (-157065249771695) false).map Grid.toRows)
private def box18909_1_gram80_left : Option (Grid 12) := box18909_1_gram80_leftRows.map Grid.ofRows
private theorem box18909_1_gram80_left_eq : splitChild? row18909Orientation.signs box18909_1_gram80_run0 0 0 3 9 (-157065249771695) false = box18909_1_gram80_left := by decide +kernel

private def box18909_1_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram80_run0 0 0 3 9 (-157065249771695) true).map Grid.toRows)
private def box18909_1_gram80_right : Option (Grid 12) := box18909_1_gram80_rightRows.map Grid.ofRows
private theorem box18909_1_gram80_right_eq : splitChild? row18909Orientation.signs box18909_1_gram80_run0 0 0 3 9 (-157065249771695) true = box18909_1_gram80_right := by decide +kernel

private def box18909_1_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram80_left.bind (run row18909Orientation.signs 21 0x329772a57583a253536287916591a2917291925185419831723091306120a39763955493819370939083))).map Grid.toRows)
private def box18909_1_gram81_run0 : Option (Grid 12) := box18909_1_gram81_run0Rows.map Grid.ofRows
private theorem box18909_1_gram81_run0_eq : (box18909_1_gram80_left.bind (run row18909Orientation.signs 21 0x329772a57583a253536287916591a2917291925185419831723091306120a39763955493819370939083)) = box18909_1_gram81_run0 := by decide +kernel

private theorem box18909_1_gram81_run : box18909_1_gram80_left.bind (run row18909Orientation.signs 21 0x329772a57583a253536287916591a2917291925185419831723091306120a39763955493819370939083) = box18909_1_gram81_run0 :=
  box18909_1_gram81_run0_eq

def box18909_1_gram81 : Tree 12 := .close 21 0x329772a57583a253536287916591a2917291925185419831723091306120a39763955493819370939083
private theorem box18909_1_gram81_checked : box18909_1_gram81.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram80_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram81_run (by decide +kernel)

private def box18909_1_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram80_right.bind (run row18909Orientation.signs 5 0x91a59532a132a253a397))).map Grid.toRows)
private def box18909_1_gram82_run0 : Option (Grid 12) := box18909_1_gram82_run0Rows.map Grid.ofRows
private theorem box18909_1_gram82_run0_eq : (box18909_1_gram80_right.bind (run row18909Orientation.signs 5 0x91a59532a132a253a397)) = box18909_1_gram82_run0 := by decide +kernel

private theorem box18909_1_gram82_run : box18909_1_gram80_right.bind (run row18909Orientation.signs 5 0x91a59532a132a253a397) = box18909_1_gram82_run0 :=
  box18909_1_gram82_run0_eq

def box18909_1_gram82 : Tree 12 := .close 5 0x91a59532a132a253a397
private theorem box18909_1_gram82_checked : box18909_1_gram82.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram80_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram82_run (by decide +kernel)

def box18909_1_gram80 : Tree 12 := .split 1 0xa951 3 9 (-157065249771695) box18909_1_gram81 box18909_1_gram82
private theorem box18909_1_gram80_checked : box18909_1_gram80.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram79_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram80_run box18909_1_gram80_left_eq box18909_1_gram80_right_eq box18909_1_gram81_checked box18909_1_gram82_checked

private def box18909_1_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram79_right.bind (run row18909Orientation.signs 1 0xa971))).map Grid.toRows)
private def box18909_1_gram83_run0 : Option (Grid 12) := box18909_1_gram83_run0Rows.map Grid.ofRows
private theorem box18909_1_gram83_run0_eq : (box18909_1_gram79_right.bind (run row18909Orientation.signs 1 0xa971)) = box18909_1_gram83_run0 := by decide +kernel

private theorem box18909_1_gram83_run : box18909_1_gram79_right.bind (run row18909Orientation.signs 1 0xa971) = box18909_1_gram83_run0 :=
  box18909_1_gram83_run0_eq

private def box18909_1_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram83_run0 0 0 3 9 (-149099518540784) false).map Grid.toRows)
private def box18909_1_gram83_left : Option (Grid 12) := box18909_1_gram83_leftRows.map Grid.ofRows
private theorem box18909_1_gram83_left_eq : splitChild? row18909Orientation.signs box18909_1_gram83_run0 0 0 3 9 (-149099518540784) false = box18909_1_gram83_left := by decide +kernel

private def box18909_1_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram83_run0 0 0 3 9 (-149099518540784) true).map Grid.toRows)
private def box18909_1_gram83_right : Option (Grid 12) := box18909_1_gram83_rightRows.map Grid.ofRows
private theorem box18909_1_gram83_right_eq : splitChild? row18909Orientation.signs box18909_1_gram83_run0 0 0 3 9 (-149099518540784) true = box18909_1_gram83_right := by decide +kernel

private def box18909_1_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram83_left.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_1_gram84_run0 : Option (Grid 12) := box18909_1_gram84_run0Rows.map Grid.ofRows
private theorem box18909_1_gram84_run0_eq : (box18909_1_gram83_left.bind (run row18909Orientation.signs 1 0x9031)) = box18909_1_gram84_run0 := by decide +kernel

private theorem box18909_1_gram84_run : box18909_1_gram83_left.bind (run row18909Orientation.signs 1 0x9031) = box18909_1_gram84_run0 :=
  box18909_1_gram84_run0_eq

def box18909_1_gram84 : Tree 12 := .close 1 0x9031
private theorem box18909_1_gram84_checked : box18909_1_gram84.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram83_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram84_run (by decide +kernel)

private def box18909_1_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram83_right.bind (run row18909Orientation.signs 4 0x9132a39770939253))).map Grid.toRows)
private def box18909_1_gram85_run0 : Option (Grid 12) := box18909_1_gram85_run0Rows.map Grid.ofRows
private theorem box18909_1_gram85_run0_eq : (box18909_1_gram83_right.bind (run row18909Orientation.signs 4 0x9132a39770939253)) = box18909_1_gram85_run0 := by decide +kernel

private theorem box18909_1_gram85_run : box18909_1_gram83_right.bind (run row18909Orientation.signs 4 0x9132a39770939253) = box18909_1_gram85_run0 :=
  box18909_1_gram85_run0_eq

private def box18909_1_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram85_run0 0 0 5 9 (159433349964432) false).map Grid.toRows)
private def box18909_1_gram85_left : Option (Grid 12) := box18909_1_gram85_leftRows.map Grid.ofRows
private theorem box18909_1_gram85_left_eq : splitChild? row18909Orientation.signs box18909_1_gram85_run0 0 0 5 9 (159433349964432) false = box18909_1_gram85_left := by decide +kernel

private def box18909_1_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram85_run0 0 0 5 9 (159433349964432) true).map Grid.toRows)
private def box18909_1_gram85_right : Option (Grid 12) := box18909_1_gram85_rightRows.map Grid.ofRows
private theorem box18909_1_gram85_right_eq : splitChild? row18909Orientation.signs box18909_1_gram85_run0 0 0 5 9 (159433349964432) true = box18909_1_gram85_right := by decide +kernel

private def box18909_1_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram85_left.bind (run row18909Orientation.signs 13 0xa397a195a971a951a195a971a195a971a195a971a195a971a195))).map Grid.toRows)
private def box18909_1_gram86_run0 : Option (Grid 12) := box18909_1_gram86_run0Rows.map Grid.ofRows
private theorem box18909_1_gram86_run0_eq : (box18909_1_gram85_left.bind (run row18909Orientation.signs 13 0xa397a195a971a951a195a971a195a971a195a971a195a971a195)) = box18909_1_gram86_run0 := by decide +kernel

private theorem box18909_1_gram86_run : box18909_1_gram85_left.bind (run row18909Orientation.signs 13 0xa397a195a971a951a195a971a195a971a195a971a195a971a195) = box18909_1_gram86_run0 :=
  box18909_1_gram86_run0_eq

private def box18909_1_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram86_run0 0 0 1 9 (99783360755475) false).map Grid.toRows)
private def box18909_1_gram86_left : Option (Grid 12) := box18909_1_gram86_leftRows.map Grid.ofRows
private theorem box18909_1_gram86_left_eq : splitChild? row18909Orientation.signs box18909_1_gram86_run0 0 0 1 9 (99783360755475) false = box18909_1_gram86_left := by decide +kernel

private def box18909_1_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram86_run0 0 0 1 9 (99783360755475) true).map Grid.toRows)
private def box18909_1_gram86_right : Option (Grid 12) := box18909_1_gram86_rightRows.map Grid.ofRows
private theorem box18909_1_gram86_right_eq : splitChild? row18909Orientation.signs box18909_1_gram86_run0 0 0 1 9 (99783360755475) true = box18909_1_gram86_right := by decide +kernel

private def box18909_1_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram86_left.bind (run row18909Orientation.signs 11 0xa052a231a031a397a195a973a073a352a291a971a951))).map Grid.toRows)
private def box18909_1_gram87_run0 : Option (Grid 12) := box18909_1_gram87_run0Rows.map Grid.ofRows
private theorem box18909_1_gram87_run0_eq : (box18909_1_gram86_left.bind (run row18909Orientation.signs 11 0xa052a231a031a397a195a973a073a352a291a971a951)) = box18909_1_gram87_run0 := by decide +kernel

private theorem box18909_1_gram87_run : box18909_1_gram86_left.bind (run row18909Orientation.signs 11 0xa052a231a031a397a195a973a073a352a291a971a951) = box18909_1_gram87_run0 :=
  box18909_1_gram87_run0_eq

def box18909_1_gram87 : Tree 12 := .close 11 0xa052a231a031a397a195a973a073a352a291a971a951
private theorem box18909_1_gram87_checked : box18909_1_gram87.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram86_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram87_run (by decide +kernel)

private def box18909_1_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram86_right.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_1_gram88_run0 : Option (Grid 12) := box18909_1_gram88_run0Rows.map Grid.ofRows
private theorem box18909_1_gram88_run0_eq : (box18909_1_gram86_right.bind (run row18909Orientation.signs 1 0x9031)) = box18909_1_gram88_run0 := by decide +kernel

private theorem box18909_1_gram88_run : box18909_1_gram86_right.bind (run row18909Orientation.signs 1 0x9031) = box18909_1_gram88_run0 :=
  box18909_1_gram88_run0_eq

def box18909_1_gram88 : Tree 12 := .close 1 0x9031
private theorem box18909_1_gram88_checked : box18909_1_gram88.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram86_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram88_run (by decide +kernel)

def box18909_1_gram86 : Tree 12 := .split 13 0xa397a195a971a951a195a971a195a971a195a971a195a971a195 1 9 (99783360755475) box18909_1_gram87 box18909_1_gram88
private theorem box18909_1_gram86_checked : box18909_1_gram86.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram85_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram86_run box18909_1_gram86_left_eq box18909_1_gram86_right_eq box18909_1_gram87_checked box18909_1_gram88_checked

private def box18909_1_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram85_right.bind (run row18909Orientation.signs 11 0xa293a973a2535362a352a3976395a29392536592a951))).map Grid.toRows)
private def box18909_1_gram89_run0 : Option (Grid 12) := box18909_1_gram89_run0Rows.map Grid.ofRows
private theorem box18909_1_gram89_run0_eq : (box18909_1_gram85_right.bind (run row18909Orientation.signs 11 0xa293a973a2535362a352a3976395a29392536592a951)) = box18909_1_gram89_run0 := by decide +kernel

private theorem box18909_1_gram89_run : box18909_1_gram85_right.bind (run row18909Orientation.signs 11 0xa293a973a2535362a352a3976395a29392536592a951) = box18909_1_gram89_run0 :=
  box18909_1_gram89_run0_eq

def box18909_1_gram89 : Tree 12 := .close 11 0xa293a973a2535362a352a3976395a29392536592a951
private theorem box18909_1_gram89_checked : box18909_1_gram89.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram85_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram89_run (by decide +kernel)

def box18909_1_gram85 : Tree 12 := .split 4 0x9132a39770939253 5 9 (159433349964432) box18909_1_gram86 box18909_1_gram89
private theorem box18909_1_gram85_checked : box18909_1_gram85.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram83_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram85_run box18909_1_gram85_left_eq box18909_1_gram85_right_eq box18909_1_gram86_checked box18909_1_gram89_checked

def box18909_1_gram83 : Tree 12 := .split 1 0xa971 3 9 (-149099518540784) box18909_1_gram84 box18909_1_gram85
private theorem box18909_1_gram83_checked : box18909_1_gram83.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram79_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram83_run box18909_1_gram83_left_eq box18909_1_gram83_right_eq box18909_1_gram84_checked box18909_1_gram85_checked

def box18909_1_gram79 : Tree 12 := .split 0 0x0 1 9 (72041554074382) box18909_1_gram80 box18909_1_gram83
private theorem box18909_1_gram79_checked : box18909_1_gram79.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram67_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram79_run box18909_1_gram79_left_eq box18909_1_gram79_right_eq box18909_1_gram80_checked box18909_1_gram83_checked

def box18909_1_gram67 : Tree 12 := .split 2 0x63979083 5 9 (124618991809986) box18909_1_gram68 box18909_1_gram79
theorem box18909_1_gram67_checked : box18909_1_gram67.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram66_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram67_run box18909_1_gram67_left_eq box18909_1_gram67_right_eq box18909_1_gram68_checked box18909_1_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
