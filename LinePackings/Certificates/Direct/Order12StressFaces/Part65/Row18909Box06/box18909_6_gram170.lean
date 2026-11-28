module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

/-! # Gram checks for row 18909 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_6_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram169_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_6_gram170_run0 : Option (Grid 12) := box18909_6_gram170_run0Rows.map Grid.ofRows
private theorem box18909_6_gram170_run0_eq : (box18909_6_gram169_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_6_gram170_run0 := by decide +kernel

private theorem box18909_6_gram170_run : box18909_6_gram169_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_6_gram170_run0 :=
  box18909_6_gram170_run0_eq

private def box18909_6_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram170_run0 0 0 5 9 (93349245035687) false).map Grid.toRows)
private def box18909_6_gram170_left : Option (Grid 12) := box18909_6_gram170_leftRows.map Grid.ofRows
private theorem box18909_6_gram170_left_eq : splitChild? row18909Orientation.signs box18909_6_gram170_run0 0 0 5 9 (93349245035687) false = box18909_6_gram170_left := by decide +kernel

private def box18909_6_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram170_run0 0 0 5 9 (93349245035687) true).map Grid.toRows)
private def box18909_6_gram170_right : Option (Grid 12) := box18909_6_gram170_rightRows.map Grid.ofRows
private theorem box18909_6_gram170_right_eq : splitChild? row18909Orientation.signs box18909_6_gram170_run0 0 0 5 9 (93349245035687) true = box18909_6_gram170_right := by decide +kernel

private theorem box18909_6_gram171_run : box18909_6_gram170_left.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram170_left :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram170_left

private def box18909_6_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram170_left 0 0 1 9 (110106675752732) false).map Grid.toRows)
private def box18909_6_gram171_left : Option (Grid 12) := box18909_6_gram171_leftRows.map Grid.ofRows
private theorem box18909_6_gram171_left_eq : splitChild? row18909Orientation.signs box18909_6_gram170_left 0 0 1 9 (110106675752732) false = box18909_6_gram171_left := by decide +kernel

private def box18909_6_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram170_left 0 0 1 9 (110106675752732) true).map Grid.toRows)
private def box18909_6_gram171_right : Option (Grid 12) := box18909_6_gram171_rightRows.map Grid.ofRows
private theorem box18909_6_gram171_right_eq : splitChild? row18909Orientation.signs box18909_6_gram170_left 0 0 1 9 (110106675752732) true = box18909_6_gram171_right := by decide +kernel

private def box18909_6_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram171_left.bind (run row18909Orientation.signs 13 0x6593605243515021639021303210619421535491539143919051))).map Grid.toRows)
private def box18909_6_gram172_run0 : Option (Grid 12) := box18909_6_gram172_run0Rows.map Grid.ofRows
private theorem box18909_6_gram172_run0_eq : (box18909_6_gram171_left.bind (run row18909Orientation.signs 13 0x6593605243515021639021303210619421535491539143919051)) = box18909_6_gram172_run0 := by decide +kernel

private theorem box18909_6_gram172_run : box18909_6_gram171_left.bind (run row18909Orientation.signs 13 0x6593605243515021639021303210619421535491539143919051) = box18909_6_gram172_run0 :=
  box18909_6_gram172_run0_eq

private def box18909_6_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram172_run0 0 0 3 9 (-89930292986378) false).map Grid.toRows)
private def box18909_6_gram172_left : Option (Grid 12) := box18909_6_gram172_leftRows.map Grid.ofRows
private theorem box18909_6_gram172_left_eq : splitChild? row18909Orientation.signs box18909_6_gram172_run0 0 0 3 9 (-89930292986378) false = box18909_6_gram172_left := by decide +kernel

private def box18909_6_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram172_run0 0 0 3 9 (-89930292986378) true).map Grid.toRows)
private def box18909_6_gram172_right : Option (Grid 12) := box18909_6_gram172_rightRows.map Grid.ofRows
private theorem box18909_6_gram172_right_eq : splitChild? row18909Orientation.signs box18909_6_gram172_run0 0 0 3 9 (-89930292986378) true = box18909_6_gram172_right := by decide +kernel

private def box18909_6_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram172_left.bind (run row18909Orientation.signs 11 0x50425031429664539253425365326391539143919531))).map Grid.toRows)
private def box18909_6_gram173_run0 : Option (Grid 12) := box18909_6_gram173_run0Rows.map Grid.ofRows
private theorem box18909_6_gram173_run0_eq : (box18909_6_gram172_left.bind (run row18909Orientation.signs 11 0x50425031429664539253425365326391539143919531)) = box18909_6_gram173_run0 := by decide +kernel

private theorem box18909_6_gram173_run : box18909_6_gram172_left.bind (run row18909Orientation.signs 11 0x50425031429664539253425365326391539143919531) = box18909_6_gram173_run0 :=
  box18909_6_gram173_run0_eq

def box18909_6_gram173 : Tree 12 := .close 11 0x50425031429664539253425365326391539143919531
private theorem box18909_6_gram173_checked : box18909_6_gram173.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram172_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram173_run (by decide +kernel)

private def box18909_6_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram172_right.bind (run row18909Orientation.signs 23 0x96516521213032102196619561946453925361526532639163906194645360526532503132106593215353916390))).map Grid.toRows)
private def box18909_6_gram174_run0 : Option (Grid 12) := box18909_6_gram174_run0Rows.map Grid.ofRows
private theorem box18909_6_gram174_run0_eq : (box18909_6_gram172_right.bind (run row18909Orientation.signs 23 0x96516521213032102196619561946453925361526532639163906194645360526532503132106593215353916390)) = box18909_6_gram174_run0 := by decide +kernel

private theorem box18909_6_gram174_run : box18909_6_gram172_right.bind (run row18909Orientation.signs 23 0x96516521213032102196619561946453925361526532639163906194645360526532503132106593215353916390) = box18909_6_gram174_run0 :=
  box18909_6_gram174_run0_eq

def box18909_6_gram174 : Tree 12 := .close 23 0x96516521213032102196619561946453925361526532639163906194645360526532503132106593215353916390
private theorem box18909_6_gram174_checked : box18909_6_gram174.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram172_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram174_run (by decide +kernel)

def box18909_6_gram172 : Tree 12 := .split 13 0x6593605243515021639021303210619421535491539143919051 3 9 (-89930292986378) box18909_6_gram173 box18909_6_gram174
private theorem box18909_6_gram172_checked : box18909_6_gram172.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram171_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram172_run box18909_6_gram172_left_eq box18909_6_gram172_right_eq box18909_6_gram173_checked box18909_6_gram174_checked

private def box18909_6_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram171_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_6_gram175_run0 : Option (Grid 12) := box18909_6_gram175_run0Rows.map Grid.ofRows
private theorem box18909_6_gram175_run0_eq : (box18909_6_gram171_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_6_gram175_run0 := by decide +kernel

private theorem box18909_6_gram175_run : box18909_6_gram171_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_6_gram175_run0 :=
  box18909_6_gram175_run0_eq

def box18909_6_gram175 : Tree 12 := .close 1 0x9531
private theorem box18909_6_gram175_checked : box18909_6_gram175.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram171_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram175_run (by decide +kernel)

def box18909_6_gram171 : Tree 12 := .split 0 0x0 1 9 (110106675752732) box18909_6_gram172 box18909_6_gram175
private theorem box18909_6_gram171_checked : box18909_6_gram171.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram170_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram171_run box18909_6_gram171_left_eq box18909_6_gram171_right_eq box18909_6_gram172_checked box18909_6_gram175_checked

private theorem box18909_6_gram176_run : box18909_6_gram170_right.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram170_right :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram170_right

private def box18909_6_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram170_right 0 0 1 9 (110619794915045) false).map Grid.toRows)
private def box18909_6_gram176_left : Option (Grid 12) := box18909_6_gram176_leftRows.map Grid.ofRows
private theorem box18909_6_gram176_left_eq : splitChild? row18909Orientation.signs box18909_6_gram170_right 0 0 1 9 (110619794915045) false = box18909_6_gram176_left := by decide +kernel

private def box18909_6_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram170_right 0 0 1 9 (110619794915045) true).map Grid.toRows)
private def box18909_6_gram176_right : Option (Grid 12) := box18909_6_gram176_rightRows.map Grid.ofRows
private theorem box18909_6_gram176_right_eq : splitChild? row18909Orientation.signs box18909_6_gram170_right 0 0 1 9 (110619794915045) true = box18909_6_gram176_right := by decide +kernel

private def box18909_6_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram176_left.bind (run row18909Orientation.signs 5 0x43517541549143919051))).map Grid.toRows)
private def box18909_6_gram177_run0 : Option (Grid 12) := box18909_6_gram177_run0Rows.map Grid.ofRows
private theorem box18909_6_gram177_run0_eq : (box18909_6_gram176_left.bind (run row18909Orientation.signs 5 0x43517541549143919051)) = box18909_6_gram177_run0 := by decide +kernel

private theorem box18909_6_gram177_run : box18909_6_gram176_left.bind (run row18909Orientation.signs 5 0x43517541549143919051) = box18909_6_gram177_run0 :=
  box18909_6_gram177_run0_eq

private def box18909_6_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram177_run0 0 0 3 9 (-89930292986378) false).map Grid.toRows)
private def box18909_6_gram177_left : Option (Grid 12) := box18909_6_gram177_leftRows.map Grid.ofRows
private theorem box18909_6_gram177_left_eq : splitChild? row18909Orientation.signs box18909_6_gram177_run0 0 0 3 9 (-89930292986378) false = box18909_6_gram177_left := by decide +kernel

private def box18909_6_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram177_run0 0 0 3 9 (-89930292986378) true).map Grid.toRows)
private def box18909_6_gram177_right : Option (Grid 12) := box18909_6_gram177_rightRows.map Grid.ofRows
private theorem box18909_6_gram177_right_eq : splitChild? row18909Orientation.signs box18909_6_gram177_run0 0 0 3 9 (-89930292986378) true = box18909_6_gram177_right := by decide +kernel

private def box18909_6_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram177_left.bind (run row18909Orientation.signs 17 0x619464532153639161946453653263906052503153417230a3976397709343919031))).map Grid.toRows)
private def box18909_6_gram178_run0 : Option (Grid 12) := box18909_6_gram178_run0Rows.map Grid.ofRows
private theorem box18909_6_gram178_run0_eq : (box18909_6_gram177_left.bind (run row18909Orientation.signs 17 0x619464532153639161946453653263906052503153417230a3976397709343919031)) = box18909_6_gram178_run0 := by decide +kernel

private theorem box18909_6_gram178_run : box18909_6_gram177_left.bind (run row18909Orientation.signs 17 0x619464532153639161946453653263906052503153417230a3976397709343919031) = box18909_6_gram178_run0 :=
  box18909_6_gram178_run0_eq

private def box18909_6_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram178_run0 0 0 5 9 (111333961225150) false).map Grid.toRows)
private def box18909_6_gram178_left : Option (Grid 12) := box18909_6_gram178_leftRows.map Grid.ofRows
private theorem box18909_6_gram178_left_eq : splitChild? row18909Orientation.signs box18909_6_gram178_run0 0 0 5 9 (111333961225150) false = box18909_6_gram178_left := by decide +kernel

private def box18909_6_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram178_run0 0 0 5 9 (111333961225150) true).map Grid.toRows)
private def box18909_6_gram178_right : Option (Grid 12) := box18909_6_gram178_rightRows.map Grid.ofRows
private theorem box18909_6_gram178_right_eq : splitChild? row18909Orientation.signs box18909_6_gram178_run0 0 0 5 9 (111333961225150) true = box18909_6_gram178_right := by decide +kernel

private def box18909_6_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram178_left.bind (run row18909Orientation.signs 30 0x915353626591639132102196639561956194645392536152653263914351534163902130321061946093645321536532549163915391905121303210))).map Grid.toRows)
private def box18909_6_gram179_run0 : Option (Grid 12) := box18909_6_gram179_run0Rows.map Grid.ofRows
private theorem box18909_6_gram179_run0_eq : (box18909_6_gram178_left.bind (run row18909Orientation.signs 30 0x915353626591639132102196639561956194645392536152653263914351534163902130321061946093645321536532549163915391905121303210)) = box18909_6_gram179_run0 := by decide +kernel

private theorem box18909_6_gram179_run : box18909_6_gram178_left.bind (run row18909Orientation.signs 30 0x915353626591639132102196639561956194645392536152653263914351534163902130321061946093645321536532549163915391905121303210) = box18909_6_gram179_run0 :=
  box18909_6_gram179_run0_eq

def box18909_6_gram179 : Tree 12 := .close 30 0x915353626591639132102196639561956194645392536152653263914351534163902130321061946093645321536532549163915391905121303210
private theorem box18909_6_gram179_checked : box18909_6_gram179.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram178_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram179_run (by decide +kernel)

private def box18909_6_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram178_right.bind (run row18909Orientation.signs 32 0xa6212130a610a2103210219692a5a1956194a973645392536152a05260526532a691a271a031503163902130a3103210539772a5a1957293a97392532153a3526152a052605275a1a271a0315031539772a5a195a975a2937293925375a1a97121303210a097a395a195a9757593))).map Grid.toRows)
private def box18909_6_gram180_run0 : Option (Grid 12) := box18909_6_gram180_run0Rows.map Grid.ofRows
private theorem box18909_6_gram180_run0_eq : (box18909_6_gram178_right.bind (run row18909Orientation.signs 32 0xa6212130a610a2103210219692a5a1956194a973645392536152a05260526532a691a271a031503163902130a3103210539772a5a1957293a97392532153a3526152a052605275a1a271a0315031539772a5a195a975a2937293925375a1a97121303210a097a395a195a9757593)) = box18909_6_gram180_run0 := by decide +kernel

private def box18909_6_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram180_run0.bind (run row18909Orientation.signs 23 0xa6212130a610a2103210219692a5a1956194a973645392536152a05260526532a691a271a031503163902130a310))).map Grid.toRows)
private def box18909_6_gram180_run32 : Option (Grid 12) := box18909_6_gram180_run32Rows.map Grid.ofRows
private theorem box18909_6_gram180_run32_eq : (box18909_6_gram180_run0.bind (run row18909Orientation.signs 23 0xa6212130a610a2103210219692a5a1956194a973645392536152a05260526532a691a271a031503163902130a310)) = box18909_6_gram180_run32 := by decide +kernel

private theorem box18909_6_gram180_run : box18909_6_gram178_right.bind (run row18909Orientation.signs 55 0xa6212130a610a2103210219692a5a1956194a973645392536152a05260526532a691a271a031503163902130a3103210539772a5a1957293a97392532153a3526152a052605275a1a271a0315031539772a5a195a975a2937293925375a1a97121303210a097a395a195a9757593) = box18909_6_gram180_run32 :=
  run_from_eq row18909Orientation.signs 32 23 0xa6212130a610a2103210219692a5a1956194a973645392536152a05260526532a691a271a031503163902130a3103210539772a5a1957293a97392532153a3526152a052605275a1a271a0315031539772a5a195a975a2937293925375a1a97121303210a097a395a195a9757593 box18909_6_gram180_run0_eq (box18909_6_gram180_run32_eq)

def box18909_6_gram180 : Tree 12 := .close 55 0xa6212130a610a2103210219692a5a1956194a973645392536152a05260526532a691a271a031503163902130a3103210539772a5a1957293a97392532153a3526152a052605275a1a271a0315031539772a5a195a975a2937293925375a1a97121303210a097a395a195a9757593
private theorem box18909_6_gram180_checked : box18909_6_gram180.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram178_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram180_run (by decide +kernel)

def box18909_6_gram178 : Tree 12 := .split 17 0x619464532153639161946453653263906052503153417230a3976397709343919031 5 9 (111333961225150) box18909_6_gram179 box18909_6_gram180
private theorem box18909_6_gram178_checked : box18909_6_gram178.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram177_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram178_run box18909_6_gram178_left_eq box18909_6_gram178_right_eq box18909_6_gram179_checked box18909_6_gram180_checked

private def box18909_6_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram177_right.bind (run row18909Orientation.signs 1 0x6593))).map Grid.toRows)
private def box18909_6_gram181_run0 : Option (Grid 12) := box18909_6_gram181_run0Rows.map Grid.ofRows
private theorem box18909_6_gram181_run0_eq : (box18909_6_gram177_right.bind (run row18909Orientation.signs 1 0x6593)) = box18909_6_gram181_run0 := by decide +kernel

private theorem box18909_6_gram181_run : box18909_6_gram177_right.bind (run row18909Orientation.signs 1 0x6593) = box18909_6_gram181_run0 :=
  box18909_6_gram181_run0_eq

private def box18909_6_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram181_run0 0 0 5 9 (111333961225150) false).map Grid.toRows)
private def box18909_6_gram181_left : Option (Grid 12) := box18909_6_gram181_leftRows.map Grid.ofRows
private theorem box18909_6_gram181_left_eq : splitChild? row18909Orientation.signs box18909_6_gram181_run0 0 0 5 9 (111333961225150) false = box18909_6_gram181_left := by decide +kernel

private def box18909_6_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram181_run0 0 0 5 9 (111333961225150) true).map Grid.toRows)
private def box18909_6_gram181_right : Option (Grid 12) := box18909_6_gram181_rightRows.map Grid.ofRows
private theorem box18909_6_gram181_right_eq : splitChild? row18909Orientation.signs box18909_6_gram181_run0 0 0 5 9 (111333961225150) true = box18909_6_gram181_right := by decide +kernel

private def box18909_6_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram181_left.bind (run row18909Orientation.signs 32 0x31202196619591656194653263919261645121303210219663956195619464536152653263916194645365326391619464536532435163906395925354919051))).map Grid.toRows)
private def box18909_6_gram182_run0 : Option (Grid 12) := box18909_6_gram182_run0Rows.map Grid.ofRows
private theorem box18909_6_gram182_run0_eq : (box18909_6_gram181_left.bind (run row18909Orientation.signs 32 0x31202196619591656194653263919261645121303210219663956195619464536152653263916194645365326391619464536532435163906395925354919051)) = box18909_6_gram182_run0 := by decide +kernel

private theorem box18909_6_gram182_run : box18909_6_gram181_left.bind (run row18909Orientation.signs 32 0x31202196619591656194653263919261645121303210219663956195619464536152653263916194645365326391619464536532435163906395925354919051) = box18909_6_gram182_run0 :=
  box18909_6_gram182_run0_eq

def box18909_6_gram182 : Tree 12 := .close 32 0x31202196619591656194653263919261645121303210219663956195619464536152653263916194645365326391619464536532435163906395925354919051
private theorem box18909_6_gram182_checked : box18909_6_gram182.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram181_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram182_run (by decide +kernel)

private def box18909_6_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram181_right.bind (run row18909Orientation.signs 32 0x53972153605275a12130321053976395a195a975215375a190515021213032105397a195a9757593215375a1213032105397a195a9757593215375a1213032105397a195a9757593215375a1213032105397a195a9757593215375a15397a195a97575a1a195a97575a1a195a97575a1a195a9757593))).map Grid.toRows)
private def box18909_6_gram183_run0 : Option (Grid 12) := box18909_6_gram183_run0Rows.map Grid.ofRows
private theorem box18909_6_gram183_run0_eq : (box18909_6_gram181_right.bind (run row18909Orientation.signs 32 0x53972153605275a12130321053976395a195a975215375a190515021213032105397a195a9757593215375a1213032105397a195a9757593215375a1213032105397a195a9757593215375a1213032105397a195a9757593215375a15397a195a97575a1a195a97575a1a195a97575a1a195a9757593)) = box18909_6_gram183_run0 := by decide +kernel

private def box18909_6_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram183_run0.bind (run row18909Orientation.signs 27 0x53972153605275a12130321053976395a195a975215375a190515021213032105397a195a9757593215375a1213032105397a195a975))).map Grid.toRows)
private def box18909_6_gram183_run32 : Option (Grid 12) := box18909_6_gram183_run32Rows.map Grid.ofRows
private theorem box18909_6_gram183_run32_eq : (box18909_6_gram183_run0.bind (run row18909Orientation.signs 27 0x53972153605275a12130321053976395a195a975215375a190515021213032105397a195a9757593215375a1213032105397a195a975)) = box18909_6_gram183_run32 := by decide +kernel

private theorem box18909_6_gram183_run : box18909_6_gram181_right.bind (run row18909Orientation.signs 59 0x53972153605275a12130321053976395a195a975215375a190515021213032105397a195a9757593215375a1213032105397a195a9757593215375a1213032105397a195a9757593215375a1213032105397a195a9757593215375a15397a195a97575a1a195a97575a1a195a97575a1a195a9757593) = box18909_6_gram183_run32 :=
  run_from_eq row18909Orientation.signs 32 27 0x53972153605275a12130321053976395a195a975215375a190515021213032105397a195a9757593215375a1213032105397a195a9757593215375a1213032105397a195a9757593215375a1213032105397a195a9757593215375a15397a195a97575a1a195a97575a1a195a97575a1a195a9757593 box18909_6_gram183_run0_eq (box18909_6_gram183_run32_eq)

private def box18909_6_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram183_run32 0 0 1 9 (96192093454421) false).map Grid.toRows)
private def box18909_6_gram183_left : Option (Grid 12) := box18909_6_gram183_leftRows.map Grid.ofRows
private theorem box18909_6_gram183_left_eq : splitChild? row18909Orientation.signs box18909_6_gram183_run32 0 0 1 9 (96192093454421) false = box18909_6_gram183_left := by decide +kernel

private def box18909_6_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram183_run32 0 0 1 9 (96192093454421) true).map Grid.toRows)
private def box18909_6_gram183_right : Option (Grid 12) := box18909_6_gram183_rightRows.map Grid.ofRows
private theorem box18909_6_gram183_right_eq : splitChild? row18909Orientation.signs box18909_6_gram183_run32 0 0 1 9 (96192093454421) true = box18909_6_gram183_right := by decide +kernel

private def box18909_6_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram183_left.bind (run row18909Orientation.signs 32 0x916261526532924142316390213032104296219692a561946152653264a1a691a4916391a971a951a451a251a1956194719364536152653254914391a97190316390))).map Grid.toRows)
private def box18909_6_gram184_run0 : Option (Grid 12) := box18909_6_gram184_run0Rows.map Grid.ofRows
private theorem box18909_6_gram184_run0_eq : (box18909_6_gram183_left.bind (run row18909Orientation.signs 32 0x916261526532924142316390213032104296219692a561946152653264a1a691a4916391a971a951a451a251a1956194719364536152653254914391a97190316390)) = box18909_6_gram184_run0 := by decide +kernel

private def box18909_6_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram184_run0.bind (run row18909Orientation.signs 1 0x9162))).map Grid.toRows)
private def box18909_6_gram184_run32 : Option (Grid 12) := box18909_6_gram184_run32Rows.map Grid.ofRows
private theorem box18909_6_gram184_run32_eq : (box18909_6_gram184_run0.bind (run row18909Orientation.signs 1 0x9162)) = box18909_6_gram184_run32 := by decide +kernel

private theorem box18909_6_gram184_run : box18909_6_gram183_left.bind (run row18909Orientation.signs 33 0x916261526532924142316390213032104296219692a561946152653264a1a691a4916391a971a951a451a251a1956194719364536152653254914391a97190316390) = box18909_6_gram184_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x916261526532924142316390213032104296219692a561946152653264a1a691a4916391a971a951a451a251a1956194719364536152653254914391a97190316390 box18909_6_gram184_run0_eq (box18909_6_gram184_run32_eq)

def box18909_6_gram184 : Tree 12 := .close 33 0x916261526532924142316390213032104296219692a561946152653264a1a691a4916391a971a951a451a251a1956194719364536152653254914391a97190316390
private theorem box18909_6_gram184_checked : box18909_6_gram184.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram183_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram184_run (by decide +kernel)

private def box18909_6_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram183_right.bind (run row18909Orientation.signs 32 0x43104096609390535362506260526591649163916051503140316390321061946094609364532153615260526532639143515341403150216390213032106194645321536052653254914391905190315021639021303210))).map Grid.toRows)
private def box18909_6_gram185_run0 : Option (Grid 12) := box18909_6_gram185_run0Rows.map Grid.ofRows
private theorem box18909_6_gram185_run0_eq : (box18909_6_gram183_right.bind (run row18909Orientation.signs 32 0x43104096609390535362506260526591649163916051503140316390321061946094609364532153615260526532639143515341403150216390213032106194645321536052653254914391905190315021639021303210)) = box18909_6_gram185_run0 := by decide +kernel

private def box18909_6_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram185_run0.bind (run row18909Orientation.signs 12 0x431040966093905353625062605265916491639160515031))).map Grid.toRows)
private def box18909_6_gram185_run32 : Option (Grid 12) := box18909_6_gram185_run32Rows.map Grid.ofRows
private theorem box18909_6_gram185_run32_eq : (box18909_6_gram185_run0.bind (run row18909Orientation.signs 12 0x431040966093905353625062605265916491639160515031)) = box18909_6_gram185_run32 := by decide +kernel

private theorem box18909_6_gram185_run : box18909_6_gram183_right.bind (run row18909Orientation.signs 44 0x43104096609390535362506260526591649163916051503140316390321061946094609364532153615260526532639143515341403150216390213032106194645321536052653254914391905190315021639021303210) = box18909_6_gram185_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0x43104096609390535362506260526591649163916051503140316390321061946094609364532153615260526532639143515341403150216390213032106194645321536052653254914391905190315021639021303210 box18909_6_gram185_run0_eq (box18909_6_gram185_run32_eq)

def box18909_6_gram185 : Tree 12 := .close 44 0x43104096609390535362506260526591649163916051503140316390321061946094609364532153615260526532639143515341403150216390213032106194645321536052653254914391905190315021639021303210
private theorem box18909_6_gram185_checked : box18909_6_gram185.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram183_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram185_run (by decide +kernel)

def box18909_6_gram183 : Tree 12 := .split 59 0x53972153605275a12130321053976395a195a975215375a190515021213032105397a195a9757593215375a1213032105397a195a9757593215375a1213032105397a195a9757593215375a1213032105397a195a9757593215375a15397a195a97575a1a195a97575a1a195a97575a1a195a9757593 1 9 (96192093454421) box18909_6_gram184 box18909_6_gram185
private theorem box18909_6_gram183_checked : box18909_6_gram183.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram181_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram183_run box18909_6_gram183_left_eq box18909_6_gram183_right_eq box18909_6_gram184_checked box18909_6_gram185_checked

def box18909_6_gram181 : Tree 12 := .split 1 0x6593 5 9 (111333961225150) box18909_6_gram182 box18909_6_gram183
private theorem box18909_6_gram181_checked : box18909_6_gram181.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram177_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram181_run box18909_6_gram181_left_eq box18909_6_gram181_right_eq box18909_6_gram182_checked box18909_6_gram183_checked

def box18909_6_gram177 : Tree 12 := .split 5 0x43517541549143919051 3 9 (-89930292986378) box18909_6_gram178 box18909_6_gram181
private theorem box18909_6_gram177_checked : box18909_6_gram177.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram176_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram177_run box18909_6_gram177_left_eq box18909_6_gram177_right_eq box18909_6_gram178_checked box18909_6_gram181_checked

private def box18909_6_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram176_right.bind (run row18909Orientation.signs 32 0x60526591605150316194917464536152653274916391534163902130321061949174645321536052653274915491639143919051534190315031639021303210619491742153749154919351905153419031659471949174749154914391))).map Grid.toRows)
private def box18909_6_gram186_run0 : Option (Grid 12) := box18909_6_gram186_run0Rows.map Grid.ofRows
private theorem box18909_6_gram186_run0_eq : (box18909_6_gram176_right.bind (run row18909Orientation.signs 32 0x60526591605150316194917464536152653274916391534163902130321061949174645321536052653274915491639143919051534190315031639021303210619491742153749154919351905153419031659471949174749154914391)) = box18909_6_gram186_run0 := by decide +kernel

private def box18909_6_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram186_run0.bind (run row18909Orientation.signs 15 0x605265916051503161949174645361526532749163915341639021303210))).map Grid.toRows)
private def box18909_6_gram186_run32 : Option (Grid 12) := box18909_6_gram186_run32Rows.map Grid.ofRows
private theorem box18909_6_gram186_run32_eq : (box18909_6_gram186_run0.bind (run row18909Orientation.signs 15 0x605265916051503161949174645361526532749163915341639021303210)) = box18909_6_gram186_run32 := by decide +kernel

private theorem box18909_6_gram186_run : box18909_6_gram176_right.bind (run row18909Orientation.signs 47 0x60526591605150316194917464536152653274916391534163902130321061949174645321536052653274915491639143919051534190315031639021303210619491742153749154919351905153419031659471949174749154914391) = box18909_6_gram186_run32 :=
  run_from_eq row18909Orientation.signs 32 15 0x60526591605150316194917464536152653274916391534163902130321061949174645321536052653274915491639143919051534190315031639021303210619491742153749154919351905153419031659471949174749154914391 box18909_6_gram186_run0_eq (box18909_6_gram186_run32_eq)

def box18909_6_gram186 : Tree 12 := .close 47 0x60526591605150316194917464536152653274916391534163902130321061949174645321536052653274915491639143919051534190315031639021303210619491742153749154919351905153419031659471949174749154914391
private theorem box18909_6_gram186_checked : box18909_6_gram186.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram176_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram186_run (by decide +kernel)

def box18909_6_gram176 : Tree 12 := .split 0 0x0 1 9 (110619794915045) box18909_6_gram177 box18909_6_gram186
private theorem box18909_6_gram176_checked : box18909_6_gram176.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram170_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram176_run box18909_6_gram176_left_eq box18909_6_gram176_right_eq box18909_6_gram177_checked box18909_6_gram186_checked

def box18909_6_gram170 : Tree 12 := .split 1 0x6397 5 9 (93349245035687) box18909_6_gram171 box18909_6_gram176
theorem box18909_6_gram170_checked : box18909_6_gram170.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram169_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram170_run box18909_6_gram170_left_eq box18909_6_gram170_right_eq box18909_6_gram171_checked box18909_6_gram176_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
