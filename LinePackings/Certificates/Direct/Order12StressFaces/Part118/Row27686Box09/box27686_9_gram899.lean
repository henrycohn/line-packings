module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram871_right.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_9_gram899_run0 : Option (Grid 12) := box27686_9_gram899_run0Rows.map Grid.ofRows
private theorem box27686_9_gram899_run0_eq : (box27686_9_gram871_right.bind (run row27686Orientation.signs 1 0x7531)) = box27686_9_gram899_run0 := by decide +kernel

private theorem box27686_9_gram899_run : box27686_9_gram871_right.bind (run row27686Orientation.signs 1 0x7531) = box27686_9_gram899_run0 :=
  box27686_9_gram899_run0_eq

private def box27686_9_gram899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram899_run0 0 0 1 7 (-88640651402745) false).map Grid.toRows)
private def box27686_9_gram899_left : Option (Grid 12) := box27686_9_gram899_leftRows.map Grid.ofRows
private theorem box27686_9_gram899_left_eq : splitChild? row27686Orientation.signs box27686_9_gram899_run0 0 0 1 7 (-88640651402745) false = box27686_9_gram899_left := by decide +kernel

private def box27686_9_gram899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram899_run0 0 0 1 7 (-88640651402745) true).map Grid.toRows)
private def box27686_9_gram899_right : Option (Grid 12) := box27686_9_gram899_rightRows.map Grid.ofRows
private theorem box27686_9_gram899_right_eq : splitChild? row27686Orientation.signs box27686_9_gram899_run0 0 0 1 7 (-88640651402745) true = box27686_9_gram899_right := by decide +kernel

private def box27686_9_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram899_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_9_gram900_run0 : Option (Grid 12) := box27686_9_gram900_run0Rows.map Grid.ofRows
private theorem box27686_9_gram900_run0_eq : (box27686_9_gram899_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_9_gram900_run0 := by decide +kernel

private theorem box27686_9_gram900_run : box27686_9_gram899_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_9_gram900_run0 :=
  box27686_9_gram900_run0_eq

def box27686_9_gram900 : Tree 12 := .close 2 0x71a57531
private theorem box27686_9_gram900_checked : box27686_9_gram900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram899_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram900_run (by decide +kernel)

private def box27686_9_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram899_right.bind (run row27686Orientation.signs 4 0x8073437187317031))).map Grid.toRows)
private def box27686_9_gram901_run0 : Option (Grid 12) := box27686_9_gram901_run0Rows.map Grid.ofRows
private theorem box27686_9_gram901_run0_eq : (box27686_9_gram899_right.bind (run row27686Orientation.signs 4 0x8073437187317031)) = box27686_9_gram901_run0 := by decide +kernel

private theorem box27686_9_gram901_run : box27686_9_gram899_right.bind (run row27686Orientation.signs 4 0x8073437187317031) = box27686_9_gram901_run0 :=
  box27686_9_gram901_run0_eq

private def box27686_9_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram901_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram901_left : Option (Grid 12) := box27686_9_gram901_leftRows.map Grid.ofRows
private theorem box27686_9_gram901_left_eq : splitChild? row27686Orientation.signs box27686_9_gram901_run0 0 0 1 10 (135438415910916) false = box27686_9_gram901_left := by decide +kernel

private def box27686_9_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram901_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram901_right : Option (Grid 12) := box27686_9_gram901_rightRows.map Grid.ofRows
private theorem box27686_9_gram901_right_eq : splitChild? row27686Orientation.signs box27686_9_gram901_run0 0 0 1 10 (135438415910916) true = box27686_9_gram901_right := by decide +kernel

private def box27686_9_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram901_left.bind (run row27686Orientation.signs 11 0x8493a0514031984084935073435184a775a154a1a471))).map Grid.toRows)
private def box27686_9_gram902_run0 : Option (Grid 12) := box27686_9_gram902_run0Rows.map Grid.ofRows
private theorem box27686_9_gram902_run0_eq : (box27686_9_gram901_left.bind (run row27686Orientation.signs 11 0x8493a0514031984084935073435184a775a154a1a471)) = box27686_9_gram902_run0 := by decide +kernel

private theorem box27686_9_gram902_run : box27686_9_gram901_left.bind (run row27686Orientation.signs 11 0x8493a0514031984084935073435184a775a154a1a471) = box27686_9_gram902_run0 :=
  box27686_9_gram902_run0_eq

private def box27686_9_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram902_run0 0 0 3 7 (97315743676151) false).map Grid.toRows)
private def box27686_9_gram902_left : Option (Grid 12) := box27686_9_gram902_leftRows.map Grid.ofRows
private theorem box27686_9_gram902_left_eq : splitChild? row27686Orientation.signs box27686_9_gram902_run0 0 0 3 7 (97315743676151) false = box27686_9_gram902_left := by decide +kernel

private def box27686_9_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram902_run0 0 0 3 7 (97315743676151) true).map Grid.toRows)
private def box27686_9_gram902_right : Option (Grid 12) := box27686_9_gram902_rightRows.map Grid.ofRows
private theorem box27686_9_gram902_right_eq : splitChild? row27686Orientation.signs box27686_9_gram902_run0 0 0 3 7 (97315743676151) true = box27686_9_gram902_right := by decide +kernel

private def box27686_9_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram902_left.bind (run row27686Orientation.signs 6 0x984084a0a0738073a3717031))).map Grid.toRows)
private def box27686_9_gram903_run0 : Option (Grid 12) := box27686_9_gram903_run0Rows.map Grid.ofRows
private theorem box27686_9_gram903_run0_eq : (box27686_9_gram902_left.bind (run row27686Orientation.signs 6 0x984084a0a0738073a3717031)) = box27686_9_gram903_run0 := by decide +kernel

private theorem box27686_9_gram903_run : box27686_9_gram902_left.bind (run row27686Orientation.signs 6 0x984084a0a0738073a3717031) = box27686_9_gram903_run0 :=
  box27686_9_gram903_run0_eq

private def box27686_9_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram903_run0 0 0 1 7 (-76941210275702) false).map Grid.toRows)
private def box27686_9_gram903_left : Option (Grid 12) := box27686_9_gram903_leftRows.map Grid.ofRows
private theorem box27686_9_gram903_left_eq : splitChild? row27686Orientation.signs box27686_9_gram903_run0 0 0 1 7 (-76941210275702) false = box27686_9_gram903_left := by decide +kernel

private def box27686_9_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram903_run0 0 0 1 7 (-76941210275702) true).map Grid.toRows)
private def box27686_9_gram903_right : Option (Grid 12) := box27686_9_gram903_rightRows.map Grid.ofRows
private theorem box27686_9_gram903_right_eq : splitChild? row27686Orientation.signs box27686_9_gram903_run0 0 0 1 7 (-76941210275702) true = box27686_9_gram903_right := by decide +kernel

private def box27686_9_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram903_left.bind (run row27686Orientation.signs 16 0x708387a187a071a5a17580a484938193a073914375a1a471a371437175317031))).map Grid.toRows)
private def box27686_9_gram904_run0 : Option (Grid 12) := box27686_9_gram904_run0Rows.map Grid.ofRows
private theorem box27686_9_gram904_run0_eq : (box27686_9_gram903_left.bind (run row27686Orientation.signs 16 0x708387a187a071a5a17580a484938193a073914375a1a471a371437175317031)) = box27686_9_gram904_run0 := by decide +kernel

private theorem box27686_9_gram904_run : box27686_9_gram903_left.bind (run row27686Orientation.signs 16 0x708387a187a071a5a17580a484938193a073914375a1a471a371437175317031) = box27686_9_gram904_run0 :=
  box27686_9_gram904_run0_eq

def box27686_9_gram904 : Tree 12 := .close 16 0x708387a187a071a5a17580a484938193a073914375a1a471a371437175317031
private theorem box27686_9_gram904_checked : box27686_9_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram903_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram904_run (by decide +kernel)

private def box27686_9_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram903_right.bind (run row27686Orientation.signs 26 0xa09490844081903184a0a4908490a980a9409810a08491749783807387a1403184a087a384938193a0739143a471a37143717031))).map Grid.toRows)
private def box27686_9_gram905_run0 : Option (Grid 12) := box27686_9_gram905_run0Rows.map Grid.ofRows
private theorem box27686_9_gram905_run0_eq : (box27686_9_gram903_right.bind (run row27686Orientation.signs 26 0xa09490844081903184a0a4908490a980a9409810a08491749783807387a1403184a087a384938193a0739143a471a37143717031)) = box27686_9_gram905_run0 := by decide +kernel

private theorem box27686_9_gram905_run : box27686_9_gram903_right.bind (run row27686Orientation.signs 26 0xa09490844081903184a0a4908490a980a9409810a08491749783807387a1403184a087a384938193a0739143a471a37143717031) = box27686_9_gram905_run0 :=
  box27686_9_gram905_run0_eq

def box27686_9_gram905 : Tree 12 := .close 26 0xa09490844081903184a0a4908490a980a9409810a08491749783807387a1403184a087a384938193a0739143a471a37143717031
private theorem box27686_9_gram905_checked : box27686_9_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram903_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram905_run (by decide +kernel)

def box27686_9_gram903 : Tree 12 := .split 6 0x984084a0a0738073a3717031 1 7 (-76941210275702) box27686_9_gram904 box27686_9_gram905
private theorem box27686_9_gram903_checked : box27686_9_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram902_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram903_run box27686_9_gram903_left_eq box27686_9_gram903_right_eq box27686_9_gram904_checked box27686_9_gram905_checked

private def box27686_9_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram902_right.bind (run row27686Orientation.signs 6 0xa751753171a5753171a57531))).map Grid.toRows)
private def box27686_9_gram906_run0 : Option (Grid 12) := box27686_9_gram906_run0Rows.map Grid.ofRows
private theorem box27686_9_gram906_run0_eq : (box27686_9_gram902_right.bind (run row27686Orientation.signs 6 0xa751753171a5753171a57531)) = box27686_9_gram906_run0 := by decide +kernel

private theorem box27686_9_gram906_run : box27686_9_gram902_right.bind (run row27686Orientation.signs 6 0xa751753171a5753171a57531) = box27686_9_gram906_run0 :=
  box27686_9_gram906_run0_eq

def box27686_9_gram906 : Tree 12 := .close 6 0xa751753171a5753171a57531
private theorem box27686_9_gram906_checked : box27686_9_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram902_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram906_run (by decide +kernel)

def box27686_9_gram902 : Tree 12 := .split 11 0x8493a0514031984084935073435184a775a154a1a471 3 7 (97315743676151) box27686_9_gram903 box27686_9_gram906
private theorem box27686_9_gram902_checked : box27686_9_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram901_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram902_run box27686_9_gram902_left_eq box27686_9_gram902_right_eq box27686_9_gram903_checked box27686_9_gram906_checked

private def box27686_9_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram901_right.bind (run row27686Orientation.signs 2 0x507375a1))).map Grid.toRows)
private def box27686_9_gram907_run0 : Option (Grid 12) := box27686_9_gram907_run0Rows.map Grid.ofRows
private theorem box27686_9_gram907_run0_eq : (box27686_9_gram901_right.bind (run row27686Orientation.signs 2 0x507375a1)) = box27686_9_gram907_run0 := by decide +kernel

private theorem box27686_9_gram907_run : box27686_9_gram901_right.bind (run row27686Orientation.signs 2 0x507375a1) = box27686_9_gram907_run0 :=
  box27686_9_gram907_run0_eq

private def box27686_9_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram907_run0 0 0 3 7 (97315743676151) false).map Grid.toRows)
private def box27686_9_gram907_left : Option (Grid 12) := box27686_9_gram907_leftRows.map Grid.ofRows
private theorem box27686_9_gram907_left_eq : splitChild? row27686Orientation.signs box27686_9_gram907_run0 0 0 3 7 (97315743676151) false = box27686_9_gram907_left := by decide +kernel

private def box27686_9_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram907_run0 0 0 3 7 (97315743676151) true).map Grid.toRows)
private def box27686_9_gram907_right : Option (Grid 12) := box27686_9_gram907_rightRows.map Grid.ofRows
private theorem box27686_9_gram907_right_eq : splitChild? row27686Orientation.signs box27686_9_gram907_run0 0 0 3 7 (97315743676151) true = box27686_9_gram907_right := by decide +kernel

private theorem box27686_9_gram908_run : box27686_9_gram907_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram907_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram907_left

private def box27686_9_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram907_left 0 0 1 7 (-76941210275702) false).map Grid.toRows)
private def box27686_9_gram908_left : Option (Grid 12) := box27686_9_gram908_leftRows.map Grid.ofRows
private theorem box27686_9_gram908_left_eq : splitChild? row27686Orientation.signs box27686_9_gram907_left 0 0 1 7 (-76941210275702) false = box27686_9_gram908_left := by decide +kernel

private def box27686_9_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram907_left 0 0 1 7 (-76941210275702) true).map Grid.toRows)
private def box27686_9_gram908_right : Option (Grid 12) := box27686_9_gram908_rightRows.map Grid.ofRows
private theorem box27686_9_gram908_right_eq : splitChild? row27686Orientation.signs box27686_9_gram907_left 0 0 1 7 (-76941210275702) true = box27686_9_gram908_right := by decide +kernel

private def box27686_9_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram908_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_9_gram909_run0 : Option (Grid 12) := box27686_9_gram909_run0Rows.map Grid.ofRows
private theorem box27686_9_gram909_run0_eq : (box27686_9_gram908_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_9_gram909_run0 := by decide +kernel

private theorem box27686_9_gram909_run : box27686_9_gram908_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_9_gram909_run0 :=
  box27686_9_gram909_run0_eq

def box27686_9_gram909 : Tree 12 := .close 2 0xa7517531
private theorem box27686_9_gram909_checked : box27686_9_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram908_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram909_run (by decide +kernel)

private def box27686_9_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram908_right.bind (run row27686Orientation.signs 32 0x98b696759783954375a1957154718621762182a09840974082a761a59783a2738073765387414031a62184a0213043a732a7a17587a384938193a2738073914390436372615275a1a451a351a0515431403132709840213084a743a7a375a17587a380a35273a0737653637275a1a4715371a451a05170515431327043a732a7a375a17575a1a471a371537170517031))).map Grid.toRows)
private def box27686_9_gram910_run0 : Option (Grid 12) := box27686_9_gram910_run0Rows.map Grid.ofRows
private theorem box27686_9_gram910_run0_eq : (box27686_9_gram908_right.bind (run row27686Orientation.signs 32 0x98b696759783954375a1957154718621762182a09840974082a761a59783a2738073765387414031a62184a0213043a732a7a17587a384938193a2738073914390436372615275a1a451a351a0515431403132709840213084a743a7a375a17587a380a35273a0737653637275a1a4715371a451a05170515431327043a732a7a375a17575a1a471a371537170517031)) = box27686_9_gram910_run0 := by decide +kernel

private def box27686_9_gram910_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram910_run0.bind (run row27686Orientation.signs 32 0x98b696759783954375a1957154718621762182a09840974082a761a59783a2738073765387414031a62184a0213043a732a7a17587a384938193a2738073914390436372615275a1a451a351a0515431))).map Grid.toRows)
private def box27686_9_gram910_run32 : Option (Grid 12) := box27686_9_gram910_run32Rows.map Grid.ofRows
private theorem box27686_9_gram910_run32_eq : (box27686_9_gram910_run0.bind (run row27686Orientation.signs 32 0x98b696759783954375a1957154718621762182a09840974082a761a59783a2738073765387414031a62184a0213043a732a7a17587a384938193a2738073914390436372615275a1a451a351a0515431)) = box27686_9_gram910_run32 := by decide +kernel

private def box27686_9_gram910_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram910_run32.bind (run row27686Orientation.signs 8 0x98b696759783954375a1957154718621))).map Grid.toRows)
private def box27686_9_gram910_run64 : Option (Grid 12) := box27686_9_gram910_run64Rows.map Grid.ofRows
private theorem box27686_9_gram910_run64_eq : (box27686_9_gram910_run32.bind (run row27686Orientation.signs 8 0x98b696759783954375a1957154718621)) = box27686_9_gram910_run64 := by decide +kernel

private theorem box27686_9_gram910_run : box27686_9_gram908_right.bind (run row27686Orientation.signs 72 0x98b696759783954375a1957154718621762182a09840974082a761a59783a2738073765387414031a62184a0213043a732a7a17587a384938193a2738073914390436372615275a1a451a351a0515431403132709840213084a743a7a375a17587a380a35273a0737653637275a1a4715371a451a05170515431327043a732a7a375a17575a1a471a371537170517031) = box27686_9_gram910_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x98b696759783954375a1957154718621762182a09840974082a761a59783a2738073765387414031a62184a0213043a732a7a17587a384938193a2738073914390436372615275a1a451a351a0515431403132709840213084a743a7a375a17587a380a35273a0737653637275a1a4715371a451a05170515431327043a732a7a375a17575a1a471a371537170517031 box27686_9_gram910_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x98b696759783954375a1957154718621762182a09840974082a761a59783a2738073765387414031a62184a0213043a732a7a17587a384938193a2738073914390436372615275a1a451a351a0515431 box27686_9_gram910_run32_eq (box27686_9_gram910_run64_eq))

def box27686_9_gram910 : Tree 12 := .close 72 0x98b696759783954375a1957154718621762182a09840974082a761a59783a2738073765387414031a62184a0213043a732a7a17587a384938193a2738073914390436372615275a1a451a351a0515431403132709840213084a743a7a375a17587a380a35273a0737653637275a1a4715371a451a05170515431327043a732a7a375a17575a1a471a371537170517031
private theorem box27686_9_gram910_checked : box27686_9_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram908_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram910_run (by decide +kernel)

def box27686_9_gram908 : Tree 12 := .split 0 0x0 1 7 (-76941210275702) box27686_9_gram909 box27686_9_gram910
private theorem box27686_9_gram908_checked : box27686_9_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram907_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram908_run box27686_9_gram908_left_eq box27686_9_gram908_right_eq box27686_9_gram909_checked box27686_9_gram910_checked

private def box27686_9_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram907_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_9_gram911_run0 : Option (Grid 12) := box27686_9_gram911_run0Rows.map Grid.ofRows
private theorem box27686_9_gram911_run0_eq : (box27686_9_gram907_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_9_gram911_run0 := by decide +kernel

private theorem box27686_9_gram911_run : box27686_9_gram907_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_9_gram911_run0 :=
  box27686_9_gram911_run0_eq

def box27686_9_gram911 : Tree 12 := .close 2 0xa1757531
private theorem box27686_9_gram911_checked : box27686_9_gram911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram907_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram911_run (by decide +kernel)

def box27686_9_gram907 : Tree 12 := .split 2 0x507375a1 3 7 (97315743676151) box27686_9_gram908 box27686_9_gram911
private theorem box27686_9_gram907_checked : box27686_9_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram901_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram907_run box27686_9_gram907_left_eq box27686_9_gram907_right_eq box27686_9_gram908_checked box27686_9_gram911_checked

def box27686_9_gram901 : Tree 12 := .split 4 0x8073437187317031 1 10 (135438415910916) box27686_9_gram902 box27686_9_gram907
private theorem box27686_9_gram901_checked : box27686_9_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram899_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram901_run box27686_9_gram901_left_eq box27686_9_gram901_right_eq box27686_9_gram902_checked box27686_9_gram907_checked

def box27686_9_gram899 : Tree 12 := .split 1 0x7531 1 7 (-88640651402745) box27686_9_gram900 box27686_9_gram901
theorem box27686_9_gram899_checked : box27686_9_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram871_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram899_run box27686_9_gram899_left_eq box27686_9_gram899_right_eq box27686_9_gram900_checked box27686_9_gram901_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
