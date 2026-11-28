module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

/-! # Gram checks for row 30328 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram116_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150))).map Grid.toRows)
private def box30328_13_gram117_run0 : Option (Grid 12) := box30328_13_gram117_run0Rows.map Grid.ofRows
private theorem box30328_13_gram117_run0_eq : (box30328_13_gram116_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150)) = box30328_13_gram117_run0 := by decide +kernel

private theorem box30328_13_gram117_run : box30328_13_gram116_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150) = box30328_13_gram117_run0 :=
  box30328_13_gram117_run0_eq

private def box30328_13_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram117_run0 0 0 0 7 (90268420643304) false).map Grid.toRows)
private def box30328_13_gram117_left : Option (Grid 12) := box30328_13_gram117_leftRows.map Grid.ofRows
private theorem box30328_13_gram117_left_eq : splitChild? row30328Orientation.signs box30328_13_gram117_run0 0 0 0 7 (90268420643304) false = box30328_13_gram117_left := by decide +kernel

private def box30328_13_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram117_run0 0 0 0 7 (90268420643304) true).map Grid.toRows)
private def box30328_13_gram117_right : Option (Grid 12) := box30328_13_gram117_rightRows.map Grid.ofRows
private theorem box30328_13_gram117_right_eq : splitChild? row30328Orientation.signs box30328_13_gram117_run0 0 0 0 7 (90268420643304) true = box30328_13_gram117_right := by decide +kernel

private theorem box30328_13_gram118_run : box30328_13_gram117_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram117_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram117_left

private def box30328_13_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram117_left 0 0 5 7 (-184436386170806) false).map Grid.toRows)
private def box30328_13_gram118_left : Option (Grid 12) := box30328_13_gram118_leftRows.map Grid.ofRows
private theorem box30328_13_gram118_left_eq : splitChild? row30328Orientation.signs box30328_13_gram117_left 0 0 5 7 (-184436386170806) false = box30328_13_gram118_left := by decide +kernel

private def box30328_13_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram117_left 0 0 5 7 (-184436386170806) true).map Grid.toRows)
private def box30328_13_gram118_right : Option (Grid 12) := box30328_13_gram118_rightRows.map Grid.ofRows
private theorem box30328_13_gram118_right_eq : splitChild? row30328Orientation.signs box30328_13_gram117_left 0 0 5 7 (-184436386170806) true = box30328_13_gram118_right := by decide +kernel

private def box30328_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram118_left.bind (run row30328Orientation.signs 32 0x429686ba92a6a853a672a372a0726072b071a6b071b072a0321043b853b7ba70b370317031b7a8b565a2a0726072b071a05171b0b3a072a0ba70a670a37072b571a5b073a172a0726072b052b271a05171b0b3a072a0a370a12071a5b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram119_run0 : Option (Grid 12) := box30328_13_gram119_run0Rows.map Grid.ofRows
private theorem box30328_13_gram119_run0_eq : (box30328_13_gram118_left.bind (run row30328Orientation.signs 32 0x429686ba92a6a853a672a372a0726072b071a6b071b072a0321043b853b7ba70b370317031b7a8b565a2a0726072b071a05171b0b3a072a0ba70a670a37072b571a5b073a172a0726072b052b271a05171b0b3a072a0a370a12071a5b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75)) = box30328_13_gram119_run0 := by decide +kernel

private def box30328_13_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram119_run0.bind (run row30328Orientation.signs 24 0x429686ba92a6a853a672a372a0726072b071a6b071b072a0321043b853b7ba70b370317031b7a8b565a2a0726072b071))).map Grid.toRows)
private def box30328_13_gram119_run32 : Option (Grid 12) := box30328_13_gram119_run32Rows.map Grid.ofRows
private theorem box30328_13_gram119_run32_eq : (box30328_13_gram119_run0.bind (run row30328Orientation.signs 24 0x429686ba92a6a853a672a372a0726072b071a6b071b072a0321043b853b7ba70b370317031b7a8b565a2a0726072b071)) = box30328_13_gram119_run32 := by decide +kernel

private theorem box30328_13_gram119_run : box30328_13_gram118_left.bind (run row30328Orientation.signs 56 0x429686ba92a6a853a672a372a0726072b071a6b071b072a0321043b853b7ba70b370317031b7a8b565a2a0726072b071a05171b0b3a072a0ba70a670a37072b571a5b073a172a0726072b052b271a05171b0b3a072a0a370a12071a5b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75) = box30328_13_gram119_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x429686ba92a6a853a672a372a0726072b071a6b071b072a0321043b853b7ba70b370317031b7a8b565a2a0726072b071a05171b0b3a072a0ba70a670a37072b571a5b073a172a0726072b052b271a05171b0b3a072a0a370a12071a5b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75 box30328_13_gram119_run0_eq (box30328_13_gram119_run32_eq)

private def box30328_13_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram119_run32 0 0 0 5 (125100074796425) false).map Grid.toRows)
private def box30328_13_gram119_left : Option (Grid 12) := box30328_13_gram119_leftRows.map Grid.ofRows
private theorem box30328_13_gram119_left_eq : splitChild? row30328Orientation.signs box30328_13_gram119_run32 0 0 0 5 (125100074796425) false = box30328_13_gram119_left := by decide +kernel

private def box30328_13_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram119_run32 0 0 0 5 (125100074796425) true).map Grid.toRows)
private def box30328_13_gram119_right : Option (Grid 12) := box30328_13_gram119_rightRows.map Grid.ofRows
private theorem box30328_13_gram119_right_eq : splitChild? row30328Orientation.signs box30328_13_gram119_run32 0 0 0 5 (125100074796425) true = box30328_13_gram119_right := by decide +kernel

private def box30328_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram119_left.bind (run row30328Orientation.signs 32 0x9263924393a243a2a3726372936276329271436172a064a961a963b843b84296b4869184a46392638653a25397a293a253829872a672a372937263729172817261728732653264314231a6b0a1b071b097a0b3a072a0421064a963b882b692a6876565838653a25390a2a672a37263726172a0726072a432b0714031a6b065b071b093a0b2a072a0ba70532031204210321090a2b052a0512150))).map Grid.toRows)
private def box30328_13_gram120_run0 : Option (Grid 12) := box30328_13_gram120_run0Rows.map Grid.ofRows
private theorem box30328_13_gram120_run0_eq : (box30328_13_gram119_left.bind (run row30328Orientation.signs 32 0x9263924393a243a2a3726372936276329271436172a064a961a963b843b84296b4869184a46392638653a25397a293a253829872a672a372937263729172817261728732653264314231a6b0a1b071b097a0b3a072a0421064a963b882b692a6876565838653a25390a2a672a37263726172a0726072a432b0714031a6b065b071b093a0b2a072a0ba70532031204210321090a2b052a0512150)) = box30328_13_gram120_run0 := by decide +kernel

private def box30328_13_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram120_run0.bind (run row30328Orientation.signs 32 0x9263924393a243a2a3726372936276329271436172a064a961a963b843b84296b4869184a46392638653a25397a293a253829872a672a372937263729172817261728732653264314231a6b0a1b071b097a0b3a072a0421064a9))).map Grid.toRows)
private def box30328_13_gram120_run32 : Option (Grid 12) := box30328_13_gram120_run32Rows.map Grid.ofRows
private theorem box30328_13_gram120_run32_eq : (box30328_13_gram120_run0.bind (run row30328Orientation.signs 32 0x9263924393a243a2a3726372936276329271436172a064a961a963b843b84296b4869184a46392638653a25397a293a253829872a672a372937263729172817261728732653264314231a6b0a1b071b097a0b3a072a0421064a9)) = box30328_13_gram120_run32 := by decide +kernel

private def box30328_13_gram120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram120_run32.bind (run row30328Orientation.signs 13 0x9263924393a243a2a3726372936276329271436172a064a961a9))).map Grid.toRows)
private def box30328_13_gram120_run64 : Option (Grid 12) := box30328_13_gram120_run64Rows.map Grid.ofRows
private theorem box30328_13_gram120_run64_eq : (box30328_13_gram120_run32.bind (run row30328Orientation.signs 13 0x9263924393a243a2a3726372936276329271436172a064a961a9)) = box30328_13_gram120_run64 := by decide +kernel

private theorem box30328_13_gram120_run : box30328_13_gram119_left.bind (run row30328Orientation.signs 77 0x9263924393a243a2a3726372936276329271436172a064a961a963b843b84296b4869184a46392638653a25397a293a253829872a672a372937263729172817261728732653264314231a6b0a1b071b097a0b3a072a0421064a963b882b692a6876565838653a25390a2a672a37263726172a0726072a432b0714031a6b065b071b093a0b2a072a0ba70532031204210321090a2b052a0512150) = box30328_13_gram120_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x9263924393a243a2a3726372936276329271436172a064a961a963b843b84296b4869184a46392638653a25397a293a253829872a672a372937263729172817261728732653264314231a6b0a1b071b097a0b3a072a0421064a963b882b692a6876565838653a25390a2a672a37263726172a0726072a432b0714031a6b065b071b093a0b2a072a0ba70532031204210321090a2b052a0512150 box30328_13_gram120_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x9263924393a243a2a3726372936276329271436172a064a961a963b843b84296b4869184a46392638653a25397a293a253829872a672a372937263729172817261728732653264314231a6b0a1b071b097a0b3a072a0421064a9 box30328_13_gram120_run32_eq (box30328_13_gram120_run64_eq))

def box30328_13_gram120 : Tree 12 := .close 77 0x9263924393a243a2a3726372936276329271436172a064a961a963b843b84296b4869184a46392638653a25397a293a253829872a672a372937263729172817261728732653264314231a6b0a1b071b097a0b3a072a0421064a963b882b692a6876565838653a25390a2a672a37263726172a0726072a432b0714031a6b065b071b093a0b2a072a0ba70532031204210321090a2b052a0512150
private theorem box30328_13_gram120_checked : box30328_13_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram119_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram120_run (by decide +kernel)

private def box30328_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram119_right.bind (run row30328Orientation.signs 32 0x6321316061a963b891848653538298729172817287326532a6b071b097a072a063b882b682768765865390a260728732653263b882b692a687b38653a67263726172a072b271b071a6b065b071b086ba63b853b772a0ba70b370ba50321086bab052a051ba502150))).map Grid.toRows)
private def box30328_13_gram121_run0 : Option (Grid 12) := box30328_13_gram121_run0Rows.map Grid.ofRows
private theorem box30328_13_gram121_run0_eq : (box30328_13_gram119_right.bind (run row30328Orientation.signs 32 0x6321316061a963b891848653538298729172817287326532a6b071b097a072a063b882b682768765865390a260728732653263b882b692a687b38653a67263726172a072b271b071a6b065b071b086ba63b853b772a0ba70b370ba50321086bab052a051ba502150)) = box30328_13_gram121_run0 := by decide +kernel

private def box30328_13_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram121_run0.bind (run row30328Orientation.signs 20 0x6321316061a963b891848653538298729172817287326532a6b071b097a072a063b882b682768765))).map Grid.toRows)
private def box30328_13_gram121_run32 : Option (Grid 12) := box30328_13_gram121_run32Rows.map Grid.ofRows
private theorem box30328_13_gram121_run32_eq : (box30328_13_gram121_run0.bind (run row30328Orientation.signs 20 0x6321316061a963b891848653538298729172817287326532a6b071b097a072a063b882b682768765)) = box30328_13_gram121_run32 := by decide +kernel

private theorem box30328_13_gram121_run : box30328_13_gram119_right.bind (run row30328Orientation.signs 52 0x6321316061a963b891848653538298729172817287326532a6b071b097a072a063b882b682768765865390a260728732653263b882b692a687b38653a67263726172a072b271b071a6b065b071b086ba63b853b772a0ba70b370ba50321086bab052a051ba502150) = box30328_13_gram121_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x6321316061a963b891848653538298729172817287326532a6b071b097a072a063b882b682768765865390a260728732653263b882b692a687b38653a67263726172a072b271b071a6b065b071b086ba63b853b772a0ba70b370ba50321086bab052a051ba502150 box30328_13_gram121_run0_eq (box30328_13_gram121_run32_eq)

def box30328_13_gram121 : Tree 12 := .close 52 0x6321316061a963b891848653538298729172817287326532a6b071b097a072a063b882b682768765865390a260728732653263b882b692a687b38653a67263726172a072b271b071a6b065b071b086ba63b853b772a0ba70b370ba50321086bab052a051ba502150
private theorem box30328_13_gram121_checked : box30328_13_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram119_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram121_run (by decide +kernel)

def box30328_13_gram119 : Tree 12 := .split 56 0x429686ba92a6a853a672a372a0726072b071a6b071b072a0321043b853b7ba70b370317031b7a8b565a2a0726072b071a05171b0b3a072a0ba70a670a37072b571a5b073a172a0726072b052b271a05171b0b3a072a0a370a12071a5b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75 0 5 (125100074796425) box30328_13_gram120 box30328_13_gram121
private theorem box30328_13_gram119_checked : box30328_13_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram118_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram119_run box30328_13_gram119_left_eq box30328_13_gram119_right_eq box30328_13_gram120_checked box30328_13_gram121_checked

private def box30328_13_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram118_right.bind (run row30328Orientation.signs 32 0xa4324271436174316431423172a032a061703170765021507630a230713021303120421064a943b831b750a7327676b572b560b571a570a56385b26565838653a372637253726172a0726072b0715071a451a051a6b076b075b065b0a1b071b053a072a032a0ba70b370a270b17021505320b410b31050b772b570b5a3723172a0726072b052b271b071a0513270b1707120721072b571a5a172b052b27172a07120a0b7b0a772b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_13_gram122_run0 : Option (Grid 12) := box30328_13_gram122_run0Rows.map Grid.ofRows
private theorem box30328_13_gram122_run0_eq : (box30328_13_gram118_right.bind (run row30328Orientation.signs 32 0xa4324271436174316431423172a032a061703170765021507630a230713021303120421064a943b831b750a7327676b572b560b571a570a56385b26565838653a372637253726172a0726072b0715071a451a051a6b076b075b065b0a1b071b053a072a032a0ba70b370a270b17021505320b410b31050b772b570b5a3723172a0726072b052b271b071a0513270b1707120721072b571a5a172b052b27172a07120a0b7b0a772b5a0b5b2a571a5ba75)) = box30328_13_gram122_run0 := by decide +kernel

private def box30328_13_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram122_run0.bind (run row30328Orientation.signs 32 0xa4324271436174316431423172a032a061703170765021507630a230713021303120421064a943b831b750a7327676b572b560b571a570a56385b26565838653a372637253726172a0726072b0715071a451a051a6b076b075b065b0a1b071b053a072a032a0ba70b370a270b1702150))).map Grid.toRows)
private def box30328_13_gram122_run32 : Option (Grid 12) := box30328_13_gram122_run32Rows.map Grid.ofRows
private theorem box30328_13_gram122_run32_eq : (box30328_13_gram122_run0.bind (run row30328Orientation.signs 32 0xa4324271436174316431423172a032a061703170765021507630a230713021303120421064a943b831b750a7327676b572b560b571a570a56385b26565838653a372637253726172a0726072b0715071a451a051a6b076b075b065b0a1b071b053a072a032a0ba70b370a270b1702150)) = box30328_13_gram122_run32 := by decide +kernel

private def box30328_13_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram122_run32.bind (run row30328Orientation.signs 24 0xa4324271436174316431423172a032a061703170765021507630a230713021303120421064a943b831b750a7327676b5))).map Grid.toRows)
private def box30328_13_gram122_run64 : Option (Grid 12) := box30328_13_gram122_run64Rows.map Grid.ofRows
private theorem box30328_13_gram122_run64_eq : (box30328_13_gram122_run32.bind (run row30328Orientation.signs 24 0xa4324271436174316431423172a032a061703170765021507630a230713021303120421064a943b831b750a7327676b5)) = box30328_13_gram122_run64 := by decide +kernel

private theorem box30328_13_gram122_run : box30328_13_gram118_right.bind (run row30328Orientation.signs 88 0xa4324271436174316431423172a032a061703170765021507630a230713021303120421064a943b831b750a7327676b572b560b571a570a56385b26565838653a372637253726172a0726072b0715071a451a051a6b076b075b065b0a1b071b053a072a032a0ba70b370a270b17021505320b410b31050b772b570b5a3723172a0726072b052b271b071a0513270b1707120721072b571a5a172b052b27172a07120a0b7b0a772b5a0b5b2a571a5ba75) = box30328_13_gram122_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0xa4324271436174316431423172a032a061703170765021507630a230713021303120421064a943b831b750a7327676b572b560b571a570a56385b26565838653a372637253726172a0726072b0715071a451a051a6b076b075b065b0a1b071b053a072a032a0ba70b370a270b17021505320b410b31050b772b570b5a3723172a0726072b052b271b071a0513270b1707120721072b571a5a172b052b27172a07120a0b7b0a772b5a0b5b2a571a5ba75 box30328_13_gram122_run0_eq (run_from_eq row30328Orientation.signs 32 24 0xa4324271436174316431423172a032a061703170765021507630a230713021303120421064a943b831b750a7327676b572b560b571a570a56385b26565838653a372637253726172a0726072b0715071a451a051a6b076b075b065b0a1b071b053a072a032a0ba70b370a270b1702150 box30328_13_gram122_run32_eq (box30328_13_gram122_run64_eq))

def box30328_13_gram122 : Tree 12 := .close 88 0xa4324271436174316431423172a032a061703170765021507630a230713021303120421064a943b831b750a7327676b572b560b571a570a56385b26565838653a372637253726172a0726072b0715071a451a051a6b076b075b065b0a1b071b053a072a032a0ba70b370a270b17021505320b410b31050b772b570b5a3723172a0726072b052b271b071a0513270b1707120721072b571a5a172b052b27172a07120a0b7b0a772b5a0b5b2a571a5ba75
private theorem box30328_13_gram122_checked : box30328_13_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram118_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram122_run (by decide +kernel)

def box30328_13_gram118 : Tree 12 := .split 0 0x0 5 7 (-184436386170806) box30328_13_gram119 box30328_13_gram122
private theorem box30328_13_gram118_checked : box30328_13_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram117_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram118_run box30328_13_gram118_left_eq box30328_13_gram118_right_eq box30328_13_gram119_checked box30328_13_gram122_checked

private def box30328_13_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram117_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_13_gram123_run0 : Option (Grid 12) := box30328_13_gram123_run0Rows.map Grid.ofRows
private theorem box30328_13_gram123_run0_eq : (box30328_13_gram117_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_13_gram123_run0 := by decide +kernel

private theorem box30328_13_gram123_run : box30328_13_gram117_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_13_gram123_run0 :=
  box30328_13_gram123_run0_eq

private def box30328_13_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram123_run0 0 0 5 7 (-184436386170806) false).map Grid.toRows)
private def box30328_13_gram123_left : Option (Grid 12) := box30328_13_gram123_leftRows.map Grid.ofRows
private theorem box30328_13_gram123_left_eq : splitChild? row30328Orientation.signs box30328_13_gram123_run0 0 0 5 7 (-184436386170806) false = box30328_13_gram123_left := by decide +kernel

private def box30328_13_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram123_run0 0 0 5 7 (-184436386170806) true).map Grid.toRows)
private def box30328_13_gram123_right : Option (Grid 12) := box30328_13_gram123_rightRows.map Grid.ofRows
private theorem box30328_13_gram123_right_eq : splitChild? row30328Orientation.signs box30328_13_gram123_run0 0 0 5 7 (-184436386170806) true = box30328_13_gram123_right := by decide +kernel

private def box30328_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram123_left.bind (run row30328Orientation.signs 9 0xa0b5b0a5b052a051a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram124_run0 : Option (Grid 12) := box30328_13_gram124_run0Rows.map Grid.ofRows
private theorem box30328_13_gram124_run0_eq : (box30328_13_gram123_left.bind (run row30328Orientation.signs 9 0xa0b5b0a5b052a051a8b572b5a1b5b2a5ba75)) = box30328_13_gram124_run0 := by decide +kernel

private theorem box30328_13_gram124_run : box30328_13_gram123_left.bind (run row30328Orientation.signs 9 0xa0b5b0a5b052a051a8b572b5a1b5b2a5ba75) = box30328_13_gram124_run0 :=
  box30328_13_gram124_run0_eq

private def box30328_13_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram124_run0 0 0 0 7 (101878972027678) false).map Grid.toRows)
private def box30328_13_gram124_left : Option (Grid 12) := box30328_13_gram124_leftRows.map Grid.ofRows
private theorem box30328_13_gram124_left_eq : splitChild? row30328Orientation.signs box30328_13_gram124_run0 0 0 0 7 (101878972027678) false = box30328_13_gram124_left := by decide +kernel

private def box30328_13_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram124_run0 0 0 0 7 (101878972027678) true).map Grid.toRows)
private def box30328_13_gram124_right : Option (Grid 12) := box30328_13_gram124_rightRows.map Grid.ofRows
private theorem box30328_13_gram124_right_eq : splitChild? row30328Orientation.signs box30328_13_gram124_run0 0 0 0 7 (101878972027678) true = box30328_13_gram124_right := by decide +kernel

private def box30328_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram124_left.bind (run row30328Orientation.signs 18 0x317053b731b7b07371b0b37071a5b073b052a1b0b3a0b2a0a370b073a072b3a072a0a370))).map Grid.toRows)
private def box30328_13_gram125_run0 : Option (Grid 12) := box30328_13_gram125_run0Rows.map Grid.ofRows
private theorem box30328_13_gram125_run0_eq : (box30328_13_gram124_left.bind (run row30328Orientation.signs 18 0x317053b731b7b07371b0b37071a5b073b052a1b0b3a0b2a0a370b073a072b3a072a0a370)) = box30328_13_gram125_run0 := by decide +kernel

private theorem box30328_13_gram125_run : box30328_13_gram124_left.bind (run row30328Orientation.signs 18 0x317053b731b7b07371b0b37071a5b073b052a1b0b3a0b2a0a370b073a072b3a072a0a370) = box30328_13_gram125_run0 :=
  box30328_13_gram125_run0_eq

private def box30328_13_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram125_run0 0 0 0 5 (125100074796425) false).map Grid.toRows)
private def box30328_13_gram125_left : Option (Grid 12) := box30328_13_gram125_leftRows.map Grid.ofRows
private theorem box30328_13_gram125_left_eq : splitChild? row30328Orientation.signs box30328_13_gram125_run0 0 0 0 5 (125100074796425) false = box30328_13_gram125_left := by decide +kernel

private def box30328_13_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram125_run0 0 0 0 5 (125100074796425) true).map Grid.toRows)
private def box30328_13_gram125_right : Option (Grid 12) := box30328_13_gram125_rightRows.map Grid.ofRows
private theorem box30328_13_gram125_right_eq : splitChild? row30328Orientation.signs box30328_13_gram125_run0 0 0 0 5 (125100074796425) true = box30328_13_gram125_right := by decide +kernel

private def box30328_13_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram125_left.bind (run row30328Orientation.signs 25 0x63b865b086baa853a37263726072a6b072a0ba7087b3a253a372a072607272a0b37053203120321065b2b052a051b2502150))).map Grid.toRows)
private def box30328_13_gram126_run0 : Option (Grid 12) := box30328_13_gram126_run0Rows.map Grid.ofRows
private theorem box30328_13_gram126_run0_eq : (box30328_13_gram125_left.bind (run row30328Orientation.signs 25 0x63b865b086baa853a37263726072a6b072a0ba7087b3a253a372a072607272a0b37053203120321065b2b052a051b2502150)) = box30328_13_gram126_run0 := by decide +kernel

private theorem box30328_13_gram126_run : box30328_13_gram125_left.bind (run row30328Orientation.signs 25 0x63b865b086baa853a37263726072a6b072a0ba7087b3a253a372a072607272a0b37053203120321065b2b052a051b2502150) = box30328_13_gram126_run0 :=
  box30328_13_gram126_run0_eq

private def box30328_13_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram126_run0 0 0 5 7 (-195405160328925) false).map Grid.toRows)
private def box30328_13_gram126_left : Option (Grid 12) := box30328_13_gram126_leftRows.map Grid.ofRows
private theorem box30328_13_gram126_left_eq : splitChild? row30328Orientation.signs box30328_13_gram126_run0 0 0 5 7 (-195405160328925) false = box30328_13_gram126_left := by decide +kernel

private def box30328_13_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram126_run0 0 0 5 7 (-195405160328925) true).map Grid.toRows)
private def box30328_13_gram126_right : Option (Grid 12) := box30328_13_gram126_rightRows.map Grid.ofRows
private theorem box30328_13_gram126_right_eq : splitChild? row30328Orientation.signs box30328_13_gram126_run0 0 0 5 7 (-195405160328925) true = box30328_13_gram126_right := by decide +kernel

private def box30328_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram126_left.bind (run row30328Orientation.signs 28 0x80767685608587658073876260528732863276326532321063b882b66583865382536372317086ba63b853b772b571a5ba75867382738753))).map Grid.toRows)
private def box30328_13_gram127_run0 : Option (Grid 12) := box30328_13_gram127_run0Rows.map Grid.ofRows
private theorem box30328_13_gram127_run0_eq : (box30328_13_gram126_left.bind (run row30328Orientation.signs 28 0x80767685608587658073876260528732863276326532321063b882b66583865382536372317086ba63b853b772b571a5ba75867382738753)) = box30328_13_gram127_run0 := by decide +kernel

private theorem box30328_13_gram127_run : box30328_13_gram126_left.bind (run row30328Orientation.signs 28 0x80767685608587658073876260528732863276326532321063b882b66583865382536372317086ba63b853b772b571a5ba75867382738753) = box30328_13_gram127_run0 :=
  box30328_13_gram127_run0_eq

def box30328_13_gram127 : Tree 12 := .close 28 0x80767685608587658073876260528732863276326532321063b882b66583865382536372317086ba63b853b772b571a5ba75867382738753
private theorem box30328_13_gram127_checked : box30328_13_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram126_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram127_run (by decide +kernel)

private def box30328_13_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram126_right.bind (run row30328Orientation.signs 13 0x6532321063b86583865363723170721086ba53b772b571a5ba75))).map Grid.toRows)
private def box30328_13_gram128_run0 : Option (Grid 12) := box30328_13_gram128_run0Rows.map Grid.ofRows
private theorem box30328_13_gram128_run0_eq : (box30328_13_gram126_right.bind (run row30328Orientation.signs 13 0x6532321063b86583865363723170721086ba53b772b571a5ba75)) = box30328_13_gram128_run0 := by decide +kernel

private theorem box30328_13_gram128_run : box30328_13_gram126_right.bind (run row30328Orientation.signs 13 0x6532321063b86583865363723170721086ba53b772b571a5ba75) = box30328_13_gram128_run0 :=
  box30328_13_gram128_run0_eq

def box30328_13_gram128 : Tree 12 := .close 13 0x6532321063b86583865363723170721086ba53b772b571a5ba75
private theorem box30328_13_gram128_checked : box30328_13_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram126_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram128_run (by decide +kernel)

def box30328_13_gram126 : Tree 12 := .split 25 0x63b865b086baa853a37263726072a6b072a0ba7087b3a253a372a072607272a0b37053203120321065b2b052a051b2502150 5 7 (-195405160328925) box30328_13_gram127 box30328_13_gram128
private theorem box30328_13_gram126_checked : box30328_13_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram125_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram126_run box30328_13_gram126_left_eq box30328_13_gram126_right_eq box30328_13_gram127_checked box30328_13_gram128_checked

private def box30328_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram125_right.bind (run row30328Orientation.signs 7 0x87b3b37031203210b052a0512150))).map Grid.toRows)
private def box30328_13_gram129_run0 : Option (Grid 12) := box30328_13_gram129_run0Rows.map Grid.ofRows
private theorem box30328_13_gram129_run0_eq : (box30328_13_gram125_right.bind (run row30328Orientation.signs 7 0x87b3b37031203210b052a0512150)) = box30328_13_gram129_run0 := by decide +kernel

private theorem box30328_13_gram129_run : box30328_13_gram125_right.bind (run row30328Orientation.signs 7 0x87b3b37031203210b052a0512150) = box30328_13_gram129_run0 :=
  box30328_13_gram129_run0_eq

private def box30328_13_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram129_run0 0 0 5 7 (-195405160328925) false).map Grid.toRows)
private def box30328_13_gram129_left : Option (Grid 12) := box30328_13_gram129_leftRows.map Grid.ofRows
private theorem box30328_13_gram129_left_eq : splitChild? row30328Orientation.signs box30328_13_gram129_run0 0 0 5 7 (-195405160328925) false = box30328_13_gram129_left := by decide +kernel

private def box30328_13_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram129_run0 0 0 5 7 (-195405160328925) true).map Grid.toRows)
private def box30328_13_gram129_right : Option (Grid 12) := box30328_13_gram129_rightRows.map Grid.ofRows
private theorem box30328_13_gram129_right_eq : splitChild? row30328Orientation.signs box30328_13_gram129_run0 0 0 5 7 (-195405160328925) true = box30328_13_gram129_right := by decide +kernel

private def box30328_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram129_left.bind (run row30328Orientation.signs 32 0x21858194987291728762873282b692a68653825397a2a6726372a6b065b0321063b853b792a672b571a586738753a253a672a372637260726571a6b0a1b0b2a0b3703170823053b772b5a0b571a5b0a5ba7580738753617260727250))).map Grid.toRows)
private def box30328_13_gram130_run0 : Option (Grid 12) := box30328_13_gram130_run0Rows.map Grid.ofRows
private theorem box30328_13_gram130_run0_eq : (box30328_13_gram129_left.bind (run row30328Orientation.signs 32 0x21858194987291728762873282b692a68653825397a2a6726372a6b065b0321063b853b792a672b571a586738753a253a672a372637260726571a6b0a1b0b2a0b3703170823053b772b5a0b571a5b0a5ba7580738753617260727250)) = box30328_13_gram130_run0 := by decide +kernel

private def box30328_13_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram130_run0.bind (run row30328Orientation.signs 14 0x21858194987291728762873282b692a68653825397a2a6726372a6b0))).map Grid.toRows)
private def box30328_13_gram130_run32 : Option (Grid 12) := box30328_13_gram130_run32Rows.map Grid.ofRows
private theorem box30328_13_gram130_run32_eq : (box30328_13_gram130_run0.bind (run row30328Orientation.signs 14 0x21858194987291728762873282b692a68653825397a2a6726372a6b0)) = box30328_13_gram130_run32 := by decide +kernel

private theorem box30328_13_gram130_run : box30328_13_gram129_left.bind (run row30328Orientation.signs 46 0x21858194987291728762873282b692a68653825397a2a6726372a6b065b0321063b853b792a672b571a586738753a253a672a372637260726571a6b0a1b0b2a0b3703170823053b772b5a0b571a5b0a5ba7580738753617260727250) = box30328_13_gram130_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x21858194987291728762873282b692a68653825397a2a6726372a6b065b0321063b853b792a672b571a586738753a253a672a372637260726571a6b0a1b0b2a0b3703170823053b772b5a0b571a5b0a5ba7580738753617260727250 box30328_13_gram130_run0_eq (box30328_13_gram130_run32_eq)

def box30328_13_gram130 : Tree 12 := .close 46 0x21858194987291728762873282b692a68653825397a2a6726372a6b065b0321063b853b792a672b571a586738753a253a672a372637260726571a6b0a1b0b2a0b3703170823053b772b5a0b571a5b0a5ba7580738753617260727250
private theorem box30328_13_gram130_checked : box30328_13_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram129_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram130_run (by decide +kernel)

private def box30328_13_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram129_right.bind (run row30328Orientation.signs 21 0x653263b8658386536372653272a0321063b886738753a253a372637272a0317053b772b5a0b571a5ba75))).map Grid.toRows)
private def box30328_13_gram131_run0 : Option (Grid 12) := box30328_13_gram131_run0Rows.map Grid.ofRows
private theorem box30328_13_gram131_run0_eq : (box30328_13_gram129_right.bind (run row30328Orientation.signs 21 0x653263b8658386536372653272a0321063b886738753a253a372637272a0317053b772b5a0b571a5ba75)) = box30328_13_gram131_run0 := by decide +kernel

private theorem box30328_13_gram131_run : box30328_13_gram129_right.bind (run row30328Orientation.signs 21 0x653263b8658386536372653272a0321063b886738753a253a372637272a0317053b772b5a0b571a5ba75) = box30328_13_gram131_run0 :=
  box30328_13_gram131_run0_eq

def box30328_13_gram131 : Tree 12 := .close 21 0x653263b8658386536372653272a0321063b886738753a253a372637272a0317053b772b5a0b571a5ba75
private theorem box30328_13_gram131_checked : box30328_13_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram129_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram131_run (by decide +kernel)

def box30328_13_gram129 : Tree 12 := .split 7 0x87b3b37031203210b052a0512150 5 7 (-195405160328925) box30328_13_gram130 box30328_13_gram131
private theorem box30328_13_gram129_checked : box30328_13_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram125_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram129_run box30328_13_gram129_left_eq box30328_13_gram129_right_eq box30328_13_gram130_checked box30328_13_gram131_checked

def box30328_13_gram125 : Tree 12 := .split 18 0x317053b731b7b07371b0b37071a5b073b052a1b0b3a0b2a0a370b073a072b3a072a0a370 0 5 (125100074796425) box30328_13_gram126 box30328_13_gram129
private theorem box30328_13_gram125_checked : box30328_13_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram124_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram125_run box30328_13_gram125_left_eq box30328_13_gram125_right_eq box30328_13_gram126_checked box30328_13_gram129_checked

private def box30328_13_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram124_right.bind (run row30328Orientation.signs 21 0x72b565a26072a6b0b2a072b571a5b0736072b052a051a1b0b3a0b2a0b0738073b3a2a372a07232707230))).map Grid.toRows)
private def box30328_13_gram132_run0 : Option (Grid 12) := box30328_13_gram132_run0Rows.map Grid.ofRows
private theorem box30328_13_gram132_run0_eq : (box30328_13_gram124_right.bind (run row30328Orientation.signs 21 0x72b565a26072a6b0b2a072b571a5b0736072b052a051a1b0b3a0b2a0b0738073b3a2a372a07232707230)) = box30328_13_gram132_run0 := by decide +kernel

private theorem box30328_13_gram132_run : box30328_13_gram124_right.bind (run row30328Orientation.signs 21 0x72b565a26072a6b0b2a072b571a5b0736072b052a051a1b0b3a0b2a0b0738073b3a2a372a07232707230) = box30328_13_gram132_run0 :=
  box30328_13_gram132_run0_eq

private def box30328_13_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram132_run0 0 0 0 5 (125100074796425) false).map Grid.toRows)
private def box30328_13_gram132_left : Option (Grid 12) := box30328_13_gram132_leftRows.map Grid.ofRows
private theorem box30328_13_gram132_left_eq : splitChild? row30328Orientation.signs box30328_13_gram132_run0 0 0 0 5 (125100074796425) false = box30328_13_gram132_left := by decide +kernel

private def box30328_13_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram132_run0 0 0 0 5 (125100074796425) true).map Grid.toRows)
private def box30328_13_gram132_right : Option (Grid 12) := box30328_13_gram132_rightRows.map Grid.ofRows
private theorem box30328_13_gram132_right_eq : splitChild? row30328Orientation.signs box30328_13_gram132_run0 0 0 0 5 (125100074796425) true = box30328_13_gram132_right := by decide +kernel

private def box30328_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram132_left.bind (run row30328Orientation.signs 32 0x85635382637276328532726076206520321063b8658782766073865382538732653232a0317063b882b631a58653a3726372a072607265b032a063b853b772b5a37271b032a0b37086506572a372a0726072b052a05165b0b2502150))).map Grid.toRows)
private def box30328_13_gram133_run0 : Option (Grid 12) := box30328_13_gram133_run0Rows.map Grid.ofRows
private theorem box30328_13_gram133_run0_eq : (box30328_13_gram132_left.bind (run row30328Orientation.signs 32 0x85635382637276328532726076206520321063b8658782766073865382538732653232a0317063b882b631a58653a3726372a072607265b032a063b853b772b5a37271b032a0b37086506572a372a0726072b052a05165b0b2502150)) = box30328_13_gram133_run0 := by decide +kernel

private def box30328_13_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram133_run0.bind (run row30328Orientation.signs 14 0x85635382637276328532726076206520321063b86587827660738653))).map Grid.toRows)
private def box30328_13_gram133_run32 : Option (Grid 12) := box30328_13_gram133_run32Rows.map Grid.ofRows
private theorem box30328_13_gram133_run32_eq : (box30328_13_gram133_run0.bind (run row30328Orientation.signs 14 0x85635382637276328532726076206520321063b86587827660738653)) = box30328_13_gram133_run32 := by decide +kernel

private theorem box30328_13_gram133_run : box30328_13_gram132_left.bind (run row30328Orientation.signs 46 0x85635382637276328532726076206520321063b8658782766073865382538732653232a0317063b882b631a58653a3726372a072607265b032a063b853b772b5a37271b032a0b37086506572a372a0726072b052a05165b0b2502150) = box30328_13_gram133_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x85635382637276328532726076206520321063b8658782766073865382538732653232a0317063b882b631a58653a3726372a072607265b032a063b853b772b5a37271b032a0b37086506572a372a0726072b052a05165b0b2502150 box30328_13_gram133_run0_eq (box30328_13_gram133_run32_eq)

def box30328_13_gram133 : Tree 12 := .close 46 0x85635382637276328532726076206520321063b8658782766073865382538732653232a0317063b882b631a58653a3726372a072607265b032a063b853b772b5a37271b032a0b37086506572a372a0726072b052a05165b0b2502150
private theorem box30328_13_gram133_checked : box30328_13_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram132_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram133_run (by decide +kernel)

private def box30328_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram132_right.bind (run row30328Orientation.signs 20 0x63b886baa853a37232a053b772b5a372a6b065b065a032a0b370ba50b250a0726072b052a051a6b0))).map Grid.toRows)
private def box30328_13_gram134_run0 : Option (Grid 12) := box30328_13_gram134_run0Rows.map Grid.ofRows
private theorem box30328_13_gram134_run0_eq : (box30328_13_gram132_right.bind (run row30328Orientation.signs 20 0x63b886baa853a37232a053b772b5a372a6b065b065a032a0b370ba50b250a0726072b052a051a6b0)) = box30328_13_gram134_run0 := by decide +kernel

private theorem box30328_13_gram134_run : box30328_13_gram132_right.bind (run row30328Orientation.signs 20 0x63b886baa853a37232a053b772b5a372a6b065b065a032a0b370ba50b250a0726072b052a051a6b0) = box30328_13_gram134_run0 :=
  box30328_13_gram134_run0_eq

private def box30328_13_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram134_run0 0 0 5 7 (-195405160328925) false).map Grid.toRows)
private def box30328_13_gram134_left : Option (Grid 12) := box30328_13_gram134_leftRows.map Grid.ofRows
private theorem box30328_13_gram134_left_eq : splitChild? row30328Orientation.signs box30328_13_gram134_run0 0 0 5 7 (-195405160328925) false = box30328_13_gram134_left := by decide +kernel

private def box30328_13_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram134_run0 0 0 5 7 (-195405160328925) true).map Grid.toRows)
private def box30328_13_gram134_right : Option (Grid 12) := box30328_13_gram134_rightRows.map Grid.ofRows
private theorem box30328_13_gram134_right_eq : splitChild? row30328Orientation.signs box30328_13_gram134_run0 0 0 5 7 (-195405160328925) true = box30328_13_gram134_right := by decide +kernel

private def box30328_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram134_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_13_gram135_run0 : Option (Grid 12) := box30328_13_gram135_run0Rows.map Grid.ofRows
private theorem box30328_13_gram135_run0_eq : (box30328_13_gram134_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_13_gram135_run0 := by decide +kernel

private theorem box30328_13_gram135_run : box30328_13_gram134_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_13_gram135_run0 :=
  box30328_13_gram135_run0_eq

def box30328_13_gram135 : Tree 12 := .close 1 0x7150
private theorem box30328_13_gram135_checked : box30328_13_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram134_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram135_run (by decide +kernel)

private def box30328_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram134_right.bind (run row30328Orientation.signs 11 0x7063605263b865838653637232a086ba53b7a0b5ba75))).map Grid.toRows)
private def box30328_13_gram136_run0 : Option (Grid 12) := box30328_13_gram136_run0Rows.map Grid.ofRows
private theorem box30328_13_gram136_run0_eq : (box30328_13_gram134_right.bind (run row30328Orientation.signs 11 0x7063605263b865838653637232a086ba53b7a0b5ba75)) = box30328_13_gram136_run0 := by decide +kernel

private theorem box30328_13_gram136_run : box30328_13_gram134_right.bind (run row30328Orientation.signs 11 0x7063605263b865838653637232a086ba53b7a0b5ba75) = box30328_13_gram136_run0 :=
  box30328_13_gram136_run0_eq

def box30328_13_gram136 : Tree 12 := .close 11 0x7063605263b865838653637232a086ba53b7a0b5ba75
private theorem box30328_13_gram136_checked : box30328_13_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram134_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram136_run (by decide +kernel)

def box30328_13_gram134 : Tree 12 := .split 20 0x63b886baa853a37232a053b772b5a372a6b065b065a032a0b370ba50b250a0726072b052a051a6b0 5 7 (-195405160328925) box30328_13_gram135 box30328_13_gram136
private theorem box30328_13_gram134_checked : box30328_13_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram132_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram134_run box30328_13_gram134_left_eq box30328_13_gram134_right_eq box30328_13_gram135_checked box30328_13_gram136_checked

def box30328_13_gram132 : Tree 12 := .split 21 0x72b565a26072a6b0b2a072b571a5b0736072b052a051a1b0b3a0b2a0b0738073b3a2a372a07232707230 0 5 (125100074796425) box30328_13_gram133 box30328_13_gram134
private theorem box30328_13_gram132_checked : box30328_13_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram124_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram132_run box30328_13_gram132_left_eq box30328_13_gram132_right_eq box30328_13_gram133_checked box30328_13_gram134_checked

def box30328_13_gram124 : Tree 12 := .split 9 0xa0b5b0a5b052a051a8b572b5a1b5b2a5ba75 0 7 (101878972027678) box30328_13_gram125 box30328_13_gram132
private theorem box30328_13_gram124_checked : box30328_13_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram123_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram124_run box30328_13_gram124_left_eq box30328_13_gram124_right_eq box30328_13_gram125_checked box30328_13_gram132_checked

private def box30328_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram123_right.bind (run row30328Orientation.signs 8 0x72a0a0b571a5a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram137_run0 : Option (Grid 12) := box30328_13_gram137_run0Rows.map Grid.ofRows
private theorem box30328_13_gram137_run0_eq : (box30328_13_gram123_right.bind (run row30328Orientation.signs 8 0x72a0a0b571a5a05172b5a1b5b2a5ba75)) = box30328_13_gram137_run0 := by decide +kernel

private theorem box30328_13_gram137_run : box30328_13_gram123_right.bind (run row30328Orientation.signs 8 0x72a0a0b571a5a05172b5a1b5b2a5ba75) = box30328_13_gram137_run0 :=
  box30328_13_gram137_run0_eq

private def box30328_13_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram137_run0 0 0 0 7 (101878972027678) false).map Grid.toRows)
private def box30328_13_gram137_left : Option (Grid 12) := box30328_13_gram137_leftRows.map Grid.ofRows
private theorem box30328_13_gram137_left_eq : splitChild? row30328Orientation.signs box30328_13_gram137_run0 0 0 0 7 (101878972027678) false = box30328_13_gram137_left := by decide +kernel

private def box30328_13_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram137_run0 0 0 0 7 (101878972027678) true).map Grid.toRows)
private def box30328_13_gram137_right : Option (Grid 12) := box30328_13_gram137_rightRows.map Grid.ofRows
private theorem box30328_13_gram137_right_eq : splitChild? row30328Orientation.signs box30328_13_gram137_run0 0 0 0 7 (101878972027678) true = box30328_13_gram137_right := by decide +kernel

private def box30328_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram137_left.bind (run row30328Orientation.signs 32 0x8562853282b6b265658386538253637272a063b8867587b38273875365b0b3705320321053b7a0726072b071a05171b0b3a072a0a3703170712031b772b571a5a172b052b271b071a051a1b071b0b3a072a0a37071a5b073b3a2a372a172a072b052b271327071207210))).map Grid.toRows)
private def box30328_13_gram138_run0 : Option (Grid 12) := box30328_13_gram138_run0Rows.map Grid.ofRows
private theorem box30328_13_gram138_run0_eq : (box30328_13_gram137_left.bind (run row30328Orientation.signs 32 0x8562853282b6b265658386538253637272a063b8867587b38273875365b0b3705320321053b7a0726072b071a05171b0b3a072a0a3703170712031b772b571a5a172b052b271b071a051a1b071b0b3a072a0a37071a5b073b3a2a372a172a072b052b271327071207210)) = box30328_13_gram138_run0 := by decide +kernel

private def box30328_13_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram138_run0.bind (run row30328Orientation.signs 21 0x8562853282b6b265658386538253637272a063b8867587b38273875365b0b3705320321053b7a0726072))).map Grid.toRows)
private def box30328_13_gram138_run32 : Option (Grid 12) := box30328_13_gram138_run32Rows.map Grid.ofRows
private theorem box30328_13_gram138_run32_eq : (box30328_13_gram138_run0.bind (run row30328Orientation.signs 21 0x8562853282b6b265658386538253637272a063b8867587b38273875365b0b3705320321053b7a0726072)) = box30328_13_gram138_run32 := by decide +kernel

private theorem box30328_13_gram138_run : box30328_13_gram137_left.bind (run row30328Orientation.signs 53 0x8562853282b6b265658386538253637272a063b8867587b38273875365b0b3705320321053b7a0726072b071a05171b0b3a072a0a3703170712031b772b571a5a172b052b271b071a051a1b071b0b3a072a0a37071a5b073b3a2a372a172a072b052b271327071207210) = box30328_13_gram138_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x8562853282b6b265658386538253637272a063b8867587b38273875365b0b3705320321053b7a0726072b071a05171b0b3a072a0a3703170712031b772b571a5a172b052b271b071a051a1b071b0b3a072a0a37071a5b073b3a2a372a172a072b052b271327071207210 box30328_13_gram138_run0_eq (box30328_13_gram138_run32_eq)

def box30328_13_gram138 : Tree 12 := .close 53 0x8562853282b6b265658386538253637272a063b8867587b38273875365b0b3705320321053b7a0726072b071a05171b0b3a072a0a3703170712031b772b571a5a172b052b271b071a051a1b071b0b3a072a0a37071a5b073b3a2a372a172a072b052b271327071207210
private theorem box30328_13_gram138_checked : box30328_13_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram137_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram138_run (by decide +kernel)

private def box30328_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram137_right.bind (run row30328Orientation.signs 32 0x60b880b6608565838673807360728762653272a063b882b665a286a08073a8538753a2538253a372637272a0823053203210a8b753b787b380738753b37031705320321053b731b771a5b0736072b052a051a1b071b0b3a0b2a072a071a5b073a372a072b052a051a1b0b3a0b2a072a032a0b073b3a2a672a372a07232707230))).map Grid.toRows)
private def box30328_13_gram139_run0 : Option (Grid 12) := box30328_13_gram139_run0Rows.map Grid.ofRows
private theorem box30328_13_gram139_run0_eq : (box30328_13_gram137_right.bind (run row30328Orientation.signs 32 0x60b880b6608565838673807360728762653272a063b882b665a286a08073a8538753a2538253a372637272a0823053203210a8b753b787b380738753b37031705320321053b731b771a5b0736072b052a051a1b071b0b3a0b2a072a071a5b073a372a072b052a051a1b0b3a0b2a072a032a0b073b3a2a672a372a07232707230)) = box30328_13_gram139_run0 := by decide +kernel

private def box30328_13_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram139_run0.bind (run row30328Orientation.signs 32 0x60b880b6608565838673807360728762653272a063b882b665a286a08073a8538753a2538253a372637272a0823053203210a8b753b787b380738753b3703170))).map Grid.toRows)
private def box30328_13_gram139_run32 : Option (Grid 12) := box30328_13_gram139_run32Rows.map Grid.ofRows
private theorem box30328_13_gram139_run32_eq : (box30328_13_gram139_run0.bind (run row30328Orientation.signs 32 0x60b880b6608565838673807360728762653272a063b882b665a286a08073a8538753a2538253a372637272a0823053203210a8b753b787b380738753b3703170)) = box30328_13_gram139_run32 := by decide +kernel

private theorem box30328_13_gram139_run : box30328_13_gram137_right.bind (run row30328Orientation.signs 64 0x60b880b6608565838673807360728762653272a063b882b665a286a08073a8538753a2538253a372637272a0823053203210a8b753b787b380738753b37031705320321053b731b771a5b0736072b052a051a1b071b0b3a0b2a072a071a5b073a372a072b052a051a1b0b3a0b2a072a032a0b073b3a2a672a372a07232707230) = box30328_13_gram139_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x60b880b6608565838673807360728762653272a063b882b665a286a08073a8538753a2538253a372637272a0823053203210a8b753b787b380738753b37031705320321053b731b771a5b0736072b052a051a1b071b0b3a0b2a072a071a5b073a372a072b052a051a1b0b3a0b2a072a032a0b073b3a2a672a372a07232707230 box30328_13_gram139_run0_eq (box30328_13_gram139_run32_eq)

def box30328_13_gram139 : Tree 12 := .close 64 0x60b880b6608565838673807360728762653272a063b882b665a286a08073a8538753a2538253a372637272a0823053203210a8b753b787b380738753b37031705320321053b731b771a5b0736072b052a051a1b071b0b3a0b2a072a071a5b073a372a072b052a051a1b0b3a0b2a072a032a0b073b3a2a672a372a07232707230
private theorem box30328_13_gram139_checked : box30328_13_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram137_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram139_run (by decide +kernel)

def box30328_13_gram137 : Tree 12 := .split 8 0x72a0a0b571a5a05172b5a1b5b2a5ba75 0 7 (101878972027678) box30328_13_gram138 box30328_13_gram139
private theorem box30328_13_gram137_checked : box30328_13_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram123_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram137_run box30328_13_gram137_left_eq box30328_13_gram137_right_eq box30328_13_gram138_checked box30328_13_gram139_checked

def box30328_13_gram123 : Tree 12 := .split 1 0x7230 5 7 (-184436386170806) box30328_13_gram124 box30328_13_gram137
private theorem box30328_13_gram123_checked : box30328_13_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram117_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram123_run box30328_13_gram123_left_eq box30328_13_gram123_right_eq box30328_13_gram124_checked box30328_13_gram137_checked

def box30328_13_gram117 : Tree 12 := .split 4 0x3120b052a0512150 0 7 (90268420643304) box30328_13_gram118 box30328_13_gram123
theorem box30328_13_gram117_checked : box30328_13_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram116_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram117_run box30328_13_gram117_left_eq box30328_13_gram117_right_eq box30328_13_gram118_checked box30328_13_gram123_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
