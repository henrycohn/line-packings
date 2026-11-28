module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1713_right.bind (run row27686Orientation.signs 14 0xa2732130321021303210213032102130321021303210217332717531))).map Grid.toRows)
private def box27686_22_gram1753_run0 : Option (Grid 12) := box27686_22_gram1753_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1753_run0_eq : (box27686_22_gram1713_right.bind (run row27686Orientation.signs 14 0xa2732130321021303210213032102130321021303210217332717531)) = box27686_22_gram1753_run0 := by decide +kernel

private theorem box27686_22_gram1753_run : box27686_22_gram1713_right.bind (run row27686Orientation.signs 14 0xa2732130321021303210213032102130321021303210217332717531) = box27686_22_gram1753_run0 :=
  box27686_22_gram1753_run0_eq

private def box27686_22_gram1753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1753_run0 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram1753_left : Option (Grid 12) := box27686_22_gram1753_leftRows.map Grid.ofRows
private theorem box27686_22_gram1753_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1753_run0 0 0 1 7 (-93948630028777) false = box27686_22_gram1753_left := by decide +kernel

private def box27686_22_gram1753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1753_run0 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram1753_right : Option (Grid 12) := box27686_22_gram1753_rightRows.map Grid.ofRows
private theorem box27686_22_gram1753_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1753_run0 0 0 1 7 (-93948630028777) true = box27686_22_gram1753_right := by decide +kernel

private def box27686_22_gram1754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1753_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_22_gram1754_run0 : Option (Grid 12) := box27686_22_gram1754_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1754_run0_eq : (box27686_22_gram1753_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_22_gram1754_run0 := by decide +kernel

private theorem box27686_22_gram1754_run : box27686_22_gram1753_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_22_gram1754_run0 :=
  box27686_22_gram1754_run0_eq

def box27686_22_gram1754 : Tree 12 := .close 2 0xa7517531
private theorem box27686_22_gram1754_checked : box27686_22_gram1754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1753_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1754_run (by decide +kernel)

private def box27686_22_gram1755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1753_right.bind (run row27686Orientation.signs 1 0x9731))).map Grid.toRows)
private def box27686_22_gram1755_run0 : Option (Grid 12) := box27686_22_gram1755_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1755_run0_eq : (box27686_22_gram1753_right.bind (run row27686Orientation.signs 1 0x9731)) = box27686_22_gram1755_run0 := by decide +kernel

private theorem box27686_22_gram1755_run : box27686_22_gram1753_right.bind (run row27686Orientation.signs 1 0x9731) = box27686_22_gram1755_run0 :=
  box27686_22_gram1755_run0_eq

private def box27686_22_gram1755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1755_run0 0 0 1 10 (139583736444561) false).map Grid.toRows)
private def box27686_22_gram1755_left : Option (Grid 12) := box27686_22_gram1755_leftRows.map Grid.ofRows
private theorem box27686_22_gram1755_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1755_run0 0 0 1 10 (139583736444561) false = box27686_22_gram1755_left := by decide +kernel

private def box27686_22_gram1755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1755_run0 0 0 1 10 (139583736444561) true).map Grid.toRows)
private def box27686_22_gram1755_right : Option (Grid 12) := box27686_22_gram1755_rightRows.map Grid.ofRows
private theorem box27686_22_gram1755_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1755_run0 0 0 1 10 (139583736444561) true = box27686_22_gram1755_right := by decide +kernel

private def box27686_22_gram1756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1755_left.bind (run row27686Orientation.signs 7 0xa05150735371705184a775a1a471))).map Grid.toRows)
private def box27686_22_gram1756_run0 : Option (Grid 12) := box27686_22_gram1756_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1756_run0_eq : (box27686_22_gram1755_left.bind (run row27686Orientation.signs 7 0xa05150735371705184a775a1a471)) = box27686_22_gram1756_run0 := by decide +kernel

private theorem box27686_22_gram1756_run : box27686_22_gram1755_left.bind (run row27686Orientation.signs 7 0xa05150735371705184a775a1a471) = box27686_22_gram1756_run0 :=
  box27686_22_gram1756_run0_eq

private def box27686_22_gram1756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1756_run0 0 0 3 7 (101378774236981) false).map Grid.toRows)
private def box27686_22_gram1756_left : Option (Grid 12) := box27686_22_gram1756_leftRows.map Grid.ofRows
private theorem box27686_22_gram1756_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1756_run0 0 0 3 7 (101378774236981) false = box27686_22_gram1756_left := by decide +kernel

private def box27686_22_gram1756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1756_run0 0 0 3 7 (101378774236981) true).map Grid.toRows)
private def box27686_22_gram1756_right : Option (Grid 12) := box27686_22_gram1756_rightRows.map Grid.ofRows
private theorem box27686_22_gram1756_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1756_run0 0 0 3 7 (101378774236981) true = box27686_22_gram1756_right := by decide +kernel

private def box27686_22_gram1757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1756_left.bind (run row27686Orientation.signs 27 0x8073602187a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031))).map Grid.toRows)
private def box27686_22_gram1757_run0 : Option (Grid 12) := box27686_22_gram1757_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1757_run0_eq : (box27686_22_gram1756_left.bind (run row27686Orientation.signs 27 0x8073602187a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031)) = box27686_22_gram1757_run0 := by decide +kernel

private theorem box27686_22_gram1757_run : box27686_22_gram1756_left.bind (run row27686Orientation.signs 27 0x8073602187a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031) = box27686_22_gram1757_run0 :=
  box27686_22_gram1757_run0_eq

private def box27686_22_gram1757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1757_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram1757_left : Option (Grid 12) := box27686_22_gram1757_leftRows.map Grid.ofRows
private theorem box27686_22_gram1757_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1757_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram1757_left := by decide +kernel

private def box27686_22_gram1757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1757_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram1757_right : Option (Grid 12) := box27686_22_gram1757_rightRows.map Grid.ofRows
private theorem box27686_22_gram1757_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1757_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram1757_right := by decide +kernel

private def box27686_22_gram1758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1757_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_22_gram1758_run0 : Option (Grid 12) := box27686_22_gram1758_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1758_run0_eq : (box27686_22_gram1757_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_22_gram1758_run0 := by decide +kernel

private theorem box27686_22_gram1758_run : box27686_22_gram1757_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_22_gram1758_run0 :=
  box27686_22_gram1758_run0_eq

def box27686_22_gram1758 : Tree 12 := .close 2 0xa7517531
private theorem box27686_22_gram1758_checked : box27686_22_gram1758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1757_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1758_run (by decide +kernel)

private def box27686_22_gram1759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1757_right.bind (run row27686Orientation.signs 32 0x716575a3a3826182a2718261762182a03270213086b996b896a561758193a98380739543914375a1957154715371a2714351a0517051a6218621762187a082a03270a94098409740213061a5a375a1758493819382738073914375a154715371a2714351a051705187414031a62187a084a0849032709840a175a07380737653615275a1a4715471a27152714351a05170515431403187a084a0a375a175a073807375a1a4715471a3714371703187a06320))).map Grid.toRows)
private def box27686_22_gram1759_run0 : Option (Grid 12) := box27686_22_gram1759_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1759_run0_eq : (box27686_22_gram1757_right.bind (run row27686Orientation.signs 32 0x716575a3a3826182a2718261762182a03270213086b996b896a561758193a98380739543914375a1957154715371a2714351a0517051a6218621762187a082a03270a94098409740213061a5a375a1758493819382738073914375a154715371a2714351a051705187414031a62187a084a0849032709840a175a07380737653615275a1a4715471a27152714351a05170515431403187a084a0a375a175a073807375a1a4715471a3714371703187a06320)) = box27686_22_gram1759_run0 := by decide +kernel

private def box27686_22_gram1759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1759_run0.bind (run row27686Orientation.signs 32 0x716575a3a3826182a2718261762182a03270213086b996b896a561758193a98380739543914375a1957154715371a2714351a0517051a6218621762187a082a03270a94098409740213061a5a375a1758493819382738073914375a154715371a2714351a051705187414031a62187a084a0))).map Grid.toRows)
private def box27686_22_gram1759_run32 : Option (Grid 12) := box27686_22_gram1759_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1759_run32_eq : (box27686_22_gram1759_run0.bind (run row27686Orientation.signs 32 0x716575a3a3826182a2718261762182a03270213086b996b896a561758193a98380739543914375a1957154715371a2714351a0517051a6218621762187a082a03270a94098409740213061a5a375a1758493819382738073914375a154715371a2714351a051705187414031a62187a084a0)) = box27686_22_gram1759_run32 := by decide +kernel

private def box27686_22_gram1759_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1759_run32.bind (run row27686Orientation.signs 25 0x716575a3a3826182a2718261762182a03270213086b996b896a561758193a98380739543914375a1957154715371a2714351))).map Grid.toRows)
private def box27686_22_gram1759_run64 : Option (Grid 12) := box27686_22_gram1759_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1759_run64_eq : (box27686_22_gram1759_run32.bind (run row27686Orientation.signs 25 0x716575a3a3826182a2718261762182a03270213086b996b896a561758193a98380739543914375a1957154715371a2714351)) = box27686_22_gram1759_run64 := by decide +kernel

private theorem box27686_22_gram1759_run : box27686_22_gram1757_right.bind (run row27686Orientation.signs 89 0x716575a3a3826182a2718261762182a03270213086b996b896a561758193a98380739543914375a1957154715371a2714351a0517051a6218621762187a082a03270a94098409740213061a5a375a1758493819382738073914375a154715371a2714351a051705187414031a62187a084a0849032709840a175a07380737653615275a1a4715471a27152714351a05170515431403187a084a0a375a175a073807375a1a4715471a3714371703187a06320) = box27686_22_gram1759_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x716575a3a3826182a2718261762182a03270213086b996b896a561758193a98380739543914375a1957154715371a2714351a0517051a6218621762187a082a03270a94098409740213061a5a375a1758493819382738073914375a154715371a2714351a051705187414031a62187a084a0849032709840a175a07380737653615275a1a4715471a27152714351a05170515431403187a084a0a375a175a073807375a1a4715471a3714371703187a06320 box27686_22_gram1759_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x716575a3a3826182a2718261762182a03270213086b996b896a561758193a98380739543914375a1957154715371a2714351a0517051a6218621762187a082a03270a94098409740213061a5a375a1758493819382738073914375a154715371a2714351a051705187414031a62187a084a0 box27686_22_gram1759_run32_eq (box27686_22_gram1759_run64_eq))

def box27686_22_gram1759 : Tree 12 := .close 89 0x716575a3a3826182a2718261762182a03270213086b996b896a561758193a98380739543914375a1957154715371a2714351a0517051a6218621762187a082a03270a94098409740213061a5a375a1758493819382738073914375a154715371a2714351a051705187414031a62187a084a0849032709840a175a07380737653615275a1a4715471a27152714351a05170515431403187a084a0a375a175a073807375a1a4715471a3714371703187a06320
private theorem box27686_22_gram1759_checked : box27686_22_gram1759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1757_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1759_run (by decide +kernel)

def box27686_22_gram1757 : Tree 12 := .split 27 0x8073602187a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031 1 7 (-82539853424831) box27686_22_gram1758 box27686_22_gram1759
private theorem box27686_22_gram1757_checked : box27686_22_gram1757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1756_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1757_run box27686_22_gram1757_left_eq box27686_22_gram1757_right_eq box27686_22_gram1758_checked box27686_22_gram1759_checked

private def box27686_22_gram1760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1756_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_22_gram1760_run0 : Option (Grid 12) := box27686_22_gram1760_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1760_run0_eq : (box27686_22_gram1756_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_22_gram1760_run0 := by decide +kernel

private theorem box27686_22_gram1760_run : box27686_22_gram1756_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_22_gram1760_run0 :=
  box27686_22_gram1760_run0_eq

def box27686_22_gram1760 : Tree 12 := .close 2 0xa1757531
private theorem box27686_22_gram1760_checked : box27686_22_gram1760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1756_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1760_run (by decide +kernel)

def box27686_22_gram1756 : Tree 12 := .split 7 0xa05150735371705184a775a1a471 3 7 (101378774236981) box27686_22_gram1757 box27686_22_gram1760
private theorem box27686_22_gram1756_checked : box27686_22_gram1756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1755_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1756_run box27686_22_gram1756_left_eq box27686_22_gram1756_right_eq box27686_22_gram1757_checked box27686_22_gram1760_checked

private def box27686_22_gram1761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1755_right.bind (run row27686Orientation.signs 1 0x71a5))).map Grid.toRows)
private def box27686_22_gram1761_run0 : Option (Grid 12) := box27686_22_gram1761_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1761_run0_eq : (box27686_22_gram1755_right.bind (run row27686Orientation.signs 1 0x71a5)) = box27686_22_gram1761_run0 := by decide +kernel

private theorem box27686_22_gram1761_run : box27686_22_gram1755_right.bind (run row27686Orientation.signs 1 0x71a5) = box27686_22_gram1761_run0 :=
  box27686_22_gram1761_run0_eq

def box27686_22_gram1761 : Tree 12 := .close 1 0x71a5
private theorem box27686_22_gram1761_checked : box27686_22_gram1761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1755_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1761_run (by decide +kernel)

def box27686_22_gram1755 : Tree 12 := .split 1 0x9731 1 10 (139583736444561) box27686_22_gram1756 box27686_22_gram1761
private theorem box27686_22_gram1755_checked : box27686_22_gram1755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1753_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1755_run box27686_22_gram1755_left_eq box27686_22_gram1755_right_eq box27686_22_gram1756_checked box27686_22_gram1761_checked

def box27686_22_gram1753 : Tree 12 := .split 14 0xa2732130321021303210213032102130321021303210217332717531 1 7 (-93948630028777) box27686_22_gram1754 box27686_22_gram1755
theorem box27686_22_gram1753_checked : box27686_22_gram1753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1713_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1753_run box27686_22_gram1753_left_eq box27686_22_gram1753_right_eq box27686_22_gram1754_checked box27686_22_gram1755_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
