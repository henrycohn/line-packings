module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1574_right.bind (run row27686Orientation.signs 2 0xa273a371))).map Grid.toRows)
private def box27686_19_gram1592_run0 : Option (Grid 12) := box27686_19_gram1592_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1592_run0_eq : (box27686_19_gram1574_right.bind (run row27686Orientation.signs 2 0xa273a371)) = box27686_19_gram1592_run0 := by decide +kernel

private theorem box27686_19_gram1592_run : box27686_19_gram1574_right.bind (run row27686Orientation.signs 2 0xa273a371) = box27686_19_gram1592_run0 :=
  box27686_19_gram1592_run0_eq

private def box27686_19_gram1592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1592_run0 0 0 1 7 (-58290243255845) false).map Grid.toRows)
private def box27686_19_gram1592_left : Option (Grid 12) := box27686_19_gram1592_leftRows.map Grid.ofRows
private theorem box27686_19_gram1592_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1592_run0 0 0 1 7 (-58290243255845) false = box27686_19_gram1592_left := by decide +kernel

private def box27686_19_gram1592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1592_run0 0 0 1 7 (-58290243255845) true).map Grid.toRows)
private def box27686_19_gram1592_right : Option (Grid 12) := box27686_19_gram1592_rightRows.map Grid.ofRows
private theorem box27686_19_gram1592_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1592_run0 0 0 1 7 (-58290243255845) true = box27686_19_gram1592_right := by decide +kernel

private def box27686_19_gram1593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1592_left.bind (run row27686Orientation.signs 30 0x43a76152a2715271a4515431403121305273a0738073327043a787a35371a45143517051543184a743a7a37575a1a4715471a3715371327175317031))).map Grid.toRows)
private def box27686_19_gram1593_run0 : Option (Grid 12) := box27686_19_gram1593_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1593_run0_eq : (box27686_19_gram1592_left.bind (run row27686Orientation.signs 30 0x43a76152a2715271a4515431403121305273a0738073327043a787a35371a45143517051543184a743a7a37575a1a4715471a3715371327175317031)) = box27686_19_gram1593_run0 := by decide +kernel

private theorem box27686_19_gram1593_run : box27686_19_gram1592_left.bind (run row27686Orientation.signs 30 0x43a76152a2715271a4515431403121305273a0738073327043a787a35371a45143517051543184a743a7a37575a1a4715471a3715371327175317031) = box27686_19_gram1593_run0 :=
  box27686_19_gram1593_run0_eq

private def box27686_19_gram1593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1593_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1593_left : Option (Grid 12) := box27686_19_gram1593_leftRows.map Grid.ofRows
private theorem box27686_19_gram1593_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1593_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1593_left := by decide +kernel

private def box27686_19_gram1593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1593_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1593_right : Option (Grid 12) := box27686_19_gram1593_rightRows.map Grid.ofRows
private theorem box27686_19_gram1593_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1593_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1593_right := by decide +kernel

private def box27686_19_gram1594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1593_left.bind (run row27686Orientation.signs 32 0x98b696759783975398439543957143518621762187a084a082a043a761a581939783a0739143804376a254715371a45143515431a62198a084a0a94061a5a375804375a154a1a471a271a051a62184a0))).map Grid.toRows)
private def box27686_19_gram1594_run0 : Option (Grid 12) := box27686_19_gram1594_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1594_run0_eq : (box27686_19_gram1593_left.bind (run row27686Orientation.signs 32 0x98b696759783975398439543957143518621762187a084a082a043a761a581939783a0739143804376a254715371a45143515431a62198a084a0a94061a5a375804375a154a1a471a271a051a62184a0)) = box27686_19_gram1594_run0 := by decide +kernel

private def box27686_19_gram1594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1594_run0.bind (run row27686Orientation.signs 8 0x98b69675978397539843954395714351))).map Grid.toRows)
private def box27686_19_gram1594_run32 : Option (Grid 12) := box27686_19_gram1594_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1594_run32_eq : (box27686_19_gram1594_run0.bind (run row27686Orientation.signs 8 0x98b69675978397539843954395714351)) = box27686_19_gram1594_run32 := by decide +kernel

private theorem box27686_19_gram1594_run : box27686_19_gram1593_left.bind (run row27686Orientation.signs 40 0x98b696759783975398439543957143518621762187a084a082a043a761a581939783a0739143804376a254715371a45143515431a62198a084a0a94061a5a375804375a154a1a471a271a051a62184a0) = box27686_19_gram1594_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b696759783975398439543957143518621762187a084a082a043a761a581939783a0739143804376a254715371a45143515431a62198a084a0a94061a5a375804375a154a1a471a271a051a62184a0 box27686_19_gram1594_run0_eq (box27686_19_gram1594_run32_eq)

def box27686_19_gram1594 : Tree 12 := .close 40 0x98b696759783975398439543957143518621762187a084a082a043a761a581939783a0739143804376a254715371a45143515431a62198a084a0a94061a5a375804375a154a1a471a271a051a62184a0
private theorem box27686_19_gram1594_checked : box27686_19_gram1594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1593_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1594_run (by decide +kernel)

private def box27686_19_gram1595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1593_right.bind (run row27686Orientation.signs 10 0x41a771a5a17575a1a4517531543143a771a5a471))).map Grid.toRows)
private def box27686_19_gram1595_run0 : Option (Grid 12) := box27686_19_gram1595_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1595_run0_eq : (box27686_19_gram1593_right.bind (run row27686Orientation.signs 10 0x41a771a5a17575a1a4517531543143a771a5a471)) = box27686_19_gram1595_run0 := by decide +kernel

private theorem box27686_19_gram1595_run : box27686_19_gram1593_right.bind (run row27686Orientation.signs 10 0x41a771a5a17575a1a4517531543143a771a5a471) = box27686_19_gram1595_run0 :=
  box27686_19_gram1595_run0_eq

def box27686_19_gram1595 : Tree 12 := .close 10 0x41a771a5a17575a1a4517531543143a771a5a471
private theorem box27686_19_gram1595_checked : box27686_19_gram1595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1593_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1595_run (by decide +kernel)

def box27686_19_gram1593 : Tree 12 := .split 30 0x43a76152a2715271a4515431403121305273a0738073327043a787a35371a45143517051543184a743a7a37575a1a4715471a3715371327175317031 1 10 (127148088925996) box27686_19_gram1594 box27686_19_gram1595
private theorem box27686_19_gram1593_checked : box27686_19_gram1593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1592_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1593_run box27686_19_gram1593_left_eq box27686_19_gram1593_right_eq box27686_19_gram1594_checked box27686_19_gram1595_checked

private def box27686_19_gram1596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1592_right.bind (run row27686Orientation.signs 12 0x32707051954184a732a775a1a4715471a371437187317031))).map Grid.toRows)
private def box27686_19_gram1596_run0 : Option (Grid 12) := box27686_19_gram1596_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1596_run0_eq : (box27686_19_gram1592_right.bind (run row27686Orientation.signs 12 0x32707051954184a732a775a1a4715471a371437187317031)) = box27686_19_gram1596_run0 := by decide +kernel

private theorem box27686_19_gram1596_run : box27686_19_gram1592_right.bind (run row27686Orientation.signs 12 0x32707051954184a732a775a1a4715471a371437187317031) = box27686_19_gram1596_run0 :=
  box27686_19_gram1596_run0_eq

private def box27686_19_gram1596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1596_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1596_left : Option (Grid 12) := box27686_19_gram1596_leftRows.map Grid.ofRows
private theorem box27686_19_gram1596_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1596_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1596_left := by decide +kernel

private def box27686_19_gram1596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1596_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1596_right : Option (Grid 12) := box27686_19_gram1596_rightRows.map Grid.ofRows
private theorem box27686_19_gram1596_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1596_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1596_right := by decide +kernel

private def box27686_19_gram1597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1596_left.bind (run row27686Orientation.signs 12 0x84a0327054717051403187a380a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_19_gram1597_run0 : Option (Grid 12) := box27686_19_gram1597_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1597_run0_eq : (box27686_19_gram1596_left.bind (run row27686Orientation.signs 12 0x84a0327054717051403187a380a3a07375a1a471a371a051)) = box27686_19_gram1597_run0 := by decide +kernel

private theorem box27686_19_gram1597_run : box27686_19_gram1596_left.bind (run row27686Orientation.signs 12 0x84a0327054717051403187a380a3a07375a1a471a371a051) = box27686_19_gram1597_run0 :=
  box27686_19_gram1597_run0_eq

private def box27686_19_gram1597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1597_run0 0 0 3 7 (106379365111458) false).map Grid.toRows)
private def box27686_19_gram1597_left : Option (Grid 12) := box27686_19_gram1597_leftRows.map Grid.ofRows
private theorem box27686_19_gram1597_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1597_run0 0 0 3 7 (106379365111458) false = box27686_19_gram1597_left := by decide +kernel

private def box27686_19_gram1597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1597_run0 0 0 3 7 (106379365111458) true).map Grid.toRows)
private def box27686_19_gram1597_right : Option (Grid 12) := box27686_19_gram1597_rightRows.map Grid.ofRows
private theorem box27686_19_gram1597_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1597_run0 0 0 3 7 (106379365111458) true = box27686_19_gram1597_right := by decide +kernel

private def box27686_19_gram1598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1597_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637598438621762184a082a061a597838573807376a287a195719741a62121306320819395439143615252a1a27140313270213043a732a787a35273a073a3715371703132709840))).map Grid.toRows)
private def box27686_19_gram1598_run0 : Option (Grid 12) := box27686_19_gram1598_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1598_run0_eq : (box27686_19_gram1597_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637598438621762184a082a061a597838573807376a287a195719741a62121306320819395439143615252a1a27140313270213043a732a787a35273a073a3715371703132709840)) = box27686_19_gram1598_run0 := by decide +kernel

private def box27686_19_gram1598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1598_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6967586756375984386217621))).map Grid.toRows)
private def box27686_19_gram1598_run32 : Option (Grid 12) := box27686_19_gram1598_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1598_run32_eq : (box27686_19_gram1598_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6967586756375984386217621)) = box27686_19_gram1598_run32 := by decide +kernel

private theorem box27686_19_gram1598_run : box27686_19_gram1597_left.bind (run row27686Orientation.signs 42 0x63b996b8b39898b696758675637598438621762184a082a061a597838573807376a287a195719741a62121306320819395439143615252a1a27140313270213043a732a787a35273a073a3715371703132709840) = box27686_19_gram1598_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b996b8b39898b696758675637598438621762184a082a061a597838573807376a287a195719741a62121306320819395439143615252a1a27140313270213043a732a787a35273a073a3715371703132709840 box27686_19_gram1598_run0_eq (box27686_19_gram1598_run32_eq)

def box27686_19_gram1598 : Tree 12 := .close 42 0x63b996b8b39898b696758675637598438621762184a082a061a597838573807376a287a195719741a62121306320819395439143615252a1a27140313270213043a732a787a35273a073a3715371703132709840
private theorem box27686_19_gram1598_checked : box27686_19_gram1598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1597_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1598_run (by decide +kernel)

private def box27686_19_gram1599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1597_right.bind (run row27686Orientation.signs 32 0x826182a086b996b896a561a598438043a621862184a082a0a9802130819398439543914390438043615252a1a271403184a03270a9409840213043a732a75273a0738073a371537132717031))).map Grid.toRows)
private def box27686_19_gram1599_run0 : Option (Grid 12) := box27686_19_gram1599_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1599_run0_eq : (box27686_19_gram1597_right.bind (run row27686Orientation.signs 32 0x826182a086b996b896a561a598438043a621862184a082a0a9802130819398439543914390438043615252a1a271403184a03270a9409840213043a732a75273a0738073a371537132717031)) = box27686_19_gram1599_run0 := by decide +kernel

private def box27686_19_gram1599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1599_run0.bind (run row27686Orientation.signs 6 0x826182a086b996b896a561a5))).map Grid.toRows)
private def box27686_19_gram1599_run32 : Option (Grid 12) := box27686_19_gram1599_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1599_run32_eq : (box27686_19_gram1599_run0.bind (run row27686Orientation.signs 6 0x826182a086b996b896a561a5)) = box27686_19_gram1599_run32 := by decide +kernel

private theorem box27686_19_gram1599_run : box27686_19_gram1597_right.bind (run row27686Orientation.signs 38 0x826182a086b996b896a561a598438043a621862184a082a0a9802130819398439543914390438043615252a1a271403184a03270a9409840213043a732a75273a0738073a371537132717031) = box27686_19_gram1599_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x826182a086b996b896a561a598438043a621862184a082a0a9802130819398439543914390438043615252a1a271403184a03270a9409840213043a732a75273a0738073a371537132717031 box27686_19_gram1599_run0_eq (box27686_19_gram1599_run32_eq)

def box27686_19_gram1599 : Tree 12 := .close 38 0x826182a086b996b896a561a598438043a621862184a082a0a9802130819398439543914390438043615252a1a271403184a03270a9409840213043a732a75273a0738073a371537132717031
private theorem box27686_19_gram1599_checked : box27686_19_gram1599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1597_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1599_run (by decide +kernel)

def box27686_19_gram1597 : Tree 12 := .split 12 0x84a0327054717051403187a380a3a07375a1a471a371a051 3 7 (106379365111458) box27686_19_gram1598 box27686_19_gram1599
private theorem box27686_19_gram1597_checked : box27686_19_gram1597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1596_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1597_run box27686_19_gram1597_left_eq box27686_19_gram1597_right_eq box27686_19_gram1598_checked box27686_19_gram1599_checked

private def box27686_19_gram1600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1596_right.bind (run row27686Orientation.signs 32 0x409884a798b686a5967587a38573807387a280a2a382a372a671957187618261762182a0327086b9967561758073975370a29571a271762198409540213061a58493a0515031a62198a084a03270a94080739753914376a2615252a154715371a271527170514031213043a732a787a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_19_gram1600_run0 : Option (Grid 12) := box27686_19_gram1600_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1600_run0_eq : (box27686_19_gram1596_right.bind (run row27686Orientation.signs 32 0x409884a798b686a5967587a38573807387a280a2a382a372a671957187618261762182a0327086b9967561758073975370a29571a271762198409540213061a58493a0515031a62198a084a03270a94080739753914376a2615252a154715371a271527170514031213043a732a787a3a07375a1a471a371a051)) = box27686_19_gram1600_run0 := by decide +kernel

private def box27686_19_gram1600_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1600_run0.bind (run row27686Orientation.signs 29 0x409884a798b686a5967587a38573807387a280a2a382a372a671957187618261762182a0327086b9967561758073975370a29571a27176219840))).map Grid.toRows)
private def box27686_19_gram1600_run32 : Option (Grid 12) := box27686_19_gram1600_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1600_run32_eq : (box27686_19_gram1600_run0.bind (run row27686Orientation.signs 29 0x409884a798b686a5967587a38573807387a280a2a382a372a671957187618261762182a0327086b9967561758073975370a29571a27176219840)) = box27686_19_gram1600_run32 := by decide +kernel

private theorem box27686_19_gram1600_run : box27686_19_gram1596_right.bind (run row27686Orientation.signs 61 0x409884a798b686a5967587a38573807387a280a2a382a372a671957187618261762182a0327086b9967561758073975370a29571a271762198409540213061a58493a0515031a62198a084a03270a94080739753914376a2615252a154715371a271527170514031213043a732a787a3a07375a1a471a371a051) = box27686_19_gram1600_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x409884a798b686a5967587a38573807387a280a2a382a372a671957187618261762182a0327086b9967561758073975370a29571a271762198409540213061a58493a0515031a62198a084a03270a94080739753914376a2615252a154715371a271527170514031213043a732a787a3a07375a1a471a371a051 box27686_19_gram1600_run0_eq (box27686_19_gram1600_run32_eq)

def box27686_19_gram1600 : Tree 12 := .close 61 0x409884a798b686a5967587a38573807387a280a2a382a372a671957187618261762182a0327086b9967561758073975370a29571a271762198409540213061a58493a0515031a62198a084a03270a94080739753914376a2615252a154715371a271527170514031213043a732a787a3a07375a1a471a371a051
private theorem box27686_19_gram1600_checked : box27686_19_gram1600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1596_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1600_run (by decide +kernel)

def box27686_19_gram1596 : Tree 12 := .split 12 0x32707051954184a732a775a1a4715471a371437187317031 1 10 (127148088925996) box27686_19_gram1597 box27686_19_gram1600
private theorem box27686_19_gram1596_checked : box27686_19_gram1596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1592_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1596_run box27686_19_gram1596_left_eq box27686_19_gram1596_right_eq box27686_19_gram1597_checked box27686_19_gram1600_checked

def box27686_19_gram1592 : Tree 12 := .split 2 0xa273a371 1 7 (-58290243255845) box27686_19_gram1593 box27686_19_gram1596
theorem box27686_19_gram1592_checked : box27686_19_gram1592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1574_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1592_run box27686_19_gram1592_left_eq box27686_19_gram1592_right_eq box27686_19_gram1593_checked box27686_19_gram1596_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
