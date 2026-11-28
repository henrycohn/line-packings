module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram2752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2734_right.bind (run row27686Orientation.signs 6 0xa2735073a371327175317031))).map Grid.toRows)
private def box27686_28_gram2752_run0 : Option (Grid 12) := box27686_28_gram2752_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2752_run0_eq : (box27686_28_gram2734_right.bind (run row27686Orientation.signs 6 0xa2735073a371327175317031)) = box27686_28_gram2752_run0 := by decide +kernel

private theorem box27686_28_gram2752_run : box27686_28_gram2734_right.bind (run row27686Orientation.signs 6 0xa2735073a371327175317031) = box27686_28_gram2752_run0 :=
  box27686_28_gram2752_run0_eq

private def box27686_28_gram2752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2752_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram2752_left : Option (Grid 12) := box27686_28_gram2752_leftRows.map Grid.ofRows
private theorem box27686_28_gram2752_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2752_run0 0 0 1 10 (130234429369519) false = box27686_28_gram2752_left := by decide +kernel

private def box27686_28_gram2752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2752_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram2752_right : Option (Grid 12) := box27686_28_gram2752_rightRows.map Grid.ofRows
private theorem box27686_28_gram2752_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2752_run0 0 0 1 10 (130234429369519) true = box27686_28_gram2752_right := by decide +kernel

private def box27686_28_gram2753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2752_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_28_gram2753_run0 : Option (Grid 12) := box27686_28_gram2753_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2753_run0_eq : (box27686_28_gram2752_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_28_gram2753_run0 := by decide +kernel

private theorem box27686_28_gram2753_run : box27686_28_gram2752_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_28_gram2753_run0 :=
  box27686_28_gram2753_run0_eq

private def box27686_28_gram2753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2753_run0 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram2753_left : Option (Grid 12) := box27686_28_gram2753_leftRows.map Grid.ofRows
private theorem box27686_28_gram2753_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2753_run0 0 0 1 7 (-62104447762052) false = box27686_28_gram2753_left := by decide +kernel

private def box27686_28_gram2753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2753_run0 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram2753_right : Option (Grid 12) := box27686_28_gram2753_rightRows.map Grid.ofRows
private theorem box27686_28_gram2753_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2753_run0 0 0 1 7 (-62104447762052) true = box27686_28_gram2753_right := by decide +kernel

private def box27686_28_gram2754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2753_left.bind (run row27686Orientation.signs 4 0x753171a575a17531))).map Grid.toRows)
private def box27686_28_gram2754_run0 : Option (Grid 12) := box27686_28_gram2754_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2754_run0_eq : (box27686_28_gram2753_left.bind (run row27686Orientation.signs 4 0x753171a575a17531)) = box27686_28_gram2754_run0 := by decide +kernel

private theorem box27686_28_gram2754_run : box27686_28_gram2753_left.bind (run row27686Orientation.signs 4 0x753171a575a17531) = box27686_28_gram2754_run0 :=
  box27686_28_gram2754_run0_eq

def box27686_28_gram2754 : Tree 12 := .close 4 0x753171a575a17531
private theorem box27686_28_gram2754_checked : box27686_28_gram2754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2753_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2754_run (by decide +kernel)

private def box27686_28_gram2755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2753_right.bind (run row27686Orientation.signs 32 0x804384a0804384a0804384a0804384a063208043602184a08043615252a15271403184a0213080434351a0519541503184a03270849380736072547153717051403198a0a94043a787a3a073807375a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram2755_run0 : Option (Grid 12) := box27686_28_gram2755_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2755_run0_eq : (box27686_28_gram2753_right.bind (run row27686Orientation.signs 32 0x804384a0804384a0804384a0804384a063208043602184a08043615252a15271403184a0213080434351a0519541503184a03270849380736072547153717051403198a0a94043a787a3a073807375a1a471a3717031)) = box27686_28_gram2755_run0 := by decide +kernel

private def box27686_28_gram2755_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2755_run0.bind (run row27686Orientation.signs 11 0x804384a0804384a0804384a0804384a0632080436021))).map Grid.toRows)
private def box27686_28_gram2755_run32 : Option (Grid 12) := box27686_28_gram2755_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2755_run32_eq : (box27686_28_gram2755_run0.bind (run row27686Orientation.signs 11 0x804384a0804384a0804384a0804384a0632080436021)) = box27686_28_gram2755_run32 := by decide +kernel

private theorem box27686_28_gram2755_run : box27686_28_gram2753_right.bind (run row27686Orientation.signs 43 0x804384a0804384a0804384a0804384a063208043602184a08043615252a15271403184a0213080434351a0519541503184a03270849380736072547153717051403198a0a94043a787a3a073807375a1a471a3717031) = box27686_28_gram2755_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x804384a0804384a0804384a0804384a063208043602184a08043615252a15271403184a0213080434351a0519541503184a03270849380736072547153717051403198a0a94043a787a3a073807375a1a471a3717031 box27686_28_gram2755_run0_eq (box27686_28_gram2755_run32_eq)

private def box27686_28_gram2755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2755_run32 0 0 3 7 (109169274574467) false).map Grid.toRows)
private def box27686_28_gram2755_left : Option (Grid 12) := box27686_28_gram2755_leftRows.map Grid.ofRows
private theorem box27686_28_gram2755_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2755_run32 0 0 3 7 (109169274574467) false = box27686_28_gram2755_left := by decide +kernel

private def box27686_28_gram2755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2755_run32 0 0 3 7 (109169274574467) true).map Grid.toRows)
private def box27686_28_gram2755_right : Option (Grid 12) := box27686_28_gram2755_rightRows.map Grid.ofRows
private theorem box27686_28_gram2755_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2755_run32 0 0 3 7 (109169274574467) true = box27686_28_gram2755_right := by decide +kernel

private def box27686_28_gram2756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2755_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967598438621762184a082a086b996756175984380439541762184a0975376539543914380436352615252a1a2712130632043a732a75273a371537132709840))).map Grid.toRows)
private def box27686_28_gram2756_run0 : Option (Grid 12) := box27686_28_gram2756_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2756_run0_eq : (box27686_28_gram2755_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967598438621762184a082a086b996756175984380439541762184a0975376539543914380436352615252a1a2712130632043a732a75273a371537132709840)) = box27686_28_gram2756_run0 := by decide +kernel

private def box27686_28_gram2756_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2756_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_28_gram2756_run32 : Option (Grid 12) := box27686_28_gram2756_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2756_run32_eq : (box27686_28_gram2756_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_28_gram2756_run32 := by decide +kernel

private theorem box27686_28_gram2756_run : box27686_28_gram2755_left.bind (run row27686Orientation.signs 35 0x86b996b898b6967598438621762184a082a086b996756175984380439541762184a0975376539543914380436352615252a1a2712130632043a732a75273a371537132709840) = box27686_28_gram2756_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b898b6967598438621762184a082a086b996756175984380439541762184a0975376539543914380436352615252a1a2712130632043a732a75273a371537132709840 box27686_28_gram2756_run0_eq (box27686_28_gram2756_run32_eq)

def box27686_28_gram2756 : Tree 12 := .close 35 0x86b996b898b6967598438621762184a082a086b996756175984380439541762184a0975376539543914380436352615252a1a2712130632043a732a75273a371537132709840
private theorem box27686_28_gram2756_checked : box27686_28_gram2756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2755_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2756_run (by decide +kernel)

private def box27686_28_gram2757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2755_right.bind (run row27686Orientation.signs 32 0x409898b69675984390438043957140318621762184a082a09540213086b943a7967561758493a073975398439543914390438043a271a451a3519541543150314031762184a032709840213043a732a7a375a07376539143804363526152a37153714371527132717531703184a0))).map Grid.toRows)
private def box27686_28_gram2757_run0 : Option (Grid 12) := box27686_28_gram2757_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2757_run0_eq : (box27686_28_gram2755_right.bind (run row27686Orientation.signs 32 0x409898b69675984390438043957140318621762184a082a09540213086b943a7967561758493a073975398439543914390438043a271a451a3519541543150314031762184a032709840213043a732a7a375a07376539143804363526152a37153714371527132717531703184a0)) = box27686_28_gram2757_run0 := by decide +kernel

private def box27686_28_gram2757_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2757_run0.bind (run row27686Orientation.signs 23 0x409898b69675984390438043957140318621762184a082a09540213086b943a7967561758493a073975398439543))).map Grid.toRows)
private def box27686_28_gram2757_run32 : Option (Grid 12) := box27686_28_gram2757_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2757_run32_eq : (box27686_28_gram2757_run0.bind (run row27686Orientation.signs 23 0x409898b69675984390438043957140318621762184a082a09540213086b943a7967561758493a073975398439543)) = box27686_28_gram2757_run32 := by decide +kernel

private theorem box27686_28_gram2757_run : box27686_28_gram2755_right.bind (run row27686Orientation.signs 55 0x409898b69675984390438043957140318621762184a082a09540213086b943a7967561758493a073975398439543914390438043a271a451a3519541543150314031762184a032709840213043a732a7a375a07376539143804363526152a37153714371527132717531703184a0) = box27686_28_gram2757_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x409898b69675984390438043957140318621762184a082a09540213086b943a7967561758493a073975398439543914390438043a271a451a3519541543150314031762184a032709840213043a732a7a375a07376539143804363526152a37153714371527132717531703184a0 box27686_28_gram2757_run0_eq (box27686_28_gram2757_run32_eq)

def box27686_28_gram2757 : Tree 12 := .close 55 0x409898b69675984390438043957140318621762184a082a09540213086b943a7967561758493a073975398439543914390438043a271a451a3519541543150314031762184a032709840213043a732a7a375a07376539143804363526152a37153714371527132717531703184a0
private theorem box27686_28_gram2757_checked : box27686_28_gram2757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2755_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2757_run (by decide +kernel)

def box27686_28_gram2755 : Tree 12 := .split 43 0x804384a0804384a0804384a0804384a063208043602184a08043615252a15271403184a0213080434351a0519541503184a03270849380736072547153717051403198a0a94043a787a3a073807375a1a471a3717031 3 7 (109169274574467) box27686_28_gram2756 box27686_28_gram2757
private theorem box27686_28_gram2755_checked : box27686_28_gram2755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2753_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2755_run box27686_28_gram2755_left_eq box27686_28_gram2755_right_eq box27686_28_gram2756_checked box27686_28_gram2757_checked

def box27686_28_gram2753 : Tree 12 := .split 1 0xa051 1 7 (-62104447762052) box27686_28_gram2754 box27686_28_gram2755
private theorem box27686_28_gram2753_checked : box27686_28_gram2753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2752_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2753_run box27686_28_gram2753_left_eq box27686_28_gram2753_right_eq box27686_28_gram2754_checked box27686_28_gram2755_checked

private def box27686_28_gram2758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2752_right.bind (run row27686Orientation.signs 13 0x60212130321021303210213032102130321032a7a351537175a1))).map Grid.toRows)
private def box27686_28_gram2758_run0 : Option (Grid 12) := box27686_28_gram2758_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2758_run0_eq : (box27686_28_gram2752_right.bind (run row27686Orientation.signs 13 0x60212130321021303210213032102130321032a7a351537175a1)) = box27686_28_gram2758_run0 := by decide +kernel

private theorem box27686_28_gram2758_run : box27686_28_gram2752_right.bind (run row27686Orientation.signs 13 0x60212130321021303210213032102130321032a7a351537175a1) = box27686_28_gram2758_run0 :=
  box27686_28_gram2758_run0_eq

private def box27686_28_gram2758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2758_run0 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram2758_left : Option (Grid 12) := box27686_28_gram2758_leftRows.map Grid.ofRows
private theorem box27686_28_gram2758_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2758_run0 0 0 1 7 (-62104447762052) false = box27686_28_gram2758_left := by decide +kernel

private def box27686_28_gram2758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2758_run0 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram2758_right : Option (Grid 12) := box27686_28_gram2758_rightRows.map Grid.ofRows
private theorem box27686_28_gram2758_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2758_run0 0 0 1 7 (-62104447762052) true = box27686_28_gram2758_right := by decide +kernel

private def box27686_28_gram2759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2758_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_28_gram2759_run0 : Option (Grid 12) := box27686_28_gram2759_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2759_run0_eq : (box27686_28_gram2758_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_28_gram2759_run0 := by decide +kernel

private theorem box27686_28_gram2759_run : box27686_28_gram2758_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_28_gram2759_run0 :=
  box27686_28_gram2759_run0_eq

def box27686_28_gram2759 : Tree 12 := .close 2 0xa1757531
private theorem box27686_28_gram2759_checked : box27686_28_gram2759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2758_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2759_run (by decide +kernel)

private def box27686_28_gram2760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2758_right.bind (run row27686Orientation.signs 32 0x649060a996b890a8a09898b6a98380a2a38296716471826186217621602182a086b996b898b661a5a372a6719671a271a62186217621213086b998b661a59753a671967182618621762198a082a032a0a940954086b961a596759753a6719571a2714031762198a0a9409540213082a732a7617587a39143a3514351a0515031403176213270213097537653647263526152547153715271427143517051954132702130632032a78073607275a154a142a1a4715471a3714371a27170517031))).map Grid.toRows)
private def box27686_28_gram2760_run0 : Option (Grid 12) := box27686_28_gram2760_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2760_run0_eq : (box27686_28_gram2758_right.bind (run row27686Orientation.signs 32 0x649060a996b890a8a09898b6a98380a2a38296716471826186217621602182a086b996b898b661a5a372a6719671a271a62186217621213086b998b661a59753a671967182618621762198a082a032a0a940954086b961a596759753a6719571a2714031762198a0a9409540213082a732a7617587a39143a3514351a0515031403176213270213097537653647263526152547153715271427143517051954132702130632032a78073607275a154a142a1a4715471a3714371a27170517031)) = box27686_28_gram2760_run0 := by decide +kernel

private def box27686_28_gram2760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2760_run0.bind (run row27686Orientation.signs 32 0x649060a996b890a8a09898b6a98380a2a38296716471826186217621602182a086b996b898b661a5a372a6719671a271a62186217621213086b998b661a59753a671967182618621762198a082a032a0a940954086b961a596759753a6719571a2714031762198a0a9409540213082a732a7617587a39143a3514351a0515031))).map Grid.toRows)
private def box27686_28_gram2760_run32 : Option (Grid 12) := box27686_28_gram2760_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2760_run32_eq : (box27686_28_gram2760_run0.bind (run row27686Orientation.signs 32 0x649060a996b890a8a09898b6a98380a2a38296716471826186217621602182a086b996b898b661a5a372a6719671a271a62186217621213086b998b661a59753a671967182618621762198a082a032a0a940954086b961a596759753a6719571a2714031762198a0a9409540213082a732a7617587a39143a3514351a0515031)) = box27686_28_gram2760_run32 := by decide +kernel

private def box27686_28_gram2760_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2760_run32.bind (run row27686Orientation.signs 32 0x649060a996b890a8a09898b6a98380a2a38296716471826186217621602182a086b996b898b661a5a372a6719671a271a62186217621213086b998b661a59753))).map Grid.toRows)
private def box27686_28_gram2760_run64 : Option (Grid 12) := box27686_28_gram2760_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2760_run64_eq : (box27686_28_gram2760_run32.bind (run row27686Orientation.signs 32 0x649060a996b890a8a09898b6a98380a2a38296716471826186217621602182a086b996b898b661a5a372a6719671a271a62186217621213086b998b661a59753)) = box27686_28_gram2760_run64 := by decide +kernel

private theorem box27686_28_gram2760_run : box27686_28_gram2758_right.bind (run row27686Orientation.signs 96 0x649060a996b890a8a09898b6a98380a2a38296716471826186217621602182a086b996b898b661a5a372a6719671a271a62186217621213086b998b661a59753a671967182618621762198a082a032a0a940954086b961a596759753a6719571a2714031762198a0a9409540213082a732a7617587a39143a3514351a0515031403176213270213097537653647263526152547153715271427143517051954132702130632032a78073607275a154a142a1a4715471a3714371a27170517031) = box27686_28_gram2760_run64 :=
  run_from_eq row27686Orientation.signs 32 64 0x649060a996b890a8a09898b6a98380a2a38296716471826186217621602182a086b996b898b661a5a372a6719671a271a62186217621213086b998b661a59753a671967182618621762198a082a032a0a940954086b961a596759753a6719571a2714031762198a0a9409540213082a732a7617587a39143a3514351a0515031403176213270213097537653647263526152547153715271427143517051954132702130632032a78073607275a154a142a1a4715471a3714371a27170517031 box27686_28_gram2760_run0_eq (run_from_eq row27686Orientation.signs 32 32 0x649060a996b890a8a09898b6a98380a2a38296716471826186217621602182a086b996b898b661a5a372a6719671a271a62186217621213086b998b661a59753a671967182618621762198a082a032a0a940954086b961a596759753a6719571a2714031762198a0a9409540213082a732a7617587a39143a3514351a0515031 box27686_28_gram2760_run32_eq (box27686_28_gram2760_run64_eq))

def box27686_28_gram2760 : Tree 12 := .close 96 0x649060a996b890a8a09898b6a98380a2a38296716471826186217621602182a086b996b898b661a5a372a6719671a271a62186217621213086b998b661a59753a671967182618621762198a082a032a0a940954086b961a596759753a6719571a2714031762198a0a9409540213082a732a7617587a39143a3514351a0515031403176213270213097537653647263526152547153715271427143517051954132702130632032a78073607275a154a142a1a4715471a3714371a27170517031
private theorem box27686_28_gram2760_checked : box27686_28_gram2760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2758_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2760_run (by decide +kernel)

def box27686_28_gram2758 : Tree 12 := .split 13 0x60212130321021303210213032102130321032a7a351537175a1 1 7 (-62104447762052) box27686_28_gram2759 box27686_28_gram2760
private theorem box27686_28_gram2758_checked : box27686_28_gram2758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2752_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2758_run box27686_28_gram2758_left_eq box27686_28_gram2758_right_eq box27686_28_gram2759_checked box27686_28_gram2760_checked

def box27686_28_gram2752 : Tree 12 := .split 6 0xa2735073a371327175317031 1 10 (130234429369519) box27686_28_gram2753 box27686_28_gram2758
theorem box27686_28_gram2752_checked : box27686_28_gram2752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2734_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2752_run box27686_28_gram2752_left_eq box27686_28_gram2752_right_eq box27686_28_gram2753_checked box27686_28_gram2758_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
