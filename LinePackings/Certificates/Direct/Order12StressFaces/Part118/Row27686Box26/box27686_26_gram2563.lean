module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram2563_run : box27686_26_gram2547_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2547_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2547_right

private def box27686_26_gram2563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2547_right 0 0 1 7 (-40212193666883) false).map Grid.toRows)
private def box27686_26_gram2563_left : Option (Grid 12) := box27686_26_gram2563_leftRows.map Grid.ofRows
private theorem box27686_26_gram2563_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2547_right 0 0 1 7 (-40212193666883) false = box27686_26_gram2563_left := by decide +kernel

private def box27686_26_gram2563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2547_right 0 0 1 7 (-40212193666883) true).map Grid.toRows)
private def box27686_26_gram2563_right : Option (Grid 12) := box27686_26_gram2563_rightRows.map Grid.ofRows
private theorem box27686_26_gram2563_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2547_right 0 0 1 7 (-40212193666883) true = box27686_26_gram2563_right := by decide +kernel

private def box27686_26_gram2564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2563_left.bind (run row27686Orientation.signs 11 0x21303210a271a051213032102130504375a143713271))).map Grid.toRows)
private def box27686_26_gram2564_run0 : Option (Grid 12) := box27686_26_gram2564_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2564_run0_eq : (box27686_26_gram2563_left.bind (run row27686Orientation.signs 11 0x21303210a271a051213032102130504375a143713271)) = box27686_26_gram2564_run0 := by decide +kernel

private theorem box27686_26_gram2564_run : box27686_26_gram2563_left.bind (run row27686Orientation.signs 11 0x21303210a271a051213032102130504375a143713271) = box27686_26_gram2564_run0 :=
  box27686_26_gram2564_run0_eq

private def box27686_26_gram2564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2564_run0 0 0 3 7 (126232936708885) false).map Grid.toRows)
private def box27686_26_gram2564_left : Option (Grid 12) := box27686_26_gram2564_leftRows.map Grid.ofRows
private theorem box27686_26_gram2564_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2564_run0 0 0 3 7 (126232936708885) false = box27686_26_gram2564_left := by decide +kernel

private def box27686_26_gram2564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2564_run0 0 0 3 7 (126232936708885) true).map Grid.toRows)
private def box27686_26_gram2564_right : Option (Grid 12) := box27686_26_gram2564_rightRows.map Grid.ofRows
private theorem box27686_26_gram2564_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2564_run0 0 0 3 7 (126232936708885) true = box27686_26_gram2564_right := by decide +kernel

private def box27686_26_gram2565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2564_left.bind (run row27686Orientation.signs 5 0x503187a3a37153717031))).map Grid.toRows)
private def box27686_26_gram2565_run0 : Option (Grid 12) := box27686_26_gram2565_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2565_run0_eq : (box27686_26_gram2564_left.bind (run row27686Orientation.signs 5 0x503187a3a37153717031)) = box27686_26_gram2565_run0 := by decide +kernel

private theorem box27686_26_gram2565_run : box27686_26_gram2564_left.bind (run row27686Orientation.signs 5 0x503187a3a37153717031) = box27686_26_gram2565_run0 :=
  box27686_26_gram2565_run0_eq

private def box27686_26_gram2565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2565_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram2565_left : Option (Grid 12) := box27686_26_gram2565_leftRows.map Grid.ofRows
private theorem box27686_26_gram2565_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2565_run0 0 0 1 10 (106910469005980) false = box27686_26_gram2565_left := by decide +kernel

private def box27686_26_gram2565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2565_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram2565_right : Option (Grid 12) := box27686_26_gram2565_rightRows.map Grid.ofRows
private theorem box27686_26_gram2565_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2565_run0 0 0 1 10 (106910469005980) true = box27686_26_gram2565_right := by decide +kernel

private def box27686_26_gram2566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2565_left.bind (run row27686Orientation.signs 8 0x87a14051817387a154a152a1a471a051))).map Grid.toRows)
private def box27686_26_gram2566_run0 : Option (Grid 12) := box27686_26_gram2566_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2566_run0_eq : (box27686_26_gram2565_left.bind (run row27686Orientation.signs 8 0x87a14051817387a154a152a1a471a051)) = box27686_26_gram2566_run0 := by decide +kernel

private theorem box27686_26_gram2566_run : box27686_26_gram2565_left.bind (run row27686Orientation.signs 8 0x87a14051817387a154a152a1a471a051) = box27686_26_gram2566_run0 :=
  box27686_26_gram2566_run0_eq

private def box27686_26_gram2566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2566_run0 0 0 1 7 (-46477144449161) false).map Grid.toRows)
private def box27686_26_gram2566_left : Option (Grid 12) := box27686_26_gram2566_leftRows.map Grid.ofRows
private theorem box27686_26_gram2566_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2566_run0 0 0 1 7 (-46477144449161) false = box27686_26_gram2566_left := by decide +kernel

private def box27686_26_gram2566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2566_run0 0 0 1 7 (-46477144449161) true).map Grid.toRows)
private def box27686_26_gram2566_right : Option (Grid 12) := box27686_26_gram2566_rightRows.map Grid.ofRows
private theorem box27686_26_gram2566_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2566_run0 0 0 1 7 (-46477144449161) true = box27686_26_gram2566_right := by decide +kernel

private def box27686_26_gram2567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2566_left.bind (run row27686Orientation.signs 32 0x86b996b896758675978387a1854176218490984081737692615252a14081957185715271923184a092a08490a980a94021308073914387a175a1a47184713271a0717051973187317031))).map Grid.toRows)
private def box27686_26_gram2567_run0 : Option (Grid 12) := box27686_26_gram2567_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2567_run0_eq : (box27686_26_gram2566_left.bind (run row27686Orientation.signs 32 0x86b996b896758675978387a1854176218490984081737692615252a14081957185715271923184a092a08490a980a94021308073914387a175a1a47184713271a0717051973187317031)) = box27686_26_gram2567_run0 := by decide +kernel

private def box27686_26_gram2567_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2567_run0.bind (run row27686Orientation.signs 5 0x86b996b8967586759783))).map Grid.toRows)
private def box27686_26_gram2567_run32 : Option (Grid 12) := box27686_26_gram2567_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2567_run32_eq : (box27686_26_gram2567_run0.bind (run row27686Orientation.signs 5 0x86b996b8967586759783)) = box27686_26_gram2567_run32 := by decide +kernel

private theorem box27686_26_gram2567_run : box27686_26_gram2566_left.bind (run row27686Orientation.signs 37 0x86b996b896758675978387a1854176218490984081737692615252a14081957185715271923184a092a08490a980a94021308073914387a175a1a47184713271a0717051973187317031) = box27686_26_gram2567_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b896758675978387a1854176218490984081737692615252a14081957185715271923184a092a08490a980a94021308073914387a175a1a47184713271a0717051973187317031 box27686_26_gram2567_run0_eq (box27686_26_gram2567_run32_eq)

def box27686_26_gram2567 : Tree 12 := .close 37 0x86b996b896758675978387a1854176218490984081737692615252a14081957185715271923184a092a08490a980a94021308073914387a175a1a47184713271a0717051973187317031
private theorem box27686_26_gram2567_checked : box27686_26_gram2567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2566_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2567_run (by decide +kernel)

private def box27686_26_gram2568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2566_right.bind (run row27686Orientation.signs 32 0x8621618086b996b896758675617581738073607395718571827185418621762182a0849098402130632061a5978376a287a195419731a62184a0849032709840213081738073914390436072615287a1547152717051403184a0327043a78173a073807375a1a471a37163714371a27187317031))).map Grid.toRows)
private def box27686_26_gram2568_run0 : Option (Grid 12) := box27686_26_gram2568_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2568_run0_eq : (box27686_26_gram2566_right.bind (run row27686Orientation.signs 32 0x8621618086b996b896758675617581738073607395718571827185418621762182a0849098402130632061a5978376a287a195419731a62184a0849032709840213081738073914390436072615287a1547152717051403184a0327043a78173a073807375a1a471a37163714371a27187317031)) = box27686_26_gram2568_run0 := by decide +kernel

private def box27686_26_gram2568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2568_run0.bind (run row27686Orientation.signs 26 0x8621618086b996b896758675617581738073607395718571827185418621762182a0849098402130632061a5978376a287a19541))).map Grid.toRows)
private def box27686_26_gram2568_run32 : Option (Grid 12) := box27686_26_gram2568_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2568_run32_eq : (box27686_26_gram2568_run0.bind (run row27686Orientation.signs 26 0x8621618086b996b896758675617581738073607395718571827185418621762182a0849098402130632061a5978376a287a19541)) = box27686_26_gram2568_run32 := by decide +kernel

private theorem box27686_26_gram2568_run : box27686_26_gram2566_right.bind (run row27686Orientation.signs 58 0x8621618086b996b896758675617581738073607395718571827185418621762182a0849098402130632061a5978376a287a195419731a62184a0849032709840213081738073914390436072615287a1547152717051403184a0327043a78173a073807375a1a471a37163714371a27187317031) = box27686_26_gram2568_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x8621618086b996b896758675617581738073607395718571827185418621762182a0849098402130632061a5978376a287a195419731a62184a0849032709840213081738073914390436072615287a1547152717051403184a0327043a78173a073807375a1a471a37163714371a27187317031 box27686_26_gram2568_run0_eq (box27686_26_gram2568_run32_eq)

def box27686_26_gram2568 : Tree 12 := .close 58 0x8621618086b996b896758675617581738073607395718571827185418621762182a0849098402130632061a5978376a287a195419731a62184a0849032709840213081738073914390436072615287a1547152717051403184a0327043a78173a073807375a1a471a37163714371a27187317031
private theorem box27686_26_gram2568_checked : box27686_26_gram2568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2566_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2568_run (by decide +kernel)

def box27686_26_gram2566 : Tree 12 := .split 8 0x87a14051817387a154a152a1a471a051 1 7 (-46477144449161) box27686_26_gram2567 box27686_26_gram2568
private theorem box27686_26_gram2566_checked : box27686_26_gram2566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2565_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2566_run box27686_26_gram2566_left_eq box27686_26_gram2566_right_eq box27686_26_gram2567_checked box27686_26_gram2568_checked

private def box27686_26_gram2569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2565_right.bind (run row27686Orientation.signs 19 0x4051503198a084a03270a94087a1547153717051405187a3a073807375a154a1a471a371a051))).map Grid.toRows)
private def box27686_26_gram2569_run0 : Option (Grid 12) := box27686_26_gram2569_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2569_run0_eq : (box27686_26_gram2565_right.bind (run row27686Orientation.signs 19 0x4051503198a084a03270a94087a1547153717051405187a3a073807375a154a1a471a371a051)) = box27686_26_gram2569_run0 := by decide +kernel

private theorem box27686_26_gram2569_run : box27686_26_gram2565_right.bind (run row27686Orientation.signs 19 0x4051503198a084a03270a94087a1547153717051405187a3a073807375a154a1a471a371a051) = box27686_26_gram2569_run0 :=
  box27686_26_gram2569_run0_eq

private def box27686_26_gram2569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2569_run0 0 0 1 7 (-46477144449161) false).map Grid.toRows)
private def box27686_26_gram2569_left : Option (Grid 12) := box27686_26_gram2569_leftRows.map Grid.ofRows
private theorem box27686_26_gram2569_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2569_run0 0 0 1 7 (-46477144449161) false = box27686_26_gram2569_left := by decide +kernel

private def box27686_26_gram2569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2569_run0 0 0 1 7 (-46477144449161) true).map Grid.toRows)
private def box27686_26_gram2569_right : Option (Grid 12) := box27686_26_gram2569_rightRows.map Grid.ofRows
private theorem box27686_26_gram2569_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2569_run0 0 0 1 7 (-46477144449161) true = box27686_26_gram2569_right := by decide +kernel

private def box27686_26_gram2570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2569_left.bind (run row27686Orientation.signs 32 0x76217680213086b996b898b69675617560739753984380438621762184a082a032702130804360726352615295715371a27152714351705140519541543198a084a032702130632043a76075a0738073914387a175a1a4715471a3716371437132717651705175317031))).map Grid.toRows)
private def box27686_26_gram2570_run0 : Option (Grid 12) := box27686_26_gram2570_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2570_run0_eq : (box27686_26_gram2569_left.bind (run row27686Orientation.signs 32 0x76217680213086b996b898b69675617560739753984380438621762184a082a032702130804360726352615295715371a27152714351705140519541543198a084a032702130632043a76075a0738073914387a175a1a4715471a3716371437132717651705175317031)) = box27686_26_gram2570_run0 := by decide +kernel

private def box27686_26_gram2570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2570_run0.bind (run row27686Orientation.signs 21 0x76217680213086b996b898b69675617560739753984380438621762184a082a032702130804360726352))).map Grid.toRows)
private def box27686_26_gram2570_run32 : Option (Grid 12) := box27686_26_gram2570_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2570_run32_eq : (box27686_26_gram2570_run0.bind (run row27686Orientation.signs 21 0x76217680213086b996b898b69675617560739753984380438621762184a082a032702130804360726352)) = box27686_26_gram2570_run32 := by decide +kernel

private theorem box27686_26_gram2570_run : box27686_26_gram2569_left.bind (run row27686Orientation.signs 53 0x76217680213086b996b898b69675617560739753984380438621762184a082a032702130804360726352615295715371a27152714351705140519541543198a084a032702130632043a76075a0738073914387a175a1a4715471a3716371437132717651705175317031) = box27686_26_gram2570_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x76217680213086b996b898b69675617560739753984380438621762184a082a032702130804360726352615295715371a27152714351705140519541543198a084a032702130632043a76075a0738073914387a175a1a4715471a3716371437132717651705175317031 box27686_26_gram2570_run0_eq (box27686_26_gram2570_run32_eq)

def box27686_26_gram2570 : Tree 12 := .close 53 0x76217680213086b996b898b69675617560739753984380438621762184a082a032702130804360726352615295715371a27152714351705140519541543198a084a032702130632043a76075a0738073914387a175a1a4715471a3716371437132717651705175317031
private theorem box27686_26_gram2570_checked : box27686_26_gram2570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2569_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2570_run (by decide +kernel)

private def box27686_26_gram2571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2569_right.bind (run row27686Orientation.signs 32 0x108381a280a2a2718261213086b996b896758675617585939753954185418621762182a08490327098402130a072615252a1957154715371527170519741403184a084903270213032a7a07380739143904376a275a1a471a3714371a27170517031))).map Grid.toRows)
private def box27686_26_gram2571_run0 : Option (Grid 12) := box27686_26_gram2571_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2571_run0_eq : (box27686_26_gram2569_right.bind (run row27686Orientation.signs 32 0x108381a280a2a2718261213086b996b896758675617585939753954185418621762182a08490327098402130a072615252a1957154715371527170519741403184a084903270213032a7a07380739143904376a275a1a471a3714371a27170517031)) = box27686_26_gram2571_run0 := by decide +kernel

private def box27686_26_gram2571_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2571_run0.bind (run row27686Orientation.signs 17 0x108381a280a2a2718261213086b996b8967586756175859397539541854186217621))).map Grid.toRows)
private def box27686_26_gram2571_run32 : Option (Grid 12) := box27686_26_gram2571_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2571_run32_eq : (box27686_26_gram2571_run0.bind (run row27686Orientation.signs 17 0x108381a280a2a2718261213086b996b8967586756175859397539541854186217621)) = box27686_26_gram2571_run32 := by decide +kernel

private theorem box27686_26_gram2571_run : box27686_26_gram2569_right.bind (run row27686Orientation.signs 49 0x108381a280a2a2718261213086b996b896758675617585939753954185418621762182a08490327098402130a072615252a1957154715371527170519741403184a084903270213032a7a07380739143904376a275a1a471a3714371a27170517031) = box27686_26_gram2571_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x108381a280a2a2718261213086b996b896758675617585939753954185418621762182a08490327098402130a072615252a1957154715371527170519741403184a084903270213032a7a07380739143904376a275a1a471a3714371a27170517031 box27686_26_gram2571_run0_eq (box27686_26_gram2571_run32_eq)

def box27686_26_gram2571 : Tree 12 := .close 49 0x108381a280a2a2718261213086b996b896758675617585939753954185418621762182a08490327098402130a072615252a1957154715371527170519741403184a084903270213032a7a07380739143904376a275a1a471a3714371a27170517031
private theorem box27686_26_gram2571_checked : box27686_26_gram2571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2569_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2571_run (by decide +kernel)

def box27686_26_gram2569 : Tree 12 := .split 19 0x4051503198a084a03270a94087a1547153717051405187a3a073807375a154a1a471a371a051 1 7 (-46477144449161) box27686_26_gram2570 box27686_26_gram2571
private theorem box27686_26_gram2569_checked : box27686_26_gram2569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2565_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2569_run box27686_26_gram2569_left_eq box27686_26_gram2569_right_eq box27686_26_gram2570_checked box27686_26_gram2571_checked

def box27686_26_gram2565 : Tree 12 := .split 5 0x503187a3a37153717031 1 10 (106910469005980) box27686_26_gram2566 box27686_26_gram2569
private theorem box27686_26_gram2565_checked : box27686_26_gram2565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2564_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2565_run box27686_26_gram2565_left_eq box27686_26_gram2565_right_eq box27686_26_gram2566_checked box27686_26_gram2569_checked

private def box27686_26_gram2572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2564_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759541973154318621762182a0983021303210617580739143904387a176214390904387a2615282a1a2715271405182a0213082a7a073807350735471a371437132717651873175317031))).map Grid.toRows)
private def box27686_26_gram2572_run0 : Option (Grid 12) := box27686_26_gram2572_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2572_run0_eq : (box27686_26_gram2564_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759541973154318621762182a0983021303210617580739143904387a176214390904387a2615282a1a2715271405182a0213082a7a073807350735471a371437132717651873175317031)) = box27686_26_gram2572_run0 := by decide +kernel

private def box27686_26_gram2572_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2572_run0.bind (run row27686Orientation.signs 9 0x86b996b898b6967595419731543186217621))).map Grid.toRows)
private def box27686_26_gram2572_run32 : Option (Grid 12) := box27686_26_gram2572_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2572_run32_eq : (box27686_26_gram2572_run0.bind (run row27686Orientation.signs 9 0x86b996b898b6967595419731543186217621)) = box27686_26_gram2572_run32 := by decide +kernel

private theorem box27686_26_gram2572_run : box27686_26_gram2564_right.bind (run row27686Orientation.signs 41 0x86b996b898b696759541973154318621762182a0983021303210617580739143904387a176214390904387a2615282a1a2715271405182a0213082a7a073807350735471a371437132717651873175317031) = box27686_26_gram2572_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x86b996b898b696759541973154318621762182a0983021303210617580739143904387a176214390904387a2615282a1a2715271405182a0213082a7a073807350735471a371437132717651873175317031 box27686_26_gram2572_run0_eq (box27686_26_gram2572_run32_eq)

def box27686_26_gram2572 : Tree 12 := .close 41 0x86b996b898b696759541973154318621762182a0983021303210617580739143904387a176214390904387a2615282a1a2715271405182a0213082a7a073807350735471a371437132717651873175317031
private theorem box27686_26_gram2572_checked : box27686_26_gram2572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2564_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2572_run (by decide +kernel)

def box27686_26_gram2564 : Tree 12 := .split 11 0x21303210a271a051213032102130504375a143713271 3 7 (126232936708885) box27686_26_gram2565 box27686_26_gram2572
private theorem box27686_26_gram2564_checked : box27686_26_gram2564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2563_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2564_run box27686_26_gram2564_left_eq box27686_26_gram2564_right_eq box27686_26_gram2565_checked box27686_26_gram2572_checked

private def box27686_26_gram2573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2563_right.bind (run row27686Orientation.signs 5 0xa0515043a47154714371))).map Grid.toRows)
private def box27686_26_gram2573_run0 : Option (Grid 12) := box27686_26_gram2573_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2573_run0_eq : (box27686_26_gram2563_right.bind (run row27686Orientation.signs 5 0xa0515043a47154714371)) = box27686_26_gram2573_run0 := by decide +kernel

private theorem box27686_26_gram2573_run : box27686_26_gram2563_right.bind (run row27686Orientation.signs 5 0xa0515043a47154714371) = box27686_26_gram2573_run0 :=
  box27686_26_gram2573_run0_eq

private def box27686_26_gram2573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2573_run0 0 0 3 7 (126232936708885) false).map Grid.toRows)
private def box27686_26_gram2573_left : Option (Grid 12) := box27686_26_gram2573_leftRows.map Grid.ofRows
private theorem box27686_26_gram2573_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2573_run0 0 0 3 7 (126232936708885) false = box27686_26_gram2573_left := by decide +kernel

private def box27686_26_gram2573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2573_run0 0 0 3 7 (126232936708885) true).map Grid.toRows)
private def box27686_26_gram2573_right : Option (Grid 12) := box27686_26_gram2573_rightRows.map Grid.ofRows
private theorem box27686_26_gram2573_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2573_run0 0 0 3 7 (126232936708885) true = box27686_26_gram2573_right := by decide +kernel

private def box27686_26_gram2574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2573_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031))).map Grid.toRows)
private def box27686_26_gram2574_run0 : Option (Grid 12) := box27686_26_gram2574_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2574_run0_eq : (box27686_26_gram2573_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031)) = box27686_26_gram2574_run0 := by decide +kernel

private theorem box27686_26_gram2574_run : box27686_26_gram2573_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031) = box27686_26_gram2574_run0 :=
  box27686_26_gram2574_run0_eq

private def box27686_26_gram2574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2574_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram2574_left : Option (Grid 12) := box27686_26_gram2574_leftRows.map Grid.ofRows
private theorem box27686_26_gram2574_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2574_run0 0 0 1 10 (106910469005980) false = box27686_26_gram2574_left := by decide +kernel

private def box27686_26_gram2574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2574_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram2574_right : Option (Grid 12) := box27686_26_gram2574_rightRows.map Grid.ofRows
private theorem box27686_26_gram2574_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2574_run0 0 0 1 10 (106910469005980) true = box27686_26_gram2574_right := by decide +kernel

private def box27686_26_gram2575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2574_left.bind (run row27686Orientation.signs 3 0x4390405154a1))).map Grid.toRows)
private def box27686_26_gram2575_run0 : Option (Grid 12) := box27686_26_gram2575_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2575_run0_eq : (box27686_26_gram2574_left.bind (run row27686Orientation.signs 3 0x4390405154a1)) = box27686_26_gram2575_run0 := by decide +kernel

private theorem box27686_26_gram2575_run : box27686_26_gram2574_left.bind (run row27686Orientation.signs 3 0x4390405154a1) = box27686_26_gram2575_run0 :=
  box27686_26_gram2575_run0_eq

private def box27686_26_gram2575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2575_run0 0 0 1 7 (-33947242884606) false).map Grid.toRows)
private def box27686_26_gram2575_left : Option (Grid 12) := box27686_26_gram2575_leftRows.map Grid.ofRows
private theorem box27686_26_gram2575_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2575_run0 0 0 1 7 (-33947242884606) false = box27686_26_gram2575_left := by decide +kernel

private def box27686_26_gram2575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2575_run0 0 0 1 7 (-33947242884606) true).map Grid.toRows)
private def box27686_26_gram2575_right : Option (Grid 12) := box27686_26_gram2575_rightRows.map Grid.ofRows
private theorem box27686_26_gram2575_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2575_run0 0 0 1 7 (-33947242884606) true = box27686_26_gram2575_right := by decide +kernel

private def box27686_26_gram2576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2575_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198406175762184a076929672615252a1527192a0a940213063209571a27176519741973140313270213032a7a073807391439043a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram2576_run0 : Option (Grid 12) := box27686_26_gram2576_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2576_run0_eq : (box27686_26_gram2575_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198406175762184a076929672615252a1527192a0a940213063209571a27176519741973140313270213032a7a073807391439043a07287a175a1a471a37143717031)) = box27686_26_gram2576_run0 := by decide +kernel

private def box27686_26_gram2576_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2576_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696756375867176219840))).map Grid.toRows)
private def box27686_26_gram2576_run32 : Option (Grid 12) := box27686_26_gram2576_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2576_run32_eq : (box27686_26_gram2576_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696756375867176219840)) = box27686_26_gram2576_run32 := by decide +kernel

private theorem box27686_26_gram2576_run : box27686_26_gram2575_left.bind (run row27686Orientation.signs 41 0x63b996b8b39898b6967563758671762198406175762184a076929672615252a1527192a0a940213063209571a27176519741973140313270213032a7a073807391439043a07287a175a1a471a37143717031) = box27686_26_gram2576_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b6967563758671762198406175762184a076929672615252a1527192a0a940213063209571a27176519741973140313270213032a7a073807391439043a07287a175a1a471a37143717031 box27686_26_gram2576_run0_eq (box27686_26_gram2576_run32_eq)

def box27686_26_gram2576 : Tree 12 := .close 41 0x63b996b8b39898b6967563758671762198406175762184a076929672615252a1527192a0a940213063209571a27176519741973140313270213032a7a073807391439043a07287a175a1a471a37143717031
private theorem box27686_26_gram2576_checked : box27686_26_gram2576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2575_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2576_run (by decide +kernel)

private def box27686_26_gram2577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2575_right.bind (run row27686Orientation.signs 32 0x98b696758671762186b996b89675867561758621762198a082a02130321021a785937692615252a1a971957185715371a2715271974195419731923192a02130321032a721a7a974a073807391439043a07287a175a15471a3714371a271974197317031))).map Grid.toRows)
private def box27686_26_gram2577_run0 : Option (Grid 12) := box27686_26_gram2577_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2577_run0_eq : (box27686_26_gram2575_right.bind (run row27686Orientation.signs 32 0x98b696758671762186b996b89675867561758621762198a082a02130321021a785937692615252a1a971957185715371a2715271974195419731923192a02130321032a721a7a974a073807391439043a07287a175a15471a3714371a271974197317031)) = box27686_26_gram2577_run0 := by decide +kernel

private def box27686_26_gram2577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2577_run0.bind (run row27686Orientation.signs 18 0x98b696758671762186b996b89675867561758621762198a082a02130321021a785937692))).map Grid.toRows)
private def box27686_26_gram2577_run32 : Option (Grid 12) := box27686_26_gram2577_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2577_run32_eq : (box27686_26_gram2577_run0.bind (run row27686Orientation.signs 18 0x98b696758671762186b996b89675867561758621762198a082a02130321021a785937692)) = box27686_26_gram2577_run32 := by decide +kernel

private theorem box27686_26_gram2577_run : box27686_26_gram2575_right.bind (run row27686Orientation.signs 50 0x98b696758671762186b996b89675867561758621762198a082a02130321021a785937692615252a1a971957185715371a2715271974195419731923192a02130321032a721a7a974a073807391439043a07287a175a15471a3714371a271974197317031) = box27686_26_gram2577_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x98b696758671762186b996b89675867561758621762198a082a02130321021a785937692615252a1a971957185715371a2715271974195419731923192a02130321032a721a7a974a073807391439043a07287a175a15471a3714371a271974197317031 box27686_26_gram2577_run0_eq (box27686_26_gram2577_run32_eq)

def box27686_26_gram2577 : Tree 12 := .close 50 0x98b696758671762186b996b89675867561758621762198a082a02130321021a785937692615252a1a971957185715371a2715271974195419731923192a02130321032a721a7a974a073807391439043a07287a175a15471a3714371a271974197317031
private theorem box27686_26_gram2577_checked : box27686_26_gram2577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2575_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2577_run (by decide +kernel)

def box27686_26_gram2575 : Tree 12 := .split 3 0x4390405154a1 1 7 (-33947242884606) box27686_26_gram2576 box27686_26_gram2577
private theorem box27686_26_gram2575_checked : box27686_26_gram2575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2574_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2575_run box27686_26_gram2575_left_eq box27686_26_gram2575_right_eq box27686_26_gram2576_checked box27686_26_gram2577_checked

private def box27686_26_gram2578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2574_right.bind (run row27686Orientation.signs 32 0x96b898b6987196718671974197317621617587a39143a372a2717621a3212130321021a761a5a271a6212130321021a776a2615252a1a2715271213032a775a1a371))).map Grid.toRows)
private def box27686_26_gram2578_run0 : Option (Grid 12) := box27686_26_gram2578_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2578_run0_eq : (box27686_26_gram2574_right.bind (run row27686Orientation.signs 32 0x96b898b6987196718671974197317621617587a39143a372a2717621a3212130321021a761a5a271a6212130321021a776a2615252a1a2715271213032a775a1a371)) = box27686_26_gram2578_run0 := by decide +kernel

private def box27686_26_gram2578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2578_run0.bind (run row27686Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box27686_26_gram2578_run32 : Option (Grid 12) := box27686_26_gram2578_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2578_run32_eq : (box27686_26_gram2578_run0.bind (run row27686Orientation.signs 1 0x96b8)) = box27686_26_gram2578_run32 := by decide +kernel

private theorem box27686_26_gram2578_run : box27686_26_gram2574_right.bind (run row27686Orientation.signs 33 0x96b898b6987196718671974197317621617587a39143a372a2717621a3212130321021a761a5a271a6212130321021a776a2615252a1a2715271213032a775a1a371) = box27686_26_gram2578_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x96b898b6987196718671974197317621617587a39143a372a2717621a3212130321021a761a5a271a6212130321021a776a2615252a1a2715271213032a775a1a371 box27686_26_gram2578_run0_eq (box27686_26_gram2578_run32_eq)

def box27686_26_gram2578 : Tree 12 := .close 33 0x96b898b6987196718671974197317621617587a39143a372a2717621a3212130321021a761a5a271a6212130321021a776a2615252a1a2715271213032a775a1a371
private theorem box27686_26_gram2578_checked : box27686_26_gram2578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2574_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2578_run (by decide +kernel)

def box27686_26_gram2574 : Tree 12 := .split 5 0x2130327032a7a3717031 1 10 (106910469005980) box27686_26_gram2575 box27686_26_gram2578
private theorem box27686_26_gram2574_checked : box27686_26_gram2574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2573_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2574_run box27686_26_gram2574_left_eq box27686_26_gram2574_right_eq box27686_26_gram2575_checked box27686_26_gram2578_checked

private def box27686_26_gram2579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2573_right.bind (run row27686Orientation.signs 26 0x769292a021303210a971a271a941974197319231213032109143439021303210403121303210213032a7a073a371437187317031))).map Grid.toRows)
private def box27686_26_gram2579_run0 : Option (Grid 12) := box27686_26_gram2579_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2579_run0_eq : (box27686_26_gram2573_right.bind (run row27686Orientation.signs 26 0x769292a021303210a971a271a941974197319231213032109143439021303210403121303210213032a7a073a371437187317031)) = box27686_26_gram2579_run0 := by decide +kernel

private theorem box27686_26_gram2579_run : box27686_26_gram2573_right.bind (run row27686Orientation.signs 26 0x769292a021303210a971a271a941974197319231213032109143439021303210403121303210213032a7a073a371437187317031) = box27686_26_gram2579_run0 :=
  box27686_26_gram2579_run0_eq

private def box27686_26_gram2579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2579_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram2579_left : Option (Grid 12) := box27686_26_gram2579_leftRows.map Grid.ofRows
private theorem box27686_26_gram2579_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2579_run0 0 0 1 10 (106910469005980) false = box27686_26_gram2579_left := by decide +kernel

private def box27686_26_gram2579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2579_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram2579_right : Option (Grid 12) := box27686_26_gram2579_rightRows.map Grid.ofRows
private theorem box27686_26_gram2579_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2579_run0 0 0 1 10 (106910469005980) true = box27686_26_gram2579_right := by decide +kernel

private def box27686_26_gram2580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2579_left.bind (run row27686Orientation.signs 29 0x98b696758671762186b996b8967586756175857387a185a1957153718621762182a0983085738173a0738073615287a175a152a1a371a271a051))).map Grid.toRows)
private def box27686_26_gram2580_run0 : Option (Grid 12) := box27686_26_gram2580_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2580_run0_eq : (box27686_26_gram2579_left.bind (run row27686Orientation.signs 29 0x98b696758671762186b996b8967586756175857387a185a1957153718621762182a0983085738173a0738073615287a175a152a1a371a271a051)) = box27686_26_gram2580_run0 := by decide +kernel

private theorem box27686_26_gram2580_run : box27686_26_gram2579_left.bind (run row27686Orientation.signs 29 0x98b696758671762186b996b8967586756175857387a185a1957153718621762182a0983085738173a0738073615287a175a152a1a371a271a051) = box27686_26_gram2580_run0 :=
  box27686_26_gram2580_run0_eq

def box27686_26_gram2580 : Tree 12 := .close 29 0x98b696758671762186b996b8967586756175857387a185a1957153718621762182a0983085738173a0738073615287a175a152a1a371a271a051
private theorem box27686_26_gram2580_checked : box27686_26_gram2580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2579_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2580_run (by decide +kernel)

private def box27686_26_gram2581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2579_right.bind (run row27686Orientation.signs 8 0x21a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_26_gram2581_run0 : Option (Grid 12) := box27686_26_gram2581_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2581_run0_eq : (box27686_26_gram2579_right.bind (run row27686Orientation.signs 8 0x21a7a2712130321032a721a7a371a271)) = box27686_26_gram2581_run0 := by decide +kernel

private theorem box27686_26_gram2581_run : box27686_26_gram2579_right.bind (run row27686Orientation.signs 8 0x21a7a2712130321032a721a7a371a271) = box27686_26_gram2581_run0 :=
  box27686_26_gram2581_run0_eq

def box27686_26_gram2581 : Tree 12 := .close 8 0x21a7a2712130321032a721a7a371a271
private theorem box27686_26_gram2581_checked : box27686_26_gram2581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2579_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2581_run (by decide +kernel)

def box27686_26_gram2579 : Tree 12 := .split 26 0x769292a021303210a971a271a941974197319231213032109143439021303210403121303210213032a7a073a371437187317031 1 10 (106910469005980) box27686_26_gram2580 box27686_26_gram2581
private theorem box27686_26_gram2579_checked : box27686_26_gram2579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2573_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2579_run box27686_26_gram2579_left_eq box27686_26_gram2579_right_eq box27686_26_gram2580_checked box27686_26_gram2581_checked

def box27686_26_gram2573 : Tree 12 := .split 5 0xa0515043a47154714371 3 7 (126232936708885) box27686_26_gram2574 box27686_26_gram2579
private theorem box27686_26_gram2573_checked : box27686_26_gram2573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2563_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2573_run box27686_26_gram2573_left_eq box27686_26_gram2573_right_eq box27686_26_gram2574_checked box27686_26_gram2579_checked

def box27686_26_gram2563 : Tree 12 := .split 0 0x0 1 7 (-40212193666883) box27686_26_gram2564 box27686_26_gram2573
theorem box27686_26_gram2563_checked : box27686_26_gram2563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2547_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2563_run box27686_26_gram2563_left_eq box27686_26_gram2563_right_eq box27686_26_gram2564_checked box27686_26_gram2573_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
