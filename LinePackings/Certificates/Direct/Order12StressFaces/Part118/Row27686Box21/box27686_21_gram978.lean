module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram977_left.bind (run row27686Orientation.signs 7 0x978398309273807387a132707031))).map Grid.toRows)
private def box27686_21_gram978_run0 : Option (Grid 12) := box27686_21_gram978_run0Rows.map Grid.ofRows
private theorem box27686_21_gram978_run0_eq : (box27686_21_gram977_left.bind (run row27686Orientation.signs 7 0x978398309273807387a132707031)) = box27686_21_gram978_run0 := by decide +kernel

private theorem box27686_21_gram978_run : box27686_21_gram977_left.bind (run row27686Orientation.signs 7 0x978398309273807387a132707031) = box27686_21_gram978_run0 :=
  box27686_21_gram978_run0_eq

private def box27686_21_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram978_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram978_left : Option (Grid 12) := box27686_21_gram978_leftRows.map Grid.ofRows
private theorem box27686_21_gram978_left_eq : splitChild? row27686Orientation.signs box27686_21_gram978_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram978_left := by decide +kernel

private def box27686_21_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram978_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram978_right : Option (Grid 12) := box27686_21_gram978_rightRows.map Grid.ofRows
private theorem box27686_21_gram978_right_eq : splitChild? row27686Orientation.signs box27686_21_gram978_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram978_right := by decide +kernel

private def box27686_21_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram978_left.bind (run row27686Orientation.signs 28 0x8174817387a184909840819340819031917481939783918381738073984387a184a14371849084a743a791749173817387a1a471a3717031))).map Grid.toRows)
private def box27686_21_gram979_run0 : Option (Grid 12) := box27686_21_gram979_run0Rows.map Grid.ofRows
private theorem box27686_21_gram979_run0_eq : (box27686_21_gram978_left.bind (run row27686Orientation.signs 28 0x8174817387a184909840819340819031917481939783918381738073984387a184a14371849084a743a791749173817387a1a471a3717031)) = box27686_21_gram979_run0 := by decide +kernel

private theorem box27686_21_gram979_run : box27686_21_gram978_left.bind (run row27686Orientation.signs 28 0x8174817387a184909840819340819031917481939783918381738073984387a184a14371849084a743a791749173817387a1a471a3717031) = box27686_21_gram979_run0 :=
  box27686_21_gram979_run0_eq

def box27686_21_gram979 : Tree 12 := .close 28 0x8174817387a184909840819340819031917481939783918381738073984387a184a14371849084a743a791749173817387a1a471a3717031
private theorem box27686_21_gram979_checked : box27686_21_gram979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram978_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram979_run (by decide +kernel)

private def box27686_21_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram978_right.bind (run row27686Orientation.signs 8 0x7653914363723270607275a143717031))).map Grid.toRows)
private def box27686_21_gram980_run0 : Option (Grid 12) := box27686_21_gram980_run0Rows.map Grid.ofRows
private theorem box27686_21_gram980_run0_eq : (box27686_21_gram978_right.bind (run row27686Orientation.signs 8 0x7653914363723270607275a143717031)) = box27686_21_gram980_run0 := by decide +kernel

private theorem box27686_21_gram980_run : box27686_21_gram978_right.bind (run row27686Orientation.signs 8 0x7653914363723270607275a143717031) = box27686_21_gram980_run0 :=
  box27686_21_gram980_run0_eq

private def box27686_21_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram980_run0 0 0 1 10 (59244553927812) false).map Grid.toRows)
private def box27686_21_gram980_left : Option (Grid 12) := box27686_21_gram980_leftRows.map Grid.ofRows
private theorem box27686_21_gram980_left_eq : splitChild? row27686Orientation.signs box27686_21_gram980_run0 0 0 1 10 (59244553927812) false = box27686_21_gram980_left := by decide +kernel

private def box27686_21_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram980_run0 0 0 1 10 (59244553927812) true).map Grid.toRows)
private def box27686_21_gram980_right : Option (Grid 12) := box27686_21_gram980_rightRows.map Grid.ofRows
private theorem box27686_21_gram980_right_eq : splitChild? row27686Orientation.signs box27686_21_gram980_run0 0 0 1 10 (59244553927812) true = box27686_21_gram980_right := by decide +kernel

private def box27686_21_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram980_left.bind (run row27686Orientation.signs 22 0x8490765387a140816451b783b18384a15471637153718490b3a86175847381738073637287a175a1a471a371))).map Grid.toRows)
private def box27686_21_gram981_run0 : Option (Grid 12) := box27686_21_gram981_run0Rows.map Grid.ofRows
private theorem box27686_21_gram981_run0_eq : (box27686_21_gram980_left.bind (run row27686Orientation.signs 22 0x8490765387a140816451b783b18384a15471637153718490b3a86175847381738073637287a175a1a471a371)) = box27686_21_gram981_run0 := by decide +kernel

private theorem box27686_21_gram981_run : box27686_21_gram980_left.bind (run row27686Orientation.signs 22 0x8490765387a140816451b783b18384a15471637153718490b3a86175847381738073637287a175a1a471a371) = box27686_21_gram981_run0 :=
  box27686_21_gram981_run0_eq

private def box27686_21_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram981_run0 0 0 3 7 (95129900223887) false).map Grid.toRows)
private def box27686_21_gram981_left : Option (Grid 12) := box27686_21_gram981_leftRows.map Grid.ofRows
private theorem box27686_21_gram981_left_eq : splitChild? row27686Orientation.signs box27686_21_gram981_run0 0 0 3 7 (95129900223887) false = box27686_21_gram981_left := by decide +kernel

private def box27686_21_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram981_run0 0 0 3 7 (95129900223887) true).map Grid.toRows)
private def box27686_21_gram981_right : Option (Grid 12) := box27686_21_gram981_rightRows.map Grid.ofRows
private theorem box27686_21_gram981_right_eq : splitChild? row27686Orientation.signs box27686_21_gram981_run0 0 0 3 7 (95129900223887) true = box27686_21_gram981_right := by decide +kernel

private def box27686_21_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram981_left.bind (run row27686Orientation.signs 32 0x983292a182a1a981a27198b021303210b0983287218782b6b285a974978391838673b062763221806387608782b68673b253763287a16387b58652868673857382738173807376326370638760877632637063a86087a6852173a653763287a185a198316370327098408640b3a8b0a864a59183857352738173a0738073a65376536072a371537170316370))).map Grid.toRows)
private def box27686_21_gram982_run0 : Option (Grid 12) := box27686_21_gram982_run0Rows.map Grid.ofRows
private theorem box27686_21_gram982_run0_eq : (box27686_21_gram981_left.bind (run row27686Orientation.signs 32 0x983292a182a1a981a27198b021303210b0983287218782b6b285a974978391838673b062763221806387608782b68673b253763287a16387b58652868673857382738173807376326370638760877632637063a86087a6852173a653763287a185a198316370327098408640b3a8b0a864a59183857352738173a0738073a65376536072a371537170316370)) = box27686_21_gram982_run0 := by decide +kernel

private def box27686_21_gram982_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram982_run0.bind (run row27686Orientation.signs 32 0x983292a182a1a981a27198b021303210b0983287218782b6b285a974978391838673b062763221806387608782b68673b253763287a16387b586528686738573827381738073763263706387))).map Grid.toRows)
private def box27686_21_gram982_run32 : Option (Grid 12) := box27686_21_gram982_run32Rows.map Grid.ofRows
private theorem box27686_21_gram982_run32_eq : (box27686_21_gram982_run0.bind (run row27686Orientation.signs 32 0x983292a182a1a981a27198b021303210b0983287218782b6b285a974978391838673b062763221806387608782b68673b253763287a16387b586528686738573827381738073763263706387)) = box27686_21_gram982_run32 := by decide +kernel

private def box27686_21_gram982_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram982_run32.bind (run row27686Orientation.signs 6 0x983292a182a1a981a27198b0))).map Grid.toRows)
private def box27686_21_gram982_run64 : Option (Grid 12) := box27686_21_gram982_run64Rows.map Grid.ofRows
private theorem box27686_21_gram982_run64_eq : (box27686_21_gram982_run32.bind (run row27686Orientation.signs 6 0x983292a182a1a981a27198b0)) = box27686_21_gram982_run64 := by decide +kernel

private theorem box27686_21_gram982_run : box27686_21_gram981_left.bind (run row27686Orientation.signs 70 0x983292a182a1a981a27198b021303210b0983287218782b6b285a974978391838673b062763221806387608782b68673b253763287a16387b58652868673857382738173807376326370638760877632637063a86087a6852173a653763287a185a198316370327098408640b3a8b0a864a59183857352738173a0738073a65376536072a371537170316370) = box27686_21_gram982_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x983292a182a1a981a27198b021303210b0983287218782b6b285a974978391838673b062763221806387608782b68673b253763287a16387b58652868673857382738173807376326370638760877632637063a86087a6852173a653763287a185a198316370327098408640b3a8b0a864a59183857352738173a0738073a65376536072a371537170316370 box27686_21_gram982_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x983292a182a1a981a27198b021303210b0983287218782b6b285a974978391838673b062763221806387608782b68673b253763287a16387b586528686738573827381738073763263706387 box27686_21_gram982_run32_eq (box27686_21_gram982_run64_eq))

def box27686_21_gram982 : Tree 12 := .close 70 0x983292a182a1a981a27198b021303210b0983287218782b6b285a974978391838673b062763221806387608782b68673b253763287a16387b58652868673857382738173807376326370638760877632637063a86087a6852173a653763287a185a198316370327098408640b3a8b0a864a59183857352738173a0738073a65376536072a371537170316370
private theorem box27686_21_gram982_checked : box27686_21_gram982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram981_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram982_run (by decide +kernel)

private def box27686_21_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram981_right.bind (run row27686Orientation.signs 32 0x90b8b062b281b190b180218060b8b09882b69183867382738173b0627632637063a8b2976087a6859783867385738073a6539253763287a1b78195419831903192a0b180637063a8b098b19760875286a685a9749783918381738073a653b062763287a185a182a1b781a081a2719831903163703270864064a5b193a9839183b08385738273527381732173a0738073a65376536072a37163715371703163703270))).map Grid.toRows)
private def box27686_21_gram983_run0 : Option (Grid 12) := box27686_21_gram983_run0Rows.map Grid.ofRows
private theorem box27686_21_gram983_run0_eq : (box27686_21_gram981_right.bind (run row27686Orientation.signs 32 0x90b8b062b281b190b180218060b8b09882b69183867382738173b0627632637063a8b2976087a6859783867385738073a6539253763287a1b78195419831903192a0b180637063a8b098b19760875286a685a9749783918381738073a653b062763287a185a182a1b781a081a2719831903163703270864064a5b193a9839183b08385738273527381732173a0738073a65376536072a37163715371703163703270)) = box27686_21_gram983_run0 := by decide +kernel

private def box27686_21_gram983_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram983_run0.bind (run row27686Orientation.signs 32 0x90b8b062b281b190b180218060b8b09882b69183867382738173b0627632637063a8b2976087a6859783867385738073a6539253763287a1b78195419831903192a0b180637063a8b098b19760875286a685a9749783918381738073a653b0627632))).map Grid.toRows)
private def box27686_21_gram983_run32 : Option (Grid 12) := box27686_21_gram983_run32Rows.map Grid.ofRows
private theorem box27686_21_gram983_run32_eq : (box27686_21_gram983_run0.bind (run row27686Orientation.signs 32 0x90b8b062b281b190b180218060b8b09882b69183867382738173b0627632637063a8b2976087a6859783867385738073a6539253763287a1b78195419831903192a0b180637063a8b098b19760875286a685a9749783918381738073a653b0627632)) = box27686_21_gram983_run32 := by decide +kernel

private def box27686_21_gram983_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram983_run32.bind (run row27686Orientation.signs 17 0x90b8b062b281b190b180218060b8b09882b69183867382738173b0627632637063a8))).map Grid.toRows)
private def box27686_21_gram983_run64 : Option (Grid 12) := box27686_21_gram983_run64Rows.map Grid.ofRows
private theorem box27686_21_gram983_run64_eq : (box27686_21_gram983_run32.bind (run row27686Orientation.signs 17 0x90b8b062b281b190b180218060b8b09882b69183867382738173b0627632637063a8)) = box27686_21_gram983_run64 := by decide +kernel

private theorem box27686_21_gram983_run : box27686_21_gram981_right.bind (run row27686Orientation.signs 81 0x90b8b062b281b190b180218060b8b09882b69183867382738173b0627632637063a8b2976087a6859783867385738073a6539253763287a1b78195419831903192a0b180637063a8b098b19760875286a685a9749783918381738073a653b062763287a185a182a1b781a081a2719831903163703270864064a5b193a9839183b08385738273527381732173a0738073a65376536072a37163715371703163703270) = box27686_21_gram983_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x90b8b062b281b190b180218060b8b09882b69183867382738173b0627632637063a8b2976087a6859783867385738073a6539253763287a1b78195419831903192a0b180637063a8b098b19760875286a685a9749783918381738073a653b062763287a185a182a1b781a081a2719831903163703270864064a5b193a9839183b08385738273527381732173a0738073a65376536072a37163715371703163703270 box27686_21_gram983_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x90b8b062b281b190b180218060b8b09882b69183867382738173b0627632637063a8b2976087a6859783867385738073a6539253763287a1b78195419831903192a0b180637063a8b098b19760875286a685a9749783918381738073a653b0627632 box27686_21_gram983_run32_eq (box27686_21_gram983_run64_eq))

def box27686_21_gram983 : Tree 12 := .close 81 0x90b8b062b281b190b180218060b8b09882b69183867382738173b0627632637063a8b2976087a6859783867385738073a6539253763287a1b78195419831903192a0b180637063a8b098b19760875286a685a9749783918381738073a653b062763287a185a182a1b781a081a2719831903163703270864064a5b193a9839183b08385738273527381732173a0738073a65376536072a37163715371703163703270
private theorem box27686_21_gram983_checked : box27686_21_gram983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram981_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram983_run (by decide +kernel)

def box27686_21_gram981 : Tree 12 := .split 22 0x8490765387a140816451b783b18384a15471637153718490b3a86175847381738073637287a175a1a471a371 3 7 (95129900223887) box27686_21_gram982 box27686_21_gram983
private theorem box27686_21_gram981_checked : box27686_21_gram981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram980_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram981_run box27686_21_gram981_left_eq box27686_21_gram981_right_eq box27686_21_gram982_checked box27686_21_gram983_checked

private def box27686_21_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram980_right.bind (run row27686Orientation.signs 4 0x6175637275a1a471))).map Grid.toRows)
private def box27686_21_gram984_run0 : Option (Grid 12) := box27686_21_gram984_run0Rows.map Grid.ofRows
private theorem box27686_21_gram984_run0_eq : (box27686_21_gram980_right.bind (run row27686Orientation.signs 4 0x6175637275a1a471)) = box27686_21_gram984_run0 := by decide +kernel

private theorem box27686_21_gram984_run : box27686_21_gram980_right.bind (run row27686Orientation.signs 4 0x6175637275a1a471) = box27686_21_gram984_run0 :=
  box27686_21_gram984_run0_eq

private def box27686_21_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram984_run0 0 0 3 7 (95129900223887) false).map Grid.toRows)
private def box27686_21_gram984_left : Option (Grid 12) := box27686_21_gram984_leftRows.map Grid.ofRows
private theorem box27686_21_gram984_left_eq : splitChild? row27686Orientation.signs box27686_21_gram984_run0 0 0 3 7 (95129900223887) false = box27686_21_gram984_left := by decide +kernel

private def box27686_21_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram984_run0 0 0 3 7 (95129900223887) true).map Grid.toRows)
private def box27686_21_gram984_right : Option (Grid 12) := box27686_21_gram984_rightRows.map Grid.ofRows
private theorem box27686_21_gram984_right_eq : splitChild? row27686Orientation.signs box27686_21_gram984_run0 0 0 3 7 (95129900223887) true = box27686_21_gram984_right := by decide +kernel

private def box27686_21_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram984_left.bind (run row27686Orientation.signs 21 0x8173807387a1817387a181737653635287a18473a273527363703270b3a8817376536072a37153717031))).map Grid.toRows)
private def box27686_21_gram985_run0 : Option (Grid 12) := box27686_21_gram985_run0Rows.map Grid.ofRows
private theorem box27686_21_gram985_run0_eq : (box27686_21_gram984_left.bind (run row27686Orientation.signs 21 0x8173807387a1817387a181737653635287a18473a273527363703270b3a8817376536072a37153717031)) = box27686_21_gram985_run0 := by decide +kernel

private theorem box27686_21_gram985_run : box27686_21_gram984_left.bind (run row27686Orientation.signs 21 0x8173807387a1817387a181737653635287a18473a273527363703270b3a8817376536072a37153717031) = box27686_21_gram985_run0 :=
  box27686_21_gram985_run0_eq

private def box27686_21_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram985_run0 0 0 1 7 (-30666260814936) false).map Grid.toRows)
private def box27686_21_gram985_left : Option (Grid 12) := box27686_21_gram985_leftRows.map Grid.ofRows
private theorem box27686_21_gram985_left_eq : splitChild? row27686Orientation.signs box27686_21_gram985_run0 0 0 1 7 (-30666260814936) false = box27686_21_gram985_left := by decide +kernel

private def box27686_21_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram985_run0 0 0 1 7 (-30666260814936) true).map Grid.toRows)
private def box27686_21_gram985_right : Option (Grid 12) := box27686_21_gram985_rightRows.map Grid.ofRows
private theorem box27686_21_gram985_right_eq : splitChild? row27686Orientation.signs box27686_21_gram985_run0 0 0 1 7 (-30666260814936) true = box27686_21_gram985_right := by decide +kernel

private def box27686_21_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram985_left.bind (run row27686Orientation.signs 32 0x864086b996b896a564a58493a6539843408184715471437195416370864043a764a59174a9839783918381738073a6536072763287a175a184a1a4715471a37163714071703184909830))).map Grid.toRows)
private def box27686_21_gram986_run0 : Option (Grid 12) := box27686_21_gram986_run0Rows.map Grid.ofRows
private theorem box27686_21_gram986_run0_eq : (box27686_21_gram985_left.bind (run row27686Orientation.signs 32 0x864086b996b896a564a58493a6539843408184715471437195416370864043a764a59174a9839783918381738073a6536072763287a175a184a1a4715471a37163714071703184909830)) = box27686_21_gram986_run0 := by decide +kernel

private def box27686_21_gram986_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram986_run0.bind (run row27686Orientation.signs 5 0x864086b996b896a564a5))).map Grid.toRows)
private def box27686_21_gram986_run32 : Option (Grid 12) := box27686_21_gram986_run32Rows.map Grid.ofRows
private theorem box27686_21_gram986_run32_eq : (box27686_21_gram986_run0.bind (run row27686Orientation.signs 5 0x864086b996b896a564a5)) = box27686_21_gram986_run32 := by decide +kernel

private theorem box27686_21_gram986_run : box27686_21_gram985_left.bind (run row27686Orientation.signs 37 0x864086b996b896a564a58493a6539843408184715471437195416370864043a764a59174a9839783918381738073a6536072763287a175a184a1a4715471a37163714071703184909830) = box27686_21_gram986_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x864086b996b896a564a58493a6539843408184715471437195416370864043a764a59174a9839783918381738073a6536072763287a175a184a1a4715471a37163714071703184909830 box27686_21_gram986_run0_eq (box27686_21_gram986_run32_eq)

def box27686_21_gram986 : Tree 12 := .close 37 0x864086b996b896a564a58493a6539843408184715471437195416370864043a764a59174a9839783918381738073a6536072763287a175a184a1a4715471a37163714071703184909830
private theorem box27686_21_gram986_checked : box27686_21_gram986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram985_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram986_run (by decide +kernel)

private def box27686_21_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram985_right.bind (run row27686Orientation.signs 32 0x928798b692b682b6b286b285967582658673857392536352763287a19541983196b863a8b297b5865286a6859783918386738573827352738173a65392536352763287a185a1b7818571547163715371954192a06370327098306175a974b193a983b7839783b183918352738173a073807391436072763287a175a15471a3716371537143717031))).map Grid.toRows)
private def box27686_21_gram987_run0 : Option (Grid 12) := box27686_21_gram987_run0Rows.map Grid.ofRows
private theorem box27686_21_gram987_run0_eq : (box27686_21_gram985_right.bind (run row27686Orientation.signs 32 0x928798b692b682b6b286b285967582658673857392536352763287a19541983196b863a8b297b5865286a6859783918386738573827352738173a65392536352763287a185a1b7818571547163715371954192a06370327098306175a974b193a983b7839783b183918352738173a073807391436072763287a175a15471a3716371537143717031)) = box27686_21_gram987_run0 := by decide +kernel

private def box27686_21_gram987_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram987_run0.bind (run row27686Orientation.signs 32 0x928798b692b682b6b286b285967582658673857392536352763287a19541983196b863a8b297b5865286a6859783918386738573827352738173a65392536352763287a185a1b781))).map Grid.toRows)
private def box27686_21_gram987_run32 : Option (Grid 12) := box27686_21_gram987_run32Rows.map Grid.ofRows
private theorem box27686_21_gram987_run32_eq : (box27686_21_gram987_run0.bind (run row27686Orientation.signs 32 0x928798b692b682b6b286b285967582658673857392536352763287a19541983196b863a8b297b5865286a6859783918386738573827352738173a65392536352763287a185a1b781)) = box27686_21_gram987_run32 := by decide +kernel

private def box27686_21_gram987_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram987_run32.bind (run row27686Orientation.signs 4 0x928798b692b682b6))).map Grid.toRows)
private def box27686_21_gram987_run64 : Option (Grid 12) := box27686_21_gram987_run64Rows.map Grid.ofRows
private theorem box27686_21_gram987_run64_eq : (box27686_21_gram987_run32.bind (run row27686Orientation.signs 4 0x928798b692b682b6)) = box27686_21_gram987_run64 := by decide +kernel

private theorem box27686_21_gram987_run : box27686_21_gram985_right.bind (run row27686Orientation.signs 68 0x928798b692b682b6b286b285967582658673857392536352763287a19541983196b863a8b297b5865286a6859783918386738573827352738173a65392536352763287a185a1b7818571547163715371954192a06370327098306175a974b193a983b7839783b183918352738173a073807391436072763287a175a15471a3716371537143717031) = box27686_21_gram987_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x928798b692b682b6b286b285967582658673857392536352763287a19541983196b863a8b297b5865286a6859783918386738573827352738173a65392536352763287a185a1b7818571547163715371954192a06370327098306175a974b193a983b7839783b183918352738173a073807391436072763287a175a15471a3716371537143717031 box27686_21_gram987_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x928798b692b682b6b286b285967582658673857392536352763287a19541983196b863a8b297b5865286a6859783918386738573827352738173a65392536352763287a185a1b781 box27686_21_gram987_run32_eq (box27686_21_gram987_run64_eq))

def box27686_21_gram987 : Tree 12 := .close 68 0x928798b692b682b6b286b285967582658673857392536352763287a19541983196b863a8b297b5865286a6859783918386738573827352738173a65392536352763287a185a1b7818571547163715371954192a06370327098306175a974b193a983b7839783b183918352738173a073807391436072763287a175a15471a3716371537143717031
private theorem box27686_21_gram987_checked : box27686_21_gram987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram985_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram987_run (by decide +kernel)

def box27686_21_gram985 : Tree 12 := .split 21 0x8173807387a1817387a181737653635287a18473a273527363703270b3a8817376536072a37153717031 1 7 (-30666260814936) box27686_21_gram986 box27686_21_gram987
private theorem box27686_21_gram985_checked : box27686_21_gram985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram984_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram985_run box27686_21_gram985_left_eq box27686_21_gram985_right_eq box27686_21_gram986_checked box27686_21_gram987_checked

private def box27686_21_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram984_right.bind (run row27686Orientation.signs 31 0x7653637076534081849063709783765387a184a1983181732173807387a1403163703270983043a79183847381738073765391436072a371537143717031))).map Grid.toRows)
private def box27686_21_gram988_run0 : Option (Grid 12) := box27686_21_gram988_run0Rows.map Grid.ofRows
private theorem box27686_21_gram988_run0_eq : (box27686_21_gram984_right.bind (run row27686Orientation.signs 31 0x7653637076534081849063709783765387a184a1983181732173807387a1403163703270983043a79183847381738073765391436072a371537143717031)) = box27686_21_gram988_run0 := by decide +kernel

private theorem box27686_21_gram988_run : box27686_21_gram984_right.bind (run row27686Orientation.signs 31 0x7653637076534081849063709783765387a184a1983181732173807387a1403163703270983043a79183847381738073765391436072a371537143717031) = box27686_21_gram988_run0 :=
  box27686_21_gram988_run0_eq

private def box27686_21_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram988_run0 0 0 1 7 (-30666260814936) false).map Grid.toRows)
private def box27686_21_gram988_left : Option (Grid 12) := box27686_21_gram988_leftRows.map Grid.ofRows
private theorem box27686_21_gram988_left_eq : splitChild? row27686Orientation.signs box27686_21_gram988_run0 0 0 1 7 (-30666260814936) false = box27686_21_gram988_left := by decide +kernel

private def box27686_21_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram988_run0 0 0 1 7 (-30666260814936) true).map Grid.toRows)
private def box27686_21_gram988_right : Option (Grid 12) := box27686_21_gram988_rightRows.map Grid.ofRows
private theorem box27686_21_gram988_right_eq : splitChild? row27686Orientation.signs box27686_21_gram988_run0 0 0 1 7 (-30666260814936) true = box27686_21_gram988_right := by decide +kernel

private def box27686_21_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram988_left.bind (run row27686Orientation.signs 32 0x86b996b896a58673a6539843763287a184716371437195416370327043a7617560849174a983918381738073645364726072763287a175a184a142a1a4715471a371637153714371a27170316370))).map Grid.toRows)
private def box27686_21_gram989_run0 : Option (Grid 12) := box27686_21_gram989_run0Rows.map Grid.ofRows
private theorem box27686_21_gram989_run0_eq : (box27686_21_gram988_left.bind (run row27686Orientation.signs 32 0x86b996b896a58673a6539843763287a184716371437195416370327043a7617560849174a983918381738073645364726072763287a175a184a142a1a4715471a371637153714371a27170316370)) = box27686_21_gram989_run0 := by decide +kernel

private def box27686_21_gram989_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram989_run0.bind (run row27686Orientation.signs 7 0x86b996b896a58673a65398437632))).map Grid.toRows)
private def box27686_21_gram989_run32 : Option (Grid 12) := box27686_21_gram989_run32Rows.map Grid.ofRows
private theorem box27686_21_gram989_run32_eq : (box27686_21_gram989_run0.bind (run row27686Orientation.signs 7 0x86b996b896a58673a65398437632)) = box27686_21_gram989_run32 := by decide +kernel

private theorem box27686_21_gram989_run : box27686_21_gram988_left.bind (run row27686Orientation.signs 39 0x86b996b896a58673a6539843763287a184716371437195416370327043a7617560849174a983918381738073645364726072763287a175a184a142a1a4715471a371637153714371a27170316370) = box27686_21_gram989_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b896a58673a6539843763287a184716371437195416370327043a7617560849174a983918381738073645364726072763287a175a184a142a1a4715471a371637153714371a27170316370 box27686_21_gram989_run0_eq (box27686_21_gram989_run32_eq)

def box27686_21_gram989 : Tree 12 := .close 39 0x86b996b896a58673a6539843763287a184716371437195416370327043a7617560849174a983918381738073645364726072763287a175a184a142a1a4715471a371637153714371a27170316370
private theorem box27686_21_gram989_checked : box27686_21_gram989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram988_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram989_run (by decide +kernel)

private def box27686_21_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram988_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967597838673763287a195419831637096b863a86087a685918385738173a653763287a185a18571547163703270864064a581738073a65376536453607287a175a184a1a4715471a37163715371437140717031))).map Grid.toRows)
private def box27686_21_gram990_run0 : Option (Grid 12) := box27686_21_gram990_run0Rows.map Grid.ofRows
private theorem box27686_21_gram990_run0_eq : (box27686_21_gram988_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967597838673763287a195419831637096b863a86087a685918385738173a653763287a185a18571547163703270864064a581738073a65376536453607287a175a184a1a4715471a37163715371437140717031)) = box27686_21_gram990_run0 := by decide +kernel

private def box27686_21_gram990_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram990_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b6967597838673763287a195419831637096b863a8))).map Grid.toRows)
private def box27686_21_gram990_run32 : Option (Grid 12) := box27686_21_gram990_run32Rows.map Grid.ofRows
private theorem box27686_21_gram990_run32_eq : (box27686_21_gram990_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b6967597838673763287a195419831637096b863a8)) = box27686_21_gram990_run32 := by decide +kernel

private theorem box27686_21_gram990_run : box27686_21_gram988_right.bind (run row27686Orientation.signs 46 0x63b996b8b39898b6967597838673763287a195419831637096b863a86087a685918385738173a653763287a185a18571547163703270864064a581738073a65376536453607287a175a184a1a4715471a37163715371437140717031) = box27686_21_gram990_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63b996b8b39898b6967597838673763287a195419831637096b863a86087a685918385738173a653763287a185a18571547163703270864064a581738073a65376536453607287a175a184a1a4715471a37163715371437140717031 box27686_21_gram990_run0_eq (box27686_21_gram990_run32_eq)

def box27686_21_gram990 : Tree 12 := .close 46 0x63b996b8b39898b6967597838673763287a195419831637096b863a86087a685918385738173a653763287a185a18571547163703270864064a581738073a65376536453607287a175a184a1a4715471a37163715371437140717031
private theorem box27686_21_gram990_checked : box27686_21_gram990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram988_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram990_run (by decide +kernel)

def box27686_21_gram988 : Tree 12 := .split 31 0x7653637076534081849063709783765387a184a1983181732173807387a1403163703270983043a79183847381738073765391436072a371537143717031 1 7 (-30666260814936) box27686_21_gram989 box27686_21_gram990
private theorem box27686_21_gram988_checked : box27686_21_gram988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram984_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram988_run box27686_21_gram988_left_eq box27686_21_gram988_right_eq box27686_21_gram989_checked box27686_21_gram990_checked

def box27686_21_gram984 : Tree 12 := .split 4 0x6175637275a1a471 3 7 (95129900223887) box27686_21_gram985 box27686_21_gram988
private theorem box27686_21_gram984_checked : box27686_21_gram984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram980_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram984_run box27686_21_gram984_left_eq box27686_21_gram984_right_eq box27686_21_gram985_checked box27686_21_gram988_checked

def box27686_21_gram980 : Tree 12 := .split 8 0x7653914363723270607275a143717031 1 10 (59244553927812) box27686_21_gram981 box27686_21_gram984
private theorem box27686_21_gram980_checked : box27686_21_gram980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram978_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram980_run box27686_21_gram980_left_eq box27686_21_gram980_right_eq box27686_21_gram981_checked box27686_21_gram984_checked

def box27686_21_gram978 : Tree 12 := .split 7 0x978398309273807387a132707031 1 7 (-36381919437511) box27686_21_gram979 box27686_21_gram980
theorem box27686_21_gram978_checked : box27686_21_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram977_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram978_run box27686_21_gram978_left_eq box27686_21_gram978_right_eq box27686_21_gram979_checked box27686_21_gram980_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
