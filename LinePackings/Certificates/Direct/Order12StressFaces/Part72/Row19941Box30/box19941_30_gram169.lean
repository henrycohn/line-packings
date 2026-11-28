module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_30_gram169_run : box19941_30_gram3_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram3_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram3_right

private def box19941_30_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram3_right 0 0 4 11 (74785813889194) false).map Grid.toRows)
private def box19941_30_gram169_left : Option (Grid 12) := box19941_30_gram169_leftRows.map Grid.ofRows
private theorem box19941_30_gram169_left_eq : splitChild? row19941Orientation.signs box19941_30_gram3_right 0 0 4 11 (74785813889194) false = box19941_30_gram169_left := by decide +kernel

private def box19941_30_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram3_right 0 0 4 11 (74785813889194) true).map Grid.toRows)
private def box19941_30_gram169_right : Option (Grid 12) := box19941_30_gram169_rightRows.map Grid.ofRows
private theorem box19941_30_gram169_right_eq : splitChild? row19941Orientation.signs box19941_30_gram3_right 0 0 4 11 (74785813889194) true = box19941_30_gram169_right := by decide +kernel

private theorem box19941_30_gram170_run : box19941_30_gram169_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram169_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram169_left

private def box19941_30_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram169_left 0 0 1 11 (97240534856990) false).map Grid.toRows)
private def box19941_30_gram170_left : Option (Grid 12) := box19941_30_gram170_leftRows.map Grid.ofRows
private theorem box19941_30_gram170_left_eq : splitChild? row19941Orientation.signs box19941_30_gram169_left 0 0 1 11 (97240534856990) false = box19941_30_gram170_left := by decide +kernel

private def box19941_30_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram169_left 0 0 1 11 (97240534856990) true).map Grid.toRows)
private def box19941_30_gram170_right : Option (Grid 12) := box19941_30_gram170_rightRows.map Grid.ofRows
private theorem box19941_30_gram170_right_eq : splitChild? row19941Orientation.signs box19941_30_gram169_left 0 0 1 11 (97240534856990) true = box19941_30_gram170_right := by decide +kernel

private def box19941_30_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram170_left.bind (run row19941Orientation.signs 4 0x708187b381b3b341))).map Grid.toRows)
private def box19941_30_gram171_run0 : Option (Grid 12) := box19941_30_gram171_run0Rows.map Grid.ofRows
private theorem box19941_30_gram171_run0_eq : (box19941_30_gram170_left.bind (run row19941Orientation.signs 4 0x708187b381b3b341)) = box19941_30_gram171_run0 := by decide +kernel

private theorem box19941_30_gram171_run : box19941_30_gram170_left.bind (run row19941Orientation.signs 4 0x708187b381b3b341) = box19941_30_gram171_run0 :=
  box19941_30_gram171_run0_eq

private def box19941_30_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram171_run0 0 0 4 11 (52331092921398) false).map Grid.toRows)
private def box19941_30_gram171_left : Option (Grid 12) := box19941_30_gram171_leftRows.map Grid.ofRows
private theorem box19941_30_gram171_left_eq : splitChild? row19941Orientation.signs box19941_30_gram171_run0 0 0 4 11 (52331092921398) false = box19941_30_gram171_left := by decide +kernel

private def box19941_30_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram171_run0 0 0 4 11 (52331092921398) true).map Grid.toRows)
private def box19941_30_gram171_right : Option (Grid 12) := box19941_30_gram171_rightRows.map Grid.ofRows
private theorem box19941_30_gram171_right_eq : splitChild? row19941Orientation.signs box19941_30_gram171_run0 0 0 4 11 (52331092921398) true = box19941_30_gram171_right := by decide +kernel

private def box19941_30_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram171_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_30_gram172_run0 : Option (Grid 12) := box19941_30_gram172_run0Rows.map Grid.ofRows
private theorem box19941_30_gram172_run0_eq : (box19941_30_gram171_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_30_gram172_run0 := by decide +kernel

private theorem box19941_30_gram172_run : box19941_30_gram171_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_30_gram172_run0 :=
  box19941_30_gram172_run0_eq

private def box19941_30_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram172_run0 0 0 1 11 (86013174373092) false).map Grid.toRows)
private def box19941_30_gram172_left : Option (Grid 12) := box19941_30_gram172_leftRows.map Grid.ofRows
private theorem box19941_30_gram172_left_eq : splitChild? row19941Orientation.signs box19941_30_gram172_run0 0 0 1 11 (86013174373092) false = box19941_30_gram172_left := by decide +kernel

private def box19941_30_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram172_run0 0 0 1 11 (86013174373092) true).map Grid.toRows)
private def box19941_30_gram172_right : Option (Grid 12) := box19941_30_gram172_rightRows.map Grid.ofRows
private theorem box19941_30_gram172_right_eq : splitChild? row19941Orientation.signs box19941_30_gram172_run0 0 0 1 11 (86013174373092) true = box19941_30_gram172_right := by decide +kernel

private def box19941_30_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram172_left.bind (run row19941Orientation.signs 27 0x80a37183a8b387b381b3605250b1a051b073a04350b1b341403143bab341a34143bab07365b2b652a5b143b1b671b251b341b731b031))).map Grid.toRows)
private def box19941_30_gram173_run0 : Option (Grid 12) := box19941_30_gram173_run0Rows.map Grid.ofRows
private theorem box19941_30_gram173_run0_eq : (box19941_30_gram172_left.bind (run row19941Orientation.signs 27 0x80a37183a8b387b381b3605250b1a051b073a04350b1b341403143bab341a34143bab07365b2b652a5b143b1b671b251b341b731b031)) = box19941_30_gram173_run0 := by decide +kernel

private theorem box19941_30_gram173_run : box19941_30_gram172_left.bind (run row19941Orientation.signs 27 0x80a37183a8b387b381b3605250b1a051b073a04350b1b341403143bab341a34143bab07365b2b652a5b143b1b671b251b341b731b031) = box19941_30_gram173_run0 :=
  box19941_30_gram173_run0_eq

private def box19941_30_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram173_run0 0 0 4 11 (41103732437500) false).map Grid.toRows)
private def box19941_30_gram173_left : Option (Grid 12) := box19941_30_gram173_leftRows.map Grid.ofRows
private theorem box19941_30_gram173_left_eq : splitChild? row19941Orientation.signs box19941_30_gram173_run0 0 0 4 11 (41103732437500) false = box19941_30_gram173_left := by decide +kernel

private def box19941_30_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram173_run0 0 0 4 11 (41103732437500) true).map Grid.toRows)
private def box19941_30_gram173_right : Option (Grid 12) := box19941_30_gram173_rightRows.map Grid.ofRows
private theorem box19941_30_gram173_right_eq : splitChild? row19941Orientation.signs box19941_30_gram173_run0 0 0 4 11 (41103732437500) true = box19941_30_gram173_right := by decide +kernel

private def box19941_30_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram173_left.bind (run row19941Orientation.signs 32 0x9062605265326081927190415041403161b043ba63b897a86198b6a786a791a4a974a8b387b3a1b381b3b7a387a374a372a381a3b0a380a3a873a673a253b341a34174ba43ba63b8a9b4a3b4a1b4a0b4a1b354b143b1))).map Grid.toRows)
private def box19941_30_gram174_run0 : Option (Grid 12) := box19941_30_gram174_run0Rows.map Grid.ofRows
private theorem box19941_30_gram174_run0_eq : (box19941_30_gram173_left.bind (run row19941Orientation.signs 32 0x9062605265326081927190415041403161b043ba63b897a86198b6a786a791a4a974a8b387b3a1b381b3b7a387a374a372a381a3b0a380a3a873a673a253b341a34174ba43ba63b8a9b4a3b4a1b4a0b4a1b354b143b1)) = box19941_30_gram174_run0 := by decide +kernel

private def box19941_30_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram174_run0.bind (run row19941Orientation.signs 11 0x9062605265326081927190415041403161b043ba63b8))).map Grid.toRows)
private def box19941_30_gram174_run32 : Option (Grid 12) := box19941_30_gram174_run32Rows.map Grid.ofRows
private theorem box19941_30_gram174_run32_eq : (box19941_30_gram174_run0.bind (run row19941Orientation.signs 11 0x9062605265326081927190415041403161b043ba63b8)) = box19941_30_gram174_run32 := by decide +kernel

private theorem box19941_30_gram174_run : box19941_30_gram173_left.bind (run row19941Orientation.signs 43 0x9062605265326081927190415041403161b043ba63b897a86198b6a786a791a4a974a8b387b3a1b381b3b7a387a374a372a381a3b0a380a3a873a673a253b341a34174ba43ba63b8a9b4a3b4a1b4a0b4a1b354b143b1) = box19941_30_gram174_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x9062605265326081927190415041403161b043ba63b897a86198b6a786a791a4a974a8b387b3a1b381b3b7a387a374a372a381a3b0a380a3a873a673a253b341a34174ba43ba63b8a9b4a3b4a1b4a0b4a1b354b143b1 box19941_30_gram174_run0_eq (box19941_30_gram174_run32_eq)

def box19941_30_gram174 : Tree 12 := .close 43 0x9062605265326081927190415041403161b043ba63b897a86198b6a786a791a4a974a8b387b3a1b381b3b7a387a374a372a381a3b0a380a3a873a673a253b341a34174ba43ba63b8a9b4a3b4a1b4a0b4a1b354b143b1
private theorem box19941_30_gram174_checked : box19941_30_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram173_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram174_run (by decide +kernel)

private def box19941_30_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram173_right.bind (run row19941Orientation.signs 32 0xb08480a3a05184b08490906292b1b980b94021303210b265a0b460b4918481b380a3215390626052653292b150b1b671b251a051b3415341403184b064b0b980b94021306120321043ba63b8b6a79076b265a0b460b491849084a8b380a371838173b07321536052653250b19781b671a051b341534190415041403184b064b0a63021306120321043ba63b8b6a7a0b460b49184a8b387b381b370b380a371838173b0732153605250b1b671a051b341a3415341403184b064b0a630612043ba63b8a5b4a1b4a0b460b4a8b387b381b3a0b3b07354b1b671b34164b06120))).map Grid.toRows)
private def box19941_30_gram175_run0 : Option (Grid 12) := box19941_30_gram175_run0Rows.map Grid.ofRows
private theorem box19941_30_gram175_run0_eq : (box19941_30_gram173_right.bind (run row19941Orientation.signs 32 0xb08480a3a05184b08490906292b1b980b94021303210b265a0b460b4918481b380a3215390626052653292b150b1b671b251a051b3415341403184b064b0b980b94021306120321043ba63b8b6a79076b265a0b460b491849084a8b380a371838173b07321536052653250b19781b671a051b341534190415041403184b064b0a63021306120321043ba63b8b6a7a0b460b49184a8b387b381b370b380a371838173b0732153605250b1b671a051b341a3415341403184b064b0a630612043ba63b8a5b4a1b4a0b460b4a8b387b381b3a0b3b07354b1b671b34164b06120)) = box19941_30_gram175_run0 := by decide +kernel

private def box19941_30_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram175_run0.bind (run row19941Orientation.signs 32 0xb08480a3a05184b08490906292b1b980b94021303210b265a0b460b4918481b380a3215390626052653292b150b1b671b251a051b3415341403184b064b0b980b94021306120321043ba63b8b6a79076b265a0b460b491849084a8b380a371838173b07321536052653250b19781b671a051b341534190415041403184b064b0a63021306120321043ba63b8b6a7a0b460b49184a8b387b381b370b380a3))).map Grid.toRows)
private def box19941_30_gram175_run32 : Option (Grid 12) := box19941_30_gram175_run32Rows.map Grid.ofRows
private theorem box19941_30_gram175_run32_eq : (box19941_30_gram175_run0.bind (run row19941Orientation.signs 32 0xb08480a3a05184b08490906292b1b980b94021303210b265a0b460b4918481b380a3215390626052653292b150b1b671b251a051b3415341403184b064b0b980b94021306120321043ba63b8b6a79076b265a0b460b491849084a8b380a371838173b07321536052653250b19781b671a051b341534190415041403184b064b0a63021306120321043ba63b8b6a7a0b460b49184a8b387b381b370b380a3)) = box19941_30_gram175_run32 := by decide +kernel

private def box19941_30_gram175_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram175_run32.bind (run row19941Orientation.signs 32 0xb08480a3a05184b08490906292b1b980b94021303210b265a0b460b4918481b380a3215390626052653292b150b1b671b251a051b3415341403184b064b0b980b94021306120321043ba63b8b6a79076b265a0b460b491849084a8b380a3))).map Grid.toRows)
private def box19941_30_gram175_run64 : Option (Grid 12) := box19941_30_gram175_run64Rows.map Grid.ofRows
private theorem box19941_30_gram175_run64_eq : (box19941_30_gram175_run32.bind (run row19941Orientation.signs 32 0xb08480a3a05184b08490906292b1b980b94021303210b265a0b460b4918481b380a3215390626052653292b150b1b671b251a051b3415341403184b064b0b980b94021306120321043ba63b8b6a79076b265a0b460b491849084a8b380a3)) = box19941_30_gram175_run64 := by decide +kernel

private def box19941_30_gram175_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram175_run64.bind (run row19941Orientation.signs 15 0xb08480a3a05184b08490906292b1b980b94021303210b265a0b460b49184))).map Grid.toRows)
private def box19941_30_gram175_run96 : Option (Grid 12) := box19941_30_gram175_run96Rows.map Grid.ofRows
private theorem box19941_30_gram175_run96_eq : (box19941_30_gram175_run64.bind (run row19941Orientation.signs 15 0xb08480a3a05184b08490906292b1b980b94021303210b265a0b460b49184)) = box19941_30_gram175_run96 := by decide +kernel

private theorem box19941_30_gram175_run : box19941_30_gram173_right.bind (run row19941Orientation.signs 111 0xb08480a3a05184b08490906292b1b980b94021303210b265a0b460b4918481b380a3215390626052653292b150b1b671b251a051b3415341403184b064b0b980b94021306120321043ba63b8b6a79076b265a0b460b491849084a8b380a371838173b07321536052653250b19781b671a051b341534190415041403184b064b0a63021306120321043ba63b8b6a7a0b460b49184a8b387b381b370b380a371838173b0732153605250b1b671a051b341a3415341403184b064b0a630612043ba63b8a5b4a1b4a0b460b4a8b387b381b3a0b3b07354b1b671b34164b06120) = box19941_30_gram175_run96 :=
  run_from_eq row19941Orientation.signs 32 79 0xb08480a3a05184b08490906292b1b980b94021303210b265a0b460b4918481b380a3215390626052653292b150b1b671b251a051b3415341403184b064b0b980b94021306120321043ba63b8b6a79076b265a0b460b491849084a8b380a371838173b07321536052653250b19781b671a051b341534190415041403184b064b0a63021306120321043ba63b8b6a7a0b460b49184a8b387b381b370b380a371838173b0732153605250b1b671a051b341a3415341403184b064b0a630612043ba63b8a5b4a1b4a0b460b4a8b387b381b3a0b3b07354b1b671b34164b06120 box19941_30_gram175_run0_eq (run_from_eq row19941Orientation.signs 32 47 0xb08480a3a05184b08490906292b1b980b94021303210b265a0b460b4918481b380a3215390626052653292b150b1b671b251a051b3415341403184b064b0b980b94021306120321043ba63b8b6a79076b265a0b460b491849084a8b380a371838173b07321536052653250b19781b671a051b341534190415041403184b064b0a63021306120321043ba63b8b6a7a0b460b49184a8b387b381b370b380a3 box19941_30_gram175_run32_eq (run_from_eq row19941Orientation.signs 32 15 0xb08480a3a05184b08490906292b1b980b94021303210b265a0b460b4918481b380a3215390626052653292b150b1b671b251a051b3415341403184b064b0b980b94021306120321043ba63b8b6a79076b265a0b460b491849084a8b380a3 box19941_30_gram175_run64_eq (box19941_30_gram175_run96_eq)))

def box19941_30_gram175 : Tree 12 := .close 111 0xb08480a3a05184b08490906292b1b980b94021303210b265a0b460b4918481b380a3215390626052653292b150b1b671b251a051b3415341403184b064b0b980b94021306120321043ba63b8b6a79076b265a0b460b491849084a8b380a371838173b07321536052653250b19781b671a051b341534190415041403184b064b0a63021306120321043ba63b8b6a7a0b460b49184a8b387b381b370b380a371838173b0732153605250b1b671a051b341a3415341403184b064b0a630612043ba63b8a5b4a1b4a0b460b4a8b387b381b3a0b3b07354b1b671b34164b06120
private theorem box19941_30_gram175_checked : box19941_30_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram173_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram175_run (by decide +kernel)

def box19941_30_gram173 : Tree 12 := .split 27 0x80a37183a8b387b381b3605250b1a051b073a04350b1b341403143bab341a34143bab07365b2b652a5b143b1b671b251b341b731b031 4 11 (41103732437500) box19941_30_gram174 box19941_30_gram175
private theorem box19941_30_gram173_checked : box19941_30_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram172_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram173_run box19941_30_gram173_left_eq box19941_30_gram173_right_eq box19941_30_gram174_checked box19941_30_gram175_checked

private def box19941_30_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram172_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram176_run0 : Option (Grid 12) := box19941_30_gram176_run0Rows.map Grid.ofRows
private theorem box19941_30_gram176_run0_eq : (box19941_30_gram172_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram176_run0 := by decide +kernel

private theorem box19941_30_gram176_run : box19941_30_gram172_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram176_run0 :=
  box19941_30_gram176_run0_eq

def box19941_30_gram176 : Tree 12 := .close 1 0xb031
private theorem box19941_30_gram176_checked : box19941_30_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram172_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram176_run (by decide +kernel)

def box19941_30_gram172 : Tree 12 := .split 1 0xa1b4 1 11 (86013174373092) box19941_30_gram173 box19941_30_gram176
private theorem box19941_30_gram172_checked : box19941_30_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram171_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram172_run box19941_30_gram172_left_eq box19941_30_gram172_right_eq box19941_30_gram173_checked box19941_30_gram176_checked

private def box19941_30_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram171_right.bind (run row19941Orientation.signs 2 0x65716153))).map Grid.toRows)
private def box19941_30_gram177_run0 : Option (Grid 12) := box19941_30_gram177_run0Rows.map Grid.ofRows
private theorem box19941_30_gram177_run0_eq : (box19941_30_gram171_right.bind (run row19941Orientation.signs 2 0x65716153)) = box19941_30_gram177_run0 := by decide +kernel

private theorem box19941_30_gram177_run : box19941_30_gram171_right.bind (run row19941Orientation.signs 2 0x65716153) = box19941_30_gram177_run0 :=
  box19941_30_gram177_run0_eq

private def box19941_30_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram177_run0 0 0 1 11 (86013174373092) false).map Grid.toRows)
private def box19941_30_gram177_left : Option (Grid 12) := box19941_30_gram177_leftRows.map Grid.ofRows
private theorem box19941_30_gram177_left_eq : splitChild? row19941Orientation.signs box19941_30_gram177_run0 0 0 1 11 (86013174373092) false = box19941_30_gram177_left := by decide +kernel

private def box19941_30_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram177_run0 0 0 1 11 (86013174373092) true).map Grid.toRows)
private def box19941_30_gram177_right : Option (Grid 12) := box19941_30_gram177_rightRows.map Grid.ofRows
private theorem box19941_30_gram177_right_eq : splitChild? row19941Orientation.signs box19941_30_gram177_run0 0 0 1 11 (86013174373092) true = box19941_30_gram177_right := by decide +kernel

private def box19941_30_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram177_left.bind (run row19941Orientation.signs 15 0x6052653250b163b8b073b671b3416120605243b150b1b073b251b731b031))).map Grid.toRows)
private def box19941_30_gram178_run0 : Option (Grid 12) := box19941_30_gram178_run0Rows.map Grid.ofRows
private theorem box19941_30_gram178_run0_eq : (box19941_30_gram177_left.bind (run row19941Orientation.signs 15 0x6052653250b163b8b073b671b3416120605243b150b1b073b251b731b031)) = box19941_30_gram178_run0 := by decide +kernel

private theorem box19941_30_gram178_run : box19941_30_gram177_left.bind (run row19941Orientation.signs 15 0x6052653250b163b8b073b671b3416120605243b150b1b073b251b731b031) = box19941_30_gram178_run0 :=
  box19941_30_gram178_run0_eq

private def box19941_30_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram178_run0 0 0 4 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram178_left : Option (Grid 12) := box19941_30_gram178_leftRows.map Grid.ofRows
private theorem box19941_30_gram178_left_eq : splitChild? row19941Orientation.signs box19941_30_gram178_run0 0 0 4 11 (63558453405296) false = box19941_30_gram178_left := by decide +kernel

private def box19941_30_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram178_run0 0 0 4 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram178_right : Option (Grid 12) := box19941_30_gram178_rightRows.map Grid.ofRows
private theorem box19941_30_gram178_right_eq : splitChild? row19941Orientation.signs box19941_30_gram178_run0 0 0 4 11 (63558453405296) true = box19941_30_gram178_right := by decide +kernel

private def box19941_30_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram178_left.bind (run row19941Orientation.signs 32 0xa630612060b464b16120b6a7a63061b460b4918464b184b0b6a7817380734031a63043ba63b8a0b487b381b370b3605250b1b671a05140316120b073605250b1b341a34143ba71baa5b4a1b4b07354b143b1b341))).map Grid.toRows)
private def box19941_30_gram179_run0 : Option (Grid 12) := box19941_30_gram179_run0Rows.map Grid.ofRows
private theorem box19941_30_gram179_run0_eq : (box19941_30_gram178_left.bind (run row19941Orientation.signs 32 0xa630612060b464b16120b6a7a63061b460b4918464b184b0b6a7817380734031a63043ba63b8a0b487b381b370b3605250b1b671a05140316120b073605250b1b341a34143ba71baa5b4a1b4b07354b143b1b341)) = box19941_30_gram179_run0 := by decide +kernel

private def box19941_30_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram179_run0.bind (run row19941Orientation.signs 10 0xa630612060b464b16120b6a7a63061b460b49184))).map Grid.toRows)
private def box19941_30_gram179_run32 : Option (Grid 12) := box19941_30_gram179_run32Rows.map Grid.ofRows
private theorem box19941_30_gram179_run32_eq : (box19941_30_gram179_run0.bind (run row19941Orientation.signs 10 0xa630612060b464b16120b6a7a63061b460b49184)) = box19941_30_gram179_run32 := by decide +kernel

private theorem box19941_30_gram179_run : box19941_30_gram178_left.bind (run row19941Orientation.signs 42 0xa630612060b464b16120b6a7a63061b460b4918464b184b0b6a7817380734031a63043ba63b8a0b487b381b370b3605250b1b671a05140316120b073605250b1b341a34143ba71baa5b4a1b4b07354b143b1b341) = box19941_30_gram179_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0xa630612060b464b16120b6a7a63061b460b4918464b184b0b6a7817380734031a63043ba63b8a0b487b381b370b3605250b1b671a05140316120b073605250b1b341a34143ba71baa5b4a1b4b07354b143b1b341 box19941_30_gram179_run0_eq (box19941_30_gram179_run32_eq)

private def box19941_30_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram179_run32 0 0 1 11 (80399494131143) false).map Grid.toRows)
private def box19941_30_gram179_left : Option (Grid 12) := box19941_30_gram179_leftRows.map Grid.ofRows
private theorem box19941_30_gram179_left_eq : splitChild? row19941Orientation.signs box19941_30_gram179_run32 0 0 1 11 (80399494131143) false = box19941_30_gram179_left := by decide +kernel

private def box19941_30_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram179_run32 0 0 1 11 (80399494131143) true).map Grid.toRows)
private def box19941_30_gram179_right : Option (Grid 12) := box19941_30_gram179_rightRows.map Grid.ofRows
private theorem box19941_30_gram179_right_eq : splitChild? row19941Orientation.signs box19941_30_gram179_run32 0 0 1 11 (80399494131143) true = box19941_30_gram179_right := by decide +kernel

private def box19941_30_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram179_left.bind (run row19941Orientation.signs 32 0x9130931093b891b491a49084906292b1b25184b08490b980b940a94021303210b26560b49174807321539062605292b150b140b1b6719761b251b980b940213061203210b6a79076b26561b460b49184908487b381b370b38173b07380732153653264b163b19781b671a051b341904184b0a63021306120321074ba71bab6a7a1b461b460b487b370b32153605264b153b143b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_30_gram180_run0 : Option (Grid 12) := box19941_30_gram180_run0Rows.map Grid.ofRows
private theorem box19941_30_gram180_run0_eq : (box19941_30_gram179_left.bind (run row19941Orientation.signs 32 0x9130931093b891b491a49084906292b1b25184b08490b980b940a94021303210b26560b49174807321539062605292b150b140b1b6719761b251b980b940213061203210b6a79076b26561b460b49184908487b381b370b38173b07380732153653264b163b19781b671a051b341904184b0a63021306120321074ba71bab6a7a1b461b460b487b370b32153605264b153b143b150b140b1b671b731b031)) = box19941_30_gram180_run0 := by decide +kernel

private def box19941_30_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram180_run0.bind (run row19941Orientation.signs 32 0x9130931093b891b491a49084906292b1b25184b08490b980b940a94021303210b26560b49174807321539062605292b150b140b1b6719761b251b980b940213061203210b6a79076b26561b460b49184908487b381b370b38173b0738073))).map Grid.toRows)
private def box19941_30_gram180_run32 : Option (Grid 12) := box19941_30_gram180_run32Rows.map Grid.ofRows
private theorem box19941_30_gram180_run32_eq : (box19941_30_gram180_run0.bind (run row19941Orientation.signs 32 0x9130931093b891b491a49084906292b1b25184b08490b980b940a94021303210b26560b49174807321539062605292b150b140b1b6719761b251b980b940213061203210b6a79076b26561b460b49184908487b381b370b38173b0738073)) = box19941_30_gram180_run32 := by decide +kernel

private def box19941_30_gram180_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram180_run32.bind (run row19941Orientation.signs 15 0x9130931093b891b491a49084906292b1b25184b08490b980b940a9402130))).map Grid.toRows)
private def box19941_30_gram180_run64 : Option (Grid 12) := box19941_30_gram180_run64Rows.map Grid.ofRows
private theorem box19941_30_gram180_run64_eq : (box19941_30_gram180_run32.bind (run row19941Orientation.signs 15 0x9130931093b891b491a49084906292b1b25184b08490b980b940a9402130)) = box19941_30_gram180_run64 := by decide +kernel

private theorem box19941_30_gram180_run : box19941_30_gram179_left.bind (run row19941Orientation.signs 79 0x9130931093b891b491a49084906292b1b25184b08490b980b940a94021303210b26560b49174807321539062605292b150b140b1b6719761b251b980b940213061203210b6a79076b26561b460b49184908487b381b370b38173b07380732153653264b163b19781b671a051b341904184b0a63021306120321074ba71bab6a7a1b461b460b487b370b32153605264b153b143b150b140b1b671b731b031) = box19941_30_gram180_run64 :=
  run_from_eq row19941Orientation.signs 32 47 0x9130931093b891b491a49084906292b1b25184b08490b980b940a94021303210b26560b49174807321539062605292b150b140b1b6719761b251b980b940213061203210b6a79076b26561b460b49184908487b381b370b38173b07380732153653264b163b19781b671a051b341904184b0a63021306120321074ba71bab6a7a1b461b460b487b370b32153605264b153b143b150b140b1b671b731b031 box19941_30_gram180_run0_eq (run_from_eq row19941Orientation.signs 32 15 0x9130931093b891b491a49084906292b1b25184b08490b980b940a94021303210b26560b49174807321539062605292b150b140b1b6719761b251b980b940213061203210b6a79076b26561b460b49184908487b381b370b38173b0738073 box19941_30_gram180_run32_eq (box19941_30_gram180_run64_eq))

def box19941_30_gram180 : Tree 12 := .close 79 0x9130931093b891b491a49084906292b1b25184b08490b980b940a94021303210b26560b49174807321539062605292b150b140b1b6719761b251b980b940213061203210b6a79076b26561b460b49184908487b381b370b38173b07380732153653264b163b19781b671a051b341904184b0a63021306120321074ba71bab6a7a1b461b460b487b370b32153605264b153b143b150b140b1b671b731b031
private theorem box19941_30_gram180_checked : box19941_30_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram179_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram180_run (by decide +kernel)

private def box19941_30_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram179_right.bind (run row19941Orientation.signs 21 0x809480739062605292b150b1b981403184b0918487b381b3b073b25353b143b1b971b341b731b231b031))).map Grid.toRows)
private def box19941_30_gram181_run0 : Option (Grid 12) := box19941_30_gram181_run0Rows.map Grid.ofRows
private theorem box19941_30_gram181_run0_eq : (box19941_30_gram179_right.bind (run row19941Orientation.signs 21 0x809480739062605292b150b1b981403184b0918487b381b3b073b25353b143b1b971b341b731b231b031)) = box19941_30_gram181_run0 := by decide +kernel

private theorem box19941_30_gram181_run : box19941_30_gram179_right.bind (run row19941Orientation.signs 21 0x809480739062605292b150b1b981403184b0918487b381b3b073b25353b143b1b971b341b731b231b031) = box19941_30_gram181_run0 :=
  box19941_30_gram181_run0_eq

def box19941_30_gram181 : Tree 12 := .close 21 0x809480739062605292b150b1b981403184b0918487b381b3b073b25353b143b1b971b341b731b231b031
private theorem box19941_30_gram181_checked : box19941_30_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram179_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram181_run (by decide +kernel)

def box19941_30_gram179 : Tree 12 := .split 42 0xa630612060b464b16120b6a7a63061b460b4918464b184b0b6a7817380734031a63043ba63b8a0b487b381b370b3605250b1b671a05140316120b073605250b1b341a34143ba71baa5b4a1b4b07354b143b1b341 1 11 (80399494131143) box19941_30_gram180 box19941_30_gram181
private theorem box19941_30_gram179_checked : box19941_30_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram178_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram179_run box19941_30_gram179_left_eq box19941_30_gram179_right_eq box19941_30_gram180_checked box19941_30_gram181_checked

private def box19941_30_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram178_right.bind (run row19941Orientation.signs 26 0xb6716120b6a761b460b4a67464b1b6a761b4a67464b1b6a791a4b974a974a674817364b1b6717031612074ba71bab6a7a1b440b1))).map Grid.toRows)
private def box19941_30_gram182_run0 : Option (Grid 12) := box19941_30_gram182_run0Rows.map Grid.ofRows
private theorem box19941_30_gram182_run0_eq : (box19941_30_gram178_right.bind (run row19941Orientation.signs 26 0xb6716120b6a761b460b4a67464b1b6a761b4a67464b1b6a791a4b974a974a674817364b1b6717031612074ba71bab6a7a1b440b1)) = box19941_30_gram182_run0 := by decide +kernel

private theorem box19941_30_gram182_run : box19941_30_gram178_right.bind (run row19941Orientation.signs 26 0xb6716120b6a761b460b4a67464b1b6a761b4a67464b1b6a791a4b974a974a674817364b1b6717031612074ba71bab6a7a1b440b1) = box19941_30_gram182_run0 :=
  box19941_30_gram182_run0_eq

private def box19941_30_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram182_run0 0 0 3 11 (-126628499268834) false).map Grid.toRows)
private def box19941_30_gram182_left : Option (Grid 12) := box19941_30_gram182_leftRows.map Grid.ofRows
private theorem box19941_30_gram182_left_eq : splitChild? row19941Orientation.signs box19941_30_gram182_run0 0 0 3 11 (-126628499268834) false = box19941_30_gram182_left := by decide +kernel

private def box19941_30_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram182_run0 0 0 3 11 (-126628499268834) true).map Grid.toRows)
private def box19941_30_gram182_right : Option (Grid 12) := box19941_30_gram182_rightRows.map Grid.ofRows
private theorem box19941_30_gram182_right_eq : splitChild? row19941Orientation.signs box19941_30_gram182_run0 0 0 3 11 (-126628499268834) true = box19941_30_gram182_right := by decide +kernel

private def box19941_30_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram182_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram183_run0 : Option (Grid 12) := box19941_30_gram183_run0Rows.map Grid.ofRows
private theorem box19941_30_gram183_run0_eq : (box19941_30_gram182_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram183_run0 := by decide +kernel

private theorem box19941_30_gram183_run : box19941_30_gram182_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram183_run0 :=
  box19941_30_gram183_run0_eq

def box19941_30_gram183 : Tree 12 := .close 1 0xb031
private theorem box19941_30_gram183_checked : box19941_30_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram182_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram183_run (by decide +kernel)

private def box19941_30_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram182_right.bind (run row19941Orientation.signs 32 0x30b880b4b094b0849062923193b08490b9809180b94093b891b46094906292b19081b980b940b26560b491749062653292b1b6719761904184b063706120b26561b460b49174817380736052653264b150b140b19781b6716370612060b487b381b3b073))).map Grid.toRows)
private def box19941_30_gram184_run0 : Option (Grid 12) := box19941_30_gram184_run0Rows.map Grid.ofRows
private theorem box19941_30_gram184_run0_eq : (box19941_30_gram182_right.bind (run row19941Orientation.signs 32 0x30b880b4b094b0849062923193b08490b9809180b94093b891b46094906292b19081b980b940b26560b491749062653292b1b6719761904184b063706120b26561b460b49174817380736052653264b150b140b19781b6716370612060b487b381b3b073)) = box19941_30_gram184_run0 := by decide +kernel

private def box19941_30_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram184_run0.bind (run row19941Orientation.signs 18 0x30b880b4b094b0849062923193b08490b9809180b94093b891b46094906292b19081b980))).map Grid.toRows)
private def box19941_30_gram184_run32 : Option (Grid 12) := box19941_30_gram184_run32Rows.map Grid.ofRows
private theorem box19941_30_gram184_run32_eq : (box19941_30_gram184_run0.bind (run row19941Orientation.signs 18 0x30b880b4b094b0849062923193b08490b9809180b94093b891b46094906292b19081b980)) = box19941_30_gram184_run32 := by decide +kernel

private theorem box19941_30_gram184_run : box19941_30_gram182_right.bind (run row19941Orientation.signs 50 0x30b880b4b094b0849062923193b08490b9809180b94093b891b46094906292b19081b980b940b26560b491749062653292b1b6719761904184b063706120b26561b460b49174817380736052653264b150b140b19781b6716370612060b487b381b3b073) = box19941_30_gram184_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x30b880b4b094b0849062923193b08490b9809180b94093b891b46094906292b19081b980b940b26560b491749062653292b1b6719761904184b063706120b26561b460b49174817380736052653264b150b140b19781b6716370612060b487b381b3b073 box19941_30_gram184_run0_eq (box19941_30_gram184_run32_eq)

def box19941_30_gram184 : Tree 12 := .close 50 0x30b880b4b094b0849062923193b08490b9809180b94093b891b46094906292b19081b980b940b26560b491749062653292b1b6719761904184b063706120b26561b460b49174817380736052653264b150b140b19781b6716370612060b487b381b3b073
private theorem box19941_30_gram184_checked : box19941_30_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram182_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram184_run (by decide +kernel)

def box19941_30_gram182 : Tree 12 := .split 26 0xb6716120b6a761b460b4a67464b1b6a761b4a67464b1b6a791a4b974a974a674817364b1b6717031612074ba71bab6a7a1b440b1 3 11 (-126628499268834) box19941_30_gram183 box19941_30_gram184
private theorem box19941_30_gram182_checked : box19941_30_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram178_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram182_run box19941_30_gram182_left_eq box19941_30_gram182_right_eq box19941_30_gram183_checked box19941_30_gram184_checked

def box19941_30_gram178 : Tree 12 := .split 15 0x6052653250b163b8b073b671b3416120605243b150b1b073b251b731b031 4 11 (63558453405296) box19941_30_gram179 box19941_30_gram182
private theorem box19941_30_gram178_checked : box19941_30_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram177_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram178_run box19941_30_gram178_left_eq box19941_30_gram178_right_eq box19941_30_gram179_checked box19941_30_gram182_checked

private def box19941_30_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram177_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram185_run0 : Option (Grid 12) := box19941_30_gram185_run0Rows.map Grid.ofRows
private theorem box19941_30_gram185_run0_eq : (box19941_30_gram177_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram185_run0 := by decide +kernel

private theorem box19941_30_gram185_run : box19941_30_gram177_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram185_run0 :=
  box19941_30_gram185_run0_eq

def box19941_30_gram185 : Tree 12 := .close 1 0xb031
private theorem box19941_30_gram185_checked : box19941_30_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram177_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram185_run (by decide +kernel)

def box19941_30_gram177 : Tree 12 := .split 2 0x65716153 1 11 (86013174373092) box19941_30_gram178 box19941_30_gram185
private theorem box19941_30_gram177_checked : box19941_30_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram171_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram177_run box19941_30_gram177_left_eq box19941_30_gram177_right_eq box19941_30_gram178_checked box19941_30_gram185_checked

def box19941_30_gram171 : Tree 12 := .split 4 0x708187b381b3b341 4 11 (52331092921398) box19941_30_gram172 box19941_30_gram177
private theorem box19941_30_gram171_checked : box19941_30_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram170_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram171_run box19941_30_gram171_left_eq box19941_30_gram171_right_eq box19941_30_gram172_checked box19941_30_gram177_checked

private def box19941_30_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram170_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram186_run0 : Option (Grid 12) := box19941_30_gram186_run0Rows.map Grid.ofRows
private theorem box19941_30_gram186_run0_eq : (box19941_30_gram170_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram186_run0 := by decide +kernel

private theorem box19941_30_gram186_run : box19941_30_gram170_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram186_run0 :=
  box19941_30_gram186_run0_eq

def box19941_30_gram186 : Tree 12 := .close 1 0xb031
private theorem box19941_30_gram186_checked : box19941_30_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram170_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram186_run (by decide +kernel)

def box19941_30_gram170 : Tree 12 := .split 0 0x0 1 11 (97240534856990) box19941_30_gram171 box19941_30_gram186
private theorem box19941_30_gram170_checked : box19941_30_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram169_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram170_run box19941_30_gram170_left_eq box19941_30_gram170_right_eq box19941_30_gram171_checked box19941_30_gram186_checked

private theorem box19941_30_gram187_run : box19941_30_gram169_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram169_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram169_right

private def box19941_30_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram169_right 0 0 3 11 (-146994485552333) false).map Grid.toRows)
private def box19941_30_gram187_left : Option (Grid 12) := box19941_30_gram187_leftRows.map Grid.ofRows
private theorem box19941_30_gram187_left_eq : splitChild? row19941Orientation.signs box19941_30_gram169_right 0 0 3 11 (-146994485552333) false = box19941_30_gram187_left := by decide +kernel

private def box19941_30_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram169_right 0 0 3 11 (-146994485552333) true).map Grid.toRows)
private def box19941_30_gram187_right : Option (Grid 12) := box19941_30_gram187_rightRows.map Grid.ofRows
private theorem box19941_30_gram187_right_eq : splitChild? row19941Orientation.signs box19941_30_gram169_right 0 0 3 11 (-146994485552333) true = box19941_30_gram187_right := by decide +kernel

private def box19941_30_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram187_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram188_run0 : Option (Grid 12) := box19941_30_gram188_run0Rows.map Grid.ofRows
private theorem box19941_30_gram188_run0_eq : (box19941_30_gram187_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram188_run0 := by decide +kernel

private theorem box19941_30_gram188_run : box19941_30_gram187_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram188_run0 :=
  box19941_30_gram188_run0_eq

def box19941_30_gram188 : Tree 12 := .close 1 0xb031
private theorem box19941_30_gram188_checked : box19941_30_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram187_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram188_run (by decide +kernel)

private theorem box19941_30_gram189_run : box19941_30_gram187_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram187_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram187_right

private def box19941_30_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram187_right 0 0 1 11 (97240534856990) false).map Grid.toRows)
private def box19941_30_gram189_left : Option (Grid 12) := box19941_30_gram189_leftRows.map Grid.ofRows
private theorem box19941_30_gram189_left_eq : splitChild? row19941Orientation.signs box19941_30_gram187_right 0 0 1 11 (97240534856990) false = box19941_30_gram189_left := by decide +kernel

private def box19941_30_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram187_right 0 0 1 11 (97240534856990) true).map Grid.toRows)
private def box19941_30_gram189_right : Option (Grid 12) := box19941_30_gram189_rightRows.map Grid.ofRows
private theorem box19941_30_gram189_right_eq : splitChild? row19941Orientation.signs box19941_30_gram187_right 0 0 1 11 (97240534856990) true = box19941_30_gram189_right := by decide +kernel

private def box19941_30_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram189_left.bind (run row19941Orientation.signs 3 0x74bab731b031))).map Grid.toRows)
private def box19941_30_gram190_run0 : Option (Grid 12) := box19941_30_gram190_run0Rows.map Grid.ofRows
private theorem box19941_30_gram190_run0_eq : (box19941_30_gram189_left.bind (run row19941Orientation.signs 3 0x74bab731b031)) = box19941_30_gram190_run0 := by decide +kernel

private theorem box19941_30_gram190_run : box19941_30_gram189_left.bind (run row19941Orientation.signs 3 0x74bab731b031) = box19941_30_gram190_run0 :=
  box19941_30_gram190_run0_eq

private def box19941_30_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram190_run0 0 0 4 11 (97240534856990) false).map Grid.toRows)
private def box19941_30_gram190_left : Option (Grid 12) := box19941_30_gram190_leftRows.map Grid.ofRows
private theorem box19941_30_gram190_left_eq : splitChild? row19941Orientation.signs box19941_30_gram190_run0 0 0 4 11 (97240534856990) false = box19941_30_gram190_left := by decide +kernel

private def box19941_30_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram190_run0 0 0 4 11 (97240534856990) true).map Grid.toRows)
private def box19941_30_gram190_right : Option (Grid 12) := box19941_30_gram190_rightRows.map Grid.ofRows
private theorem box19941_30_gram190_right_eq : splitChild? row19941Orientation.signs box19941_30_gram190_run0 0 0 4 11 (97240534856990) true = box19941_30_gram190_right := by decide +kernel

private def box19941_30_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram190_left.bind (run row19941Orientation.signs 4 0x657171baa1b470b4))).map Grid.toRows)
private def box19941_30_gram191_run0 : Option (Grid 12) := box19941_30_gram191_run0Rows.map Grid.ofRows
private theorem box19941_30_gram191_run0_eq : (box19941_30_gram190_left.bind (run row19941Orientation.signs 4 0x657171baa1b470b4)) = box19941_30_gram191_run0 := by decide +kernel

private theorem box19941_30_gram191_run : box19941_30_gram190_left.bind (run row19941Orientation.signs 4 0x657171baa1b470b4) = box19941_30_gram191_run0 :=
  box19941_30_gram191_run0_eq

private def box19941_30_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram191_run0 0 0 3 11 (-133344870688560) false).map Grid.toRows)
private def box19941_30_gram191_left : Option (Grid 12) := box19941_30_gram191_leftRows.map Grid.ofRows
private theorem box19941_30_gram191_left_eq : splitChild? row19941Orientation.signs box19941_30_gram191_run0 0 0 3 11 (-133344870688560) false = box19941_30_gram191_left := by decide +kernel

private def box19941_30_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram191_run0 0 0 3 11 (-133344870688560) true).map Grid.toRows)
private def box19941_30_gram191_right : Option (Grid 12) := box19941_30_gram191_rightRows.map Grid.ofRows
private theorem box19941_30_gram191_right_eq : splitChild? row19941Orientation.signs box19941_30_gram191_run0 0 0 3 11 (-133344870688560) true = box19941_30_gram191_right := by decide +kernel

private def box19941_30_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram191_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram192_run0 : Option (Grid 12) := box19941_30_gram192_run0Rows.map Grid.ofRows
private theorem box19941_30_gram192_run0_eq : (box19941_30_gram191_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram192_run0 := by decide +kernel

private theorem box19941_30_gram192_run : box19941_30_gram191_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram192_run0 :=
  box19941_30_gram192_run0_eq

def box19941_30_gram192 : Tree 12 := .close 1 0xb031
private theorem box19941_30_gram192_checked : box19941_30_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram191_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram192_run (by decide +kernel)

private def box19941_30_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram191_right.bind (run row19941Orientation.signs 12 0xb6a7a6746152653264b163b8b6a7a674b671615381b3b073))).map Grid.toRows)
private def box19941_30_gram193_run0 : Option (Grid 12) := box19941_30_gram193_run0Rows.map Grid.ofRows
private theorem box19941_30_gram193_run0_eq : (box19941_30_gram191_right.bind (run row19941Orientation.signs 12 0xb6a7a6746152653264b163b8b6a7a674b671615381b3b073)) = box19941_30_gram193_run0 := by decide +kernel

private theorem box19941_30_gram193_run : box19941_30_gram191_right.bind (run row19941Orientation.signs 12 0xb6a7a6746152653264b163b8b6a7a674b671615381b3b073) = box19941_30_gram193_run0 :=
  box19941_30_gram193_run0_eq

private def box19941_30_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram193_run0 0 0 1 11 (86013174373092) false).map Grid.toRows)
private def box19941_30_gram193_left : Option (Grid 12) := box19941_30_gram193_leftRows.map Grid.ofRows
private theorem box19941_30_gram193_left_eq : splitChild? row19941Orientation.signs box19941_30_gram193_run0 0 0 1 11 (86013174373092) false = box19941_30_gram193_left := by decide +kernel

private def box19941_30_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram193_run0 0 0 1 11 (86013174373092) true).map Grid.toRows)
private def box19941_30_gram193_right : Option (Grid 12) := box19941_30_gram193_rightRows.map Grid.ofRows
private theorem box19941_30_gram193_right_eq : splitChild? row19941Orientation.signs box19941_30_gram193_run0 0 0 1 11 (86013174373092) true = box19941_30_gram193_right := by decide +kernel

private def box19941_30_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram193_left.bind (run row19941Orientation.signs 32 0x60a7a0b4a694a0947094b0839062b091809160814081a971926186908490749081909180618097402130321074ba4097a07621b5b26561b470949174907480739062b69186919271b7418741849064908190b980918061809740724074ba429660949174907480737253906264b192b142b18691b67184719761b7417541b980612074bab26561b460949174907487b38073906264b192b19081b6719761b741904161b074bab6a786a7b26561b460b4b974a674917487b364b1b671b74161b0723074bab6a797b461b491a4a974a6748173b671b741703164b0612074ba71bab6a742b5a1b4a67487b3605264b154b150b140b1b671b251b741b031))).map Grid.toRows)
private def box19941_30_gram194_run0 : Option (Grid 12) := box19941_30_gram194_run0Rows.map Grid.ofRows
private theorem box19941_30_gram194_run0_eq : (box19941_30_gram193_left.bind (run row19941Orientation.signs 32 0x60a7a0b4a694a0947094b0839062b091809160814081a971926186908490749081909180618097402130321074ba4097a07621b5b26561b470949174907480739062b69186919271b7418741849064908190b980918061809740724074ba429660949174907480737253906264b192b142b18691b67184719761b7417541b980612074bab26561b460949174907487b38073906264b192b19081b6719761b741904161b074bab6a786a7b26561b460b4b974a674917487b364b1b671b74161b0723074bab6a797b461b491a4a974a6748173b671b741703164b0612074ba71bab6a742b5a1b4a67487b3605264b154b150b140b1b671b251b741b031)) = box19941_30_gram194_run0 := by decide +kernel

private def box19941_30_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram194_run0.bind (run row19941Orientation.signs 32 0x60a7a0b4a694a0947094b0839062b091809160814081a971926186908490749081909180618097402130321074ba4097a07621b5b26561b470949174907480739062b69186919271b7418741849064908190b980918061809740724074ba429660949174907480737253906264b192b142b18691b67184719761b7417541b980612074bab26561b460949174907487b38073906264b192b19081b6719761b741904161b074bab6a786a7b26561b460b4b974a674917487b364b1b671))).map Grid.toRows)
private def box19941_30_gram194_run32 : Option (Grid 12) := box19941_30_gram194_run32Rows.map Grid.ofRows
private theorem box19941_30_gram194_run32_eq : (box19941_30_gram194_run0.bind (run row19941Orientation.signs 32 0x60a7a0b4a694a0947094b0839062b091809160814081a971926186908490749081909180618097402130321074ba4097a07621b5b26561b470949174907480739062b69186919271b7418741849064908190b980918061809740724074ba429660949174907480737253906264b192b142b18691b67184719761b7417541b980612074bab26561b460949174907487b38073906264b192b19081b6719761b741904161b074bab6a786a7b26561b460b4b974a674917487b364b1b671)) = box19941_30_gram194_run32 := by decide +kernel

private def box19941_30_gram194_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram194_run32.bind (run row19941Orientation.signs 32 0x60a7a0b4a694a0947094b0839062b091809160814081a971926186908490749081909180618097402130321074ba4097a07621b5b26561b470949174907480739062b69186919271b7418741849064908190b980918061809740724074ba429660949174907480737253906264b192b142b18691b67184719761b741))).map Grid.toRows)
private def box19941_30_gram194_run64 : Option (Grid 12) := box19941_30_gram194_run64Rows.map Grid.ofRows
private theorem box19941_30_gram194_run64_eq : (box19941_30_gram194_run32.bind (run row19941Orientation.signs 32 0x60a7a0b4a694a0947094b0839062b091809160814081a971926186908490749081909180618097402130321074ba4097a07621b5b26561b470949174907480739062b69186919271b7418741849064908190b980918061809740724074ba429660949174907480737253906264b192b142b18691b67184719761b741)) = box19941_30_gram194_run64 := by decide +kernel

private def box19941_30_gram194_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram194_run64.bind (run row19941Orientation.signs 30 0x60a7a0b4a694a0947094b0839062b091809160814081a971926186908490749081909180618097402130321074ba4097a07621b5b26561b470949174))).map Grid.toRows)
private def box19941_30_gram194_run96 : Option (Grid 12) := box19941_30_gram194_run96Rows.map Grid.ofRows
private theorem box19941_30_gram194_run96_eq : (box19941_30_gram194_run64.bind (run row19941Orientation.signs 30 0x60a7a0b4a694a0947094b0839062b091809160814081a971926186908490749081909180618097402130321074ba4097a07621b5b26561b470949174)) = box19941_30_gram194_run96 := by decide +kernel

private theorem box19941_30_gram194_run : box19941_30_gram193_left.bind (run row19941Orientation.signs 126 0x60a7a0b4a694a0947094b0839062b091809160814081a971926186908490749081909180618097402130321074ba4097a07621b5b26561b470949174907480739062b69186919271b7418741849064908190b980918061809740724074ba429660949174907480737253906264b192b142b18691b67184719761b7417541b980612074bab26561b460949174907487b38073906264b192b19081b6719761b741904161b074bab6a786a7b26561b460b4b974a674917487b364b1b671b74161b0723074bab6a797b461b491a4a974a6748173b671b741703164b0612074ba71bab6a742b5a1b4a67487b3605264b154b150b140b1b671b251b741b031) = box19941_30_gram194_run96 :=
  run_from_eq row19941Orientation.signs 32 94 0x60a7a0b4a694a0947094b0839062b091809160814081a971926186908490749081909180618097402130321074ba4097a07621b5b26561b470949174907480739062b69186919271b7418741849064908190b980918061809740724074ba429660949174907480737253906264b192b142b18691b67184719761b7417541b980612074bab26561b460949174907487b38073906264b192b19081b6719761b741904161b074bab6a786a7b26561b460b4b974a674917487b364b1b671b74161b0723074bab6a797b461b491a4a974a6748173b671b741703164b0612074ba71bab6a742b5a1b4a67487b3605264b154b150b140b1b671b251b741b031 box19941_30_gram194_run0_eq (run_from_eq row19941Orientation.signs 32 62 0x60a7a0b4a694a0947094b0839062b091809160814081a971926186908490749081909180618097402130321074ba4097a07621b5b26561b470949174907480739062b69186919271b7418741849064908190b980918061809740724074ba429660949174907480737253906264b192b142b18691b67184719761b7417541b980612074bab26561b460949174907487b38073906264b192b19081b6719761b741904161b074bab6a786a7b26561b460b4b974a674917487b364b1b671 box19941_30_gram194_run32_eq (run_from_eq row19941Orientation.signs 32 30 0x60a7a0b4a694a0947094b0839062b091809160814081a971926186908490749081909180618097402130321074ba4097a07621b5b26561b470949174907480739062b69186919271b7418741849064908190b980918061809740724074ba429660949174907480737253906264b192b142b18691b67184719761b741 box19941_30_gram194_run64_eq (box19941_30_gram194_run96_eq)))

def box19941_30_gram194 : Tree 12 := .close 126 0x60a7a0b4a694a0947094b0839062b091809160814081a971926186908490749081909180618097402130321074ba4097a07621b5b26561b470949174907480739062b69186919271b7418741849064908190b980918061809740724074ba429660949174907480737253906264b192b142b18691b67184719761b7417541b980612074bab26561b460949174907487b38073906264b192b19081b6719761b741904161b074bab6a786a7b26561b460b4b974a674917487b364b1b671b74161b0723074bab6a797b461b491a4a974a6748173b671b741703164b0612074ba71bab6a742b5a1b4a67487b3605264b154b150b140b1b671b251b741b031
private theorem box19941_30_gram194_checked : box19941_30_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram193_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram194_run (by decide +kernel)

private def box19941_30_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram193_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram195_run0 : Option (Grid 12) := box19941_30_gram195_run0Rows.map Grid.ofRows
private theorem box19941_30_gram195_run0_eq : (box19941_30_gram193_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram195_run0 := by decide +kernel

private theorem box19941_30_gram195_run : box19941_30_gram193_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram195_run0 :=
  box19941_30_gram195_run0_eq

def box19941_30_gram195 : Tree 12 := .close 1 0xb031
private theorem box19941_30_gram195_checked : box19941_30_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram193_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram195_run (by decide +kernel)

def box19941_30_gram193 : Tree 12 := .split 12 0xb6a7a6746152653264b163b8b6a7a674b671615381b3b073 1 11 (86013174373092) box19941_30_gram194 box19941_30_gram195
private theorem box19941_30_gram193_checked : box19941_30_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram191_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram193_run box19941_30_gram193_left_eq box19941_30_gram193_right_eq box19941_30_gram194_checked box19941_30_gram195_checked

def box19941_30_gram191 : Tree 12 := .split 4 0x657171baa1b470b4 3 11 (-133344870688560) box19941_30_gram192 box19941_30_gram193
private theorem box19941_30_gram191_checked : box19941_30_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram190_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram191_run box19941_30_gram191_left_eq box19941_30_gram191_right_eq box19941_30_gram192_checked box19941_30_gram193_checked

private def box19941_30_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram190_right.bind (run row19941Orientation.signs 32 0xa691a971a67171ba61b9b6a761a7a9b4a1b4a67491746152653264b1b671b471b74174ba63b8b6a7617597b475b491a4b974a974a67461526532b6716571b741754174ba71ba63b8a1b454b1b671b741))).map Grid.toRows)
private def box19941_30_gram196_run0 : Option (Grid 12) := box19941_30_gram196_run0Rows.map Grid.ofRows
private theorem box19941_30_gram196_run0_eq : (box19941_30_gram190_right.bind (run row19941Orientation.signs 32 0xa691a971a67171ba61b9b6a761a7a9b4a1b4a67491746152653264b1b671b471b74174ba63b8b6a7617597b475b491a4b974a974a67461526532b6716571b741754174ba71ba63b8a1b454b1b671b741)) = box19941_30_gram196_run0 := by decide +kernel

private def box19941_30_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram196_run0.bind (run row19941Orientation.signs 8 0xa691a971a67171ba61b9b6a761a7a9b4))).map Grid.toRows)
private def box19941_30_gram196_run32 : Option (Grid 12) := box19941_30_gram196_run32Rows.map Grid.ofRows
private theorem box19941_30_gram196_run32_eq : (box19941_30_gram196_run0.bind (run row19941Orientation.signs 8 0xa691a971a67171ba61b9b6a761a7a9b4)) = box19941_30_gram196_run32 := by decide +kernel

private theorem box19941_30_gram196_run : box19941_30_gram190_right.bind (run row19941Orientation.signs 40 0xa691a971a67171ba61b9b6a761a7a9b4a1b4a67491746152653264b1b671b471b74174ba63b8b6a7617597b475b491a4b974a974a67461526532b6716571b741754174ba71ba63b8a1b454b1b671b741) = box19941_30_gram196_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0xa691a971a67171ba61b9b6a761a7a9b4a1b4a67491746152653264b1b671b471b74174ba63b8b6a7617597b475b491a4b974a974a67461526532b6716571b741754174ba71ba63b8a1b454b1b671b741 box19941_30_gram196_run0_eq (box19941_30_gram196_run32_eq)

def box19941_30_gram196 : Tree 12 := .close 40 0xa691a971a67171ba61b9b6a761a7a9b4a1b4a67491746152653264b1b671b471b74174ba63b8b6a7617597b475b491a4b974a974a67461526532b6716571b741754174ba71ba63b8a1b454b1b671b741
private theorem box19941_30_gram196_checked : box19941_30_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram190_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram196_run (by decide +kernel)

def box19941_30_gram190 : Tree 12 := .split 3 0x74bab731b031 4 11 (97240534856990) box19941_30_gram191 box19941_30_gram196
private theorem box19941_30_gram190_checked : box19941_30_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram189_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram190_run box19941_30_gram190_left_eq box19941_30_gram190_right_eq box19941_30_gram191_checked box19941_30_gram196_checked

private def box19941_30_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram189_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram197_run0 : Option (Grid 12) := box19941_30_gram197_run0Rows.map Grid.ofRows
private theorem box19941_30_gram197_run0_eq : (box19941_30_gram189_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram197_run0 := by decide +kernel

private theorem box19941_30_gram197_run : box19941_30_gram189_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram197_run0 :=
  box19941_30_gram197_run0_eq

def box19941_30_gram197 : Tree 12 := .close 1 0xb031
private theorem box19941_30_gram197_checked : box19941_30_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram189_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram197_run (by decide +kernel)

def box19941_30_gram189 : Tree 12 := .split 0 0x0 1 11 (97240534856990) box19941_30_gram190 box19941_30_gram197
private theorem box19941_30_gram189_checked : box19941_30_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram187_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram189_run box19941_30_gram189_left_eq box19941_30_gram189_right_eq box19941_30_gram190_checked box19941_30_gram197_checked

def box19941_30_gram187 : Tree 12 := .split 0 0x0 3 11 (-146994485552333) box19941_30_gram188 box19941_30_gram189
private theorem box19941_30_gram187_checked : box19941_30_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram169_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram187_run box19941_30_gram187_left_eq box19941_30_gram187_right_eq box19941_30_gram188_checked box19941_30_gram189_checked

def box19941_30_gram169 : Tree 12 := .split 0 0x0 4 11 (74785813889194) box19941_30_gram170 box19941_30_gram187
theorem box19941_30_gram169_checked : box19941_30_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram169_run box19941_30_gram169_left_eq box19941_30_gram169_right_eq box19941_30_gram170_checked box19941_30_gram187_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
