module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram770_left.bind (run row27686Orientation.signs 11 0x849371838173a07287a19871978371837083807387a1))).map Grid.toRows)
private def box27686_2_gram771_run0 : Option (Grid 12) := box27686_2_gram771_run0Rows.map Grid.ofRows
private theorem box27686_2_gram771_run0_eq : (box27686_2_gram770_left.bind (run row27686Orientation.signs 11 0x849371838173a07287a19871978371837083807387a1)) = box27686_2_gram771_run0 := by decide +kernel

private theorem box27686_2_gram771_run : box27686_2_gram770_left.bind (run row27686Orientation.signs 11 0x849371838173a07287a19871978371837083807387a1) = box27686_2_gram771_run0 :=
  box27686_2_gram771_run0_eq

private def box27686_2_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram771_run0 0 0 1 10 (38388397075799) false).map Grid.toRows)
private def box27686_2_gram771_left : Option (Grid 12) := box27686_2_gram771_leftRows.map Grid.ofRows
private theorem box27686_2_gram771_left_eq : splitChild? row27686Orientation.signs box27686_2_gram771_run0 0 0 1 10 (38388397075799) false = box27686_2_gram771_left := by decide +kernel

private def box27686_2_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram771_run0 0 0 1 10 (38388397075799) true).map Grid.toRows)
private def box27686_2_gram771_right : Option (Grid 12) := box27686_2_gram771_rightRows.map Grid.ofRows
private theorem box27686_2_gram771_right_eq : splitChild? row27686Orientation.signs box27686_2_gram771_run0 0 0 1 10 (38388397075799) true = box27686_2_gram771_right := by decide +kernel

private def box27686_2_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram771_left.bind (run row27686Orientation.signs 32 0x32103287218782b6217387a1b2a1ba817381a271b180327086402130b098b197ba8764a591837183b08381736072b06287a184a154a1b781738170814081a47176519831973190318031849097803270b193b783b1839183718381739143607287a175a1738170814081987197318731803184909840b3a8a38791877183847382738173807387a173814371))).map Grid.toRows)
private def box27686_2_gram772_run0 : Option (Grid 12) := box27686_2_gram772_run0Rows.map Grid.ofRows
private theorem box27686_2_gram772_run0_eq : (box27686_2_gram771_left.bind (run row27686Orientation.signs 32 0x32103287218782b6217387a1b2a1ba817381a271b180327086402130b098b197ba8764a591837183b08381736072b06287a184a154a1b781738170814081a47176519831973190318031849097803270b193b783b1839183718381739143607287a175a1738170814081987197318731803184909840b3a8a38791877183847382738173807387a173814371)) = box27686_2_gram772_run0 := by decide +kernel

private def box27686_2_gram772_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram772_run0.bind (run row27686Orientation.signs 32 0x32103287218782b6217387a1b2a1ba817381a271b180327086402130b098b197ba8764a591837183b08381736072b06287a184a154a1b781738170814081a471765198319731903180318490))).map Grid.toRows)
private def box27686_2_gram772_run32 : Option (Grid 12) := box27686_2_gram772_run32Rows.map Grid.ofRows
private theorem box27686_2_gram772_run32_eq : (box27686_2_gram772_run0.bind (run row27686Orientation.signs 32 0x32103287218782b6217387a1b2a1ba817381a271b180327086402130b098b197ba8764a591837183b08381736072b06287a184a154a1b781738170814081a471765198319731903180318490)) = box27686_2_gram772_run32 := by decide +kernel

private def box27686_2_gram772_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram772_run32.bind (run row27686Orientation.signs 6 0x32103287218782b6217387a1))).map Grid.toRows)
private def box27686_2_gram772_run64 : Option (Grid 12) := box27686_2_gram772_run64Rows.map Grid.ofRows
private theorem box27686_2_gram772_run64_eq : (box27686_2_gram772_run32.bind (run row27686Orientation.signs 6 0x32103287218782b6217387a1)) = box27686_2_gram772_run64 := by decide +kernel

private theorem box27686_2_gram772_run : box27686_2_gram771_left.bind (run row27686Orientation.signs 70 0x32103287218782b6217387a1b2a1ba817381a271b180327086402130b098b197ba8764a591837183b08381736072b06287a184a154a1b781738170814081a47176519831973190318031849097803270b193b783b1839183718381739143607287a175a1738170814081987197318731803184909840b3a8a38791877183847382738173807387a173814371) = box27686_2_gram772_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x32103287218782b6217387a1b2a1ba817381a271b180327086402130b098b197ba8764a591837183b08381736072b06287a184a154a1b781738170814081a47176519831973190318031849097803270b193b783b1839183718381739143607287a175a1738170814081987197318731803184909840b3a8a38791877183847382738173807387a173814371 box27686_2_gram772_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x32103287218782b6217387a1b2a1ba817381a271b180327086402130b098b197ba8764a591837183b08381736072b06287a184a154a1b781738170814081a471765198319731903180318490 box27686_2_gram772_run32_eq (box27686_2_gram772_run64_eq))

def box27686_2_gram772 : Tree 12 := .close 70 0x32103287218782b6217387a1b2a1ba817381a271b180327086402130b098b197ba8764a591837183b08381736072b06287a184a154a1b781738170814081a47176519831973190318031849097803270b193b783b1839183718381739143607287a175a1738170814081987197318731803184909840b3a8a38791877183847382738173807387a173814371
private theorem box27686_2_gram772_checked : box27686_2_gram772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram771_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram772_run (by decide +kernel)

private theorem box27686_2_gram773_run : box27686_2_gram771_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram771_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram771_right

private def box27686_2_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram771_right 0 0 3 7 (128533150661930) false).map Grid.toRows)
private def box27686_2_gram773_left : Option (Grid 12) := box27686_2_gram773_leftRows.map Grid.ofRows
private theorem box27686_2_gram773_left_eq : splitChild? row27686Orientation.signs box27686_2_gram771_right 0 0 3 7 (128533150661930) false = box27686_2_gram773_left := by decide +kernel

private def box27686_2_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram771_right 0 0 3 7 (128533150661930) true).map Grid.toRows)
private def box27686_2_gram773_right : Option (Grid 12) := box27686_2_gram773_rightRows.map Grid.ofRows
private theorem box27686_2_gram773_right_eq : splitChild? row27686Orientation.signs box27686_2_gram771_right 0 0 3 7 (128533150661930) true = box27686_2_gram773_right := by decide +kernel

private def box27686_2_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram773_left.bind (run row27686Orientation.signs 20 0xb193b183b3989831903180319183984092308490918032709840b783b083708384738173807387a1))).map Grid.toRows)
private def box27686_2_gram774_run0 : Option (Grid 12) := box27686_2_gram774_run0Rows.map Grid.ofRows
private theorem box27686_2_gram774_run0_eq : (box27686_2_gram773_left.bind (run row27686Orientation.signs 20 0xb193b183b3989831903180319183984092308490918032709840b783b083708384738173807387a1)) = box27686_2_gram774_run0 := by decide +kernel

private theorem box27686_2_gram774_run : box27686_2_gram773_left.bind (run row27686Orientation.signs 20 0xb193b183b3989831903180319183984092308490918032709840b783b083708384738173807387a1) = box27686_2_gram774_run0 :=
  box27686_2_gram774_run0_eq

private def box27686_2_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram774_run0 0 0 1 7 (-29223888643208) false).map Grid.toRows)
private def box27686_2_gram774_left : Option (Grid 12) := box27686_2_gram774_leftRows.map Grid.ofRows
private theorem box27686_2_gram774_left_eq : splitChild? row27686Orientation.signs box27686_2_gram774_run0 0 0 1 7 (-29223888643208) false = box27686_2_gram774_left := by decide +kernel

private def box27686_2_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram774_run0 0 0 1 7 (-29223888643208) true).map Grid.toRows)
private def box27686_2_gram774_right : Option (Grid 12) := box27686_2_gram774_rightRows.map Grid.ofRows
private theorem box27686_2_gram774_right_eq : splitChild? row27686Orientation.signs box27686_2_gram774_run0 0 0 1 7 (-29223888643208) true = box27686_2_gram774_right := by decide +kernel

private def box27686_2_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram774_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471))).map Grid.toRows)
private def box27686_2_gram775_run0 : Option (Grid 12) := box27686_2_gram775_run0Rows.map Grid.ofRows
private theorem box27686_2_gram775_run0_eq : (box27686_2_gram774_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471)) = box27686_2_gram775_run0 := by decide +kernel

private theorem box27686_2_gram775_run : box27686_2_gram774_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471) = box27686_2_gram775_run0 :=
  box27686_2_gram775_run0_eq

def box27686_2_gram775 : Tree 12 := .close 5 0x8174817387a184a1a471
private theorem box27686_2_gram775_checked : box27686_2_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram774_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram775_run (by decide +kernel)

private def box27686_2_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram774_right.bind (run row27686Orientation.signs 26 0x63b996b864728640427364518490439021736072b781408185715471765197803270a983827375a184a17081a471437197317031))).map Grid.toRows)
private def box27686_2_gram776_run0 : Option (Grid 12) := box27686_2_gram776_run0Rows.map Grid.ofRows
private theorem box27686_2_gram776_run0_eq : (box27686_2_gram774_right.bind (run row27686Orientation.signs 26 0x63b996b864728640427364518490439021736072b781408185715471765197803270a983827375a184a17081a471437197317031)) = box27686_2_gram776_run0 := by decide +kernel

private theorem box27686_2_gram776_run : box27686_2_gram774_right.bind (run row27686Orientation.signs 26 0x63b996b864728640427364518490439021736072b781408185715471765197803270a983827375a184a17081a471437197317031) = box27686_2_gram776_run0 :=
  box27686_2_gram776_run0_eq

private def box27686_2_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram776_run0 0 0 1 10 (50242228498878) false).map Grid.toRows)
private def box27686_2_gram776_left : Option (Grid 12) := box27686_2_gram776_leftRows.map Grid.ofRows
private theorem box27686_2_gram776_left_eq : splitChild? row27686Orientation.signs box27686_2_gram776_run0 0 0 1 10 (50242228498878) false = box27686_2_gram776_left := by decide +kernel

private def box27686_2_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram776_run0 0 0 1 10 (50242228498878) true).map Grid.toRows)
private def box27686_2_gram776_right : Option (Grid 12) := box27686_2_gram776_rightRows.map Grid.ofRows
private theorem box27686_2_gram776_right_eq : splitChild? row27686Orientation.signs box27686_2_gram776_run0 0 0 1 10 (50242228498878) true = box27686_2_gram776_right := by decide +kernel

private def box27686_2_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram776_left.bind (run row27686Orientation.signs 32 0x90b898b68675b062763263703270965098408640762063b960a996b8b398b297a685a9835043607285a184a150a1b781a381a08170814081a9719541983197319031803192a097808640b197a3874387a983918381737653645387a175a184a154a1a481a081a971a471a371a2716320))).map Grid.toRows)
private def box27686_2_gram777_run0 : Option (Grid 12) := box27686_2_gram777_run0Rows.map Grid.ofRows
private theorem box27686_2_gram777_run0_eq : (box27686_2_gram776_left.bind (run row27686Orientation.signs 32 0x90b898b68675b062763263703270965098408640762063b960a996b8b398b297a685a9835043607285a184a150a1b781a381a08170814081a9719541983197319031803192a097808640b197a3874387a983918381737653645387a175a184a154a1a481a081a971a471a371a2716320)) = box27686_2_gram777_run0 := by decide +kernel

private def box27686_2_gram777_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram777_run0.bind (run row27686Orientation.signs 24 0x90b898b68675b062763263703270965098408640762063b960a996b8b398b297a685a9835043607285a184a150a1b781))).map Grid.toRows)
private def box27686_2_gram777_run32 : Option (Grid 12) := box27686_2_gram777_run32Rows.map Grid.ofRows
private theorem box27686_2_gram777_run32_eq : (box27686_2_gram777_run0.bind (run row27686Orientation.signs 24 0x90b898b68675b062763263703270965098408640762063b960a996b8b398b297a685a9835043607285a184a150a1b781)) = box27686_2_gram777_run32 := by decide +kernel

private theorem box27686_2_gram777_run : box27686_2_gram776_left.bind (run row27686Orientation.signs 56 0x90b898b68675b062763263703270965098408640762063b960a996b8b398b297a685a9835043607285a184a150a1b781a381a08170814081a9719541983197319031803192a097808640b197a3874387a983918381737653645387a175a184a154a1a481a081a971a471a371a2716320) = box27686_2_gram777_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x90b898b68675b062763263703270965098408640762063b960a996b8b398b297a685a9835043607285a184a150a1b781a381a08170814081a9719541983197319031803192a097808640b197a3874387a983918381737653645387a175a184a154a1a481a081a971a471a371a2716320 box27686_2_gram777_run0_eq (box27686_2_gram777_run32_eq)

def box27686_2_gram777 : Tree 12 := .close 56 0x90b898b68675b062763263703270965098408640762063b960a996b8b398b297a685a9835043607285a184a150a1b781a381a08170814081a9719541983197319031803192a097808640b197a3874387a983918381737653645387a175a184a154a1a481a081a971a471a371a2716320
private theorem box27686_2_gram777_checked : box27686_2_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram776_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram777_run (by decide +kernel)

private def box27686_2_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram776_right.bind (run row27686Orientation.signs 32 0x90b8b062b2a1ba81ba71b780218060b882b6b194b094b062b480864060a996b8b29781736072b06287a1b781645198408640762060a996b8b297b197a685a983b183607285a184a154a1b781a481a08170814081a97164519731803192a08490978098408640b398b197a38764a561a5a685a983918381737653607287a185a184a154a1b781a481a08170814081a9715471537164519831973190318031849097809840b197a38761a5a68591838173765387a185a175a184a154a1a471a371a2716320))).map Grid.toRows)
private def box27686_2_gram778_run0 : Option (Grid 12) := box27686_2_gram778_run0Rows.map Grid.ofRows
private theorem box27686_2_gram778_run0_eq : (box27686_2_gram776_right.bind (run row27686Orientation.signs 32 0x90b8b062b2a1ba81ba71b780218060b882b6b194b094b062b480864060a996b8b29781736072b06287a1b781645198408640762060a996b8b297b197a685a983b183607285a184a154a1b781a481a08170814081a97164519731803192a08490978098408640b398b197a38764a561a5a685a983918381737653607287a185a184a154a1b781a481a08170814081a9715471537164519831973190318031849097809840b197a38761a5a68591838173765387a185a175a184a154a1a471a371a2716320)) = box27686_2_gram778_run0 := by decide +kernel

private def box27686_2_gram778_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram778_run0.bind (run row27686Orientation.signs 32 0x90b8b062b2a1ba81ba71b780218060b882b6b194b094b062b480864060a996b8b29781736072b06287a1b781645198408640762060a996b8b297b197a685a983b183607285a184a154a1b781a481a08170814081a97164519731803192a08490978098408640b398b197a38764a561a5a685a983918381737653607287a185a184a154a1))).map Grid.toRows)
private def box27686_2_gram778_run32 : Option (Grid 12) := box27686_2_gram778_run32Rows.map Grid.ofRows
private theorem box27686_2_gram778_run32_eq : (box27686_2_gram778_run0.bind (run row27686Orientation.signs 32 0x90b8b062b2a1ba81ba71b780218060b882b6b194b094b062b480864060a996b8b29781736072b06287a1b781645198408640762060a996b8b297b197a685a983b183607285a184a154a1b781a481a08170814081a97164519731803192a08490978098408640b398b197a38764a561a5a685a983918381737653607287a185a184a154a1)) = box27686_2_gram778_run32 := by decide +kernel

private def box27686_2_gram778_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram778_run32.bind (run row27686Orientation.signs 32 0x90b8b062b2a1ba81ba71b780218060b882b6b194b094b062b480864060a996b8b29781736072b06287a1b781645198408640762060a996b8b297b197a685a983b1836072))).map Grid.toRows)
private def box27686_2_gram778_run64 : Option (Grid 12) := box27686_2_gram778_run64Rows.map Grid.ofRows
private theorem box27686_2_gram778_run64_eq : (box27686_2_gram778_run32.bind (run row27686Orientation.signs 32 0x90b8b062b2a1ba81ba71b780218060b882b6b194b094b062b480864060a996b8b29781736072b06287a1b781645198408640762060a996b8b297b197a685a983b1836072)) = box27686_2_gram778_run64 := by decide +kernel

private def box27686_2_gram778_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram778_run64.bind (run row27686Orientation.signs 2 0x90b8b062))).map Grid.toRows)
private def box27686_2_gram778_run96 : Option (Grid 12) := box27686_2_gram778_run96Rows.map Grid.ofRows
private theorem box27686_2_gram778_run96_eq : (box27686_2_gram778_run64.bind (run row27686Orientation.signs 2 0x90b8b062)) = box27686_2_gram778_run96 := by decide +kernel

private theorem box27686_2_gram778_run : box27686_2_gram776_right.bind (run row27686Orientation.signs 98 0x90b8b062b2a1ba81ba71b780218060b882b6b194b094b062b480864060a996b8b29781736072b06287a1b781645198408640762060a996b8b297b197a685a983b183607285a184a154a1b781a481a08170814081a97164519731803192a08490978098408640b398b197a38764a561a5a685a983918381737653607287a185a184a154a1b781a481a08170814081a9715471537164519831973190318031849097809840b197a38761a5a68591838173765387a185a175a184a154a1a471a371a2716320) = box27686_2_gram778_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0x90b8b062b2a1ba81ba71b780218060b882b6b194b094b062b480864060a996b8b29781736072b06287a1b781645198408640762060a996b8b297b197a685a983b183607285a184a154a1b781a481a08170814081a97164519731803192a08490978098408640b398b197a38764a561a5a685a983918381737653607287a185a184a154a1b781a481a08170814081a9715471537164519831973190318031849097809840b197a38761a5a68591838173765387a185a175a184a154a1a471a371a2716320 box27686_2_gram778_run0_eq (run_from_eq row27686Orientation.signs 32 34 0x90b8b062b2a1ba81ba71b780218060b882b6b194b094b062b480864060a996b8b29781736072b06287a1b781645198408640762060a996b8b297b197a685a983b183607285a184a154a1b781a481a08170814081a97164519731803192a08490978098408640b398b197a38764a561a5a685a983918381737653607287a185a184a154a1 box27686_2_gram778_run32_eq (run_from_eq row27686Orientation.signs 32 2 0x90b8b062b2a1ba81ba71b780218060b882b6b194b094b062b480864060a996b8b29781736072b06287a1b781645198408640762060a996b8b297b197a685a983b1836072 box27686_2_gram778_run64_eq (box27686_2_gram778_run96_eq)))

def box27686_2_gram778 : Tree 12 := .close 98 0x90b8b062b2a1ba81ba71b780218060b882b6b194b094b062b480864060a996b8b29781736072b06287a1b781645198408640762060a996b8b297b197a685a983b183607285a184a154a1b781a481a08170814081a97164519731803192a08490978098408640b398b197a38764a561a5a685a983918381737653607287a185a184a154a1b781a481a08170814081a9715471537164519831973190318031849097809840b197a38761a5a68591838173765387a185a175a184a154a1a471a371a2716320
private theorem box27686_2_gram778_checked : box27686_2_gram778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram776_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram778_run (by decide +kernel)

def box27686_2_gram776 : Tree 12 := .split 26 0x63b996b864728640427364518490439021736072b781408185715471765197803270a983827375a184a17081a471437197317031 1 10 (50242228498878) box27686_2_gram777 box27686_2_gram778
private theorem box27686_2_gram776_checked : box27686_2_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram774_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram776_run box27686_2_gram776_left_eq box27686_2_gram776_right_eq box27686_2_gram777_checked box27686_2_gram778_checked

def box27686_2_gram774 : Tree 12 := .split 20 0xb193b183b3989831903180319183984092308490918032709840b783b083708384738173807387a1 1 7 (-29223888643208) box27686_2_gram775 box27686_2_gram776
private theorem box27686_2_gram774_checked : box27686_2_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram773_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram774_run box27686_2_gram774_left_eq box27686_2_gram774_right_eq box27686_2_gram775_checked box27686_2_gram776_checked

private def box27686_2_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram773_right.bind (run row27686Orientation.signs 1 0x7183))).map Grid.toRows)
private def box27686_2_gram779_run0 : Option (Grid 12) := box27686_2_gram779_run0Rows.map Grid.ofRows
private theorem box27686_2_gram779_run0_eq : (box27686_2_gram773_right.bind (run row27686Orientation.signs 1 0x7183)) = box27686_2_gram779_run0 := by decide +kernel

private theorem box27686_2_gram779_run : box27686_2_gram773_right.bind (run row27686Orientation.signs 1 0x7183) = box27686_2_gram779_run0 :=
  box27686_2_gram779_run0_eq

def box27686_2_gram779 : Tree 12 := .close 1 0x7183
private theorem box27686_2_gram779_checked : box27686_2_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram773_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram779_run (by decide +kernel)

def box27686_2_gram773 : Tree 12 := .split 0 0x0 3 7 (128533150661930) box27686_2_gram774 box27686_2_gram779
private theorem box27686_2_gram773_checked : box27686_2_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram771_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram773_run box27686_2_gram773_left_eq box27686_2_gram773_right_eq box27686_2_gram774_checked box27686_2_gram779_checked

def box27686_2_gram771 : Tree 12 := .split 11 0x849371838173a07287a19871978371837083807387a1 1 10 (38388397075799) box27686_2_gram772 box27686_2_gram773
theorem box27686_2_gram771_checked : box27686_2_gram771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram770_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram771_run box27686_2_gram771_left_eq box27686_2_gram771_right_eq box27686_2_gram772_checked box27686_2_gram773_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
