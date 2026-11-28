module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram740_left.bind (run row27686Orientation.signs 10 0x84937183a07287a19871978371837083807387a1))).map Grid.toRows)
private def box27686_1_gram741_run0 : Option (Grid 12) := box27686_1_gram741_run0Rows.map Grid.ofRows
private theorem box27686_1_gram741_run0_eq : (box27686_1_gram740_left.bind (run row27686Orientation.signs 10 0x84937183a07287a19871978371837083807387a1)) = box27686_1_gram741_run0 := by decide +kernel

private theorem box27686_1_gram741_run : box27686_1_gram740_left.bind (run row27686Orientation.signs 10 0x84937183a07287a19871978371837083807387a1) = box27686_1_gram741_run0 :=
  box27686_1_gram741_run0_eq

private def box27686_1_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram741_run0 0 0 1 10 (37896595626460) false).map Grid.toRows)
private def box27686_1_gram741_left : Option (Grid 12) := box27686_1_gram741_leftRows.map Grid.ofRows
private theorem box27686_1_gram741_left_eq : splitChild? row27686Orientation.signs box27686_1_gram741_run0 0 0 1 10 (37896595626460) false = box27686_1_gram741_left := by decide +kernel

private def box27686_1_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram741_run0 0 0 1 10 (37896595626460) true).map Grid.toRows)
private def box27686_1_gram741_right : Option (Grid 12) := box27686_1_gram741_rightRows.map Grid.ofRows
private theorem box27686_1_gram741_right_eq : splitChild? row27686Orientation.signs box27686_1_gram741_run0 0 0 1 10 (37896595626460) true = box27686_1_gram741_right := by decide +kernel

private def box27686_1_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram741_left.bind (run row27686Orientation.signs 32 0x32103287218782b6217387a1b2a1ba817381a2718731b180327086402130b098b197ba8764a591837183b08381736072b06287a184a154a1b781738170814081a47176519831973190318031849097803270b193b783b183918371838173607287a175a173817081408198719731803184909840b3a8a38791877183847382738173807387a173819731))).map Grid.toRows)
private def box27686_1_gram742_run0 : Option (Grid 12) := box27686_1_gram742_run0Rows.map Grid.ofRows
private theorem box27686_1_gram742_run0_eq : (box27686_1_gram741_left.bind (run row27686Orientation.signs 32 0x32103287218782b6217387a1b2a1ba817381a2718731b180327086402130b098b197ba8764a591837183b08381736072b06287a184a154a1b781738170814081a47176519831973190318031849097803270b193b783b183918371838173607287a175a173817081408198719731803184909840b3a8a38791877183847382738173807387a173819731)) = box27686_1_gram742_run0 := by decide +kernel

private def box27686_1_gram742_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram742_run0.bind (run row27686Orientation.signs 32 0x32103287218782b6217387a1b2a1ba817381a2718731b180327086402130b098b197ba8764a591837183b08381736072b06287a184a154a1b781738170814081a4717651983197319031))).map Grid.toRows)
private def box27686_1_gram742_run32 : Option (Grid 12) := box27686_1_gram742_run32Rows.map Grid.ofRows
private theorem box27686_1_gram742_run32_eq : (box27686_1_gram742_run0.bind (run row27686Orientation.signs 32 0x32103287218782b6217387a1b2a1ba817381a2718731b180327086402130b098b197ba8764a591837183b08381736072b06287a184a154a1b781738170814081a4717651983197319031)) = box27686_1_gram742_run32 := by decide +kernel

private def box27686_1_gram742_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram742_run32.bind (run row27686Orientation.signs 5 0x32103287218782b62173))).map Grid.toRows)
private def box27686_1_gram742_run64 : Option (Grid 12) := box27686_1_gram742_run64Rows.map Grid.ofRows
private theorem box27686_1_gram742_run64_eq : (box27686_1_gram742_run32.bind (run row27686Orientation.signs 5 0x32103287218782b62173)) = box27686_1_gram742_run64 := by decide +kernel

private theorem box27686_1_gram742_run : box27686_1_gram741_left.bind (run row27686Orientation.signs 69 0x32103287218782b6217387a1b2a1ba817381a2718731b180327086402130b098b197ba8764a591837183b08381736072b06287a184a154a1b781738170814081a47176519831973190318031849097803270b193b783b183918371838173607287a175a173817081408198719731803184909840b3a8a38791877183847382738173807387a173819731) = box27686_1_gram742_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x32103287218782b6217387a1b2a1ba817381a2718731b180327086402130b098b197ba8764a591837183b08381736072b06287a184a154a1b781738170814081a47176519831973190318031849097803270b193b783b183918371838173607287a175a173817081408198719731803184909840b3a8a38791877183847382738173807387a173819731 box27686_1_gram742_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x32103287218782b6217387a1b2a1ba817381a2718731b180327086402130b098b197ba8764a591837183b08381736072b06287a184a154a1b781738170814081a4717651983197319031 box27686_1_gram742_run32_eq (box27686_1_gram742_run64_eq))

def box27686_1_gram742 : Tree 12 := .close 69 0x32103287218782b6217387a1b2a1ba817381a2718731b180327086402130b098b197ba8764a591837183b08381736072b06287a184a154a1b781738170814081a47176519831973190318031849097803270b193b783b183918371838173607287a175a173817081408198719731803184909840b3a8a38791877183847382738173807387a173819731
private theorem box27686_1_gram742_checked : box27686_1_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram741_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram742_run (by decide +kernel)

private theorem box27686_1_gram743_run : box27686_1_gram741_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram741_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram741_right

private def box27686_1_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram741_right 0 0 3 7 (128189229323401) false).map Grid.toRows)
private def box27686_1_gram743_left : Option (Grid 12) := box27686_1_gram743_leftRows.map Grid.ofRows
private theorem box27686_1_gram743_left_eq : splitChild? row27686Orientation.signs box27686_1_gram741_right 0 0 3 7 (128189229323401) false = box27686_1_gram743_left := by decide +kernel

private def box27686_1_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram741_right 0 0 3 7 (128189229323401) true).map Grid.toRows)
private def box27686_1_gram743_right : Option (Grid 12) := box27686_1_gram743_rightRows.map Grid.ofRows
private theorem box27686_1_gram743_right_eq : splitChild? row27686Orientation.signs box27686_1_gram741_right 0 0 3 7 (128189229323401) true = box27686_1_gram743_right := by decide +kernel

private def box27686_1_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram743_left.bind (run row27686Orientation.signs 29 0xb1838490b398408198319031803191837183817387a184a1a481a47184909840b7839273408180318490978091803270b0837083847381738073))).map Grid.toRows)
private def box27686_1_gram744_run0 : Option (Grid 12) := box27686_1_gram744_run0Rows.map Grid.ofRows
private theorem box27686_1_gram744_run0_eq : (box27686_1_gram743_left.bind (run row27686Orientation.signs 29 0xb1838490b398408198319031803191837183817387a184a1a481a47184909840b7839273408180318490978091803270b0837083847381738073)) = box27686_1_gram744_run0 := by decide +kernel

private theorem box27686_1_gram744_run : box27686_1_gram743_left.bind (run row27686Orientation.signs 29 0xb1838490b398408198319031803191837183817387a184a1a481a47184909840b7839273408180318490978091803270b0837083847381738073) = box27686_1_gram744_run0 :=
  box27686_1_gram744_run0_eq

private def box27686_1_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram744_run0 0 0 1 7 (-28869258514846) false).map Grid.toRows)
private def box27686_1_gram744_left : Option (Grid 12) := box27686_1_gram744_leftRows.map Grid.ofRows
private theorem box27686_1_gram744_left_eq : splitChild? row27686Orientation.signs box27686_1_gram744_run0 0 0 1 7 (-28869258514846) false = box27686_1_gram744_left := by decide +kernel

private def box27686_1_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram744_run0 0 0 1 7 (-28869258514846) true).map Grid.toRows)
private def box27686_1_gram744_right : Option (Grid 12) := box27686_1_gram744_rightRows.map Grid.ofRows
private theorem box27686_1_gram744_right_eq : splitChild? row27686Orientation.signs box27686_1_gram744_run0 0 0 1 7 (-28869258514846) true = box27686_1_gram744_right := by decide +kernel

private def box27686_1_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram744_left.bind (run row27686Orientation.signs 3 0xa481a4718471))).map Grid.toRows)
private def box27686_1_gram745_run0 : Option (Grid 12) := box27686_1_gram745_run0Rows.map Grid.ofRows
private theorem box27686_1_gram745_run0_eq : (box27686_1_gram744_left.bind (run row27686Orientation.signs 3 0xa481a4718471)) = box27686_1_gram745_run0 := by decide +kernel

private theorem box27686_1_gram745_run : box27686_1_gram744_left.bind (run row27686Orientation.signs 3 0xa481a4718471) = box27686_1_gram745_run0 :=
  box27686_1_gram745_run0_eq

def box27686_1_gram745 : Tree 12 := .close 3 0xa481a4718471
private theorem box27686_1_gram745_checked : box27686_1_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram744_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram745_run (by decide +kernel)

private def box27686_1_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram744_right.bind (run row27686Orientation.signs 17 0x64726451827342732173607285715471765132704387a98375a17081637197317031))).map Grid.toRows)
private def box27686_1_gram746_run0 : Option (Grid 12) := box27686_1_gram746_run0Rows.map Grid.ofRows
private theorem box27686_1_gram746_run0_eq : (box27686_1_gram744_right.bind (run row27686Orientation.signs 17 0x64726451827342732173607285715471765132704387a98375a17081637197317031)) = box27686_1_gram746_run0 := by decide +kernel

private theorem box27686_1_gram746_run : box27686_1_gram744_right.bind (run row27686Orientation.signs 17 0x64726451827342732173607285715471765132704387a98375a17081637197317031) = box27686_1_gram746_run0 :=
  box27686_1_gram746_run0_eq

private def box27686_1_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram746_run0 0 0 1 10 (49772361584959) false).map Grid.toRows)
private def box27686_1_gram746_left : Option (Grid 12) := box27686_1_gram746_leftRows.map Grid.ofRows
private theorem box27686_1_gram746_left_eq : splitChild? row27686Orientation.signs box27686_1_gram746_run0 0 0 1 10 (49772361584959) false = box27686_1_gram746_left := by decide +kernel

private def box27686_1_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram746_run0 0 0 1 10 (49772361584959) true).map Grid.toRows)
private def box27686_1_gram746_right : Option (Grid 12) := box27686_1_gram746_rightRows.map Grid.ofRows
private theorem box27686_1_gram746_right_eq : splitChild? row27686Orientation.signs box27686_1_gram746_run0 0 0 1 10 (49772361584959) true = box27686_1_gram746_right := by decide +kernel

private def box27686_1_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram746_left.bind (run row27686Orientation.signs 32 0x90b898b6b06296509840864060a996b8b297a685a9835043607285a184a150a1b781a381a08170814081a97164519541983197319031803192a0978098408640a387438761a5a685b193a983918381737653645387a185a175a184a154a1a481a081a971a471a371a2716320))).map Grid.toRows)
private def box27686_1_gram747_run0 : Option (Grid 12) := box27686_1_gram747_run0Rows.map Grid.ofRows
private theorem box27686_1_gram747_run0_eq : (box27686_1_gram746_left.bind (run row27686Orientation.signs 32 0x90b898b6b06296509840864060a996b8b297a685a9835043607285a184a150a1b781a381a08170814081a97164519541983197319031803192a0978098408640a387438761a5a685b193a983918381737653645387a185a175a184a154a1a481a081a971a471a371a2716320)) = box27686_1_gram747_run0 := by decide +kernel

private def box27686_1_gram747_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram747_run0.bind (run row27686Orientation.signs 22 0x90b898b6b06296509840864060a996b8b297a685a9835043607285a184a150a1b781a381a08170814081a971))).map Grid.toRows)
private def box27686_1_gram747_run32 : Option (Grid 12) := box27686_1_gram747_run32Rows.map Grid.ofRows
private theorem box27686_1_gram747_run32_eq : (box27686_1_gram747_run0.bind (run row27686Orientation.signs 22 0x90b898b6b06296509840864060a996b8b297a685a9835043607285a184a150a1b781a381a08170814081a971)) = box27686_1_gram747_run32 := by decide +kernel

private theorem box27686_1_gram747_run : box27686_1_gram746_left.bind (run row27686Orientation.signs 54 0x90b898b6b06296509840864060a996b8b297a685a9835043607285a184a150a1b781a381a08170814081a97164519541983197319031803192a0978098408640a387438761a5a685b193a983918381737653645387a185a175a184a154a1a481a081a971a471a371a2716320) = box27686_1_gram747_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x90b898b6b06296509840864060a996b8b297a685a9835043607285a184a150a1b781a381a08170814081a97164519541983197319031803192a0978098408640a387438761a5a685b193a983918381737653645387a185a175a184a154a1a481a081a971a471a371a2716320 box27686_1_gram747_run0_eq (box27686_1_gram747_run32_eq)

def box27686_1_gram747 : Tree 12 := .close 54 0x90b898b6b06296509840864060a996b8b297a685a9835043607285a184a150a1b781a381a08170814081a97164519541983197319031803192a0978098408640a387438761a5a685b193a983918381737653645387a185a175a184a154a1a481a081a971a471a371a2716320
private theorem box27686_1_gram747_checked : box27686_1_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram746_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram747_run (by decide +kernel)

private def box27686_1_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram746_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b29442a1a481a27192a0b480218086404287218782b664a56072b0626451a690849098408640762060a996b8b297a685607285a184a154a1b781a481a08170814081a971645197319031803192a08490978098408640b19761a5a685a983918381737653607287a185a184a154a1b781a481a08170814081a9715471537164519731903180319780984042a7a38761a5a685b19391838173765387a185a175a184a154a1a471a371a27186406320))).map Grid.toRows)
private def box27686_1_gram748_run0 : Option (Grid 12) := box27686_1_gram748_run0Rows.map Grid.ofRows
private theorem box27686_1_gram748_run0_eq : (box27686_1_gram746_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b29442a1a481a27192a0b480218086404287218782b664a56072b0626451a690849098408640762060a996b8b297a685607285a184a154a1b781a481a08170814081a971645197319031803192a08490978098408640b19761a5a685a983918381737653607287a185a184a154a1b781a481a08170814081a9715471537164519731903180319780984042a7a38761a5a685b19391838173765387a185a175a184a154a1a471a371a27186406320)) = box27686_1_gram748_run0 := by decide +kernel

private def box27686_1_gram748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram748_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b29442a1a481a27192a0b480218086404287218782b664a56072b0626451a690849098408640762060a996b8b297a685607285a184a154a1b781a481a08170814081a971645197319031803192a08490978098408640b19761a5a685a983918381737653607287a185a184a154a1))).map Grid.toRows)
private def box27686_1_gram748_run32 : Option (Grid 12) := box27686_1_gram748_run32Rows.map Grid.ofRows
private theorem box27686_1_gram748_run32_eq : (box27686_1_gram748_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b29442a1a481a27192a0b480218086404287218782b664a56072b0626451a690849098408640762060a996b8b297a685607285a184a154a1b781a481a08170814081a971645197319031803192a08490978098408640b19761a5a685a983918381737653607287a185a184a154a1)) = box27686_1_gram748_run32 := by decide +kernel

private def box27686_1_gram748_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram748_run32.bind (run row27686Orientation.signs 27 0x31203287218782b6b29442a1a481a27192a0b480218086404287218782b664a56072b0626451a690849098408640762060a996b8b297))).map Grid.toRows)
private def box27686_1_gram748_run64 : Option (Grid 12) := box27686_1_gram748_run64Rows.map Grid.ofRows
private theorem box27686_1_gram748_run64_eq : (box27686_1_gram748_run32.bind (run row27686Orientation.signs 27 0x31203287218782b6b29442a1a481a27192a0b480218086404287218782b664a56072b0626451a690849098408640762060a996b8b297)) = box27686_1_gram748_run64 := by decide +kernel

private theorem box27686_1_gram748_run : box27686_1_gram746_right.bind (run row27686Orientation.signs 91 0x31203287218782b6b29442a1a481a27192a0b480218086404287218782b664a56072b0626451a690849098408640762060a996b8b297a685607285a184a154a1b781a481a08170814081a971645197319031803192a08490978098408640b19761a5a685a983918381737653607287a185a184a154a1b781a481a08170814081a9715471537164519731903180319780984042a7a38761a5a685b19391838173765387a185a175a184a154a1a471a371a27186406320) = box27686_1_gram748_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0x31203287218782b6b29442a1a481a27192a0b480218086404287218782b664a56072b0626451a690849098408640762060a996b8b297a685607285a184a154a1b781a481a08170814081a971645197319031803192a08490978098408640b19761a5a685a983918381737653607287a185a184a154a1b781a481a08170814081a9715471537164519731903180319780984042a7a38761a5a685b19391838173765387a185a175a184a154a1a471a371a27186406320 box27686_1_gram748_run0_eq (run_from_eq row27686Orientation.signs 32 27 0x31203287218782b6b29442a1a481a27192a0b480218086404287218782b664a56072b0626451a690849098408640762060a996b8b297a685607285a184a154a1b781a481a08170814081a971645197319031803192a08490978098408640b19761a5a685a983918381737653607287a185a184a154a1 box27686_1_gram748_run32_eq (box27686_1_gram748_run64_eq))

def box27686_1_gram748 : Tree 12 := .close 91 0x31203287218782b6b29442a1a481a27192a0b480218086404287218782b664a56072b0626451a690849098408640762060a996b8b297a685607285a184a154a1b781a481a08170814081a971645197319031803192a08490978098408640b19761a5a685a983918381737653607287a185a184a154a1b781a481a08170814081a9715471537164519731903180319780984042a7a38761a5a685b19391838173765387a185a175a184a154a1a471a371a27186406320
private theorem box27686_1_gram748_checked : box27686_1_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram746_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram748_run (by decide +kernel)

def box27686_1_gram746 : Tree 12 := .split 17 0x64726451827342732173607285715471765132704387a98375a17081637197317031 1 10 (49772361584959) box27686_1_gram747 box27686_1_gram748
private theorem box27686_1_gram746_checked : box27686_1_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram744_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram746_run box27686_1_gram746_left_eq box27686_1_gram746_right_eq box27686_1_gram747_checked box27686_1_gram748_checked

def box27686_1_gram744 : Tree 12 := .split 29 0xb1838490b398408198319031803191837183817387a184a1a481a47184909840b7839273408180318490978091803270b0837083847381738073 1 7 (-28869258514846) box27686_1_gram745 box27686_1_gram746
private theorem box27686_1_gram744_checked : box27686_1_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram743_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram744_run box27686_1_gram744_left_eq box27686_1_gram744_right_eq box27686_1_gram745_checked box27686_1_gram746_checked

private def box27686_1_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram743_right.bind (run row27686Orientation.signs 1 0x7183))).map Grid.toRows)
private def box27686_1_gram749_run0 : Option (Grid 12) := box27686_1_gram749_run0Rows.map Grid.ofRows
private theorem box27686_1_gram749_run0_eq : (box27686_1_gram743_right.bind (run row27686Orientation.signs 1 0x7183)) = box27686_1_gram749_run0 := by decide +kernel

private theorem box27686_1_gram749_run : box27686_1_gram743_right.bind (run row27686Orientation.signs 1 0x7183) = box27686_1_gram749_run0 :=
  box27686_1_gram749_run0_eq

def box27686_1_gram749 : Tree 12 := .close 1 0x7183
private theorem box27686_1_gram749_checked : box27686_1_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram743_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram749_run (by decide +kernel)

def box27686_1_gram743 : Tree 12 := .split 0 0x0 3 7 (128189229323401) box27686_1_gram744 box27686_1_gram749
private theorem box27686_1_gram743_checked : box27686_1_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram741_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram743_run box27686_1_gram743_left_eq box27686_1_gram743_right_eq box27686_1_gram744_checked box27686_1_gram749_checked

def box27686_1_gram741 : Tree 12 := .split 10 0x84937183a07287a19871978371837083807387a1 1 10 (37896595626460) box27686_1_gram742 box27686_1_gram743
theorem box27686_1_gram741_checked : box27686_1_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram740_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram741_run box27686_1_gram741_left_eq box27686_1_gram741_right_eq box27686_1_gram742_checked box27686_1_gram743_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
