module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram736_left.bind (run row27686Orientation.signs 9 0x84937183a07287a1987197837183708387a1))).map Grid.toRows)
private def box27686_0_gram737_run0 : Option (Grid 12) := box27686_0_gram737_run0Rows.map Grid.ofRows
private theorem box27686_0_gram737_run0_eq : (box27686_0_gram736_left.bind (run row27686Orientation.signs 9 0x84937183a07287a1987197837183708387a1)) = box27686_0_gram737_run0 := by decide +kernel

private theorem box27686_0_gram737_run : box27686_0_gram736_left.bind (run row27686Orientation.signs 9 0x84937183a07287a1987197837183708387a1) = box27686_0_gram737_run0 :=
  box27686_0_gram737_run0_eq

private def box27686_0_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram737_run0 0 0 1 10 (37405218451168) false).map Grid.toRows)
private def box27686_0_gram737_left : Option (Grid 12) := box27686_0_gram737_leftRows.map Grid.ofRows
private theorem box27686_0_gram737_left_eq : splitChild? row27686Orientation.signs box27686_0_gram737_run0 0 0 1 10 (37405218451168) false = box27686_0_gram737_left := by decide +kernel

private def box27686_0_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram737_run0 0 0 1 10 (37405218451168) true).map Grid.toRows)
private def box27686_0_gram737_right : Option (Grid 12) := box27686_0_gram737_rightRows.map Grid.ofRows
private theorem box27686_0_gram737_right_eq : splitChild? row27686Orientation.signs box27686_0_gram737_run0 0 0 1 10 (37405218451168) true = box27686_0_gram737_right := by decide +kernel

private def box27686_0_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram737_left.bind (run row27686Orientation.signs 32 0x32103287218782b6217387a1b2a1ba817381a271b180327086402130b098b197ba8764a591837183827381736072b06287a184a154a1b781738170814081a47176519831973190318031849097803270b193b783b18391837183b0838173607287a175a1738170819871765197318031b3a8a38791879783718384738173807387a175a17381))).map Grid.toRows)
private def box27686_0_gram738_run0 : Option (Grid 12) := box27686_0_gram738_run0Rows.map Grid.ofRows
private theorem box27686_0_gram738_run0_eq : (box27686_0_gram737_left.bind (run row27686Orientation.signs 32 0x32103287218782b6217387a1b2a1ba817381a271b180327086402130b098b197ba8764a591837183827381736072b06287a184a154a1b781738170814081a47176519831973190318031849097803270b193b783b18391837183b0838173607287a175a1738170819871765197318031b3a8a38791879783718384738173807387a175a17381)) = box27686_0_gram738_run0 := by decide +kernel

private def box27686_0_gram738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram738_run0.bind (run row27686Orientation.signs 32 0x32103287218782b6217387a1b2a1ba817381a271b180327086402130b098b197ba8764a591837183827381736072b06287a184a154a1b781738170814081a471765198319731))).map Grid.toRows)
private def box27686_0_gram738_run32 : Option (Grid 12) := box27686_0_gram738_run32Rows.map Grid.ofRows
private theorem box27686_0_gram738_run32_eq : (box27686_0_gram738_run0.bind (run row27686Orientation.signs 32 0x32103287218782b6217387a1b2a1ba817381a271b180327086402130b098b197ba8764a591837183827381736072b06287a184a154a1b781738170814081a471765198319731)) = box27686_0_gram738_run32 := by decide +kernel

private def box27686_0_gram738_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram738_run32.bind (run row27686Orientation.signs 3 0x321032872187))).map Grid.toRows)
private def box27686_0_gram738_run64 : Option (Grid 12) := box27686_0_gram738_run64Rows.map Grid.ofRows
private theorem box27686_0_gram738_run64_eq : (box27686_0_gram738_run32.bind (run row27686Orientation.signs 3 0x321032872187)) = box27686_0_gram738_run64 := by decide +kernel

private theorem box27686_0_gram738_run : box27686_0_gram737_left.bind (run row27686Orientation.signs 67 0x32103287218782b6217387a1b2a1ba817381a271b180327086402130b098b197ba8764a591837183827381736072b06287a184a154a1b781738170814081a47176519831973190318031849097803270b193b783b18391837183b0838173607287a175a1738170819871765197318031b3a8a38791879783718384738173807387a175a17381) = box27686_0_gram738_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x32103287218782b6217387a1b2a1ba817381a271b180327086402130b098b197ba8764a591837183827381736072b06287a184a154a1b781738170814081a47176519831973190318031849097803270b193b783b18391837183b0838173607287a175a1738170819871765197318031b3a8a38791879783718384738173807387a175a17381 box27686_0_gram738_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x32103287218782b6217387a1b2a1ba817381a271b180327086402130b098b197ba8764a591837183827381736072b06287a184a154a1b781738170814081a471765198319731 box27686_0_gram738_run32_eq (box27686_0_gram738_run64_eq))

def box27686_0_gram738 : Tree 12 := .close 67 0x32103287218782b6217387a1b2a1ba817381a271b180327086402130b098b197ba8764a591837183827381736072b06287a184a154a1b781738170814081a47176519831973190318031849097803270b193b783b18391837183b0838173607287a175a1738170819871765197318031b3a8a38791879783718384738173807387a175a17381
private theorem box27686_0_gram738_checked : box27686_0_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram737_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram738_run (by decide +kernel)

private theorem box27686_0_gram739_run : box27686_0_gram737_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram737_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram737_right

private def box27686_0_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram737_right 0 0 3 7 (127846576867651) false).map Grid.toRows)
private def box27686_0_gram739_left : Option (Grid 12) := box27686_0_gram739_leftRows.map Grid.ofRows
private theorem box27686_0_gram739_left_eq : splitChild? row27686Orientation.signs box27686_0_gram737_right 0 0 3 7 (127846576867651) false = box27686_0_gram739_left := by decide +kernel

private def box27686_0_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram737_right 0 0 3 7 (127846576867651) true).map Grid.toRows)
private def box27686_0_gram739_right : Option (Grid 12) := box27686_0_gram739_rightRows.map Grid.ofRows
private theorem box27686_0_gram739_right_eq : splitChild? row27686Orientation.signs box27686_0_gram737_right 0 0 3 7 (127846576867651) true = box27686_0_gram739_right := by decide +kernel

private def box27686_0_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram739_left.bind (run row27686Orientation.signs 25 0x8490b398983190318031b18391837183b0839840b3a8a387b7839273817387a1408184909780918032708473817380737031))).map Grid.toRows)
private def box27686_0_gram740_run0 : Option (Grid 12) := box27686_0_gram740_run0Rows.map Grid.ofRows
private theorem box27686_0_gram740_run0_eq : (box27686_0_gram739_left.bind (run row27686Orientation.signs 25 0x8490b398983190318031b18391837183b0839840b3a8a387b7839273817387a1408184909780918032708473817380737031)) = box27686_0_gram740_run0 := by decide +kernel

private theorem box27686_0_gram740_run : box27686_0_gram739_left.bind (run row27686Orientation.signs 25 0x8490b398983190318031b18391837183b0839840b3a8a387b7839273817387a1408184909780918032708473817380737031) = box27686_0_gram740_run0 :=
  box27686_0_gram740_run0_eq

private def box27686_0_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram740_run0 0 0 1 7 (-28514685402942) false).map Grid.toRows)
private def box27686_0_gram740_left : Option (Grid 12) := box27686_0_gram740_leftRows.map Grid.ofRows
private theorem box27686_0_gram740_left_eq : splitChild? row27686Orientation.signs box27686_0_gram740_run0 0 0 1 7 (-28514685402942) false = box27686_0_gram740_left := by decide +kernel

private def box27686_0_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram740_run0 0 0 1 7 (-28514685402942) true).map Grid.toRows)
private def box27686_0_gram740_right : Option (Grid 12) := box27686_0_gram740_rightRows.map Grid.ofRows
private theorem box27686_0_gram740_right_eq : splitChild? row27686Orientation.signs box27686_0_gram740_run0 0 0 1 7 (-28514685402942) true = box27686_0_gram740_right := by decide +kernel

private def box27686_0_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram740_left.bind (run row27686Orientation.signs 3 0xa481a4718471))).map Grid.toRows)
private def box27686_0_gram741_run0 : Option (Grid 12) := box27686_0_gram741_run0Rows.map Grid.ofRows
private theorem box27686_0_gram741_run0_eq : (box27686_0_gram740_left.bind (run row27686Orientation.signs 3 0xa481a4718471)) = box27686_0_gram741_run0 := by decide +kernel

private theorem box27686_0_gram741_run : box27686_0_gram740_left.bind (run row27686Orientation.signs 3 0xa481a4718471) = box27686_0_gram741_run0 :=
  box27686_0_gram741_run0_eq

def box27686_0_gram741 : Tree 12 := .close 3 0xa481a4718471
private theorem box27686_0_gram741_checked : box27686_0_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram740_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram741_run (by decide +kernel)

private def box27686_0_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram740_right.bind (run row27686Orientation.signs 22 0x63b996b864728640427343876451849043906320217360724081857154717651327075a184a17081a4717031))).map Grid.toRows)
private def box27686_0_gram742_run0 : Option (Grid 12) := box27686_0_gram742_run0Rows.map Grid.ofRows
private theorem box27686_0_gram742_run0_eq : (box27686_0_gram740_right.bind (run row27686Orientation.signs 22 0x63b996b864728640427343876451849043906320217360724081857154717651327075a184a17081a4717031)) = box27686_0_gram742_run0 := by decide +kernel

private theorem box27686_0_gram742_run : box27686_0_gram740_right.bind (run row27686Orientation.signs 22 0x63b996b864728640427343876451849043906320217360724081857154717651327075a184a17081a4717031) = box27686_0_gram742_run0 :=
  box27686_0_gram742_run0_eq

private def box27686_0_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram742_run0 0 0 1 10 (49302888639797) false).map Grid.toRows)
private def box27686_0_gram742_left : Option (Grid 12) := box27686_0_gram742_leftRows.map Grid.ofRows
private theorem box27686_0_gram742_left_eq : splitChild? row27686Orientation.signs box27686_0_gram742_run0 0 0 1 10 (49302888639797) false = box27686_0_gram742_left := by decide +kernel

private def box27686_0_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram742_run0 0 0 1 10 (49302888639797) true).map Grid.toRows)
private def box27686_0_gram742_right : Option (Grid 12) := box27686_0_gram742_rightRows.map Grid.ofRows
private theorem box27686_0_gram742_right_eq : splitChild? row27686Orientation.signs box27686_0_gram742_run0 0 0 1 10 (49302888639797) true = box27686_0_gram742_right := by decide +kernel

private def box27686_0_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram742_left.bind (run row27686Orientation.signs 32 0x409898b68675763287a185a184a1637032709650762063b960a996b8b398a685a974a98381735043607287a185a150a1a481a381a081708195419831973190318031978098408640a3874387918381737653645387a175a184a154a1a471))).map Grid.toRows)
private def box27686_0_gram743_run0 : Option (Grid 12) := box27686_0_gram743_run0Rows.map Grid.ofRows
private theorem box27686_0_gram743_run0_eq : (box27686_0_gram742_left.bind (run row27686Orientation.signs 32 0x409898b68675763287a185a184a1637032709650762063b960a996b8b398a685a974a98381735043607287a185a150a1a481a381a081708195419831973190318031978098408640a3874387918381737653645387a175a184a154a1a471)) = box27686_0_gram743_run0 := by decide +kernel

private def box27686_0_gram743_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram743_run0.bind (run row27686Orientation.signs 15 0x409898b68675763287a185a184a1637032709650762063b960a996b8b398))).map Grid.toRows)
private def box27686_0_gram743_run32 : Option (Grid 12) := box27686_0_gram743_run32Rows.map Grid.ofRows
private theorem box27686_0_gram743_run32_eq : (box27686_0_gram743_run0.bind (run row27686Orientation.signs 15 0x409898b68675763287a185a184a1637032709650762063b960a996b8b398)) = box27686_0_gram743_run32 := by decide +kernel

private theorem box27686_0_gram743_run : box27686_0_gram742_left.bind (run row27686Orientation.signs 47 0x409898b68675763287a185a184a1637032709650762063b960a996b8b398a685a974a98381735043607287a185a150a1a481a381a081708195419831973190318031978098408640a3874387918381737653645387a175a184a154a1a471) = box27686_0_gram743_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x409898b68675763287a185a184a1637032709650762063b960a996b8b398a685a974a98381735043607287a185a150a1a481a381a081708195419831973190318031978098408640a3874387918381737653645387a175a184a154a1a471 box27686_0_gram743_run0_eq (box27686_0_gram743_run32_eq)

def box27686_0_gram743 : Tree 12 := .close 47 0x409898b68675763287a185a184a1637032709650762063b960a996b8b398a685a974a98381735043607287a185a150a1a481a381a081708195419831973190318031978098408640a3874387918381737653645387a175a184a154a1a471
private theorem box27686_0_gram743_checked : box27686_0_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram742_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram743_run (by decide +kernel)

private def box27686_0_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram742_right.bind (run row27686Orientation.signs 32 0x98b696758675763295416370762063b996b860b8608464536072b06254a1a48186406340762063b960a996b8b398b098b29764a5645192a0a6908490978032709840864060a996b8607284a154a1b781a481a08170814081a9715471537164519731903180319840864061a5a685b193a983918381737653645387a185a175a184a154a1a481a471a371a271))).map Grid.toRows)
private def box27686_0_gram744_run0 : Option (Grid 12) := box27686_0_gram744_run0Rows.map Grid.ofRows
private theorem box27686_0_gram744_run0_eq : (box27686_0_gram742_right.bind (run row27686Orientation.signs 32 0x98b696758675763295416370762063b996b860b8608464536072b06254a1a48186406340762063b960a996b8b398b098b29764a5645192a0a6908490978032709840864060a996b8607284a154a1b781a481a08170814081a9715471537164519731903180319840864061a5a685b193a983918381737653645387a185a175a184a154a1a481a471a371a271)) = box27686_0_gram744_run0 := by decide +kernel

private def box27686_0_gram744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram744_run0.bind (run row27686Orientation.signs 32 0x98b696758675763295416370762063b996b860b8608464536072b06254a1a48186406340762063b960a996b8b398b098b29764a5645192a0a6908490978032709840864060a996b8607284a1))).map Grid.toRows)
private def box27686_0_gram744_run32 : Option (Grid 12) := box27686_0_gram744_run32Rows.map Grid.ofRows
private theorem box27686_0_gram744_run32_eq : (box27686_0_gram744_run0.bind (run row27686Orientation.signs 32 0x98b696758675763295416370762063b996b860b8608464536072b06254a1a48186406340762063b960a996b8b398b098b29764a5645192a0a6908490978032709840864060a996b8607284a1)) = box27686_0_gram744_run32 := by decide +kernel

private def box27686_0_gram744_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram744_run32.bind (run row27686Orientation.signs 6 0x98b696758675763295416370))).map Grid.toRows)
private def box27686_0_gram744_run64 : Option (Grid 12) := box27686_0_gram744_run64Rows.map Grid.ofRows
private theorem box27686_0_gram744_run64_eq : (box27686_0_gram744_run32.bind (run row27686Orientation.signs 6 0x98b696758675763295416370)) = box27686_0_gram744_run64 := by decide +kernel

private theorem box27686_0_gram744_run : box27686_0_gram742_right.bind (run row27686Orientation.signs 70 0x98b696758675763295416370762063b996b860b8608464536072b06254a1a48186406340762063b960a996b8b398b098b29764a5645192a0a6908490978032709840864060a996b8607284a154a1b781a481a08170814081a9715471537164519731903180319840864061a5a685b193a983918381737653645387a185a175a184a154a1a481a471a371a271) = box27686_0_gram744_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x98b696758675763295416370762063b996b860b8608464536072b06254a1a48186406340762063b960a996b8b398b098b29764a5645192a0a6908490978032709840864060a996b8607284a154a1b781a481a08170814081a9715471537164519731903180319840864061a5a685b193a983918381737653645387a185a175a184a154a1a481a471a371a271 box27686_0_gram744_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x98b696758675763295416370762063b996b860b8608464536072b06254a1a48186406340762063b960a996b8b398b098b29764a5645192a0a6908490978032709840864060a996b8607284a1 box27686_0_gram744_run32_eq (box27686_0_gram744_run64_eq))

def box27686_0_gram744 : Tree 12 := .close 70 0x98b696758675763295416370762063b996b860b8608464536072b06254a1a48186406340762063b960a996b8b398b098b29764a5645192a0a6908490978032709840864060a996b8607284a154a1b781a481a08170814081a9715471537164519731903180319840864061a5a685b193a983918381737653645387a185a175a184a154a1a481a471a371a271
private theorem box27686_0_gram744_checked : box27686_0_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram742_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram744_run (by decide +kernel)

def box27686_0_gram742 : Tree 12 := .split 22 0x63b996b864728640427343876451849043906320217360724081857154717651327075a184a17081a4717031 1 10 (49302888639797) box27686_0_gram743 box27686_0_gram744
private theorem box27686_0_gram742_checked : box27686_0_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram740_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram742_run box27686_0_gram742_left_eq box27686_0_gram742_right_eq box27686_0_gram743_checked box27686_0_gram744_checked

def box27686_0_gram740 : Tree 12 := .split 25 0x8490b398983190318031b18391837183b0839840b3a8a387b7839273817387a1408184909780918032708473817380737031 1 7 (-28514685402942) box27686_0_gram741 box27686_0_gram742
private theorem box27686_0_gram740_checked : box27686_0_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram739_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram740_run box27686_0_gram740_left_eq box27686_0_gram740_right_eq box27686_0_gram741_checked box27686_0_gram742_checked

private def box27686_0_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram739_right.bind (run row27686Orientation.signs 1 0x7183))).map Grid.toRows)
private def box27686_0_gram745_run0 : Option (Grid 12) := box27686_0_gram745_run0Rows.map Grid.ofRows
private theorem box27686_0_gram745_run0_eq : (box27686_0_gram739_right.bind (run row27686Orientation.signs 1 0x7183)) = box27686_0_gram745_run0 := by decide +kernel

private theorem box27686_0_gram745_run : box27686_0_gram739_right.bind (run row27686Orientation.signs 1 0x7183) = box27686_0_gram745_run0 :=
  box27686_0_gram745_run0_eq

def box27686_0_gram745 : Tree 12 := .close 1 0x7183
private theorem box27686_0_gram745_checked : box27686_0_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram739_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram745_run (by decide +kernel)

def box27686_0_gram739 : Tree 12 := .split 0 0x0 3 7 (127846576867651) box27686_0_gram740 box27686_0_gram745
private theorem box27686_0_gram739_checked : box27686_0_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram737_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram739_run box27686_0_gram739_left_eq box27686_0_gram739_right_eq box27686_0_gram740_checked box27686_0_gram745_checked

def box27686_0_gram737 : Tree 12 := .split 9 0x84937183a07287a1987197837183708387a1 1 10 (37405218451168) box27686_0_gram738 box27686_0_gram739
theorem box27686_0_gram737_checked : box27686_0_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram736_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram737_run box27686_0_gram737_left_eq box27686_0_gram737_right_eq box27686_0_gram738_checked box27686_0_gram739_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
