module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram854_left.bind (run row27686Orientation.signs 10 0x87a1718381738073a07287a184717183708387a1))).map Grid.toRows)
private def box27686_4_gram855_run0 : Option (Grid 12) := box27686_4_gram855_run0Rows.map Grid.ofRows
private theorem box27686_4_gram855_run0_eq : (box27686_4_gram854_left.bind (run row27686Orientation.signs 10 0x87a1718381738073a07287a184717183708387a1)) = box27686_4_gram855_run0 := by decide +kernel

private theorem box27686_4_gram855_run : box27686_4_gram854_left.bind (run row27686Orientation.signs 10 0x87a1718381738073a07287a184717183708387a1) = box27686_4_gram855_run0 :=
  box27686_4_gram855_run0_eq

private def box27686_4_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram855_run0 0 0 1 10 (39373272796630) false).map Grid.toRows)
private def box27686_4_gram855_left : Option (Grid 12) := box27686_4_gram855_leftRows.map Grid.ofRows
private theorem box27686_4_gram855_left_eq : splitChild? row27686Orientation.signs box27686_4_gram855_run0 0 0 1 10 (39373272796630) false = box27686_4_gram855_left := by decide +kernel

private def box27686_4_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram855_run0 0 0 1 10 (39373272796630) true).map Grid.toRows)
private def box27686_4_gram855_right : Option (Grid 12) := box27686_4_gram855_rightRows.map Grid.ofRows
private theorem box27686_4_gram855_right_eq : splitChild? row27686Orientation.signs box27686_4_gram855_run0 0 0 1 10 (39373272796630) true = box27686_4_gram855_right := by decide +kernel

private def box27686_4_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram855_left.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381a2718731b18032708640b098b197ba8764a591837183817321736072b06287a184a154a1b781738170814081765198319731873190318031849097803270b193b783b18391837183b083817380739143607287a175a184a17381708140819871a4714371765197318731803184909840b3a8a38771838473817387a175a17381))).map Grid.toRows)
private def box27686_4_gram856_run0 : Option (Grid 12) := box27686_4_gram856_run0Rows.map Grid.ofRows
private theorem box27686_4_gram856_run0_eq : (box27686_4_gram855_left.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381a2718731b18032708640b098b197ba8764a591837183817321736072b06287a184a154a1b781738170814081765198319731873190318031849097803270b193b783b18391837183b083817380739143607287a175a184a17381708140819871a4714371765197318731803184909840b3a8a38771838473817387a175a17381)) = box27686_4_gram856_run0 := by decide +kernel

private def box27686_4_gram856_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram856_run0.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381a2718731b18032708640b098b197ba8764a591837183817321736072b06287a184a154a1b781738170814081765198319731873190318031849097803270b193))).map Grid.toRows)
private def box27686_4_gram856_run32 : Option (Grid 12) := box27686_4_gram856_run32Rows.map Grid.ofRows
private theorem box27686_4_gram856_run32_eq : (box27686_4_gram856_run0.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381a2718731b18032708640b098b197ba8764a591837183817321736072b06287a184a154a1b781738170814081765198319731873190318031849097803270b193)) = box27686_4_gram856_run32 := by decide +kernel

private def box27686_4_gram856_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram856_run32.bind (run row27686Orientation.signs 10 0x32103287218782b67183217387a1b2a1ba817381))).map Grid.toRows)
private def box27686_4_gram856_run64 : Option (Grid 12) := box27686_4_gram856_run64Rows.map Grid.ofRows
private theorem box27686_4_gram856_run64_eq : (box27686_4_gram856_run32.bind (run row27686Orientation.signs 10 0x32103287218782b67183217387a1b2a1ba817381)) = box27686_4_gram856_run64 := by decide +kernel

private theorem box27686_4_gram856_run : box27686_4_gram855_left.bind (run row27686Orientation.signs 74 0x32103287218782b67183217387a1b2a1ba817381a2718731b18032708640b098b197ba8764a591837183817321736072b06287a184a154a1b781738170814081765198319731873190318031849097803270b193b783b18391837183b083817380739143607287a175a184a17381708140819871a4714371765197318731803184909840b3a8a38771838473817387a175a17381) = box27686_4_gram856_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x32103287218782b67183217387a1b2a1ba817381a2718731b18032708640b098b197ba8764a591837183817321736072b06287a184a154a1b781738170814081765198319731873190318031849097803270b193b783b18391837183b083817380739143607287a175a184a17381708140819871a4714371765197318731803184909840b3a8a38771838473817387a175a17381 box27686_4_gram856_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x32103287218782b67183217387a1b2a1ba817381a2718731b18032708640b098b197ba8764a591837183817321736072b06287a184a154a1b781738170814081765198319731873190318031849097803270b193 box27686_4_gram856_run32_eq (box27686_4_gram856_run64_eq))

def box27686_4_gram856 : Tree 12 := .close 74 0x32103287218782b67183217387a1b2a1ba817381a2718731b18032708640b098b197ba8764a591837183817321736072b06287a184a154a1b781738170814081765198319731873190318031849097803270b193b783b18391837183b083817380739143607287a175a184a17381708140819871a4714371765197318731803184909840b3a8a38771838473817387a175a17381
private theorem box27686_4_gram856_checked : box27686_4_gram856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram855_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram856_run (by decide +kernel)

private theorem box27686_4_gram857_run : box27686_4_gram855_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram855_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram855_right

private def box27686_4_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram855_right 0 0 3 7 (129221779504840) false).map Grid.toRows)
private def box27686_4_gram857_left : Option (Grid 12) := box27686_4_gram857_leftRows.map Grid.ofRows
private theorem box27686_4_gram857_left_eq : splitChild? row27686Orientation.signs box27686_4_gram855_right 0 0 3 7 (129221779504840) false = box27686_4_gram857_left := by decide +kernel

private def box27686_4_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram855_right 0 0 3 7 (129221779504840) true).map Grid.toRows)
private def box27686_4_gram857_right : Option (Grid 12) := box27686_4_gram857_rightRows.map Grid.ofRows
private theorem box27686_4_gram857_right_eq : splitChild? row27686Orientation.signs box27686_4_gram855_right 0 0 3 7 (129221779504840) true = box27686_4_gram857_right := by decide +kernel

private def box27686_4_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram857_left.bind (run row27686Orientation.signs 25 0xb1838490b39898319031803191839840b783b08384739273817387a140818031849097809180327098407083847381738073))).map Grid.toRows)
private def box27686_4_gram858_run0 : Option (Grid 12) := box27686_4_gram858_run0Rows.map Grid.ofRows
private theorem box27686_4_gram858_run0_eq : (box27686_4_gram857_left.bind (run row27686Orientation.signs 25 0xb1838490b39898319031803191839840b783b08384739273817387a140818031849097809180327098407083847381738073)) = box27686_4_gram858_run0 := by decide +kernel

private theorem box27686_4_gram858_run : box27686_4_gram857_left.bind (run row27686Orientation.signs 25 0xb1838490b39898319031803191839840b783b08384739273817387a140818031849097809180327098407083847381738073) = box27686_4_gram858_run0 :=
  box27686_4_gram858_run0_eq

private def box27686_4_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram858_run0 0 0 1 7 (-29933337405794) false).map Grid.toRows)
private def box27686_4_gram858_left : Option (Grid 12) := box27686_4_gram858_leftRows.map Grid.ofRows
private theorem box27686_4_gram858_left_eq : splitChild? row27686Orientation.signs box27686_4_gram858_run0 0 0 1 7 (-29933337405794) false = box27686_4_gram858_left := by decide +kernel

private def box27686_4_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram858_run0 0 0 1 7 (-29933337405794) true).map Grid.toRows)
private def box27686_4_gram858_right : Option (Grid 12) := box27686_4_gram858_rightRows.map Grid.ofRows
private theorem box27686_4_gram858_right_eq : splitChild? row27686Orientation.signs box27686_4_gram858_run0 0 0 1 7 (-29933337405794) true = box27686_4_gram858_right := by decide +kernel

private def box27686_4_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram858_left.bind (run row27686Orientation.signs 3 0x817484a1a471))).map Grid.toRows)
private def box27686_4_gram859_run0 : Option (Grid 12) := box27686_4_gram859_run0Rows.map Grid.ofRows
private theorem box27686_4_gram859_run0_eq : (box27686_4_gram858_left.bind (run row27686Orientation.signs 3 0x817484a1a471)) = box27686_4_gram859_run0 := by decide +kernel

private theorem box27686_4_gram859_run : box27686_4_gram858_left.bind (run row27686Orientation.signs 3 0x817484a1a471) = box27686_4_gram859_run0 :=
  box27686_4_gram859_run0_eq

def box27686_4_gram859 : Tree 12 := .close 3 0x817484a1a471
private theorem box27686_4_gram859_checked : box27686_4_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram858_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram859_run (by decide +kernel)

private def box27686_4_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram858_right.bind (run row27686Orientation.signs 27 0x607263b996b86472864042737653645184904390632082732173607240818571547176519780327075a184a17081a471437197317031))).map Grid.toRows)
private def box27686_4_gram860_run0 : Option (Grid 12) := box27686_4_gram860_run0Rows.map Grid.ofRows
private theorem box27686_4_gram860_run0_eq : (box27686_4_gram858_right.bind (run row27686Orientation.signs 27 0x607263b996b86472864042737653645184904390632082732173607240818571547176519780327075a184a17081a471437197317031)) = box27686_4_gram860_run0 := by decide +kernel

private theorem box27686_4_gram860_run : box27686_4_gram858_right.bind (run row27686Orientation.signs 27 0x607263b996b86472864042737653645184904390632082732173607240818571547176519780327075a184a17081a471437197317031) = box27686_4_gram860_run0 :=
  box27686_4_gram860_run0_eq

private def box27686_4_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram860_run0 0 0 1 10 (51183144233002) false).map Grid.toRows)
private def box27686_4_gram860_left : Option (Grid 12) := box27686_4_gram860_leftRows.map Grid.ofRows
private theorem box27686_4_gram860_left_eq : splitChild? row27686Orientation.signs box27686_4_gram860_run0 0 0 1 10 (51183144233002) false = box27686_4_gram860_left := by decide +kernel

private def box27686_4_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram860_run0 0 0 1 10 (51183144233002) true).map Grid.toRows)
private def box27686_4_gram860_right : Option (Grid 12) := box27686_4_gram860_rightRows.map Grid.ofRows
private theorem box27686_4_gram860_right_eq : splitChild? row27686Orientation.signs box27686_4_gram860_run0 0 0 1 10 (51183144233002) true = box27686_4_gram860_right := by decide +kernel

private def box27686_4_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram860_left.bind (run row27686Orientation.signs 32 0x90b8b062b2a1ba81ba71a271803121a0b180984060a996b8b098b197a685a98391838173607287a185a184a1b781a381a0814081a971983197319031803197808640a387b193a9839183817376536453b06287a175a184a154a1a481a471a271))).map Grid.toRows)
private def box27686_4_gram861_run0 : Option (Grid 12) := box27686_4_gram861_run0Rows.map Grid.ofRows
private theorem box27686_4_gram861_run0_eq : (box27686_4_gram860_left.bind (run row27686Orientation.signs 32 0x90b8b062b2a1ba81ba71a271803121a0b180984060a996b8b098b197a685a98391838173607287a185a184a1b781a381a0814081a971983197319031803197808640a387b193a9839183817376536453b06287a175a184a154a1a481a471a271)) = box27686_4_gram861_run0 := by decide +kernel

private def box27686_4_gram861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram861_run0.bind (run row27686Orientation.signs 16 0x90b8b062b2a1ba81ba71a271803121a0b180984060a996b8b098b197a685a983))).map Grid.toRows)
private def box27686_4_gram861_run32 : Option (Grid 12) := box27686_4_gram861_run32Rows.map Grid.ofRows
private theorem box27686_4_gram861_run32_eq : (box27686_4_gram861_run0.bind (run row27686Orientation.signs 16 0x90b8b062b2a1ba81ba71a271803121a0b180984060a996b8b098b197a685a983)) = box27686_4_gram861_run32 := by decide +kernel

private theorem box27686_4_gram861_run : box27686_4_gram860_left.bind (run row27686Orientation.signs 48 0x90b8b062b2a1ba81ba71a271803121a0b180984060a996b8b098b197a685a98391838173607287a185a184a1b781a381a0814081a971983197319031803197808640a387b193a9839183817376536453b06287a175a184a154a1a481a471a271) = box27686_4_gram861_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x90b8b062b2a1ba81ba71a271803121a0b180984060a996b8b098b197a685a98391838173607287a185a184a1b781a381a0814081a971983197319031803197808640a387b193a9839183817376536453b06287a175a184a154a1a481a471a271 box27686_4_gram861_run0_eq (box27686_4_gram861_run32_eq)

def box27686_4_gram861 : Tree 12 := .close 48 0x90b8b062b2a1ba81ba71a271803121a0b180984060a996b8b098b197a685a98391838173607287a185a184a1b781a381a0814081a971983197319031803197808640a387b193a9839183817376536453b06287a175a184a154a1a481a471a271
private theorem box27686_4_gram861_checked : box27686_4_gram861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram860_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram861_run (by decide +kernel)

private def box27686_4_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram860_right.bind (run row27686Orientation.signs 32 0x42b992b8428782b6b2818271b4802180b29782b6b062b7818640b29764a5b194b781645192a0a690b480b194b1836072b062b48060a996b8b29776536072b06254a1b7818640632060a996b8b398b297b197b781a481a0816451803192a08490978098408640b19761a5a685a983918381737653607287a185a184a154a1b781a481a08170814081a9715471537164519731903180319780b197a38761a5a685a98391838173765387a185a175a184a154a1a471a371a2716320))).map Grid.toRows)
private def box27686_4_gram862_run0 : Option (Grid 12) := box27686_4_gram862_run0Rows.map Grid.ofRows
private theorem box27686_4_gram862_run0_eq : (box27686_4_gram860_right.bind (run row27686Orientation.signs 32 0x42b992b8428782b6b2818271b4802180b29782b6b062b7818640b29764a5b194b781645192a0a690b480b194b1836072b062b48060a996b8b29776536072b06254a1b7818640632060a996b8b398b297b197b781a481a0816451803192a08490978098408640b19761a5a685a983918381737653607287a185a184a154a1b781a481a08170814081a9715471537164519731903180319780b197a38761a5a685a98391838173765387a185a175a184a154a1a471a371a2716320)) = box27686_4_gram862_run0 := by decide +kernel

private def box27686_4_gram862_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram862_run0.bind (run row27686Orientation.signs 32 0x42b992b8428782b6b2818271b4802180b29782b6b062b7818640b29764a5b194b781645192a0a690b480b194b1836072b062b48060a996b8b29776536072b06254a1b7818640632060a996b8b398b297b197b781a481a0816451803192a08490978098408640b19761a5a685a983918381737653607287a185a1))).map Grid.toRows)
private def box27686_4_gram862_run32 : Option (Grid 12) := box27686_4_gram862_run32Rows.map Grid.ofRows
private theorem box27686_4_gram862_run32_eq : (box27686_4_gram862_run0.bind (run row27686Orientation.signs 32 0x42b992b8428782b6b2818271b4802180b29782b6b062b7818640b29764a5b194b781645192a0a690b480b194b1836072b062b48060a996b8b29776536072b06254a1b7818640632060a996b8b398b297b197b781a481a0816451803192a08490978098408640b19761a5a685a983918381737653607287a185a1)) = box27686_4_gram862_run32 := by decide +kernel

private def box27686_4_gram862_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram862_run32.bind (run row27686Orientation.signs 29 0x42b992b8428782b6b2818271b4802180b29782b6b062b7818640b29764a5b194b781645192a0a690b480b194b1836072b062b48060a996b8b297))).map Grid.toRows)
private def box27686_4_gram862_run64 : Option (Grid 12) := box27686_4_gram862_run64Rows.map Grid.ofRows
private theorem box27686_4_gram862_run64_eq : (box27686_4_gram862_run32.bind (run row27686Orientation.signs 29 0x42b992b8428782b6b2818271b4802180b29782b6b062b7818640b29764a5b194b781645192a0a690b480b194b1836072b062b48060a996b8b297)) = box27686_4_gram862_run64 := by decide +kernel

private theorem box27686_4_gram862_run : box27686_4_gram860_right.bind (run row27686Orientation.signs 93 0x42b992b8428782b6b2818271b4802180b29782b6b062b7818640b29764a5b194b781645192a0a690b480b194b1836072b062b48060a996b8b29776536072b06254a1b7818640632060a996b8b398b297b197b781a481a0816451803192a08490978098408640b19761a5a685a983918381737653607287a185a184a154a1b781a481a08170814081a9715471537164519731903180319780b197a38761a5a685a98391838173765387a185a175a184a154a1a471a371a2716320) = box27686_4_gram862_run64 :=
  run_from_eq row27686Orientation.signs 32 61 0x42b992b8428782b6b2818271b4802180b29782b6b062b7818640b29764a5b194b781645192a0a690b480b194b1836072b062b48060a996b8b29776536072b06254a1b7818640632060a996b8b398b297b197b781a481a0816451803192a08490978098408640b19761a5a685a983918381737653607287a185a184a154a1b781a481a08170814081a9715471537164519731903180319780b197a38761a5a685a98391838173765387a185a175a184a154a1a471a371a2716320 box27686_4_gram862_run0_eq (run_from_eq row27686Orientation.signs 32 29 0x42b992b8428782b6b2818271b4802180b29782b6b062b7818640b29764a5b194b781645192a0a690b480b194b1836072b062b48060a996b8b29776536072b06254a1b7818640632060a996b8b398b297b197b781a481a0816451803192a08490978098408640b19761a5a685a983918381737653607287a185a1 box27686_4_gram862_run32_eq (box27686_4_gram862_run64_eq))

def box27686_4_gram862 : Tree 12 := .close 93 0x42b992b8428782b6b2818271b4802180b29782b6b062b7818640b29764a5b194b781645192a0a690b480b194b1836072b062b48060a996b8b29776536072b06254a1b7818640632060a996b8b398b297b197b781a481a0816451803192a08490978098408640b19761a5a685a983918381737653607287a185a184a154a1b781a481a08170814081a9715471537164519731903180319780b197a38761a5a685a98391838173765387a185a175a184a154a1a471a371a2716320
private theorem box27686_4_gram862_checked : box27686_4_gram862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram860_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram862_run (by decide +kernel)

def box27686_4_gram860 : Tree 12 := .split 27 0x607263b996b86472864042737653645184904390632082732173607240818571547176519780327075a184a17081a471437197317031 1 10 (51183144233002) box27686_4_gram861 box27686_4_gram862
private theorem box27686_4_gram860_checked : box27686_4_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram858_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram860_run box27686_4_gram860_left_eq box27686_4_gram860_right_eq box27686_4_gram861_checked box27686_4_gram862_checked

def box27686_4_gram858 : Tree 12 := .split 25 0xb1838490b39898319031803191839840b783b08384739273817387a140818031849097809180327098407083847381738073 1 7 (-29933337405794) box27686_4_gram859 box27686_4_gram860
private theorem box27686_4_gram858_checked : box27686_4_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram857_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram858_run box27686_4_gram858_left_eq box27686_4_gram858_right_eq box27686_4_gram859_checked box27686_4_gram860_checked

private def box27686_4_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram857_right.bind (run row27686Orientation.signs 1 0x7183))).map Grid.toRows)
private def box27686_4_gram863_run0 : Option (Grid 12) := box27686_4_gram863_run0Rows.map Grid.ofRows
private theorem box27686_4_gram863_run0_eq : (box27686_4_gram857_right.bind (run row27686Orientation.signs 1 0x7183)) = box27686_4_gram863_run0 := by decide +kernel

private theorem box27686_4_gram863_run : box27686_4_gram857_right.bind (run row27686Orientation.signs 1 0x7183) = box27686_4_gram863_run0 :=
  box27686_4_gram863_run0_eq

def box27686_4_gram863 : Tree 12 := .close 1 0x7183
private theorem box27686_4_gram863_checked : box27686_4_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram857_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram863_run (by decide +kernel)

def box27686_4_gram857 : Tree 12 := .split 0 0x0 3 7 (129221779504840) box27686_4_gram858 box27686_4_gram863
private theorem box27686_4_gram857_checked : box27686_4_gram857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram855_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram857_run box27686_4_gram857_left_eq box27686_4_gram857_right_eq box27686_4_gram858_checked box27686_4_gram863_checked

def box27686_4_gram855 : Tree 12 := .split 10 0x87a1718381738073a07287a184717183708387a1 1 10 (39373272796630) box27686_4_gram856 box27686_4_gram857
theorem box27686_4_gram855_checked : box27686_4_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram854_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram855_run box27686_4_gram855_left_eq box27686_4_gram855_right_eq box27686_4_gram856_checked box27686_4_gram857_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
