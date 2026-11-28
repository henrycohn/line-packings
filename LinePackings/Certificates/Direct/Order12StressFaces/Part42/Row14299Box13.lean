module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14299 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14299_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14299Pattern row14299Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box14299_13_start : Option (Grid 12) := box14299_13_startRows.map Grid.ofRows
private theorem box14299_13_start_eq : (some (angleStart row14299Pattern row14299Cuts (208959985835573, 209329421742506))) = box14299_13_start := by decide +kernel

private def box14299_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_13_start.bind (run row14299Orientation.signs 19 0x403121304310321040312130431032104031213043103210403121308295a893a093508243a1))).map Grid.toRows)
private def box14299_13_gram0_run0 : Option (Grid 12) := box14299_13_gram0_run0Rows.map Grid.ofRows
private theorem box14299_13_gram0_run0_eq : (box14299_13_start.bind (run row14299Orientation.signs 19 0x403121304310321040312130431032104031213043103210403121308295a893a093508243a1)) = box14299_13_gram0_run0 := by decide +kernel

private theorem box14299_13_gram0_run : box14299_13_start.bind (run row14299Orientation.signs 19 0x403121304310321040312130431032104031213043103210403121308295a893a093508243a1) = box14299_13_gram0_run0 :=
  box14299_13_gram0_run0_eq

private def box14299_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_13_gram0_run0 0 0 3 11 (-100168120158615) false).map Grid.toRows)
private def box14299_13_gram0_left : Option (Grid 12) := box14299_13_gram0_leftRows.map Grid.ofRows
private theorem box14299_13_gram0_left_eq : splitChild? row14299Orientation.signs box14299_13_gram0_run0 0 0 3 11 (-100168120158615) false = box14299_13_gram0_left := by decide +kernel

private def box14299_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_13_gram0_run0 0 0 3 11 (-100168120158615) true).map Grid.toRows)
private def box14299_13_gram0_right : Option (Grid 12) := box14299_13_gram0_rightRows.map Grid.ofRows
private theorem box14299_13_gram0_right_eq : splitChild? row14299Orientation.signs box14299_13_gram0_run0 0 0 3 11 (-100168120158615) true = box14299_13_gram0_right := by decide +kernel

private def box14299_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_13_gram0_left.bind (run row14299Orientation.signs 32 0xa231a32121b0b2a0b240ba302130321042a921a8b197b097a276a8959285a19490b370b3819397839173b073a05282a1a781a081873198b0a590b390b930a83072307130b097a276a895a194a09487b390b370b3819397839173b0738073a781a0814081873198b084b0a590b390b93072307130b097a895a19487b390b370b3819397839173b0738073a081408198b084b0a590b390b930a895a19487b390b3819397839173b0738073a081408198b084b0a590b390a895a19487b390b3819397839173b0738073a081a841403198b043b0a590b390a19487b390b3819397839173b073807343a1a081a871a841403198b0b390a19487b390b3819397839173b073807343a1a781a841a73198b0b390a19487b390b3819397839173b07398b0b39090b3b073b390b073b390b097b09370939783b0739840))).map Grid.toRows)
private def box14299_13_gram1_run0 : Option (Grid 12) := box14299_13_gram1_run0Rows.map Grid.ofRows
private theorem box14299_13_gram1_run0_eq : (box14299_13_gram0_left.bind (run row14299Orientation.signs 32 0xa231a32121b0b2a0b240ba302130321042a921a8b197b097a276a8959285a19490b370b3819397839173b073a05282a1a781a081873198b0a590b390b930a83072307130b097a276a895a194a09487b390b370b3819397839173b0738073a781a0814081873198b084b0a590b390b93072307130b097a895a19487b390b370b3819397839173b0738073a081408198b084b0a590b390b930a895a19487b390b3819397839173b0738073a081408198b084b0a590b390a895a19487b390b3819397839173b0738073a081a841403198b043b0a590b390a19487b390b3819397839173b073807343a1a081a871a841403198b0b390a19487b390b3819397839173b073807343a1a781a841a73198b0b390a19487b390b3819397839173b07398b0b39090b3b073b390b073b390b097b09370939783b0739840)) = box14299_13_gram1_run0 := by decide +kernel

private def box14299_13_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_13_gram1_run0.bind (run row14299Orientation.signs 32 0xa231a32121b0b2a0b240ba302130321042a921a8b197b097a276a8959285a19490b370b3819397839173b073a05282a1a781a081873198b0a590b390b930a83072307130b097a276a895a194a09487b390b370b3819397839173b0738073a781a0814081873198b084b0a590b390b93072307130b097a895a19487b390b370b3819397839173b0738073a081408198b084b0a590b390b930a895a19487b390b3819397839173b0738073a081408198b084b0a590b390a895a19487b390b3819397839173b0738073a081a841403198b043b0a590b390a19487b390b3819397839173b073807343a1a081a871a841403198b0b390a19487b3))).map Grid.toRows)
private def box14299_13_gram1_run32 : Option (Grid 12) := box14299_13_gram1_run32Rows.map Grid.ofRows
private theorem box14299_13_gram1_run32_eq : (box14299_13_gram1_run0.bind (run row14299Orientation.signs 32 0xa231a32121b0b2a0b240ba302130321042a921a8b197b097a276a8959285a19490b370b3819397839173b073a05282a1a781a081873198b0a590b390b930a83072307130b097a276a895a194a09487b390b370b3819397839173b0738073a781a0814081873198b084b0a590b390b93072307130b097a895a19487b390b370b3819397839173b0738073a081408198b084b0a590b390b930a895a19487b390b3819397839173b0738073a081408198b084b0a590b390a895a19487b390b3819397839173b0738073a081a841403198b043b0a590b390a19487b390b3819397839173b073807343a1a081a871a841403198b0b390a19487b3)) = box14299_13_gram1_run32 := by decide +kernel

private def box14299_13_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_13_gram1_run32.bind (run row14299Orientation.signs 32 0xa231a32121b0b2a0b240ba302130321042a921a8b197b097a276a8959285a19490b370b3819397839173b073a05282a1a781a081873198b0a590b390b930a83072307130b097a276a895a194a09487b390b370b3819397839173b0738073a781a0814081873198b084b0a590b390b93072307130b097a895a19487b390b370b3819397839173b0738073a081408198b084b0a590b390b930a895a19487b390b3819397839173b0738073a081408198b084b0a590b390a895))).map Grid.toRows)
private def box14299_13_gram1_run64 : Option (Grid 12) := box14299_13_gram1_run64Rows.map Grid.ofRows
private theorem box14299_13_gram1_run64_eq : (box14299_13_gram1_run32.bind (run row14299Orientation.signs 32 0xa231a32121b0b2a0b240ba302130321042a921a8b197b097a276a8959285a19490b370b3819397839173b073a05282a1a781a081873198b0a590b390b930a83072307130b097a276a895a194a09487b390b370b3819397839173b0738073a781a0814081873198b084b0a590b390b93072307130b097a895a19487b390b370b3819397839173b0738073a081408198b084b0a590b390b930a895a19487b390b3819397839173b0738073a081408198b084b0a590b390a895)) = box14299_13_gram1_run64 := by decide +kernel

private def box14299_13_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_13_gram1_run64.bind (run row14299Orientation.signs 32 0xa231a32121b0b2a0b240ba302130321042a921a8b197b097a276a8959285a19490b370b3819397839173b073a05282a1a781a081873198b0a590b390b930a83072307130b097a276a895a194a09487b390b370b3819397839173b0738073a781a0814081873198b084b0a590b390b93072307130b097a895))).map Grid.toRows)
private def box14299_13_gram1_run96 : Option (Grid 12) := box14299_13_gram1_run96Rows.map Grid.ofRows
private theorem box14299_13_gram1_run96_eq : (box14299_13_gram1_run64.bind (run row14299Orientation.signs 32 0xa231a32121b0b2a0b240ba302130321042a921a8b197b097a276a8959285a19490b370b3819397839173b073a05282a1a781a081873198b0a590b390b930a83072307130b097a276a895a194a09487b390b370b3819397839173b0738073a781a0814081873198b084b0a590b390b93072307130b097a895)) = box14299_13_gram1_run96 := by decide +kernel

private def box14299_13_gram1_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_13_gram1_run96.bind (run row14299Orientation.signs 28 0xa231a32121b0b2a0b240ba302130321042a921a8b197b097a276a8959285a19490b370b3819397839173b073a05282a1a781a081873198b0))).map Grid.toRows)
private def box14299_13_gram1_run128 : Option (Grid 12) := box14299_13_gram1_run128Rows.map Grid.ofRows
private theorem box14299_13_gram1_run128_eq : (box14299_13_gram1_run96.bind (run row14299Orientation.signs 28 0xa231a32121b0b2a0b240ba302130321042a921a8b197b097a276a8959285a19490b370b3819397839173b073a05282a1a781a081873198b0)) = box14299_13_gram1_run128 := by decide +kernel

private theorem box14299_13_gram1_run : box14299_13_gram0_left.bind (run row14299Orientation.signs 156 0xa231a32121b0b2a0b240ba302130321042a921a8b197b097a276a8959285a19490b370b3819397839173b073a05282a1a781a081873198b0a590b390b930a83072307130b097a276a895a194a09487b390b370b3819397839173b0738073a781a0814081873198b084b0a590b390b93072307130b097a895a19487b390b370b3819397839173b0738073a081408198b084b0a590b390b930a895a19487b390b3819397839173b0738073a081408198b084b0a590b390a895a19487b390b3819397839173b0738073a081a841403198b043b0a590b390a19487b390b3819397839173b073807343a1a081a871a841403198b0b390a19487b390b3819397839173b073807343a1a781a841a73198b0b390a19487b390b3819397839173b07398b0b39090b3b073b390b073b390b097b09370939783b0739840) = box14299_13_gram1_run128 :=
  run_from_eq row14299Orientation.signs 32 124 0xa231a32121b0b2a0b240ba302130321042a921a8b197b097a276a8959285a19490b370b3819397839173b073a05282a1a781a081873198b0a590b390b930a83072307130b097a276a895a194a09487b390b370b3819397839173b0738073a781a0814081873198b084b0a590b390b93072307130b097a895a19487b390b370b3819397839173b0738073a081408198b084b0a590b390b930a895a19487b390b3819397839173b0738073a081408198b084b0a590b390a895a19487b390b3819397839173b0738073a081a841403198b043b0a590b390a19487b390b3819397839173b073807343a1a081a871a841403198b0b390a19487b390b3819397839173b073807343a1a781a841a73198b0b390a19487b390b3819397839173b07398b0b39090b3b073b390b073b390b097b09370939783b0739840 box14299_13_gram1_run0_eq (run_from_eq row14299Orientation.signs 32 92 0xa231a32121b0b2a0b240ba302130321042a921a8b197b097a276a8959285a19490b370b3819397839173b073a05282a1a781a081873198b0a590b390b930a83072307130b097a276a895a194a09487b390b370b3819397839173b0738073a781a0814081873198b084b0a590b390b93072307130b097a895a19487b390b370b3819397839173b0738073a081408198b084b0a590b390b930a895a19487b390b3819397839173b0738073a081408198b084b0a590b390a895a19487b390b3819397839173b0738073a081a841403198b043b0a590b390a19487b390b3819397839173b073807343a1a081a871a841403198b0b390a19487b3 box14299_13_gram1_run32_eq (run_from_eq row14299Orientation.signs 32 60 0xa231a32121b0b2a0b240ba302130321042a921a8b197b097a276a8959285a19490b370b3819397839173b073a05282a1a781a081873198b0a590b390b930a83072307130b097a276a895a194a09487b390b370b3819397839173b0738073a781a0814081873198b084b0a590b390b93072307130b097a895a19487b390b370b3819397839173b0738073a081408198b084b0a590b390b930a895a19487b390b3819397839173b0738073a081408198b084b0a590b390a895 box14299_13_gram1_run64_eq (run_from_eq row14299Orientation.signs 32 28 0xa231a32121b0b2a0b240ba302130321042a921a8b197b097a276a8959285a19490b370b3819397839173b073a05282a1a781a081873198b0a590b390b930a83072307130b097a276a895a194a09487b390b370b3819397839173b0738073a781a0814081873198b084b0a590b390b93072307130b097a895 box14299_13_gram1_run96_eq (box14299_13_gram1_run128_eq))))

def box14299_13_gram1 : Tree 12 := .close 156 0xa231a32121b0b2a0b240ba302130321042a921a8b197b097a276a8959285a19490b370b3819397839173b073a05282a1a781a081873198b0a590b390b930a83072307130b097a276a895a194a09487b390b370b3819397839173b0738073a781a0814081873198b084b0a590b390b93072307130b097a895a19487b390b370b3819397839173b0738073a081408198b084b0a590b390b930a895a19487b390b3819397839173b0738073a081408198b084b0a590b390a895a19487b390b3819397839173b0738073a081a841403198b043b0a590b390a19487b390b3819397839173b073807343a1a081a871a841403198b0b390a19487b390b3819397839173b073807343a1a781a841a73198b0b390a19487b390b3819397839173b07398b0b39090b3b073b390b073b390b097b09370939783b0739840
private theorem box14299_13_gram1_checked : box14299_13_gram1.checkToFrom row14299Orientation.signs (fun _ => false) box14299_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box14299_13_gram1_run (by decide +kernel)

private theorem box14299_13_gram2_run : box14299_13_gram0_right.bind (run row14299Orientation.signs 0 0x0) = box14299_13_gram0_right :=
  run_from_zero row14299Orientation.signs 0 box14299_13_gram0_right

private def box14299_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_13_gram0_right 0 0 3 4 (98298111496197) false).map Grid.toRows)
private def box14299_13_gram2_left : Option (Grid 12) := box14299_13_gram2_leftRows.map Grid.ofRows
private theorem box14299_13_gram2_left_eq : splitChild? row14299Orientation.signs box14299_13_gram0_right 0 0 3 4 (98298111496197) false = box14299_13_gram2_left := by decide +kernel

private def box14299_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_13_gram0_right 0 0 3 4 (98298111496197) true).map Grid.toRows)
private def box14299_13_gram2_right : Option (Grid 12) := box14299_13_gram2_rightRows.map Grid.ofRows
private theorem box14299_13_gram2_right_eq : splitChild? row14299Orientation.signs box14299_13_gram0_right 0 0 3 4 (98298111496197) true = box14299_13_gram2_right := by decide +kernel

private def box14299_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_13_gram2_left.bind (run row14299Orientation.signs 6 0x43a153405394a19491434031))).map Grid.toRows)
private def box14299_13_gram3_run0 : Option (Grid 12) := box14299_13_gram3_run0Rows.map Grid.ofRows
private theorem box14299_13_gram3_run0_eq : (box14299_13_gram2_left.bind (run row14299Orientation.signs 6 0x43a153405394a19491434031)) = box14299_13_gram3_run0 := by decide +kernel

private theorem box14299_13_gram3_run : box14299_13_gram2_left.bind (run row14299Orientation.signs 6 0x43a153405394a19491434031) = box14299_13_gram3_run0 :=
  box14299_13_gram3_run0_eq

private def box14299_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_13_gram3_run0 0 0 3 11 (-64473241208663) false).map Grid.toRows)
private def box14299_13_gram3_left : Option (Grid 12) := box14299_13_gram3_leftRows.map Grid.ofRows
private theorem box14299_13_gram3_left_eq : splitChild? row14299Orientation.signs box14299_13_gram3_run0 0 0 3 11 (-64473241208663) false = box14299_13_gram3_left := by decide +kernel

private def box14299_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_13_gram3_run0 0 0 3 11 (-64473241208663) true).map Grid.toRows)
private def box14299_13_gram3_right : Option (Grid 12) := box14299_13_gram3_rightRows.map Grid.ofRows
private theorem box14299_13_gram3_right_eq : splitChild? row14299Orientation.signs box14299_13_gram3_run0 0 0 3 11 (-64473241208663) true = box14299_13_gram3_right := by decide +kernel

private def box14299_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_13_gram3_left.bind (run row14299Orientation.signs 2 0x87b3b073))).map Grid.toRows)
private def box14299_13_gram4_run0 : Option (Grid 12) := box14299_13_gram4_run0Rows.map Grid.ofRows
private theorem box14299_13_gram4_run0_eq : (box14299_13_gram3_left.bind (run row14299Orientation.signs 2 0x87b3b073)) = box14299_13_gram4_run0 := by decide +kernel

private theorem box14299_13_gram4_run : box14299_13_gram3_left.bind (run row14299Orientation.signs 2 0x87b3b073) = box14299_13_gram4_run0 :=
  box14299_13_gram4_run0_eq

private def box14299_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_13_gram4_run0 0 0 3 4 (79506417354808) false).map Grid.toRows)
private def box14299_13_gram4_left : Option (Grid 12) := box14299_13_gram4_leftRows.map Grid.ofRows
private theorem box14299_13_gram4_left_eq : splitChild? row14299Orientation.signs box14299_13_gram4_run0 0 0 3 4 (79506417354808) false = box14299_13_gram4_left := by decide +kernel

private def box14299_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_13_gram4_run0 0 0 3 4 (79506417354808) true).map Grid.toRows)
private def box14299_13_gram4_right : Option (Grid 12) := box14299_13_gram4_rightRows.map Grid.ofRows
private theorem box14299_13_gram4_right_eq : splitChild? row14299Orientation.signs box14299_13_gram4_run0 0 0 3 4 (79506417354808) true = box14299_13_gram4_right := by decide +kernel

private def box14299_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_13_gram4_left.bind (run row14299Orientation.signs 32 0xa062a271a761618060ba61a886b761b7b6a7b697619772a6a276a895b1a481a3a7839783a583ba43984343a1a831a731a290ba30a830a8955394a194a09440939843a5439143b043a0439043a3414031))).map Grid.toRows)
private def box14299_13_gram5_run0 : Option (Grid 12) := box14299_13_gram5_run0Rows.map Grid.ofRows
private theorem box14299_13_gram5_run0_eq : (box14299_13_gram4_left.bind (run row14299Orientation.signs 32 0xa062a271a761618060ba61a886b761b7b6a7b697619772a6a276a895b1a481a3a7839783a583ba43984343a1a831a731a290ba30a830a8955394a194a09440939843a5439143b043a0439043a3414031)) = box14299_13_gram5_run0 := by decide +kernel

private def box14299_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_13_gram5_run0.bind (run row14299Orientation.signs 8 0xa062a271a761618060ba61a886b761b7))).map Grid.toRows)
private def box14299_13_gram5_run32 : Option (Grid 12) := box14299_13_gram5_run32Rows.map Grid.ofRows
private theorem box14299_13_gram5_run32_eq : (box14299_13_gram5_run0.bind (run row14299Orientation.signs 8 0xa062a271a761618060ba61a886b761b7)) = box14299_13_gram5_run32 := by decide +kernel

private theorem box14299_13_gram5_run : box14299_13_gram4_left.bind (run row14299Orientation.signs 40 0xa062a271a761618060ba61a886b761b7b6a7b697619772a6a276a895b1a481a3a7839783a583ba43984343a1a831a731a290ba30a830a8955394a194a09440939843a5439143b043a0439043a3414031) = box14299_13_gram5_run32 :=
  run_from_eq row14299Orientation.signs 32 8 0xa062a271a761618060ba61a886b761b7b6a7b697619772a6a276a895b1a481a3a7839783a583ba43984343a1a831a731a290ba30a830a8955394a194a09440939843a5439143b043a0439043a3414031 box14299_13_gram5_run0_eq (box14299_13_gram5_run32_eq)

def box14299_13_gram5 : Tree 12 := .close 40 0xa062a271a761618060ba61a886b761b7b6a7b697619772a6a276a895b1a481a3a7839783a583ba43984343a1a831a731a290ba30a830a8955394a194a09440939843a5439143b043a0439043a3414031
private theorem box14299_13_gram5_checked : box14299_13_gram5.checkToFrom row14299Orientation.signs (fun _ => false) box14299_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box14299_13_gram5_run (by decide +kernel)

private def box14299_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_13_gram4_right.bind (run row14299Orientation.signs 23 0xa076607272a6a783a231327072a6a895a783a731a231a590a8307230a895a394a09470839843a543904380434031))).map Grid.toRows)
private def box14299_13_gram6_run0 : Option (Grid 12) := box14299_13_gram6_run0Rows.map Grid.ofRows
private theorem box14299_13_gram6_run0_eq : (box14299_13_gram4_right.bind (run row14299Orientation.signs 23 0xa076607272a6a783a231327072a6a895a783a731a231a590a8307230a895a394a09470839843a543904380434031)) = box14299_13_gram6_run0 := by decide +kernel

private theorem box14299_13_gram6_run : box14299_13_gram4_right.bind (run row14299Orientation.signs 23 0xa076607272a6a783a231327072a6a895a783a731a231a590a8307230a895a394a09470839843a543904380434031) = box14299_13_gram6_run0 :=
  box14299_13_gram6_run0_eq

def box14299_13_gram6 : Tree 12 := .close 23 0xa076607272a6a783a231327072a6a895a783a731a231a590a8307230a895a394a09470839843a543904380434031
private theorem box14299_13_gram6_checked : box14299_13_gram6.checkToFrom row14299Orientation.signs (fun _ => false) box14299_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box14299_13_gram6_run (by decide +kernel)

def box14299_13_gram4 : Tree 12 := .split 2 0x87b3b073 3 4 (79506417354808) box14299_13_gram5 box14299_13_gram6
private theorem box14299_13_gram4_checked : box14299_13_gram4.checkToFrom row14299Orientation.signs (fun _ => false) box14299_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box14299_13_gram4_run box14299_13_gram4_left_eq box14299_13_gram4_right_eq box14299_13_gram5_checked box14299_13_gram6_checked

private def box14299_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_13_gram3_right.bind (run row14299Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box14299_13_gram7_run0 : Option (Grid 12) := box14299_13_gram7_run0Rows.map Grid.ofRows
private theorem box14299_13_gram7_run0_eq : (box14299_13_gram3_right.bind (run row14299Orientation.signs 1 0x87b3)) = box14299_13_gram7_run0 := by decide +kernel

private theorem box14299_13_gram7_run : box14299_13_gram3_right.bind (run row14299Orientation.signs 1 0x87b3) = box14299_13_gram7_run0 :=
  box14299_13_gram7_run0_eq

def box14299_13_gram7 : Tree 12 := .close 1 0x87b3
private theorem box14299_13_gram7_checked : box14299_13_gram7.checkToFrom row14299Orientation.signs (fun _ => false) box14299_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box14299_13_gram7_run (by decide +kernel)

def box14299_13_gram3 : Tree 12 := .split 6 0x43a153405394a19491434031 3 11 (-64473241208663) box14299_13_gram4 box14299_13_gram7
private theorem box14299_13_gram3_checked : box14299_13_gram3.checkToFrom row14299Orientation.signs (fun _ => false) box14299_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box14299_13_gram3_run box14299_13_gram3_left_eq box14299_13_gram3_right_eq box14299_13_gram4_checked box14299_13_gram7_checked

private def box14299_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_13_gram2_right.bind (run row14299Orientation.signs 30 0xa052a581a081a871a841a731a231a276a394a1945184508481937193a7839783a843984391434031a830843072304310a394a0947083804340314310))).map Grid.toRows)
private def box14299_13_gram8_run0 : Option (Grid 12) := box14299_13_gram8_run0Rows.map Grid.ofRows
private theorem box14299_13_gram8_run0_eq : (box14299_13_gram2_right.bind (run row14299Orientation.signs 30 0xa052a581a081a871a841a731a231a276a394a1945184508481937193a7839783a843984391434031a830843072304310a394a0947083804340314310)) = box14299_13_gram8_run0 := by decide +kernel

private theorem box14299_13_gram8_run : box14299_13_gram2_right.bind (run row14299Orientation.signs 30 0xa052a581a081a871a841a731a231a276a394a1945184508481937193a7839783a843984391434031a830843072304310a394a0947083804340314310) = box14299_13_gram8_run0 :=
  box14299_13_gram8_run0_eq

def box14299_13_gram8 : Tree 12 := .close 30 0xa052a581a081a871a841a731a231a276a394a1945184508481937193a7839783a843984391434031a830843072304310a394a0947083804340314310
private theorem box14299_13_gram8_checked : box14299_13_gram8.checkToFrom row14299Orientation.signs (fun _ => false) box14299_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box14299_13_gram8_run (by decide +kernel)

def box14299_13_gram2 : Tree 12 := .split 0 0x0 3 4 (98298111496197) box14299_13_gram3 box14299_13_gram8
private theorem box14299_13_gram2_checked : box14299_13_gram2.checkToFrom row14299Orientation.signs (fun _ => false) box14299_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box14299_13_gram2_run box14299_13_gram2_left_eq box14299_13_gram2_right_eq box14299_13_gram3_checked box14299_13_gram8_checked

def box14299_13_gram0 : Tree 12 := .split 19 0x403121304310321040312130431032104031213043103210403121308295a893a093508243a1 3 11 (-100168120158615) box14299_13_gram1 box14299_13_gram2
private theorem box14299_13_gram0_checked : box14299_13_gram0.checkToFrom row14299Orientation.signs (fun _ => false) box14299_13_start = true :=
  Tree.checkToFrom_split_eq box14299_13_gram0_run box14299_13_gram0_left_eq box14299_13_gram0_right_eq box14299_13_gram1_checked box14299_13_gram2_checked

def box14299_13 : CoherenceTree 12 := .box box14299_13_gram0

theorem box14299_13_checked : box14299_13.withAngles row14299Pattern row14299Orientation.signs row14299Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14299Pattern) (s := row14299Orientation.signs) (cuts := row14299Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box14299_13_gram0)
    box14299_13_start_eq box14299_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
