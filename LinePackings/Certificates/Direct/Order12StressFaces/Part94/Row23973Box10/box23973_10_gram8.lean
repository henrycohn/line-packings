module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box10.Bounds

/-! # Gram checks for row 23973 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23973_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram4_right.bind (run row23973Orientation.signs 17 0x74323240425340515321432150212130324040514321502121303240405143215021))).map Grid.toRows)
private def box23973_10_gram8_run0 : Option (Grid 12) := box23973_10_gram8_run0Rows.map Grid.ofRows
private theorem box23973_10_gram8_run0_eq : (box23973_10_gram4_right.bind (run row23973Orientation.signs 17 0x74323240425340515321432150212130324040514321502121303240405143215021)) = box23973_10_gram8_run0 := by decide +kernel

private theorem box23973_10_gram8_run : box23973_10_gram4_right.bind (run row23973Orientation.signs 17 0x74323240425340515321432150212130324040514321502121303240405143215021) = box23973_10_gram8_run0 :=
  box23973_10_gram8_run0_eq

private def box23973_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_10_gram8_run0 0 0 0 7 (182781926368037) false).map Grid.toRows)
private def box23973_10_gram8_left : Option (Grid 12) := box23973_10_gram8_leftRows.map Grid.ofRows
private theorem box23973_10_gram8_left_eq : splitChild? row23973Orientation.signs box23973_10_gram8_run0 0 0 0 7 (182781926368037) false = box23973_10_gram8_left := by decide +kernel

private def box23973_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_10_gram8_run0 0 0 0 7 (182781926368037) true).map Grid.toRows)
private def box23973_10_gram8_right : Option (Grid 12) := box23973_10_gram8_rightRows.map Grid.ofRows
private theorem box23973_10_gram8_right_eq : splitChild? row23973Orientation.signs box23973_10_gram8_run0 0 0 0 7 (182781926368037) true = box23973_10_gram8_right := by decide +kernel

private def box23973_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram8_left.bind (run row23973Orientation.signs 15 0xa243a3729462a241a375a175a1b4ba747532b78173214321213074207120))).map Grid.toRows)
private def box23973_10_gram9_run0 : Option (Grid 12) := box23973_10_gram9_run0Rows.map Grid.ofRows
private theorem box23973_10_gram9_run0_eq : (box23973_10_gram8_left.bind (run row23973Orientation.signs 15 0xa243a3729462a241a375a175a1b4ba747532b78173214321213074207120)) = box23973_10_gram9_run0 := by decide +kernel

private theorem box23973_10_gram9_run : box23973_10_gram8_left.bind (run row23973Orientation.signs 15 0xa243a3729462a241a375a175a1b4ba747532b78173214321213074207120) = box23973_10_gram9_run0 :=
  box23973_10_gram9_run0_eq

private def box23973_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_10_gram9_run0 0 0 0 7 (170247050494668) false).map Grid.toRows)
private def box23973_10_gram9_left : Option (Grid 12) := box23973_10_gram9_leftRows.map Grid.ofRows
private theorem box23973_10_gram9_left_eq : splitChild? row23973Orientation.signs box23973_10_gram9_run0 0 0 0 7 (170247050494668) false = box23973_10_gram9_left := by decide +kernel

private def box23973_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_10_gram9_run0 0 0 0 7 (170247050494668) true).map Grid.toRows)
private def box23973_10_gram9_right : Option (Grid 12) := box23973_10_gram9_rightRows.map Grid.ofRows
private theorem box23973_10_gram9_right_eq : splitChild? row23973Orientation.signs box23973_10_gram9_run0 0 0 0 7 (170247050494668) true = box23973_10_gram9_right := by decide +kernel

private def box23973_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram9_left.bind (run row23973Orientation.signs 32 0xa07697a5a395b0839243a0439043956294a0a6907690a340a07697a5a3959243a04390439562b3426142b26194a0a69076906490976097a5a3959243a04390437692a0729562614294a0649097a5a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043956294a0a3959753954392439043a07295626152654294a06490b354a24392439043a072b571b241a24194a0a3754253a072753280325371827173217120))).map Grid.toRows)
private def box23973_10_gram10_run0 : Option (Grid 12) := box23973_10_gram10_run0Rows.map Grid.ofRows
private theorem box23973_10_gram10_run0_eq : (box23973_10_gram9_left.bind (run row23973Orientation.signs 32 0xa07697a5a395b0839243a0439043956294a0a6907690a340a07697a5a3959243a04390439562b3426142b26194a0a69076906490976097a5a3959243a04390437692a0729562614294a0649097a5a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043956294a0a3959753954392439043a07295626152654294a06490b354a24392439043a072b571b241a24194a0a3754253a072753280325371827173217120)) = box23973_10_gram10_run0 := by decide +kernel

private def box23973_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram10_run0.bind (run row23973Orientation.signs 32 0xa07697a5a395b0839243a0439043956294a0a6907690a340a07697a5a3959243a04390439562b3426142b26194a0a69076906490976097a5a3959243a04390437692a0729562614294a0649097a5a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a043))).map Grid.toRows)
private def box23973_10_gram10_run32 : Option (Grid 12) := box23973_10_gram10_run32Rows.map Grid.ofRows
private theorem box23973_10_gram10_run32_eq : (box23973_10_gram10_run0.bind (run row23973Orientation.signs 32 0xa07697a5a395b0839243a0439043956294a0a6907690a340a07697a5a3959243a04390439562b3426142b26194a0a69076906490976097a5a3959243a04390437692a0729562614294a0649097a5a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a043)) = box23973_10_gram10_run32 := by decide +kernel

private def box23973_10_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram10_run32.bind (run row23973Orientation.signs 32 0xa07697a5a395b0839243a0439043956294a0a6907690a340a07697a5a3959243a04390439562b3426142b26194a0a69076906490976097a5a3959243a04390437692a0729562614294a0649097a5a395a2439243a0439043a072956294a0a395a2439243a043))).map Grid.toRows)
private def box23973_10_gram10_run64 : Option (Grid 12) := box23973_10_gram10_run64Rows.map Grid.ofRows
private theorem box23973_10_gram10_run64_eq : (box23973_10_gram10_run32.bind (run row23973Orientation.signs 32 0xa07697a5a395b0839243a0439043956294a0a6907690a340a07697a5a3959243a04390439562b3426142b26194a0a69076906490976097a5a3959243a04390437692a0729562614294a0649097a5a395a2439243a0439043a072956294a0a395a2439243a043)) = box23973_10_gram10_run64 := by decide +kernel

private def box23973_10_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram10_run64.bind (run row23973Orientation.signs 19 0xa07697a5a395b0839243a0439043956294a0a6907690a340a07697a5a3959243a04390439562))).map Grid.toRows)
private def box23973_10_gram10_run96 : Option (Grid 12) := box23973_10_gram10_run96Rows.map Grid.ofRows
private theorem box23973_10_gram10_run96_eq : (box23973_10_gram10_run64.bind (run row23973Orientation.signs 19 0xa07697a5a395b0839243a0439043956294a0a6907690a340a07697a5a3959243a04390439562)) = box23973_10_gram10_run96 := by decide +kernel

private theorem box23973_10_gram10_run : box23973_10_gram9_left.bind (run row23973Orientation.signs 115 0xa07697a5a395b0839243a0439043956294a0a6907690a340a07697a5a3959243a04390439562b3426142b26194a0a69076906490976097a5a3959243a04390437692a0729562614294a0649097a5a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043956294a0a3959753954392439043a07295626152654294a06490b354a24392439043a072b571b241a24194a0a3754253a072753280325371827173217120) = box23973_10_gram10_run96 :=
  run_from_eq row23973Orientation.signs 32 83 0xa07697a5a395b0839243a0439043956294a0a6907690a340a07697a5a3959243a04390439562b3426142b26194a0a69076906490976097a5a3959243a04390437692a0729562614294a0649097a5a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043956294a0a3959753954392439043a07295626152654294a06490b354a24392439043a072b571b241a24194a0a3754253a072753280325371827173217120 box23973_10_gram10_run0_eq (run_from_eq row23973Orientation.signs 32 51 0xa07697a5a395b0839243a0439043956294a0a6907690a340a07697a5a3959243a04390439562b3426142b26194a0a69076906490976097a5a3959243a04390437692a0729562614294a0649097a5a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a043 box23973_10_gram10_run32_eq (run_from_eq row23973Orientation.signs 32 19 0xa07697a5a395b0839243a0439043956294a0a6907690a340a07697a5a3959243a04390439562b3426142b26194a0a69076906490976097a5a3959243a04390437692a0729562614294a0649097a5a395a2439243a0439043a072956294a0a395a2439243a043 box23973_10_gram10_run64_eq (box23973_10_gram10_run96_eq)))

private def box23973_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_10_gram10_run96 0 0 1 2 (92579712045147) false).map Grid.toRows)
private def box23973_10_gram10_left : Option (Grid 12) := box23973_10_gram10_leftRows.map Grid.ofRows
private theorem box23973_10_gram10_left_eq : splitChild? row23973Orientation.signs box23973_10_gram10_run96 0 0 1 2 (92579712045147) false = box23973_10_gram10_left := by decide +kernel

private def box23973_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_10_gram10_run96 0 0 1 2 (92579712045147) true).map Grid.toRows)
private def box23973_10_gram10_right : Option (Grid 12) := box23973_10_gram10_rightRows.map Grid.ofRows
private theorem box23973_10_gram10_right_eq : splitChild? row23973Orientation.signs box23973_10_gram10_run96 0 0 1 2 (92579712045147) true = box23973_10_gram10_right := by decide +kernel

private def box23973_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram10_left.bind (run row23973Orientation.signs 32 0xba90b960ba40b940b097b0a6a07697a5a095a675ba74904395626042b761762194a064a0a6907690b96097607420a07697a5a675b0839243a04390439562615260526542b342614260427532b781b26142514051762173214321502194a0a6907690649071203210))).map Grid.toRows)
private def box23973_10_gram11_run0 : Option (Grid 12) := box23973_10_gram11_run0Rows.map Grid.ofRows
private theorem box23973_10_gram11_run0_eq : (box23973_10_gram10_left.bind (run row23973Orientation.signs 32 0xba90b960ba40b940b097b0a6a07697a5a095a675ba74904395626042b761762194a064a0a6907690b96097607420a07697a5a675b0839243a04390439562615260526542b342614260427532b781b26142514051762173214321502194a0a6907690649071203210)) = box23973_10_gram11_run0 := by decide +kernel

private def box23973_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram11_run0.bind (run row23973Orientation.signs 20 0xba90b960ba40b940b097b0a6a07697a5a095a675ba74904395626042b761762194a064a0a6907690))).map Grid.toRows)
private def box23973_10_gram11_run32 : Option (Grid 12) := box23973_10_gram11_run32Rows.map Grid.ofRows
private theorem box23973_10_gram11_run32_eq : (box23973_10_gram11_run0.bind (run row23973Orientation.signs 20 0xba90b960ba40b940b097b0a6a07697a5a095a675ba74904395626042b761762194a064a0a6907690)) = box23973_10_gram11_run32 := by decide +kernel

private theorem box23973_10_gram11_run : box23973_10_gram10_left.bind (run row23973Orientation.signs 52 0xba90b960ba40b940b097b0a6a07697a5a095a675ba74904395626042b761762194a064a0a6907690b96097607420a07697a5a675b0839243a04390439562615260526542b342614260427532b781b26142514051762173214321502194a0a6907690649071203210) = box23973_10_gram11_run32 :=
  run_from_eq row23973Orientation.signs 32 20 0xba90b960ba40b940b097b0a6a07697a5a095a675ba74904395626042b761762194a064a0a6907690b96097607420a07697a5a675b0839243a04390439562615260526542b342614260427532b781b26142514051762173214321502194a0a6907690649071203210 box23973_10_gram11_run0_eq (box23973_10_gram11_run32_eq)

def box23973_10_gram11 : Tree 12 := .close 52 0xba90b960ba40b940b097b0a6a07697a5a095a675ba74904395626042b761762194a064a0a6907690b96097607420a07697a5a675b0839243a04390439562615260526542b342614260427532b781b26142514051762173214321502194a0a6907690649071203210
private theorem box23973_10_gram11_checked : box23973_10_gram11.checkToFrom row23973Orientation.signs (fun _ => false) box23973_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box23973_10_gram11_run (by decide +kernel)

private def box23973_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram10_right.bind (run row23973Orientation.signs 32 0xba90b960ba40b94094a7b097b0a6a096a076907697a576a5a675ba74975395439043956260526542604275327432b781b761425140517621732153214321502194a0a69076906490b960213071203210))).map Grid.toRows)
private def box23973_10_gram12_run0 : Option (Grid 12) := box23973_10_gram12_run0Rows.map Grid.ofRows
private theorem box23973_10_gram12_run0_eq : (box23973_10_gram10_right.bind (run row23973Orientation.signs 32 0xba90b960ba40b94094a7b097b0a6a096a076907697a576a5a675ba74975395439043956260526542604275327432b781b761425140517621732153214321502194a0a69076906490b960213071203210)) = box23973_10_gram12_run0 := by decide +kernel

private def box23973_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram12_run0.bind (run row23973Orientation.signs 8 0xba90b960ba40b94094a7b097b0a6a096))).map Grid.toRows)
private def box23973_10_gram12_run32 : Option (Grid 12) := box23973_10_gram12_run32Rows.map Grid.ofRows
private theorem box23973_10_gram12_run32_eq : (box23973_10_gram12_run0.bind (run row23973Orientation.signs 8 0xba90b960ba40b94094a7b097b0a6a096)) = box23973_10_gram12_run32 := by decide +kernel

private theorem box23973_10_gram12_run : box23973_10_gram10_right.bind (run row23973Orientation.signs 40 0xba90b960ba40b94094a7b097b0a6a096a076907697a576a5a675ba74975395439043956260526542604275327432b781b761425140517621732153214321502194a0a69076906490b960213071203210) = box23973_10_gram12_run32 :=
  run_from_eq row23973Orientation.signs 32 8 0xba90b960ba40b94094a7b097b0a6a096a076907697a576a5a675ba74975395439043956260526542604275327432b781b761425140517621732153214321502194a0a69076906490b960213071203210 box23973_10_gram12_run0_eq (box23973_10_gram12_run32_eq)

def box23973_10_gram12 : Tree 12 := .close 40 0xba90b960ba40b94094a7b097b0a6a096a076907697a576a5a675ba74975395439043956260526542604275327432b781b761425140517621732153214321502194a0a69076906490b960213071203210
private theorem box23973_10_gram12_checked : box23973_10_gram12.checkToFrom row23973Orientation.signs (fun _ => false) box23973_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box23973_10_gram12_run (by decide +kernel)

def box23973_10_gram10 : Tree 12 := .split 115 0xa07697a5a395b0839243a0439043956294a0a6907690a340a07697a5a3959243a04390439562b3426142b26194a0a69076906490976097a5a3959243a04390437692a0729562614294a0649097a5a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043a072956294a0a395a2439243a0439043956294a0a3959753954392439043a07295626152654294a06490b354a24392439043a072b571b241a24194a0a3754253a072753280325371827173217120 1 2 (92579712045147) box23973_10_gram11 box23973_10_gram12
private theorem box23973_10_gram10_checked : box23973_10_gram10.checkToFrom row23973Orientation.signs (fun _ => false) box23973_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box23973_10_gram10_run box23973_10_gram10_left_eq box23973_10_gram10_right_eq box23973_10_gram11_checked box23973_10_gram12_checked

private def box23973_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram9_right.bind (run row23973Orientation.signs 1 0xa072))).map Grid.toRows)
private def box23973_10_gram13_run0 : Option (Grid 12) := box23973_10_gram13_run0Rows.map Grid.ofRows
private theorem box23973_10_gram13_run0_eq : (box23973_10_gram9_right.bind (run row23973Orientation.signs 1 0xa072)) = box23973_10_gram13_run0 := by decide +kernel

private theorem box23973_10_gram13_run : box23973_10_gram9_right.bind (run row23973Orientation.signs 1 0xa072) = box23973_10_gram13_run0 :=
  box23973_10_gram13_run0_eq

private def box23973_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_10_gram13_run0 0 0 1 2 (92579712045147) false).map Grid.toRows)
private def box23973_10_gram13_left : Option (Grid 12) := box23973_10_gram13_leftRows.map Grid.ofRows
private theorem box23973_10_gram13_left_eq : splitChild? row23973Orientation.signs box23973_10_gram13_run0 0 0 1 2 (92579712045147) false = box23973_10_gram13_left := by decide +kernel

private def box23973_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_10_gram13_run0 0 0 1 2 (92579712045147) true).map Grid.toRows)
private def box23973_10_gram13_right : Option (Grid 12) := box23973_10_gram13_rightRows.map Grid.ofRows
private theorem box23973_10_gram13_right_eq : splitChild? row23973Orientation.signs box23973_10_gram13_run0 0 0 1 2 (92579712045147) true = box23973_10_gram13_right := by decide +kernel

private def box23973_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram13_left.bind (run row23973Orientation.signs 32 0x92b7b2a792b6b29697a5b283a2439243976295629462b342753276b1b76164b0b9a094a0ba907690b96073b8b2a7b296a07697a5a395ba74b154b083a2439243a0439043a6729562b3426142b042604276b18271b76194a0ba90a69076906490b9609760b940b29697a5a395a2439243a0439043769295626142b9a094a0649097a5a395ba74b08392439043a0729562b34294a09543a24392439043a0729562b571b271a241b04194a07420a375b354a2439243a372a072615260526542753274328032b781b57142514051b241a241732153214321502194a0732071203210))).map Grid.toRows)
private def box23973_10_gram14_run0 : Option (Grid 12) := box23973_10_gram14_run0Rows.map Grid.ofRows
private theorem box23973_10_gram14_run0_eq : (box23973_10_gram13_left.bind (run row23973Orientation.signs 32 0x92b7b2a792b6b29697a5b283a2439243976295629462b342753276b1b76164b0b9a094a0ba907690b96073b8b2a7b296a07697a5a395ba74b154b083a2439243a0439043a6729562b3426142b042604276b18271b76194a0ba90a69076906490b9609760b940b29697a5a395a2439243a0439043769295626142b9a094a0649097a5a395ba74b08392439043a0729562b34294a09543a24392439043a0729562b571b271a241b04194a07420a375b354a2439243a372a072615260526542753274328032b781b57142514051b241a241732153214321502194a0732071203210)) = box23973_10_gram14_run0 := by decide +kernel

private def box23973_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram14_run0.bind (run row23973Orientation.signs 32 0x92b7b2a792b6b29697a5b283a2439243976295629462b342753276b1b76164b0b9a094a0ba907690b96073b8b2a7b296a07697a5a395ba74b154b083a2439243a0439043a6729562b3426142b042604276b18271b76194a0ba90a69076906490b9609760b940b29697a5a395a2439243a0439043769295626142b9a094a0649097a5a395ba74b08392439043a0729562b34294a09543a24392439043a0729562))).map Grid.toRows)
private def box23973_10_gram14_run32 : Option (Grid 12) := box23973_10_gram14_run32Rows.map Grid.ofRows
private theorem box23973_10_gram14_run32_eq : (box23973_10_gram14_run0.bind (run row23973Orientation.signs 32 0x92b7b2a792b6b29697a5b283a2439243976295629462b342753276b1b76164b0b9a094a0ba907690b96073b8b2a7b296a07697a5a395ba74b154b083a2439243a0439043a6729562b3426142b042604276b18271b76194a0ba90a69076906490b9609760b940b29697a5a395a2439243a0439043769295626142b9a094a0649097a5a395ba74b08392439043a0729562b34294a09543a24392439043a0729562)) = box23973_10_gram14_run32 := by decide +kernel

private def box23973_10_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram14_run32.bind (run row23973Orientation.signs 32 0x92b7b2a792b6b29697a5b283a2439243976295629462b342753276b1b76164b0b9a094a0ba907690b96073b8b2a7b296a07697a5a395ba74b154b083a2439243a0439043a6729562b3426142b042604276b18271b76194a0ba90a69076906490))).map Grid.toRows)
private def box23973_10_gram14_run64 : Option (Grid 12) := box23973_10_gram14_run64Rows.map Grid.ofRows
private theorem box23973_10_gram14_run64_eq : (box23973_10_gram14_run32.bind (run row23973Orientation.signs 32 0x92b7b2a792b6b29697a5b283a2439243976295629462b342753276b1b76164b0b9a094a0ba907690b96073b8b2a7b296a07697a5a395ba74b154b083a2439243a0439043a6729562b3426142b042604276b18271b76194a0ba90a69076906490)) = box23973_10_gram14_run64 := by decide +kernel

private def box23973_10_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram14_run64.bind (run row23973Orientation.signs 16 0x92b7b2a792b6b29697a5b283a2439243976295629462b342753276b1b76164b0))).map Grid.toRows)
private def box23973_10_gram14_run96 : Option (Grid 12) := box23973_10_gram14_run96Rows.map Grid.ofRows
private theorem box23973_10_gram14_run96_eq : (box23973_10_gram14_run64.bind (run row23973Orientation.signs 16 0x92b7b2a792b6b29697a5b283a2439243976295629462b342753276b1b76164b0)) = box23973_10_gram14_run96 := by decide +kernel

private theorem box23973_10_gram14_run : box23973_10_gram13_left.bind (run row23973Orientation.signs 112 0x92b7b2a792b6b29697a5b283a2439243976295629462b342753276b1b76164b0b9a094a0ba907690b96073b8b2a7b296a07697a5a395ba74b154b083a2439243a0439043a6729562b3426142b042604276b18271b76194a0ba90a69076906490b9609760b940b29697a5a395a2439243a0439043769295626142b9a094a0649097a5a395ba74b08392439043a0729562b34294a09543a24392439043a0729562b571b271a241b04194a07420a375b354a2439243a372a072615260526542753274328032b781b57142514051b241a241732153214321502194a0732071203210) = box23973_10_gram14_run96 :=
  run_from_eq row23973Orientation.signs 32 80 0x92b7b2a792b6b29697a5b283a2439243976295629462b342753276b1b76164b0b9a094a0ba907690b96073b8b2a7b296a07697a5a395ba74b154b083a2439243a0439043a6729562b3426142b042604276b18271b76194a0ba90a69076906490b9609760b940b29697a5a395a2439243a0439043769295626142b9a094a0649097a5a395ba74b08392439043a0729562b34294a09543a24392439043a0729562b571b271a241b04194a07420a375b354a2439243a372a072615260526542753274328032b781b57142514051b241a241732153214321502194a0732071203210 box23973_10_gram14_run0_eq (run_from_eq row23973Orientation.signs 32 48 0x92b7b2a792b6b29697a5b283a2439243976295629462b342753276b1b76164b0b9a094a0ba907690b96073b8b2a7b296a07697a5a395ba74b154b083a2439243a0439043a6729562b3426142b042604276b18271b76194a0ba90a69076906490b9609760b940b29697a5a395a2439243a0439043769295626142b9a094a0649097a5a395ba74b08392439043a0729562b34294a09543a24392439043a0729562 box23973_10_gram14_run32_eq (run_from_eq row23973Orientation.signs 32 16 0x92b7b2a792b6b29697a5b283a2439243976295629462b342753276b1b76164b0b9a094a0ba907690b96073b8b2a7b296a07697a5a395ba74b154b083a2439243a0439043a6729562b3426142b042604276b18271b76194a0ba90a69076906490 box23973_10_gram14_run64_eq (box23973_10_gram14_run96_eq)))

def box23973_10_gram14 : Tree 12 := .close 112 0x92b7b2a792b6b29697a5b283a2439243976295629462b342753276b1b76164b0b9a094a0ba907690b96073b8b2a7b296a07697a5a395ba74b154b083a2439243a0439043a6729562b3426142b042604276b18271b76194a0ba90a69076906490b9609760b940b29697a5a395a2439243a0439043769295626142b9a094a0649097a5a395ba74b08392439043a0729562b34294a09543a24392439043a0729562b571b271a241b04194a07420a375b354a2439243a372a072615260526542753274328032b781b57142514051b241a241732153214321502194a0732071203210
private theorem box23973_10_gram14_checked : box23973_10_gram14.checkToFrom row23973Orientation.signs (fun _ => false) box23973_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box23973_10_gram14_run (by decide +kernel)

private def box23973_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram13_right.bind (run row23973Orientation.signs 32 0x9064649390439462635260526342405153214321502164b094a064a0a69032402130a0b7b7a5a095ba74b083954392439043956260526542b34275327432b781b571b27142514051b241b0417321532143218021502194a032402130742071203210a075b35492439043a07275328132b781b571827142514051a241732153214321502194a02130732071203210))).map Grid.toRows)
private def box23973_10_gram15_run0 : Option (Grid 12) := box23973_10_gram15_run0Rows.map Grid.ofRows
private theorem box23973_10_gram15_run0_eq : (box23973_10_gram13_right.bind (run row23973Orientation.signs 32 0x9064649390439462635260526342405153214321502164b094a064a0a69032402130a0b7b7a5a095ba74b083954392439043956260526542b34275327432b781b571b27142514051b241b0417321532143218021502194a032402130742071203210a075b35492439043a07275328132b781b571827142514051a241732153214321502194a02130732071203210)) = box23973_10_gram15_run0 := by decide +kernel

private def box23973_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram15_run0.bind (run row23973Orientation.signs 32 0x9064649390439462635260526342405153214321502164b094a064a0a69032402130a0b7b7a5a095ba74b083954392439043956260526542b34275327432b781b571b27142514051b241b0417321))).map Grid.toRows)
private def box23973_10_gram15_run32 : Option (Grid 12) := box23973_10_gram15_run32Rows.map Grid.ofRows
private theorem box23973_10_gram15_run32_eq : (box23973_10_gram15_run0.bind (run row23973Orientation.signs 32 0x9064649390439462635260526342405153214321502164b094a064a0a69032402130a0b7b7a5a095ba74b083954392439043956260526542b34275327432b781b571b27142514051b241b0417321)) = box23973_10_gram15_run32 := by decide +kernel

private def box23973_10_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram15_run32.bind (run row23973Orientation.signs 7 0x9064649390439462635260526342))).map Grid.toRows)
private def box23973_10_gram15_run64 : Option (Grid 12) := box23973_10_gram15_run64Rows.map Grid.ofRows
private theorem box23973_10_gram15_run64_eq : (box23973_10_gram15_run32.bind (run row23973Orientation.signs 7 0x9064649390439462635260526342)) = box23973_10_gram15_run64 := by decide +kernel

private theorem box23973_10_gram15_run : box23973_10_gram13_right.bind (run row23973Orientation.signs 71 0x9064649390439462635260526342405153214321502164b094a064a0a69032402130a0b7b7a5a095ba74b083954392439043956260526542b34275327432b781b571b27142514051b241b0417321532143218021502194a032402130742071203210a075b35492439043a07275328132b781b571827142514051a241732153214321502194a02130732071203210) = box23973_10_gram15_run64 :=
  run_from_eq row23973Orientation.signs 32 39 0x9064649390439462635260526342405153214321502164b094a064a0a69032402130a0b7b7a5a095ba74b083954392439043956260526542b34275327432b781b571b27142514051b241b0417321532143218021502194a032402130742071203210a075b35492439043a07275328132b781b571827142514051a241732153214321502194a02130732071203210 box23973_10_gram15_run0_eq (run_from_eq row23973Orientation.signs 32 7 0x9064649390439462635260526342405153214321502164b094a064a0a69032402130a0b7b7a5a095ba74b083954392439043956260526542b34275327432b781b571b27142514051b241b0417321 box23973_10_gram15_run32_eq (box23973_10_gram15_run64_eq))

def box23973_10_gram15 : Tree 12 := .close 71 0x9064649390439462635260526342405153214321502164b094a064a0a69032402130a0b7b7a5a095ba74b083954392439043956260526542b34275327432b781b571b27142514051b241b0417321532143218021502194a032402130742071203210a075b35492439043a07275328132b781b571827142514051a241732153214321502194a02130732071203210
private theorem box23973_10_gram15_checked : box23973_10_gram15.checkToFrom row23973Orientation.signs (fun _ => false) box23973_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box23973_10_gram15_run (by decide +kernel)

def box23973_10_gram13 : Tree 12 := .split 1 0xa072 1 2 (92579712045147) box23973_10_gram14 box23973_10_gram15
private theorem box23973_10_gram13_checked : box23973_10_gram13.checkToFrom row23973Orientation.signs (fun _ => false) box23973_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box23973_10_gram13_run box23973_10_gram13_left_eq box23973_10_gram13_right_eq box23973_10_gram14_checked box23973_10_gram15_checked

def box23973_10_gram9 : Tree 12 := .split 15 0xa243a3729462a241a375a175a1b4ba747532b78173214321213074207120 0 7 (170247050494668) box23973_10_gram10 box23973_10_gram13
private theorem box23973_10_gram9_checked : box23973_10_gram9.checkToFrom row23973Orientation.signs (fun _ => false) box23973_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box23973_10_gram9_run box23973_10_gram9_left_eq box23973_10_gram9_right_eq box23973_10_gram10_checked box23973_10_gram13_checked

private def box23973_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram8_right.bind (run row23973Orientation.signs 2 0xb7817120))).map Grid.toRows)
private def box23973_10_gram16_run0 : Option (Grid 12) := box23973_10_gram16_run0Rows.map Grid.ofRows
private theorem box23973_10_gram16_run0_eq : (box23973_10_gram8_right.bind (run row23973Orientation.signs 2 0xb7817120)) = box23973_10_gram16_run0 := by decide +kernel

private theorem box23973_10_gram16_run : box23973_10_gram8_right.bind (run row23973Orientation.signs 2 0xb7817120) = box23973_10_gram16_run0 :=
  box23973_10_gram16_run0_eq

private def box23973_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_10_gram16_run0 0 0 0 7 (195316802241405) false).map Grid.toRows)
private def box23973_10_gram16_left : Option (Grid 12) := box23973_10_gram16_leftRows.map Grid.ofRows
private theorem box23973_10_gram16_left_eq : splitChild? row23973Orientation.signs box23973_10_gram16_run0 0 0 0 7 (195316802241405) false = box23973_10_gram16_left := by decide +kernel

private def box23973_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_10_gram16_run0 0 0 0 7 (195316802241405) true).map Grid.toRows)
private def box23973_10_gram16_right : Option (Grid 12) := box23973_10_gram16_rightRows.map Grid.ofRows
private theorem box23973_10_gram16_right_eq : splitChild? row23973Orientation.signs box23973_10_gram16_run0 0 0 0 7 (195316802241405) true = box23973_10_gram16_right := by decide +kernel

private def box23973_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram16_left.bind (run row23973Orientation.signs 2 0xa2437320))).map Grid.toRows)
private def box23973_10_gram17_run0 : Option (Grid 12) := box23973_10_gram17_run0Rows.map Grid.ofRows
private theorem box23973_10_gram17_run0_eq : (box23973_10_gram16_left.bind (run row23973Orientation.signs 2 0xa2437320)) = box23973_10_gram17_run0 := by decide +kernel

private theorem box23973_10_gram17_run : box23973_10_gram16_left.bind (run row23973Orientation.signs 2 0xa2437320) = box23973_10_gram17_run0 :=
  box23973_10_gram17_run0_eq

private def box23973_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_10_gram17_run0 0 0 1 2 (92579712045147) false).map Grid.toRows)
private def box23973_10_gram17_left : Option (Grid 12) := box23973_10_gram17_leftRows.map Grid.ofRows
private theorem box23973_10_gram17_left_eq : splitChild? row23973Orientation.signs box23973_10_gram17_run0 0 0 1 2 (92579712045147) false = box23973_10_gram17_left := by decide +kernel

private def box23973_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_10_gram17_run0 0 0 1 2 (92579712045147) true).map Grid.toRows)
private def box23973_10_gram17_right : Option (Grid 12) := box23973_10_gram17_rightRows.map Grid.ofRows
private theorem box23973_10_gram17_right_eq : splitChild? row23973Orientation.signs box23973_10_gram17_run0 0 0 1 2 (92579712045147) true = box23973_10_gram17_right := by decide +kernel

private def box23973_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram17_left.bind (run row23973Orientation.signs 24 0xb1428132b7818271b28381328271b241a241b041a1b7ba74b35474328132b57182714251405173214321502171203210))).map Grid.toRows)
private def box23973_10_gram18_run0 : Option (Grid 12) := box23973_10_gram18_run0Rows.map Grid.ofRows
private theorem box23973_10_gram18_run0_eq : (box23973_10_gram17_left.bind (run row23973Orientation.signs 24 0xb1428132b7818271b28381328271b241a241b041a1b7ba74b35474328132b57182714251405173214321502171203210)) = box23973_10_gram18_run0 := by decide +kernel

private theorem box23973_10_gram18_run : box23973_10_gram17_left.bind (run row23973Orientation.signs 24 0xb1428132b7818271b28381328271b241a241b041a1b7ba74b35474328132b57182714251405173214321502171203210) = box23973_10_gram18_run0 :=
  box23973_10_gram18_run0_eq

private def box23973_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_10_gram18_run0 0 0 0 7 (189049364304721) false).map Grid.toRows)
private def box23973_10_gram18_left : Option (Grid 12) := box23973_10_gram18_leftRows.map Grid.ofRows
private theorem box23973_10_gram18_left_eq : splitChild? row23973Orientation.signs box23973_10_gram18_run0 0 0 0 7 (189049364304721) false = box23973_10_gram18_left := by decide +kernel

private def box23973_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_10_gram18_run0 0 0 0 7 (189049364304721) true).map Grid.toRows)
private def box23973_10_gram18_right : Option (Grid 12) := box23973_10_gram18_rightRows.map Grid.ofRows
private theorem box23973_10_gram18_right_eq : splitChild? row23973Orientation.signs box23973_10_gram18_run0 0 0 0 7 (189049364304721) true = box23973_10_gram18_right := by decide +kernel

private def box23973_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram18_left.bind (run row23973Orientation.signs 32 0xb962b942b27194a0a0b792b6b296ba74b28392439043b342b142b042b781b2718271b721b9a094a0ba90b960a0b7b296ba7492439043a072b04260428132b781b271827164b0b9a094a0a0b7ba74a243a072b142b0428132b781b271827174207120))).map Grid.toRows)
private def box23973_10_gram19_run0 : Option (Grid 12) := box23973_10_gram19_run0Rows.map Grid.ofRows
private theorem box23973_10_gram19_run0_eq : (box23973_10_gram18_left.bind (run row23973Orientation.signs 32 0xb962b942b27194a0a0b792b6b296ba74b28392439043b342b142b042b781b2718271b721b9a094a0ba90b960a0b7b296ba7492439043a072b04260428132b781b271827164b0b9a094a0a0b7ba74a243a072b142b0428132b781b271827174207120)) = box23973_10_gram19_run0 := by decide +kernel

private def box23973_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram19_run0.bind (run row23973Orientation.signs 17 0xb962b942b27194a0a0b792b6b296ba74b28392439043b342b142b042b781b2718271))).map Grid.toRows)
private def box23973_10_gram19_run32 : Option (Grid 12) := box23973_10_gram19_run32Rows.map Grid.ofRows
private theorem box23973_10_gram19_run32_eq : (box23973_10_gram19_run0.bind (run row23973Orientation.signs 17 0xb962b942b27194a0a0b792b6b296ba74b28392439043b342b142b042b781b2718271)) = box23973_10_gram19_run32 := by decide +kernel

private theorem box23973_10_gram19_run : box23973_10_gram18_left.bind (run row23973Orientation.signs 49 0xb962b942b27194a0a0b792b6b296ba74b28392439043b342b142b042b781b2718271b721b9a094a0ba90b960a0b7b296ba7492439043a072b04260428132b781b271827164b0b9a094a0a0b7ba74a243a072b142b0428132b781b271827174207120) = box23973_10_gram19_run32 :=
  run_from_eq row23973Orientation.signs 32 17 0xb962b942b27194a0a0b792b6b296ba74b28392439043b342b142b042b781b2718271b721b9a094a0ba90b960a0b7b296ba7492439043a072b04260428132b781b271827164b0b9a094a0a0b7ba74a243a072b142b0428132b781b271827174207120 box23973_10_gram19_run0_eq (box23973_10_gram19_run32_eq)

def box23973_10_gram19 : Tree 12 := .close 49 0xb962b942b27194a0a0b792b6b296ba74b28392439043b342b142b042b781b2718271b721b9a094a0ba90b960a0b7b296ba7492439043a072b04260428132b781b271827164b0b9a094a0a0b7ba74a243a072b142b0428132b781b271827174207120
private theorem box23973_10_gram19_checked : box23973_10_gram19.checkToFrom row23973Orientation.signs (fun _ => false) box23973_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box23973_10_gram19_run (by decide +kernel)

private def box23973_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram18_right.bind (run row23973Orientation.signs 32 0x92646493924394b264b2b9626342b27194a0a0b792b6b296ba74b28392439043b7818271b72164b0b9a094a0a0b7ba74b283a072b142b04274328132b781b2718271b721742073207120))).map Grid.toRows)
private def box23973_10_gram20_run0 : Option (Grid 12) := box23973_10_gram20_run0Rows.map Grid.ofRows
private theorem box23973_10_gram20_run0_eq : (box23973_10_gram18_right.bind (run row23973Orientation.signs 32 0x92646493924394b264b2b9626342b27194a0a0b792b6b296ba74b28392439043b7818271b72164b0b9a094a0a0b7ba74b283a072b142b04274328132b781b2718271b721742073207120)) = box23973_10_gram20_run0 := by decide +kernel

private def box23973_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram20_run0.bind (run row23973Orientation.signs 5 0x92646493924394b264b2))).map Grid.toRows)
private def box23973_10_gram20_run32 : Option (Grid 12) := box23973_10_gram20_run32Rows.map Grid.ofRows
private theorem box23973_10_gram20_run32_eq : (box23973_10_gram20_run0.bind (run row23973Orientation.signs 5 0x92646493924394b264b2)) = box23973_10_gram20_run32 := by decide +kernel

private theorem box23973_10_gram20_run : box23973_10_gram18_right.bind (run row23973Orientation.signs 37 0x92646493924394b264b2b9626342b27194a0a0b792b6b296ba74b28392439043b7818271b72164b0b9a094a0a0b7ba74b283a072b142b04274328132b781b2718271b721742073207120) = box23973_10_gram20_run32 :=
  run_from_eq row23973Orientation.signs 32 5 0x92646493924394b264b2b9626342b27194a0a0b792b6b296ba74b28392439043b7818271b72164b0b9a094a0a0b7ba74b283a072b142b04274328132b781b2718271b721742073207120 box23973_10_gram20_run0_eq (box23973_10_gram20_run32_eq)

def box23973_10_gram20 : Tree 12 := .close 37 0x92646493924394b264b2b9626342b27194a0a0b792b6b296ba74b28392439043b7818271b72164b0b9a094a0a0b7ba74b283a072b142b04274328132b781b2718271b721742073207120
private theorem box23973_10_gram20_checked : box23973_10_gram20.checkToFrom row23973Orientation.signs (fun _ => false) box23973_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box23973_10_gram20_run (by decide +kernel)

def box23973_10_gram18 : Tree 12 := .split 24 0xb1428132b7818271b28381328271b241a241b041a1b7ba74b35474328132b57182714251405173214321502171203210 0 7 (189049364304721) box23973_10_gram19 box23973_10_gram20
private theorem box23973_10_gram18_checked : box23973_10_gram18.checkToFrom row23973Orientation.signs (fun _ => false) box23973_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box23973_10_gram18_run box23973_10_gram18_left_eq box23973_10_gram18_right_eq box23973_10_gram19_checked box23973_10_gram20_checked

private def box23973_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram17_right.bind (run row23973Orientation.signs 32 0x82b4b26464936342843282714251432164b094a064a0a690324021307120a0b7ba74b0839043a07260526542b342b732b781b27142514051b241a241b04143218021502194a032402130742071203210a1b7a0b7ba74b354b054a072b342b142b0427432b781b571b271827142514051b2417321532143215021213071203210))).map Grid.toRows)
private def box23973_10_gram21_run0 : Option (Grid 12) := box23973_10_gram21_run0Rows.map Grid.ofRows
private theorem box23973_10_gram21_run0_eq : (box23973_10_gram17_right.bind (run row23973Orientation.signs 32 0x82b4b26464936342843282714251432164b094a064a0a690324021307120a0b7ba74b0839043a07260526542b342b732b781b27142514051b241a241b04143218021502194a032402130742071203210a1b7a0b7ba74b354b054a072b342b142b0427432b781b571b271827142514051b2417321532143215021213071203210)) = box23973_10_gram21_run0 := by decide +kernel

private def box23973_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram21_run0.bind (run row23973Orientation.signs 32 0x82b4b26464936342843282714251432164b094a064a0a690324021307120a0b7ba74b0839043a07260526542b342b732b781b27142514051b241a241b0414321))).map Grid.toRows)
private def box23973_10_gram21_run32 : Option (Grid 12) := box23973_10_gram21_run32Rows.map Grid.ofRows
private theorem box23973_10_gram21_run32_eq : (box23973_10_gram21_run0.bind (run row23973Orientation.signs 32 0x82b4b26464936342843282714251432164b094a064a0a690324021307120a0b7ba74b0839043a07260526542b342b732b781b27142514051b241a241b0414321)) = box23973_10_gram21_run32 := by decide +kernel

private theorem box23973_10_gram21_run : box23973_10_gram17_right.bind (run row23973Orientation.signs 64 0x82b4b26464936342843282714251432164b094a064a0a690324021307120a0b7ba74b0839043a07260526542b342b732b781b27142514051b241a241b04143218021502194a032402130742071203210a1b7a0b7ba74b354b054a072b342b142b0427432b781b571b271827142514051b2417321532143215021213071203210) = box23973_10_gram21_run32 :=
  run_from_eq row23973Orientation.signs 32 32 0x82b4b26464936342843282714251432164b094a064a0a690324021307120a0b7ba74b0839043a07260526542b342b732b781b27142514051b241a241b04143218021502194a032402130742071203210a1b7a0b7ba74b354b054a072b342b142b0427432b781b571b271827142514051b2417321532143215021213071203210 box23973_10_gram21_run0_eq (box23973_10_gram21_run32_eq)

def box23973_10_gram21 : Tree 12 := .close 64 0x82b4b26464936342843282714251432164b094a064a0a690324021307120a0b7ba74b0839043a07260526542b342b732b781b27142514051b241a241b04143218021502194a032402130742071203210a1b7a0b7ba74b354b054a072b342b142b0427432b781b571b271827142514051b2417321532143215021213071203210
private theorem box23973_10_gram21_checked : box23973_10_gram21.checkToFrom row23973Orientation.signs (fun _ => false) box23973_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box23973_10_gram21_run (by decide +kernel)

def box23973_10_gram17 : Tree 12 := .split 2 0xa2437320 1 2 (92579712045147) box23973_10_gram18 box23973_10_gram21
private theorem box23973_10_gram17_checked : box23973_10_gram17.checkToFrom row23973Orientation.signs (fun _ => false) box23973_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box23973_10_gram17_run box23973_10_gram17_left_eq box23973_10_gram17_right_eq box23973_10_gram18_checked box23973_10_gram21_checked

private def box23973_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram16_right.bind (run row23973Orientation.signs 3 0xb78173207120))).map Grid.toRows)
private def box23973_10_gram22_run0 : Option (Grid 12) := box23973_10_gram22_run0Rows.map Grid.ofRows
private theorem box23973_10_gram22_run0_eq : (box23973_10_gram16_right.bind (run row23973Orientation.signs 3 0xb78173207120)) = box23973_10_gram22_run0 := by decide +kernel

private theorem box23973_10_gram22_run : box23973_10_gram16_right.bind (run row23973Orientation.signs 3 0xb78173207120) = box23973_10_gram22_run0 :=
  box23973_10_gram22_run0_eq

private def box23973_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_10_gram22_run0 0 0 1 2 (92579712045147) false).map Grid.toRows)
private def box23973_10_gram22_left : Option (Grid 12) := box23973_10_gram22_leftRows.map Grid.ofRows
private theorem box23973_10_gram22_left_eq : splitChild? row23973Orientation.signs box23973_10_gram22_run0 0 0 1 2 (92579712045147) false = box23973_10_gram22_left := by decide +kernel

private def box23973_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_10_gram22_run0 0 0 1 2 (92579712045147) true).map Grid.toRows)
private def box23973_10_gram22_right : Option (Grid 12) := box23973_10_gram22_rightRows.map Grid.ofRows
private theorem box23973_10_gram22_right_eq : splitChild? row23973Orientation.signs box23973_10_gram22_run0 0 0 1 2 (92579712045147) true = box23973_10_gram22_right := by decide +kernel

private def box23973_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram22_left.bind (run row23973Orientation.signs 32 0x90646493904364b2946263426042b27164b094a064a0a0b792b6b296ba75b7a492439043b142b04260427532b781b27164b0b9a094a0ba90a690b960a0b77385ba7585b4ba74b142b042604284328132b7818271b72164b0b283b0838253b342b142604281328032b2818271b241b041532164b03240742085b4b354b154b04284328132b571b271827142514051b2414321502171203210))).map Grid.toRows)
private def box23973_10_gram23_run0 : Option (Grid 12) := box23973_10_gram23_run0Rows.map Grid.ofRows
private theorem box23973_10_gram23_run0_eq : (box23973_10_gram22_left.bind (run row23973Orientation.signs 32 0x90646493904364b2946263426042b27164b094a064a0a0b792b6b296ba75b7a492439043b142b04260427532b781b27164b0b9a094a0ba90a690b960a0b77385ba7585b4ba74b142b042604284328132b7818271b72164b0b283b0838253b342b142604281328032b2818271b241b041532164b03240742085b4b354b154b04284328132b571b271827142514051b2414321502171203210)) = box23973_10_gram23_run0 := by decide +kernel

private def box23973_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram23_run0.bind (run row23973Orientation.signs 32 0x90646493904364b2946263426042b27164b094a064a0a0b792b6b296ba75b7a492439043b142b04260427532b781b27164b0b9a094a0ba90a690b960a0b77385ba7585b4ba74b142b042604284328132b7818271b72164b0))).map Grid.toRows)
private def box23973_10_gram23_run32 : Option (Grid 12) := box23973_10_gram23_run32Rows.map Grid.ofRows
private theorem box23973_10_gram23_run32_eq : (box23973_10_gram23_run0.bind (run row23973Orientation.signs 32 0x90646493904364b2946263426042b27164b094a064a0a0b792b6b296ba75b7a492439043b142b04260427532b781b27164b0b9a094a0ba90a690b960a0b77385ba7585b4ba74b142b042604284328132b7818271b72164b0)) = box23973_10_gram23_run32 := by decide +kernel

private def box23973_10_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram23_run32.bind (run row23973Orientation.signs 12 0x90646493904364b2946263426042b27164b094a064a0a0b7))).map Grid.toRows)
private def box23973_10_gram23_run64 : Option (Grid 12) := box23973_10_gram23_run64Rows.map Grid.ofRows
private theorem box23973_10_gram23_run64_eq : (box23973_10_gram23_run32.bind (run row23973Orientation.signs 12 0x90646493904364b2946263426042b27164b094a064a0a0b7)) = box23973_10_gram23_run64 := by decide +kernel

private theorem box23973_10_gram23_run : box23973_10_gram22_left.bind (run row23973Orientation.signs 76 0x90646493904364b2946263426042b27164b094a064a0a0b792b6b296ba75b7a492439043b142b04260427532b781b27164b0b9a094a0ba90a690b960a0b77385ba7585b4ba74b142b042604284328132b7818271b72164b0b283b0838253b342b142604281328032b2818271b241b041532164b03240742085b4b354b154b04284328132b571b271827142514051b2414321502171203210) = box23973_10_gram23_run64 :=
  run_from_eq row23973Orientation.signs 32 44 0x90646493904364b2946263426042b27164b094a064a0a0b792b6b296ba75b7a492439043b142b04260427532b781b27164b0b9a094a0ba90a690b960a0b77385ba7585b4ba74b142b042604284328132b7818271b72164b0b283b0838253b342b142604281328032b2818271b241b041532164b03240742085b4b354b154b04284328132b571b271827142514051b2414321502171203210 box23973_10_gram23_run0_eq (run_from_eq row23973Orientation.signs 32 12 0x90646493904364b2946263426042b27164b094a064a0a0b792b6b296ba75b7a492439043b142b04260427532b781b27164b0b9a094a0ba90a690b960a0b77385ba7585b4ba74b142b042604284328132b7818271b72164b0 box23973_10_gram23_run32_eq (box23973_10_gram23_run64_eq))

def box23973_10_gram23 : Tree 12 := .close 76 0x90646493904364b2946263426042b27164b094a064a0a0b792b6b296ba75b7a492439043b142b04260427532b781b27164b0b9a094a0ba90a690b960a0b77385ba7585b4ba74b142b042604284328132b7818271b72164b0b283b0838253b342b142604281328032b2818271b241b041532164b03240742085b4b354b154b04284328132b571b271827142514051b2414321502171203210
private theorem box23973_10_gram23_checked : box23973_10_gram23.checkToFrom row23973Orientation.signs (fun _ => false) box23973_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box23973_10_gram23_run (by decide +kernel)

private def box23973_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram22_right.bind (run row23973Orientation.signs 32 0x90646493904394626342604240514321502164b094a02130a0b7ba74b08392439043b3426042b7327432803282b1b781b271827142514051b241b0414321502164b094a032402130742071203210a0b7738585b4ba74b354b05460526542b342b142b0427532843274328132b781b571b271827142514051b2417321532143215021213071203210))).map Grid.toRows)
private def box23973_10_gram24_run0 : Option (Grid 12) := box23973_10_gram24_run0Rows.map Grid.ofRows
private theorem box23973_10_gram24_run0_eq : (box23973_10_gram22_right.bind (run row23973Orientation.signs 32 0x90646493904394626342604240514321502164b094a02130a0b7ba74b08392439043b3426042b7327432803282b1b781b271827142514051b241b0414321502164b094a032402130742071203210a0b7738585b4ba74b354b05460526542b342b142b0427532843274328132b781b571b271827142514051b2417321532143215021213071203210)) = box23973_10_gram24_run0 := by decide +kernel

private def box23973_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram24_run0.bind (run row23973Orientation.signs 32 0x90646493904394626342604240514321502164b094a02130a0b7ba74b08392439043b3426042b7327432803282b1b781b271827142514051b241b0414321502164b094a032402130))).map Grid.toRows)
private def box23973_10_gram24_run32 : Option (Grid 12) := box23973_10_gram24_run32Rows.map Grid.ofRows
private theorem box23973_10_gram24_run32_eq : (box23973_10_gram24_run0.bind (run row23973Orientation.signs 32 0x90646493904394626342604240514321502164b094a02130a0b7ba74b08392439043b3426042b7327432803282b1b781b271827142514051b241b0414321502164b094a032402130)) = box23973_10_gram24_run32 := by decide +kernel

private def box23973_10_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram24_run32.bind (run row23973Orientation.signs 4 0x9064649390439462))).map Grid.toRows)
private def box23973_10_gram24_run64 : Option (Grid 12) := box23973_10_gram24_run64Rows.map Grid.ofRows
private theorem box23973_10_gram24_run64_eq : (box23973_10_gram24_run32.bind (run row23973Orientation.signs 4 0x9064649390439462)) = box23973_10_gram24_run64 := by decide +kernel

private theorem box23973_10_gram24_run : box23973_10_gram22_right.bind (run row23973Orientation.signs 68 0x90646493904394626342604240514321502164b094a02130a0b7ba74b08392439043b3426042b7327432803282b1b781b271827142514051b241b0414321502164b094a032402130742071203210a0b7738585b4ba74b354b05460526542b342b142b0427532843274328132b781b571b271827142514051b2417321532143215021213071203210) = box23973_10_gram24_run64 :=
  run_from_eq row23973Orientation.signs 32 36 0x90646493904394626342604240514321502164b094a02130a0b7ba74b08392439043b3426042b7327432803282b1b781b271827142514051b241b0414321502164b094a032402130742071203210a0b7738585b4ba74b354b05460526542b342b142b0427532843274328132b781b571b271827142514051b2417321532143215021213071203210 box23973_10_gram24_run0_eq (run_from_eq row23973Orientation.signs 32 4 0x90646493904394626342604240514321502164b094a02130a0b7ba74b08392439043b3426042b7327432803282b1b781b271827142514051b241b0414321502164b094a032402130 box23973_10_gram24_run32_eq (box23973_10_gram24_run64_eq))

def box23973_10_gram24 : Tree 12 := .close 68 0x90646493904394626342604240514321502164b094a02130a0b7ba74b08392439043b3426042b7327432803282b1b781b271827142514051b241b0414321502164b094a032402130742071203210a0b7738585b4ba74b354b05460526542b342b142b0427532843274328132b781b571b271827142514051b2417321532143215021213071203210
private theorem box23973_10_gram24_checked : box23973_10_gram24.checkToFrom row23973Orientation.signs (fun _ => false) box23973_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box23973_10_gram24_run (by decide +kernel)

def box23973_10_gram22 : Tree 12 := .split 3 0xb78173207120 1 2 (92579712045147) box23973_10_gram23 box23973_10_gram24
private theorem box23973_10_gram22_checked : box23973_10_gram22.checkToFrom row23973Orientation.signs (fun _ => false) box23973_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box23973_10_gram22_run box23973_10_gram22_left_eq box23973_10_gram22_right_eq box23973_10_gram23_checked box23973_10_gram24_checked

def box23973_10_gram16 : Tree 12 := .split 2 0xb7817120 0 7 (195316802241405) box23973_10_gram17 box23973_10_gram22
private theorem box23973_10_gram16_checked : box23973_10_gram16.checkToFrom row23973Orientation.signs (fun _ => false) box23973_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box23973_10_gram16_run box23973_10_gram16_left_eq box23973_10_gram16_right_eq box23973_10_gram17_checked box23973_10_gram22_checked

def box23973_10_gram8 : Tree 12 := .split 17 0x74323240425340515321432150212130324040514321502121303240405143215021 0 7 (182781926368037) box23973_10_gram9 box23973_10_gram16
theorem box23973_10_gram8_checked : box23973_10_gram8.checkToFrom row23973Orientation.signs (fun _ => false) box23973_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box23973_10_gram8_run box23973_10_gram8_left_eq box23973_10_gram8_right_eq box23973_10_gram9_checked box23973_10_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
