module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram1774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1760_right.bind (run row27686Orientation.signs 9 0x9230507384314031327043a7a37143717031))).map Grid.toRows)
private def box27686_29_gram1774_run0 : Option (Grid 12) := box27686_29_gram1774_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1774_run0_eq : (box27686_29_gram1760_right.bind (run row27686Orientation.signs 9 0x9230507384314031327043a7a37143717031)) = box27686_29_gram1774_run0 := by decide +kernel

private theorem box27686_29_gram1774_run : box27686_29_gram1760_right.bind (run row27686Orientation.signs 9 0x9230507384314031327043a7a37143717031) = box27686_29_gram1774_run0 :=
  box27686_29_gram1774_run0_eq

private def box27686_29_gram1774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1774_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram1774_left : Option (Grid 12) := box27686_29_gram1774_leftRows.map Grid.ofRows
private theorem box27686_29_gram1774_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1774_run0 0 0 1 10 (108078129635756) false = box27686_29_gram1774_left := by decide +kernel

private def box27686_29_gram1774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1774_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram1774_right : Option (Grid 12) := box27686_29_gram1774_rightRows.map Grid.ofRows
private theorem box27686_29_gram1774_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1774_run0 0 0 1 10 (108078129635756) true = box27686_29_gram1774_right := by decide +kernel

private def box27686_29_gram1775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1774_left.bind (run row27686Orientation.signs 31 0x9174978387a181939174978387a181939174978387a181939174978387a181939174978391739840978384a084909830807387a187a3a073a471a371a051))).map Grid.toRows)
private def box27686_29_gram1775_run0 : Option (Grid 12) := box27686_29_gram1775_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1775_run0_eq : (box27686_29_gram1774_left.bind (run row27686Orientation.signs 31 0x9174978387a181939174978387a181939174978387a181939174978387a181939174978391739840978384a084909830807387a187a3a073a471a371a051)) = box27686_29_gram1775_run0 := by decide +kernel

private theorem box27686_29_gram1775_run : box27686_29_gram1774_left.bind (run row27686Orientation.signs 31 0x9174978387a181939174978387a181939174978387a181939174978387a181939174978391739840978384a084909830807387a187a3a073a471a371a051) = box27686_29_gram1775_run0 :=
  box27686_29_gram1775_run0_eq

private def box27686_29_gram1775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1775_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram1775_left : Option (Grid 12) := box27686_29_gram1775_leftRows.map Grid.ofRows
private theorem box27686_29_gram1775_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1775_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram1775_left := by decide +kernel

private def box27686_29_gram1775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1775_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram1775_right : Option (Grid 12) := box27686_29_gram1775_rightRows.map Grid.ofRows
private theorem box27686_29_gram1775_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1775_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram1775_right := by decide +kernel

private def box27686_29_gram1776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1775_left.bind (run row27686Orientation.signs 9 0x87a1873181939840917497839173807387a1))).map Grid.toRows)
private def box27686_29_gram1776_run0 : Option (Grid 12) := box27686_29_gram1776_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1776_run0_eq : (box27686_29_gram1775_left.bind (run row27686Orientation.signs 9 0x87a1873181939840917497839173807387a1)) = box27686_29_gram1776_run0 := by decide +kernel

private theorem box27686_29_gram1776_run : box27686_29_gram1775_left.bind (run row27686Orientation.signs 9 0x87a1873181939840917497839173807387a1) = box27686_29_gram1776_run0 :=
  box27686_29_gram1776_run0_eq

def box27686_29_gram1776 : Tree 12 := .close 9 0x87a1873181939840917497839173807387a1
private theorem box27686_29_gram1776_checked : box27686_29_gram1776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1775_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1776_run (by decide +kernel)

private def box27686_29_gram1777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1775_right.bind (run row27686Orientation.signs 32 0x7251752152b6b265b28182718731b198b597b297b19791748193978382739173817387a1b781957195419731873192a0a9809840b198b19791748193978391738173807387a1b781a0814081847197318731903184909840b198b1849174819397838173807387a140818471903184909840b19791748193978391738173807387a1b781847197319031b1849174b7939783b183817387a184718731b3988193527391735341984091749783a2732173807387a184a154714031327084938193914375a1a47143717031))).map Grid.toRows)
private def box27686_29_gram1777_run0 : Option (Grid 12) := box27686_29_gram1777_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1777_run0_eq : (box27686_29_gram1775_right.bind (run row27686Orientation.signs 32 0x7251752152b6b265b28182718731b198b597b297b19791748193978382739173817387a1b781957195419731873192a0a9809840b198b19791748193978391738173807387a1b781a0814081847197318731903184909840b198b1849174819397838173807387a140818471903184909840b19791748193978391738173807387a1b781847197319031b1849174b7939783b183817387a184718731b3988193527391735341984091749783a2732173807387a184a154714031327084938193914375a1a47143717031)) = box27686_29_gram1777_run0 := by decide +kernel

private def box27686_29_gram1777_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1777_run0.bind (run row27686Orientation.signs 32 0x7251752152b6b265b28182718731b198b597b297b19791748193978382739173817387a1b781957195419731873192a0a9809840b198b19791748193978391738173807387a1b781a0814081847197318731903184909840b198b1849174819397838173807387a140818471903184909840b19791748193978391738173807387a1b781847197319031))).map Grid.toRows)
private def box27686_29_gram1777_run32 : Option (Grid 12) := box27686_29_gram1777_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1777_run32_eq : (box27686_29_gram1777_run0.bind (run row27686Orientation.signs 32 0x7251752152b6b265b28182718731b198b597b297b19791748193978382739173817387a1b781957195419731873192a0a9809840b198b19791748193978391738173807387a1b781a0814081847197318731903184909840b198b1849174819397838173807387a140818471903184909840b19791748193978391738173807387a1b781847197319031)) = box27686_29_gram1777_run32 := by decide +kernel

private def box27686_29_gram1777_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1777_run32.bind (run row27686Orientation.signs 32 0x7251752152b6b265b28182718731b198b597b297b19791748193978382739173817387a1b781957195419731873192a0a9809840b198b19791748193978391738173807387a1b781a081))).map Grid.toRows)
private def box27686_29_gram1777_run64 : Option (Grid 12) := box27686_29_gram1777_run64Rows.map Grid.ofRows
private theorem box27686_29_gram1777_run64_eq : (box27686_29_gram1777_run32.bind (run row27686Orientation.signs 32 0x7251752152b6b265b28182718731b198b597b297b19791748193978382739173817387a1b781957195419731873192a0a9809840b198b19791748193978391738173807387a1b781a081)) = box27686_29_gram1777_run64 := by decide +kernel

private def box27686_29_gram1777_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1777_run64.bind (run row27686Orientation.signs 5 0x7251752152b6b265b281))).map Grid.toRows)
private def box27686_29_gram1777_run96 : Option (Grid 12) := box27686_29_gram1777_run96Rows.map Grid.ofRows
private theorem box27686_29_gram1777_run96_eq : (box27686_29_gram1777_run64.bind (run row27686Orientation.signs 5 0x7251752152b6b265b281)) = box27686_29_gram1777_run96 := by decide +kernel

private theorem box27686_29_gram1777_run : box27686_29_gram1775_right.bind (run row27686Orientation.signs 101 0x7251752152b6b265b28182718731b198b597b297b19791748193978382739173817387a1b781957195419731873192a0a9809840b198b19791748193978391738173807387a1b781a0814081847197318731903184909840b198b1849174819397838173807387a140818471903184909840b19791748193978391738173807387a1b781847197319031b1849174b7939783b183817387a184718731b3988193527391735341984091749783a2732173807387a184a154714031327084938193914375a1a47143717031) = box27686_29_gram1777_run96 :=
  run_from_eq row27686Orientation.signs 32 69 0x7251752152b6b265b28182718731b198b597b297b19791748193978382739173817387a1b781957195419731873192a0a9809840b198b19791748193978391738173807387a1b781a0814081847197318731903184909840b198b1849174819397838173807387a140818471903184909840b19791748193978391738173807387a1b781847197319031b1849174b7939783b183817387a184718731b3988193527391735341984091749783a2732173807387a184a154714031327084938193914375a1a47143717031 box27686_29_gram1777_run0_eq (run_from_eq row27686Orientation.signs 32 37 0x7251752152b6b265b28182718731b198b597b297b19791748193978382739173817387a1b781957195419731873192a0a9809840b198b19791748193978391738173807387a1b781a0814081847197318731903184909840b198b1849174819397838173807387a140818471903184909840b19791748193978391738173807387a1b781847197319031 box27686_29_gram1777_run32_eq (run_from_eq row27686Orientation.signs 32 5 0x7251752152b6b265b28182718731b198b597b297b19791748193978382739173817387a1b781957195419731873192a0a9809840b198b19791748193978391738173807387a1b781a081 box27686_29_gram1777_run64_eq (box27686_29_gram1777_run96_eq)))

def box27686_29_gram1777 : Tree 12 := .close 101 0x7251752152b6b265b28182718731b198b597b297b19791748193978382739173817387a1b781957195419731873192a0a9809840b198b19791748193978391738173807387a1b781a0814081847197318731903184909840b198b1849174819397838173807387a140818471903184909840b19791748193978391738173807387a1b781847197319031b1849174b7939783b183817387a184718731b3988193527391735341984091749783a2732173807387a184a154714031327084938193914375a1a47143717031
private theorem box27686_29_gram1777_checked : box27686_29_gram1777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1775_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1777_run (by decide +kernel)

def box27686_29_gram1775 : Tree 12 := .split 31 0x9174978387a181939174978387a181939174978387a181939174978387a181939174978391739840978384a084909830807387a187a3a073a471a371a051 1 7 (-62419363790849) box27686_29_gram1776 box27686_29_gram1777
private theorem box27686_29_gram1775_checked : box27686_29_gram1775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1774_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1775_run box27686_29_gram1775_left_eq box27686_29_gram1775_right_eq box27686_29_gram1776_checked box27686_29_gram1777_checked

private theorem box27686_29_gram1778_run : box27686_29_gram1774_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1774_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1774_right

private def box27686_29_gram1778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1774_right 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram1778_left : Option (Grid 12) := box27686_29_gram1778_leftRows.map Grid.ofRows
private theorem box27686_29_gram1778_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1774_right 0 0 1 7 (-62419363790849) false = box27686_29_gram1778_left := by decide +kernel

private def box27686_29_gram1778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1774_right 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram1778_right : Option (Grid 12) := box27686_29_gram1778_rightRows.map Grid.ofRows
private theorem box27686_29_gram1778_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1774_right 0 0 1 7 (-62419363790849) true = box27686_29_gram1778_right := by decide +kernel

private def box27686_29_gram1779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1778_left.bind (run row27686Orientation.signs 15 0x984084a0807387a1a05184a787a3504375a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_29_gram1779_run0 : Option (Grid 12) := box27686_29_gram1779_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1779_run0_eq : (box27686_29_gram1778_left.bind (run row27686Orientation.signs 15 0x984084a0807387a1a05184a787a3504375a154a1a471a371537143717031)) = box27686_29_gram1779_run0 := by decide +kernel

private theorem box27686_29_gram1779_run : box27686_29_gram1778_left.bind (run row27686Orientation.signs 15 0x984084a0807387a1a05184a787a3504375a154a1a471a371537143717031) = box27686_29_gram1779_run0 :=
  box27686_29_gram1779_run0_eq

private def box27686_29_gram1779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1779_run0 0 0 3 7 (85988642750899) false).map Grid.toRows)
private def box27686_29_gram1779_left : Option (Grid 12) := box27686_29_gram1779_leftRows.map Grid.ofRows
private theorem box27686_29_gram1779_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1779_run0 0 0 3 7 (85988642750899) false = box27686_29_gram1779_left := by decide +kernel

private def box27686_29_gram1779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1779_run0 0 0 3 7 (85988642750899) true).map Grid.toRows)
private def box27686_29_gram1779_right : Option (Grid 12) := box27686_29_gram1779_rightRows.map Grid.ofRows
private theorem box27686_29_gram1779_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1779_run0 0 0 3 7 (85988642750899) true = box27686_29_gram1779_right := by decide +kernel

private def box27686_29_gram1780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1779_left.bind (run row27686Orientation.signs 32 0x52b6b584527385a175a154a1b481a481b281b571847154718490b1987194b18491749783b1839873857382738173807387a1b7818271974187319031b398b79381939173984091749783807387a1403184a03270849381932173a07391435371437170313270))).map Grid.toRows)
private def box27686_29_gram1780_run0 : Option (Grid 12) := box27686_29_gram1780_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1780_run0_eq : (box27686_29_gram1779_left.bind (run row27686Orientation.signs 32 0x52b6b584527385a175a154a1b481a481b281b571847154718490b1987194b18491749783b1839873857382738173807387a1b7818271974187319031b398b79381939173984091749783807387a1403184a03270849381932173a07391435371437170313270)) = box27686_29_gram1780_run0 := by decide +kernel

private def box27686_29_gram1780_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1780_run0.bind (run row27686Orientation.signs 19 0x52b6b584527385a175a154a1b481a481b281b571847154718490b1987194b18491749783b183))).map Grid.toRows)
private def box27686_29_gram1780_run32 : Option (Grid 12) := box27686_29_gram1780_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1780_run32_eq : (box27686_29_gram1780_run0.bind (run row27686Orientation.signs 19 0x52b6b584527385a175a154a1b481a481b281b571847154718490b1987194b18491749783b183)) = box27686_29_gram1780_run32 := by decide +kernel

private theorem box27686_29_gram1780_run : box27686_29_gram1779_left.bind (run row27686Orientation.signs 51 0x52b6b584527385a175a154a1b481a481b281b571847154718490b1987194b18491749783b1839873857382738173807387a1b7818271974187319031b398b79381939173984091749783807387a1403184a03270849381932173a07391435371437170313270) = box27686_29_gram1780_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x52b6b584527385a175a154a1b481a481b281b571847154718490b1987194b18491749783b1839873857382738173807387a1b7818271974187319031b398b79381939173984091749783807387a1403184a03270849381932173a07391435371437170313270 box27686_29_gram1780_run0_eq (box27686_29_gram1780_run32_eq)

def box27686_29_gram1780 : Tree 12 := .close 51 0x52b6b584527385a175a154a1b481a481b281b571847154718490b1987194b18491749783b1839873857382738173807387a1b7818271974187319031b398b79381939173984091749783807387a1403184a03270849381932173a07391435371437170313270
private theorem box27686_29_gram1780_checked : box27686_29_gram1780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1779_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1780_run (by decide +kernel)

private def box27686_29_gram1781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1779_right.bind (run row27686Orientation.signs 32 0xb1626152b281827152712180b19882a7b19752b67194917481939783918398738173807387a1b781b2818731b198b597b1979174819397839173817387a1b781957197319840b1849174b7939783b18382738173807387a18731b39881939840213091749783807387a1403184a0327084938193a07380739143437132717031))).map Grid.toRows)
private def box27686_29_gram1781_run0 : Option (Grid 12) := box27686_29_gram1781_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1781_run0_eq : (box27686_29_gram1779_right.bind (run row27686Orientation.signs 32 0xb1626152b281827152712180b19882a7b19752b67194917481939783918398738173807387a1b781b2818731b198b597b1979174819397839173817387a1b781957197319840b1849174b7939783b18382738173807387a18731b39881939840213091749783807387a1403184a0327084938193a07380739143437132717031)) = box27686_29_gram1781_run0 := by decide +kernel

private def box27686_29_gram1781_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1781_run0.bind (run row27686Orientation.signs 32 0xb1626152b281827152712180b19882a7b19752b67194917481939783918398738173807387a1b781b2818731b198b597b1979174819397839173817387a1b781))).map Grid.toRows)
private def box27686_29_gram1781_run32 : Option (Grid 12) := box27686_29_gram1781_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1781_run32_eq : (box27686_29_gram1781_run0.bind (run row27686Orientation.signs 32 0xb1626152b281827152712180b19882a7b19752b67194917481939783918398738173807387a1b781b2818731b198b597b1979174819397839173817387a1b781)) = box27686_29_gram1781_run32 := by decide +kernel

private theorem box27686_29_gram1781_run : box27686_29_gram1779_right.bind (run row27686Orientation.signs 64 0xb1626152b281827152712180b19882a7b19752b67194917481939783918398738173807387a1b781b2818731b198b597b1979174819397839173817387a1b781957197319840b1849174b7939783b18382738173807387a18731b39881939840213091749783807387a1403184a0327084938193a07380739143437132717031) = box27686_29_gram1781_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0xb1626152b281827152712180b19882a7b19752b67194917481939783918398738173807387a1b781b2818731b198b597b1979174819397839173817387a1b781957197319840b1849174b7939783b18382738173807387a18731b39881939840213091749783807387a1403184a0327084938193a07380739143437132717031 box27686_29_gram1781_run0_eq (box27686_29_gram1781_run32_eq)

def box27686_29_gram1781 : Tree 12 := .close 64 0xb1626152b281827152712180b19882a7b19752b67194917481939783918398738173807387a1b781b2818731b198b597b1979174819397839173817387a1b781957197319840b1849174b7939783b18382738173807387a18731b39881939840213091749783807387a1403184a0327084938193a07380739143437132717031
private theorem box27686_29_gram1781_checked : box27686_29_gram1781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1779_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1781_run (by decide +kernel)

def box27686_29_gram1779 : Tree 12 := .split 15 0x984084a0807387a1a05184a787a3504375a154a1a471a371537143717031 3 7 (85988642750899) box27686_29_gram1780 box27686_29_gram1781
private theorem box27686_29_gram1779_checked : box27686_29_gram1779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1778_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1779_run box27686_29_gram1779_left_eq box27686_29_gram1779_right_eq box27686_29_gram1780_checked box27686_29_gram1781_checked

private def box27686_29_gram1782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1778_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_29_gram1782_run0 : Option (Grid 12) := box27686_29_gram1782_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1782_run0_eq : (box27686_29_gram1778_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_29_gram1782_run0 := by decide +kernel

private theorem box27686_29_gram1782_run : box27686_29_gram1778_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_29_gram1782_run0 :=
  box27686_29_gram1782_run0_eq

private def box27686_29_gram1782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1782_run0 0 0 3 7 (85988642750899) false).map Grid.toRows)
private def box27686_29_gram1782_left : Option (Grid 12) := box27686_29_gram1782_leftRows.map Grid.ofRows
private theorem box27686_29_gram1782_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1782_run0 0 0 3 7 (85988642750899) false = box27686_29_gram1782_left := by decide +kernel

private def box27686_29_gram1782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1782_run0 0 0 3 7 (85988642750899) true).map Grid.toRows)
private def box27686_29_gram1782_right : Option (Grid 12) := box27686_29_gram1782_rightRows.map Grid.ofRows
private theorem box27686_29_gram1782_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1782_run0 0 0 3 7 (85988642750899) true = box27686_29_gram1782_right := by decide +kernel

private def box27686_29_gram1783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1782_left.bind (run row27686Orientation.signs 15 0x637284a021738073765363724031327087a38493a073a371537143717031))).map Grid.toRows)
private def box27686_29_gram1783_run0 : Option (Grid 12) := box27686_29_gram1783_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1783_run0_eq : (box27686_29_gram1782_left.bind (run row27686Orientation.signs 15 0x637284a021738073765363724031327087a38493a073a371537143717031)) = box27686_29_gram1783_run0 := by decide +kernel

private theorem box27686_29_gram1783_run : box27686_29_gram1782_left.bind (run row27686Orientation.signs 15 0x637284a021738073765363724031327087a38493a073a371537143717031) = box27686_29_gram1783_run0 :=
  box27686_29_gram1783_run0_eq

private def box27686_29_gram1783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1783_run0 0 0 1 10 (113703201419464) false).map Grid.toRows)
private def box27686_29_gram1783_left : Option (Grid 12) := box27686_29_gram1783_leftRows.map Grid.ofRows
private theorem box27686_29_gram1783_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1783_run0 0 0 1 10 (113703201419464) false = box27686_29_gram1783_left := by decide +kernel

private def box27686_29_gram1783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1783_run0 0 0 1 10 (113703201419464) true).map Grid.toRows)
private def box27686_29_gram1783_right : Option (Grid 12) := box27686_29_gram1783_rightRows.map Grid.ofRows
private theorem box27686_29_gram1783_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1783_run0 0 0 1 10 (113703201419464) true = box27686_29_gram1783_right := by decide +kernel

private def box27686_29_gram1784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1783_left.bind (run row27686Orientation.signs 32 0x98b69675978387a1967195718621762196b861758193954197318621762182a0984061a59174978382738073a6537653635287a184a184938193527391435371984043a775a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram1784_run0 : Option (Grid 12) := box27686_29_gram1784_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1784_run0_eq : (box27686_29_gram1783_left.bind (run row27686Orientation.signs 32 0x98b69675978387a1967195718621762196b861758193954197318621762182a0984061a59174978382738073a6537653635287a184a184938193527391435371984043a775a154a1a471a371)) = box27686_29_gram1784_run0 := by decide +kernel

private def box27686_29_gram1784_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1784_run0.bind (run row27686Orientation.signs 6 0x98b69675978387a196719571))).map Grid.toRows)
private def box27686_29_gram1784_run32 : Option (Grid 12) := box27686_29_gram1784_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1784_run32_eq : (box27686_29_gram1784_run0.bind (run row27686Orientation.signs 6 0x98b69675978387a196719571)) = box27686_29_gram1784_run32 := by decide +kernel

private theorem box27686_29_gram1784_run : box27686_29_gram1783_left.bind (run row27686Orientation.signs 38 0x98b69675978387a1967195718621762196b861758193954197318621762182a0984061a59174978382738073a6537653635287a184a184938193527391435371984043a775a154a1a471a371) = box27686_29_gram1784_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b69675978387a1967195718621762196b861758193954197318621762182a0984061a59174978382738073a6537653635287a184a184938193527391435371984043a775a154a1a471a371 box27686_29_gram1784_run0_eq (box27686_29_gram1784_run32_eq)

def box27686_29_gram1784 : Tree 12 := .close 38 0x98b69675978387a1967195718621762196b861758193954197318621762182a0984061a59174978382738073a6537653635287a184a184938193527391435371984043a775a154a1a471a371
private theorem box27686_29_gram1784_checked : box27686_29_gram1784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1783_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1784_run (by decide +kernel)

private def box27686_29_gram1785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1783_right.bind (run row27686Orientation.signs 32 0x98b696718621762121a096b86175a27382738621762132a021a0984061a5978382738073765387a184a1a05197315031a62161a584938193a273a653914390436352537132a0984043a75273a07375a1a471a371))).map Grid.toRows)
private def box27686_29_gram1785_run0 : Option (Grid 12) := box27686_29_gram1785_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1785_run0_eq : (box27686_29_gram1783_right.bind (run row27686Orientation.signs 32 0x98b696718621762121a096b86175a27382738621762132a021a0984061a5978382738073765387a184a1a05197315031a62161a584938193a273a653914390436352537132a0984043a75273a07375a1a471a371)) = box27686_29_gram1785_run0 := by decide +kernel

private def box27686_29_gram1785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1785_run0.bind (run row27686Orientation.signs 10 0x98b696718621762121a096b86175a27382738621))).map Grid.toRows)
private def box27686_29_gram1785_run32 : Option (Grid 12) := box27686_29_gram1785_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1785_run32_eq : (box27686_29_gram1785_run0.bind (run row27686Orientation.signs 10 0x98b696718621762121a096b86175a27382738621)) = box27686_29_gram1785_run32 := by decide +kernel

private theorem box27686_29_gram1785_run : box27686_29_gram1783_right.bind (run row27686Orientation.signs 42 0x98b696718621762121a096b86175a27382738621762132a021a0984061a5978382738073765387a184a1a05197315031a62161a584938193a273a653914390436352537132a0984043a75273a07375a1a471a371) = box27686_29_gram1785_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b696718621762121a096b86175a27382738621762132a021a0984061a5978382738073765387a184a1a05197315031a62161a584938193a273a653914390436352537132a0984043a75273a07375a1a471a371 box27686_29_gram1785_run0_eq (box27686_29_gram1785_run32_eq)

def box27686_29_gram1785 : Tree 12 := .close 42 0x98b696718621762121a096b86175a27382738621762132a021a0984061a5978382738073765387a184a1a05197315031a62161a584938193a273a653914390436352537132a0984043a75273a07375a1a471a371
private theorem box27686_29_gram1785_checked : box27686_29_gram1785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1783_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1785_run (by decide +kernel)

def box27686_29_gram1783 : Tree 12 := .split 15 0x637284a021738073765363724031327087a38493a073a371537143717031 1 10 (113703201419464) box27686_29_gram1784 box27686_29_gram1785
private theorem box27686_29_gram1783_checked : box27686_29_gram1783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1782_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1783_run box27686_29_gram1783_left_eq box27686_29_gram1783_right_eq box27686_29_gram1784_checked box27686_29_gram1785_checked

private def box27686_29_gram1786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1782_right.bind (run row27686Orientation.signs 17 0x637276539840637284a080734031327087a384932173a073a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram1786_run0 : Option (Grid 12) := box27686_29_gram1786_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1786_run0_eq : (box27686_29_gram1782_right.bind (run row27686Orientation.signs 17 0x637276539840637284a080734031327087a384932173a073a3716371537143717031)) = box27686_29_gram1786_run0 := by decide +kernel

private theorem box27686_29_gram1786_run : box27686_29_gram1782_right.bind (run row27686Orientation.signs 17 0x637276539840637284a080734031327087a384932173a073a3716371537143717031) = box27686_29_gram1786_run0 :=
  box27686_29_gram1786_run0_eq

private def box27686_29_gram1786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1786_run0 0 0 1 10 (113703201419464) false).map Grid.toRows)
private def box27686_29_gram1786_left : Option (Grid 12) := box27686_29_gram1786_leftRows.map Grid.ofRows
private theorem box27686_29_gram1786_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1786_run0 0 0 1 10 (113703201419464) false = box27686_29_gram1786_left := by decide +kernel

private def box27686_29_gram1786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1786_run0 0 0 1 10 (113703201419464) true).map Grid.toRows)
private def box27686_29_gram1786_right : Option (Grid 12) := box27686_29_gram1786_rightRows.map Grid.ofRows
private theorem box27686_29_gram1786_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1786_run0 0 0 1 10 (113703201419464) true = box27686_29_gram1786_right := by decide +kernel

private def box27686_29_gram1787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1786_left.bind (run row27686Orientation.signs 32 0xb198b297b19761759174819397838273917387a1b781a08197318731762192a021a09174819397838173763287a1b197917481939783769287a1b781a08197318731903192a0a940984096b8b18491749783b1838173807387a184a1a08190318621984081938273917384a0917497838173807387a181939174b793978387a1b398819391749783615287a121a098a384938193a273527391435371403182a032a0a94043a7a98375a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram1787_run0 : Option (Grid 12) := box27686_29_gram1787_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1787_run0_eq : (box27686_29_gram1786_left.bind (run row27686Orientation.signs 32 0xb198b297b19761759174819397838273917387a1b781a08197318731762192a021a09174819397838173763287a1b197917481939783769287a1b781a08197318731903192a0a940984096b8b18491749783b1838173807387a184a1a08190318621984081938273917384a0917497838173807387a181939174b793978387a1b398819391749783615287a121a098a384938193a273527391435371403182a032a0a94043a7a98375a1a471a371a051)) = box27686_29_gram1787_run0 := by decide +kernel

private def box27686_29_gram1787_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1787_run0.bind (run row27686Orientation.signs 32 0xb198b297b19761759174819397838273917387a1b781a08197318731762192a021a09174819397838173763287a1b197917481939783769287a1b781a08197318731903192a0a940984096b8b18491749783b1838173807387a184a1a08190318621984081938273917384a091749783))).map Grid.toRows)
private def box27686_29_gram1787_run32 : Option (Grid 12) := box27686_29_gram1787_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1787_run32_eq : (box27686_29_gram1787_run0.bind (run row27686Orientation.signs 32 0xb198b297b19761759174819397838273917387a1b781a08197318731762192a021a09174819397838173763287a1b197917481939783769287a1b781a08197318731903192a0a940984096b8b18491749783b1838173807387a184a1a08190318621984081938273917384a091749783)) = box27686_29_gram1787_run32 := by decide +kernel

private def box27686_29_gram1787_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1787_run32.bind (run row27686Orientation.signs 24 0xb198b297b19761759174819397838273917387a1b781a08197318731762192a021a09174819397838173763287a1b197))).map Grid.toRows)
private def box27686_29_gram1787_run64 : Option (Grid 12) := box27686_29_gram1787_run64Rows.map Grid.ofRows
private theorem box27686_29_gram1787_run64_eq : (box27686_29_gram1787_run32.bind (run row27686Orientation.signs 24 0xb198b297b19761759174819397838273917387a1b781a08197318731762192a021a09174819397838173763287a1b197)) = box27686_29_gram1787_run64 := by decide +kernel

private theorem box27686_29_gram1787_run : box27686_29_gram1786_left.bind (run row27686Orientation.signs 88 0xb198b297b19761759174819397838273917387a1b781a08197318731762192a021a09174819397838173763287a1b197917481939783769287a1b781a08197318731903192a0a940984096b8b18491749783b1838173807387a184a1a08190318621984081938273917384a0917497838173807387a181939174b793978387a1b398819391749783615287a121a098a384938193a273527391435371403182a032a0a94043a7a98375a1a471a371a051) = box27686_29_gram1787_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0xb198b297b19761759174819397838273917387a1b781a08197318731762192a021a09174819397838173763287a1b197917481939783769287a1b781a08197318731903192a0a940984096b8b18491749783b1838173807387a184a1a08190318621984081938273917384a0917497838173807387a181939174b793978387a1b398819391749783615287a121a098a384938193a273527391435371403182a032a0a94043a7a98375a1a471a371a051 box27686_29_gram1787_run0_eq (run_from_eq row27686Orientation.signs 32 24 0xb198b297b19761759174819397838273917387a1b781a08197318731762192a021a09174819397838173763287a1b197917481939783769287a1b781a08197318731903192a0a940984096b8b18491749783b1838173807387a184a1a08190318621984081938273917384a091749783 box27686_29_gram1787_run32_eq (box27686_29_gram1787_run64_eq))

private def box27686_29_gram1787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1787_run64 0 0 1 7 (-56903990603014) false).map Grid.toRows)
private def box27686_29_gram1787_left : Option (Grid 12) := box27686_29_gram1787_leftRows.map Grid.ofRows
private theorem box27686_29_gram1787_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1787_run64 0 0 1 7 (-56903990603014) false = box27686_29_gram1787_left := by decide +kernel

private def box27686_29_gram1787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1787_run64 0 0 1 7 (-56903990603014) true).map Grid.toRows)
private def box27686_29_gram1787_right : Option (Grid 12) := box27686_29_gram1787_rightRows.map Grid.ofRows
private theorem box27686_29_gram1787_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1787_run64 0 0 1 7 (-56903990603014) true = box27686_29_gram1787_right := by decide +kernel

private def box27686_29_gram1788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1787_left.bind (run row27686Orientation.signs 13 0x21b6b29696756175217375a1b2819571827197418731762121a0))).map Grid.toRows)
private def box27686_29_gram1788_run0 : Option (Grid 12) := box27686_29_gram1788_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1788_run0_eq : (box27686_29_gram1787_left.bind (run row27686Orientation.signs 13 0x21b6b29696756175217375a1b2819571827197418731762121a0)) = box27686_29_gram1788_run0 := by decide +kernel

private theorem box27686_29_gram1788_run : box27686_29_gram1787_left.bind (run row27686Orientation.signs 13 0x21b6b29696756175217375a1b2819571827197418731762121a0) = box27686_29_gram1788_run0 :=
  box27686_29_gram1788_run0_eq

def box27686_29_gram1788 : Tree 12 := .close 13 0x21b6b29696756175217375a1b2819571827197418731762121a0
private theorem box27686_29_gram1788_checked : box27686_29_gram1788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1787_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1788_run (by decide +kernel)

private def box27686_29_gram1789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1787_right.bind (run row27686Orientation.signs 9 0x21b6b29696756175b16275a1b28195717621))).map Grid.toRows)
private def box27686_29_gram1789_run0 : Option (Grid 12) := box27686_29_gram1789_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1789_run0_eq : (box27686_29_gram1787_right.bind (run row27686Orientation.signs 9 0x21b6b29696756175b16275a1b28195717621)) = box27686_29_gram1789_run0 := by decide +kernel

private theorem box27686_29_gram1789_run : box27686_29_gram1787_right.bind (run row27686Orientation.signs 9 0x21b6b29696756175b16275a1b28195717621) = box27686_29_gram1789_run0 :=
  box27686_29_gram1789_run0_eq

def box27686_29_gram1789 : Tree 12 := .close 9 0x21b6b29696756175b16275a1b28195717621
private theorem box27686_29_gram1789_checked : box27686_29_gram1789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1787_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1789_run (by decide +kernel)

def box27686_29_gram1787 : Tree 12 := .split 88 0xb198b297b19761759174819397838273917387a1b781a08197318731762192a021a09174819397838173763287a1b197917481939783769287a1b781a08197318731903192a0a940984096b8b18491749783b1838173807387a184a1a08190318621984081938273917384a0917497838173807387a181939174b793978387a1b398819391749783615287a121a098a384938193a273527391435371403182a032a0a94043a7a98375a1a471a371a051 1 7 (-56903990603014) box27686_29_gram1788 box27686_29_gram1789
private theorem box27686_29_gram1787_checked : box27686_29_gram1787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1786_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1787_run box27686_29_gram1787_left_eq box27686_29_gram1787_right_eq box27686_29_gram1788_checked box27686_29_gram1789_checked

private def box27686_29_gram1790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1786_right.bind (run row27686Orientation.signs 32 0x409898b696718621762196b861758621762161a5a621984061a5a273a62184a082a032a021a061a582738073a6537653635287a1a05197315031849381939783a273527391436372537132a043a7a073765375a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram1790_run0 : Option (Grid 12) := box27686_29_gram1790_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1790_run0_eq : (box27686_29_gram1786_right.bind (run row27686Orientation.signs 32 0x409898b696718621762196b861758621762161a5a621984061a5a273a62184a082a032a021a061a582738073a6537653635287a1a05197315031849381939783a273527391436372537132a043a7a073765375a1a471a371a051)) = box27686_29_gram1790_run0 := by decide +kernel

private def box27686_29_gram1790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1790_run0.bind (run row27686Orientation.signs 13 0x409898b696718621762196b861758621762161a5a621984061a5))).map Grid.toRows)
private def box27686_29_gram1790_run32 : Option (Grid 12) := box27686_29_gram1790_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1790_run32_eq : (box27686_29_gram1790_run0.bind (run row27686Orientation.signs 13 0x409898b696718621762196b861758621762161a5a621984061a5)) = box27686_29_gram1790_run32 := by decide +kernel

private theorem box27686_29_gram1790_run : box27686_29_gram1786_right.bind (run row27686Orientation.signs 45 0x409898b696718621762196b861758621762161a5a621984061a5a273a62184a082a032a021a061a582738073a6537653635287a1a05197315031849381939783a273527391436372537132a043a7a073765375a1a471a371a051) = box27686_29_gram1790_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x409898b696718621762196b861758621762161a5a621984061a5a273a62184a082a032a021a061a582738073a6537653635287a1a05197315031849381939783a273527391436372537132a043a7a073765375a1a471a371a051 box27686_29_gram1790_run0_eq (box27686_29_gram1790_run32_eq)

def box27686_29_gram1790 : Tree 12 := .close 45 0x409898b696718621762196b861758621762161a5a621984061a5a273a62184a082a032a021a061a582738073a6537653635287a1a05197315031849381939783a273527391436372537132a043a7a073765375a1a471a371a051
private theorem box27686_29_gram1790_checked : box27686_29_gram1790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1786_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1790_run (by decide +kernel)

def box27686_29_gram1786 : Tree 12 := .split 17 0x637276539840637284a080734031327087a384932173a073a3716371537143717031 1 10 (113703201419464) box27686_29_gram1787 box27686_29_gram1790
private theorem box27686_29_gram1786_checked : box27686_29_gram1786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1782_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1786_run box27686_29_gram1786_left_eq box27686_29_gram1786_right_eq box27686_29_gram1787_checked box27686_29_gram1790_checked

def box27686_29_gram1782 : Tree 12 := .split 2 0x75a1a471 3 7 (85988642750899) box27686_29_gram1783 box27686_29_gram1786
private theorem box27686_29_gram1782_checked : box27686_29_gram1782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1778_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1782_run box27686_29_gram1782_left_eq box27686_29_gram1782_right_eq box27686_29_gram1783_checked box27686_29_gram1786_checked

def box27686_29_gram1778 : Tree 12 := .split 0 0x0 1 7 (-62419363790849) box27686_29_gram1779 box27686_29_gram1782
private theorem box27686_29_gram1778_checked : box27686_29_gram1778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1774_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1778_run box27686_29_gram1778_left_eq box27686_29_gram1778_right_eq box27686_29_gram1779_checked box27686_29_gram1782_checked

def box27686_29_gram1774 : Tree 12 := .split 9 0x9230507384314031327043a7a37143717031 1 10 (108078129635756) box27686_29_gram1775 box27686_29_gram1778
theorem box27686_29_gram1774_checked : box27686_29_gram1774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1760_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1774_run box27686_29_gram1774_left_eq box27686_29_gram1774_right_eq box27686_29_gram1775_checked box27686_29_gram1778_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
