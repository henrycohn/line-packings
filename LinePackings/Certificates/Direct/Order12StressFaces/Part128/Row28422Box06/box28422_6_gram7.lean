module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box06.Bounds

/-! # Gram checks for row 28422 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28422_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram6_left.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box28422_6_gram7_run0 : Option (Grid 12) := box28422_6_gram7_run0Rows.map Grid.ofRows
private theorem box28422_6_gram7_run0_eq : (box28422_6_gram6_left.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_6_gram7_run0 := by decide +kernel

private theorem box28422_6_gram7_run : box28422_6_gram6_left.bind (run row28422Orientation.signs 1 0x97a4) = box28422_6_gram7_run0 :=
  box28422_6_gram7_run0_eq

private def box28422_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram7_run0 0 0 0 7 (159796477886776) false).map Grid.toRows)
private def box28422_6_gram7_left : Option (Grid 12) := box28422_6_gram7_leftRows.map Grid.ofRows
private theorem box28422_6_gram7_left_eq : splitChild? row28422Orientation.signs box28422_6_gram7_run0 0 0 0 7 (159796477886776) false = box28422_6_gram7_left := by decide +kernel

private def box28422_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram7_run0 0 0 0 7 (159796477886776) true).map Grid.toRows)
private def box28422_6_gram7_right : Option (Grid 12) := box28422_6_gram7_rightRows.map Grid.ofRows
private theorem box28422_6_gram7_right_eq : splitChild? row28422Orientation.signs box28422_6_gram7_run0 0 0 0 7 (159796477886776) true = box28422_6_gram7_right := by decide +kernel

private def box28422_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram7_left.bind (run row28422Orientation.signs 4 0x9781719097817190))).map Grid.toRows)
private def box28422_6_gram8_run0 : Option (Grid 12) := box28422_6_gram8_run0Rows.map Grid.ofRows
private theorem box28422_6_gram8_run0_eq : (box28422_6_gram7_left.bind (run row28422Orientation.signs 4 0x9781719097817190)) = box28422_6_gram8_run0 := by decide +kernel

private theorem box28422_6_gram8_run : box28422_6_gram7_left.bind (run row28422Orientation.signs 4 0x9781719097817190) = box28422_6_gram8_run0 :=
  box28422_6_gram8_run0_eq

private def box28422_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram8_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box28422_6_gram8_left : Option (Grid 12) := box28422_6_gram8_leftRows.map Grid.ofRows
private theorem box28422_6_gram8_left_eq : splitChild? row28422Orientation.signs box28422_6_gram8_run0 0 0 4 7 (-159796477886777) false = box28422_6_gram8_left := by decide +kernel

private def box28422_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram8_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box28422_6_gram8_right : Option (Grid 12) := box28422_6_gram8_rightRows.map Grid.ofRows
private theorem box28422_6_gram8_right_eq : splitChild? row28422Orientation.signs box28422_6_gram8_run0 0 0 4 7 (-159796477886777) true = box28422_6_gram8_right := by decide +kernel

private def box28422_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram8_left.bind (run row28422Orientation.signs 32 0x71b5b7a5718475a381937391b781ba5197a0a190a940a340b19898a784a7a097b1a5ba75718475a3a89384938193719398737391a091a940a140a197a09797a4a0947184a974b781978171909740))).map Grid.toRows)
private def box28422_6_gram9_run0 : Option (Grid 12) := box28422_6_gram9_run0Rows.map Grid.ofRows
private theorem box28422_6_gram9_run0_eq : (box28422_6_gram8_left.bind (run row28422Orientation.signs 32 0x71b5b7a5718475a381937391b781ba5197a0a190a940a340b19898a784a7a097b1a5ba75718475a3a89384938193719398737391a091a940a140a197a09797a4a0947184a974b781978171909740)) = box28422_6_gram9_run0 := by decide +kernel

private def box28422_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram9_run0.bind (run row28422Orientation.signs 7 0x71b5b7a5718475a381937391b781))).map Grid.toRows)
private def box28422_6_gram9_run32 : Option (Grid 12) := box28422_6_gram9_run32Rows.map Grid.ofRows
private theorem box28422_6_gram9_run32_eq : (box28422_6_gram9_run0.bind (run row28422Orientation.signs 7 0x71b5b7a5718475a381937391b781)) = box28422_6_gram9_run32 := by decide +kernel

private theorem box28422_6_gram9_run : box28422_6_gram8_left.bind (run row28422Orientation.signs 39 0x71b5b7a5718475a381937391b781ba5197a0a190a940a340b19898a784a7a097b1a5ba75718475a3a89384938193719398737391a091a940a140a197a09797a4a0947184a974b781978171909740) = box28422_6_gram9_run32 :=
  run_from_eq row28422Orientation.signs 32 7 0x71b5b7a5718475a381937391b781ba5197a0a190a940a340b19898a784a7a097b1a5ba75718475a3a89384938193719398737391a091a940a140a197a09797a4a0947184a974b781978171909740 box28422_6_gram9_run0_eq (box28422_6_gram9_run32_eq)

def box28422_6_gram9 : Tree 12 := .close 39 0x71b5b7a5718475a381937391b781ba5197a0a190a940a340b19898a784a7a097b1a5ba75718475a3a89384938193719398737391a091a940a140a197a09797a4a0947184a974b781978171909740
private theorem box28422_6_gram9_checked : box28422_6_gram9.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box28422_6_gram9_run (by decide +kernel)

private def box28422_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram8_right.bind (run row28422Orientation.signs 12 0x40a7a0977094a09197a074a0a190a940a097a094a9749740))).map Grid.toRows)
private def box28422_6_gram10_run0 : Option (Grid 12) := box28422_6_gram10_run0Rows.map Grid.ofRows
private theorem box28422_6_gram10_run0_eq : (box28422_6_gram8_right.bind (run row28422Orientation.signs 12 0x40a7a0977094a09197a074a0a190a940a097a094a9749740)) = box28422_6_gram10_run0 := by decide +kernel

private theorem box28422_6_gram10_run : box28422_6_gram8_right.bind (run row28422Orientation.signs 12 0x40a7a0977094a09197a074a0a190a940a097a094a9749740) = box28422_6_gram10_run0 :=
  box28422_6_gram10_run0_eq

def box28422_6_gram10 : Tree 12 := .close 12 0x40a7a0977094a09197a074a0a190a940a097a094a9749740
private theorem box28422_6_gram10_checked : box28422_6_gram10.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box28422_6_gram10_run (by decide +kernel)

def box28422_6_gram8 : Tree 12 := .split 4 0x9781719097817190 4 7 (-159796477886777) box28422_6_gram9 box28422_6_gram10
private theorem box28422_6_gram8_checked : box28422_6_gram8.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box28422_6_gram8_run box28422_6_gram8_left_eq box28422_6_gram8_right_eq box28422_6_gram9_checked box28422_6_gram10_checked

private def box28422_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram7_right.bind (run row28422Orientation.signs 4 0x9781719097817190))).map Grid.toRows)
private def box28422_6_gram11_run0 : Option (Grid 12) := box28422_6_gram11_run0Rows.map Grid.ofRows
private theorem box28422_6_gram11_run0_eq : (box28422_6_gram7_right.bind (run row28422Orientation.signs 4 0x9781719097817190)) = box28422_6_gram11_run0 := by decide +kernel

private theorem box28422_6_gram11_run : box28422_6_gram7_right.bind (run row28422Orientation.signs 4 0x9781719097817190) = box28422_6_gram11_run0 :=
  box28422_6_gram11_run0_eq

private def box28422_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram11_run0 0 0 4 7 (-157993295064954) false).map Grid.toRows)
private def box28422_6_gram11_left : Option (Grid 12) := box28422_6_gram11_leftRows.map Grid.ofRows
private theorem box28422_6_gram11_left_eq : splitChild? row28422Orientation.signs box28422_6_gram11_run0 0 0 4 7 (-157993295064954) false = box28422_6_gram11_left := by decide +kernel

private def box28422_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram11_run0 0 0 4 7 (-157993295064954) true).map Grid.toRows)
private def box28422_6_gram11_right : Option (Grid 12) := box28422_6_gram11_rightRows.map Grid.ofRows
private theorem box28422_6_gram11_right_eq : splitChild? row28422Orientation.signs box28422_6_gram11_run0 0 0 4 7 (-157993295064954) true = box28422_6_gram11_right := by decide +kernel

private def box28422_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram11_left.bind (run row28422Orientation.signs 32 0xba93b962b391b981ba51b251a34192a0a9402130b398b19898a7a197a097b3a5b1a5ba7597a475a352a3b283a2735273217373917091b781978174815371a841719032808270a940734082308130a197a097528797a470947184a974807475a38493978174819871719097407340))).map Grid.toRows)
private def box28422_6_gram12_run0 : Option (Grid 12) := box28422_6_gram12_run0Rows.map Grid.ofRows
private theorem box28422_6_gram12_run0_eq : (box28422_6_gram11_left.bind (run row28422Orientation.signs 32 0xba93b962b391b981ba51b251a34192a0a9402130b398b19898a7a197a097b3a5b1a5ba7597a475a352a3b283a2735273217373917091b781978174815371a841719032808270a940734082308130a197a097528797a470947184a974807475a38493978174819871719097407340)) = box28422_6_gram12_run0 := by decide +kernel

private def box28422_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram12_run0.bind (run row28422Orientation.signs 23 0xba93b962b391b981ba51b251a34192a0a9402130b398b19898a7a197a097b3a5b1a5ba7597a475a352a3b283a273))).map Grid.toRows)
private def box28422_6_gram12_run32 : Option (Grid 12) := box28422_6_gram12_run32Rows.map Grid.ofRows
private theorem box28422_6_gram12_run32_eq : (box28422_6_gram12_run0.bind (run row28422Orientation.signs 23 0xba93b962b391b981ba51b251a34192a0a9402130b398b19898a7a197a097b3a5b1a5ba7597a475a352a3b283a273)) = box28422_6_gram12_run32 := by decide +kernel

private theorem box28422_6_gram12_run : box28422_6_gram11_left.bind (run row28422Orientation.signs 55 0xba93b962b391b981ba51b251a34192a0a9402130b398b19898a7a197a097b3a5b1a5ba7597a475a352a3b283a2735273217373917091b781978174815371a841719032808270a940734082308130a197a097528797a470947184a974807475a38493978174819871719097407340) = box28422_6_gram12_run32 :=
  run_from_eq row28422Orientation.signs 32 23 0xba93b962b391b981ba51b251a34192a0a9402130b398b19898a7a197a097b3a5b1a5ba7597a475a352a3b283a2735273217373917091b781978174815371a841719032808270a940734082308130a197a097528797a470947184a974807475a38493978174819871719097407340 box28422_6_gram12_run0_eq (box28422_6_gram12_run32_eq)

def box28422_6_gram12 : Tree 12 := .close 55 0xba93b962b391b981ba51b251a34192a0a9402130b398b19898a7a197a097b3a5b1a5ba7597a475a352a3b283a2735273217373917091b781978174815371a841719032808270a940734082308130a197a097528797a470947184a974807475a38493978174819871719097407340
private theorem box28422_6_gram12_checked : box28422_6_gram12.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box28422_6_gram12_run (by decide +kernel)

private theorem box28422_6_gram13_run : box28422_6_gram11_right.bind (run row28422Orientation.signs 0 0x0) = box28422_6_gram11_right :=
  run_from_zero row28422Orientation.signs 0 box28422_6_gram11_right

private def box28422_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram11_right 0 0 0 7 (183085206186909) false).map Grid.toRows)
private def box28422_6_gram13_left : Option (Grid 12) := box28422_6_gram13_leftRows.map Grid.ofRows
private theorem box28422_6_gram13_left_eq : splitChild? row28422Orientation.signs box28422_6_gram11_right 0 0 0 7 (183085206186909) false = box28422_6_gram13_left := by decide +kernel

private def box28422_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram11_right 0 0 0 7 (183085206186909) true).map Grid.toRows)
private def box28422_6_gram13_right : Option (Grid 12) := box28422_6_gram13_rightRows.map Grid.ofRows
private theorem box28422_6_gram13_right_eq : splitChild? row28422Orientation.signs box28422_6_gram11_right 0 0 0 7 (183085206186909) true = box28422_6_gram13_right := by decide +kernel

private def box28422_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram13_left.bind (run row28422Orientation.signs 16 0x75a450a3a8935491a940a09795a3b1a5a190a940a097a940a097a094a9749740))).map Grid.toRows)
private def box28422_6_gram14_run0 : Option (Grid 12) := box28422_6_gram14_run0Rows.map Grid.ofRows
private theorem box28422_6_gram14_run0_eq : (box28422_6_gram13_left.bind (run row28422Orientation.signs 16 0x75a450a3a8935491a940a09795a3b1a5a190a940a097a940a097a094a9749740)) = box28422_6_gram14_run0 := by decide +kernel

private theorem box28422_6_gram14_run : box28422_6_gram13_left.bind (run row28422Orientation.signs 16 0x75a450a3a8935491a940a09795a3b1a5a190a940a097a940a097a094a9749740) = box28422_6_gram14_run0 :=
  box28422_6_gram14_run0_eq

private def box28422_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram14_run0 0 0 4 7 (-135606158175733) false).map Grid.toRows)
private def box28422_6_gram14_left : Option (Grid 12) := box28422_6_gram14_leftRows.map Grid.ofRows
private theorem box28422_6_gram14_left_eq : splitChild? row28422Orientation.signs box28422_6_gram14_run0 0 0 4 7 (-135606158175733) false = box28422_6_gram14_left := by decide +kernel

private def box28422_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram14_run0 0 0 4 7 (-135606158175733) true).map Grid.toRows)
private def box28422_6_gram14_right : Option (Grid 12) := box28422_6_gram14_rightRows.map Grid.ofRows
private theorem box28422_6_gram14_right_eq : splitChild? row28422Orientation.signs box28422_6_gram14_run0 0 0 4 7 (-135606158175733) true = box28422_6_gram14_right := by decide +kernel

private def box28422_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram14_left.bind (run row28422Orientation.signs 32 0xb962b281b971927182717190219021309720219792b6b296b1a5b981b781b9a0ba9098a7b1a5b084a8938043b471b451ba90b1a5b084849381939283549180919571b451b051ba90719092708270a94098a7b084a89384935491a0918091509197819571b471a94098a797a471a4a07475a3b451b0517190327097407340))).map Grid.toRows)
private def box28422_6_gram15_run0 : Option (Grid 12) := box28422_6_gram15_run0Rows.map Grid.ofRows
private theorem box28422_6_gram15_run0_eq : (box28422_6_gram14_left.bind (run row28422Orientation.signs 32 0xb962b281b971927182717190219021309720219792b6b296b1a5b981b781b9a0ba9098a7b1a5b084a8938043b471b451ba90b1a5b084849381939283549180919571b451b051ba90719092708270a94098a7b084a89384935491a0918091509197819571b471a94098a797a471a4a07475a3b451b0517190327097407340)) = box28422_6_gram15_run0 := by decide +kernel

private def box28422_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram15_run0.bind (run row28422Orientation.signs 31 0xb962b281b971927182717190219021309720219792b6b296b1a5b981b781b9a0ba9098a7b1a5b084a8938043b471b451ba90b1a5b0848493819392835491))).map Grid.toRows)
private def box28422_6_gram15_run32 : Option (Grid 12) := box28422_6_gram15_run32Rows.map Grid.ofRows
private theorem box28422_6_gram15_run32_eq : (box28422_6_gram15_run0.bind (run row28422Orientation.signs 31 0xb962b281b971927182717190219021309720219792b6b296b1a5b981b781b9a0ba9098a7b1a5b084a8938043b471b451ba90b1a5b0848493819392835491)) = box28422_6_gram15_run32 := by decide +kernel

private theorem box28422_6_gram15_run : box28422_6_gram14_left.bind (run row28422Orientation.signs 63 0xb962b281b971927182717190219021309720219792b6b296b1a5b981b781b9a0ba9098a7b1a5b084a8938043b471b451ba90b1a5b084849381939283549180919571b451b051ba90719092708270a94098a7b084a89384935491a0918091509197819571b471a94098a797a471a4a07475a3b451b0517190327097407340) = box28422_6_gram15_run32 :=
  run_from_eq row28422Orientation.signs 32 31 0xb962b281b971927182717190219021309720219792b6b296b1a5b981b781b9a0ba9098a7b1a5b084a8938043b471b451ba90b1a5b084849381939283549180919571b451b051ba90719092708270a94098a7b084a89384935491a0918091509197819571b471a94098a797a471a4a07475a3b451b0517190327097407340 box28422_6_gram15_run0_eq (box28422_6_gram15_run32_eq)

def box28422_6_gram15 : Tree 12 := .close 63 0xb962b281b971927182717190219021309720219792b6b296b1a5b981b781b9a0ba9098a7b1a5b084a8938043b471b451ba90b1a5b084849381939283549180919571b451b051ba90719092708270a94098a7b084a89384935491a0918091509197819571b471a94098a797a471a4a07475a3b451b0517190327097407340
private theorem box28422_6_gram15_checked : box28422_6_gram15.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box28422_6_gram15_run (by decide +kernel)

private def box28422_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram14_right.bind (run row28422Orientation.signs 32 0x61a565a3a6536571a690a1906190a940a340762063a960a9a6976197a09775a376926072a09163906190a940a0976097927675a471a476927190927097407340))).map Grid.toRows)
private def box28422_6_gram16_run0 : Option (Grid 12) := box28422_6_gram16_run0Rows.map Grid.ofRows
private theorem box28422_6_gram16_run0_eq : (box28422_6_gram14_right.bind (run row28422Orientation.signs 32 0x61a565a3a6536571a690a1906190a940a340762063a960a9a6976197a09775a376926072a09163906190a940a0976097927675a471a476927190927097407340)) = box28422_6_gram16_run0 := by decide +kernel

private theorem box28422_6_gram16_run : box28422_6_gram14_right.bind (run row28422Orientation.signs 32 0x61a565a3a6536571a690a1906190a940a340762063a960a9a6976197a09775a376926072a09163906190a940a0976097927675a471a476927190927097407340) = box28422_6_gram16_run0 :=
  box28422_6_gram16_run0_eq

def box28422_6_gram16 : Tree 12 := .close 32 0x61a565a3a6536571a690a1906190a940a340762063a960a9a6976197a09775a376926072a09163906190a940a0976097927675a471a476927190927097407340
private theorem box28422_6_gram16_checked : box28422_6_gram16.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box28422_6_gram16_run (by decide +kernel)

def box28422_6_gram14 : Tree 12 := .split 16 0x75a450a3a8935491a940a09795a3b1a5a190a940a097a940a097a094a9749740 4 7 (-135606158175733) box28422_6_gram15 box28422_6_gram16
private theorem box28422_6_gram14_checked : box28422_6_gram14.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box28422_6_gram14_run box28422_6_gram14_left_eq box28422_6_gram14_right_eq box28422_6_gram15_checked box28422_6_gram16_checked

private def box28422_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram13_right.bind (run row28422Orientation.signs 10 0x97814231423071302130a9743270974073407320))).map Grid.toRows)
private def box28422_6_gram17_run0 : Option (Grid 12) := box28422_6_gram17_run0Rows.map Grid.ofRows
private theorem box28422_6_gram17_run0_eq : (box28422_6_gram13_right.bind (run row28422Orientation.signs 10 0x97814231423071302130a9743270974073407320)) = box28422_6_gram17_run0 := by decide +kernel

private theorem box28422_6_gram17_run : box28422_6_gram13_right.bind (run row28422Orientation.signs 10 0x97814231423071302130a9743270974073407320) = box28422_6_gram17_run0 :=
  box28422_6_gram17_run0_eq

private def box28422_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram17_run0 0 0 4 7 (-135606158175733) false).map Grid.toRows)
private def box28422_6_gram17_left : Option (Grid 12) := box28422_6_gram17_leftRows.map Grid.ofRows
private theorem box28422_6_gram17_left_eq : splitChild? row28422Orientation.signs box28422_6_gram17_run0 0 0 4 7 (-135606158175733) false = box28422_6_gram17_left := by decide +kernel

private def box28422_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram17_run0 0 0 4 7 (-135606158175733) true).map Grid.toRows)
private def box28422_6_gram17_right : Option (Grid 12) := box28422_6_gram17_rightRows.map Grid.ofRows
private theorem box28422_6_gram17_right_eq : splitChild? row28422Orientation.signs box28422_6_gram17_run0 0 0 4 7 (-135606158175733) true = box28422_6_gram17_right := by decide +kernel

private def box28422_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram17_left.bind (run row28422Orientation.signs 32 0xb16261525261b251213032106197b2965296b1a5ba7575a352a392836573a2732173974376329571637153718271734021303210a1976197718475a38493217397437692703298715371927171909740734082302130612032107184a974807475a384939283827321739743703298717590529071909270327097407340))).map Grid.toRows)
private def box28422_6_gram18_run0 : Option (Grid 12) := box28422_6_gram18_run0Rows.map Grid.ofRows
private theorem box28422_6_gram18_run0_eq : (box28422_6_gram17_left.bind (run row28422Orientation.signs 32 0xb16261525261b251213032106197b2965296b1a5ba7575a352a392836573a2732173974376329571637153718271734021303210a1976197718475a38493217397437692703298715371927171909740734082302130612032107184a974807475a384939283827321739743703298717590529071909270327097407340)) = box28422_6_gram18_run0 := by decide +kernel

private def box28422_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram18_run0.bind (run row28422Orientation.signs 31 0xb16261525261b251213032106197b2965296b1a5ba7575a352a392836573a2732173974376329571637153718271734021303210a1976197718475a38493))).map Grid.toRows)
private def box28422_6_gram18_run32 : Option (Grid 12) := box28422_6_gram18_run32Rows.map Grid.ofRows
private theorem box28422_6_gram18_run32_eq : (box28422_6_gram18_run0.bind (run row28422Orientation.signs 31 0xb16261525261b251213032106197b2965296b1a5ba7575a352a392836573a2732173974376329571637153718271734021303210a1976197718475a38493)) = box28422_6_gram18_run32 := by decide +kernel

private theorem box28422_6_gram18_run : box28422_6_gram17_left.bind (run row28422Orientation.signs 63 0xb16261525261b251213032106197b2965296b1a5ba7575a352a392836573a2732173974376329571637153718271734021303210a1976197718475a38493217397437692703298715371927171909740734082302130612032107184a974807475a384939283827321739743703298717590529071909270327097407340) = box28422_6_gram18_run32 :=
  run_from_eq row28422Orientation.signs 32 31 0xb16261525261b251213032106197b2965296b1a5ba7575a352a392836573a2732173974376329571637153718271734021303210a1976197718475a38493217397437692703298715371927171909740734082302130612032107184a974807475a384939283827321739743703298717590529071909270327097407340 box28422_6_gram18_run0_eq (box28422_6_gram18_run32_eq)

def box28422_6_gram18 : Tree 12 := .close 63 0xb16261525261b251213032106197b2965296b1a5ba7575a352a392836573a2732173974376329571637153718271734021303210a1976197718475a38493217397437692703298715371927171909740734082302130612032107184a974807475a384939283827321739743703298717590529071909270327097407340
private theorem box28422_6_gram18_checked : box28422_6_gram18.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box28422_6_gram18_run (by decide +kernel)

private def box28422_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram17_right.bind (run row28422Orientation.signs 17 0xb051509175a45491a940a08795a3a893a940a087a893a940a087a893a940a087a893))).map Grid.toRows)
private def box28422_6_gram19_run0 : Option (Grid 12) := box28422_6_gram19_run0Rows.map Grid.ofRows
private theorem box28422_6_gram19_run0_eq : (box28422_6_gram17_right.bind (run row28422Orientation.signs 17 0xb051509175a45491a940a08795a3a893a940a087a893a940a087a893a940a087a893)) = box28422_6_gram19_run0 := by decide +kernel

private theorem box28422_6_gram19_run : box28422_6_gram17_right.bind (run row28422Orientation.signs 17 0xb051509175a45491a940a08795a3a893a940a087a893a940a087a893a940a087a893) = box28422_6_gram19_run0 :=
  box28422_6_gram19_run0_eq

private def box28422_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram19_run0 0 0 0 7 (194729570336976) false).map Grid.toRows)
private def box28422_6_gram19_left : Option (Grid 12) := box28422_6_gram19_leftRows.map Grid.ofRows
private theorem box28422_6_gram19_left_eq : splitChild? row28422Orientation.signs box28422_6_gram19_run0 0 0 0 7 (194729570336976) false = box28422_6_gram19_left := by decide +kernel

private def box28422_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_6_gram19_run0 0 0 0 7 (194729570336976) true).map Grid.toRows)
private def box28422_6_gram19_right : Option (Grid 12) := box28422_6_gram19_rightRows.map Grid.ofRows
private theorem box28422_6_gram19_right_eq : splitChild? row28422Orientation.signs box28422_6_gram19_run0 0 0 0 7 (194729570336976) true = box28422_6_gram19_right := by decide +kernel

private def box28422_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram19_left.bind (run row28422Orientation.signs 32 0x21b821b7b296b1a5b975ba91b781b9719571b1a5ba90a940a097b084b451b0515041b1a554718271ba90a190a9402130a097b084a97475a39283b432b4718271719092704270327097407340))).map Grid.toRows)
private def box28422_6_gram20_run0 : Option (Grid 12) := box28422_6_gram20_run0Rows.map Grid.ofRows
private theorem box28422_6_gram20_run0_eq : (box28422_6_gram19_left.bind (run row28422Orientation.signs 32 0x21b821b7b296b1a5b975ba91b781b9719571b1a5ba90a940a097b084b451b0515041b1a554718271ba90a190a9402130a097b084a97475a39283b432b4718271719092704270327097407340)) = box28422_6_gram20_run0 := by decide +kernel

private def box28422_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram20_run0.bind (run row28422Orientation.signs 6 0x21b821b7b296b1a5b975ba91))).map Grid.toRows)
private def box28422_6_gram20_run32 : Option (Grid 12) := box28422_6_gram20_run32Rows.map Grid.ofRows
private theorem box28422_6_gram20_run32_eq : (box28422_6_gram20_run0.bind (run row28422Orientation.signs 6 0x21b821b7b296b1a5b975ba91)) = box28422_6_gram20_run32 := by decide +kernel

private theorem box28422_6_gram20_run : box28422_6_gram19_left.bind (run row28422Orientation.signs 38 0x21b821b7b296b1a5b975ba91b781b9719571b1a5ba90a940a097b084b451b0515041b1a554718271ba90a190a9402130a097b084a97475a39283b432b4718271719092704270327097407340) = box28422_6_gram20_run32 :=
  run_from_eq row28422Orientation.signs 32 6 0x21b821b7b296b1a5b975ba91b781b9719571b1a5ba90a940a097b084b451b0515041b1a554718271ba90a190a9402130a097b084a97475a39283b432b4718271719092704270327097407340 box28422_6_gram20_run0_eq (box28422_6_gram20_run32_eq)

def box28422_6_gram20 : Tree 12 := .close 38 0x21b821b7b296b1a5b975ba91b781b9719571b1a5ba90a940a097b084b451b0515041b1a554718271ba90a190a9402130a097b084a97475a39283b432b4718271719092704270327097407340
private theorem box28422_6_gram20_checked : box28422_6_gram20.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box28422_6_gram20_run (by decide +kernel)

private def box28422_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram19_right.bind (run row28422Orientation.signs 32 0x216565b352b3b253b38282b15391b2815261b32163a9619795b6b296b1a5b983a6537632b281657163718271b321ba90b3986197a087b296a6b5b1a5a893b0627632957165716371b061b9a0ba90a94061976097a087b1a5a893928321736072b0627632987163719271b0619731ba907190a94061976097a087b1a5b084a8936072763263718271b451b0519731ba907190a9406197a087b1a5b084a893849376325091987195716371b451b05197316521a1907190a9406197a087b1a5a89376925491509198719571b47192719731a1907190a940713021306120a087a07475a352a3a8939283a273827321738073987197315290927032709740734071307320))).map Grid.toRows)
private def box28422_6_gram21_run0 : Option (Grid 12) := box28422_6_gram21_run0Rows.map Grid.ofRows
private theorem box28422_6_gram21_run0_eq : (box28422_6_gram19_right.bind (run row28422Orientation.signs 32 0x216565b352b3b253b38282b15391b2815261b32163a9619795b6b296b1a5b983a6537632b281657163718271b321ba90b3986197a087b296a6b5b1a5a893b0627632957165716371b061b9a0ba90a94061976097a087b1a5a893928321736072b0627632987163719271b0619731ba907190a94061976097a087b1a5b084a8936072763263718271b451b0519731ba907190a9406197a087b1a5b084a893849376325091987195716371b451b05197316521a1907190a9406197a087b1a5a89376925491509198719571b47192719731a1907190a940713021306120a087a07475a352a3a8939283a273827321738073987197315290927032709740734071307320)) = box28422_6_gram21_run0 := by decide +kernel

private def box28422_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram21_run0.bind (run row28422Orientation.signs 32 0x216565b352b3b253b38282b15391b2815261b32163a9619795b6b296b1a5b983a6537632b281657163718271b321ba90b3986197a087b296a6b5b1a5a893b0627632957165716371b061b9a0ba90a94061976097a087b1a5a893928321736072b0627632987163719271b0619731ba907190a94061976097a087b1a5b084a8936072763263718271b451b0519731ba907190a9406197a087b1a5b084a893849376325091987195716371b451b05197316521a1907190a9406197a087b1a5a8937692))).map Grid.toRows)
private def box28422_6_gram21_run32 : Option (Grid 12) := box28422_6_gram21_run32Rows.map Grid.ofRows
private theorem box28422_6_gram21_run32_eq : (box28422_6_gram21_run0.bind (run row28422Orientation.signs 32 0x216565b352b3b253b38282b15391b2815261b32163a9619795b6b296b1a5b983a6537632b281657163718271b321ba90b3986197a087b296a6b5b1a5a893b0627632957165716371b061b9a0ba90a94061976097a087b1a5a893928321736072b0627632987163719271b0619731ba907190a94061976097a087b1a5b084a8936072763263718271b451b0519731ba907190a9406197a087b1a5b084a893849376325091987195716371b451b05197316521a1907190a9406197a087b1a5a8937692)) = box28422_6_gram21_run32 := by decide +kernel

private def box28422_6_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram21_run32.bind (run row28422Orientation.signs 32 0x216565b352b3b253b38282b15391b2815261b32163a9619795b6b296b1a5b983a6537632b281657163718271b321ba90b3986197a087b296a6b5b1a5a893b0627632957165716371b061b9a0ba90a94061976097a087b1a5a893928321736072b0627632987163719271b0619731ba907190a94061976097a087b1a5b084a8936072))).map Grid.toRows)
private def box28422_6_gram21_run64 : Option (Grid 12) := box28422_6_gram21_run64Rows.map Grid.ofRows
private theorem box28422_6_gram21_run64_eq : (box28422_6_gram21_run32.bind (run row28422Orientation.signs 32 0x216565b352b3b253b38282b15391b2815261b32163a9619795b6b296b1a5b983a6537632b281657163718271b321ba90b3986197a087b296a6b5b1a5a893b0627632957165716371b061b9a0ba90a94061976097a087b1a5a893928321736072b0627632987163719271b0619731ba907190a94061976097a087b1a5b084a8936072)) = box28422_6_gram21_run64 := by decide +kernel

private def box28422_6_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram21_run64.bind (run row28422Orientation.signs 32 0x216565b352b3b253b38282b15391b2815261b32163a9619795b6b296b1a5b983a6537632b281657163718271b321ba90b3986197a087b296a6b5b1a5a893b0627632))).map Grid.toRows)
private def box28422_6_gram21_run96 : Option (Grid 12) := box28422_6_gram21_run96Rows.map Grid.ofRows
private theorem box28422_6_gram21_run96_eq : (box28422_6_gram21_run64.bind (run row28422Orientation.signs 32 0x216565b352b3b253b38282b15391b2815261b32163a9619795b6b296b1a5b983a6537632b281657163718271b321ba90b3986197a087b296a6b5b1a5a893b0627632)) = box28422_6_gram21_run96 := by decide +kernel

private def box28422_6_gram21_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_6_gram21_run96.bind (run row28422Orientation.signs 1 0x2165))).map Grid.toRows)
private def box28422_6_gram21_run128 : Option (Grid 12) := box28422_6_gram21_run128Rows.map Grid.ofRows
private theorem box28422_6_gram21_run128_eq : (box28422_6_gram21_run96.bind (run row28422Orientation.signs 1 0x2165)) = box28422_6_gram21_run128 := by decide +kernel

private theorem box28422_6_gram21_run : box28422_6_gram19_right.bind (run row28422Orientation.signs 129 0x216565b352b3b253b38282b15391b2815261b32163a9619795b6b296b1a5b983a6537632b281657163718271b321ba90b3986197a087b296a6b5b1a5a893b0627632957165716371b061b9a0ba90a94061976097a087b1a5a893928321736072b0627632987163719271b0619731ba907190a94061976097a087b1a5b084a8936072763263718271b451b0519731ba907190a9406197a087b1a5b084a893849376325091987195716371b451b05197316521a1907190a9406197a087b1a5a89376925491509198719571b47192719731a1907190a940713021306120a087a07475a352a3a8939283a273827321738073987197315290927032709740734071307320) = box28422_6_gram21_run128 :=
  run_from_eq row28422Orientation.signs 32 97 0x216565b352b3b253b38282b15391b2815261b32163a9619795b6b296b1a5b983a6537632b281657163718271b321ba90b3986197a087b296a6b5b1a5a893b0627632957165716371b061b9a0ba90a94061976097a087b1a5a893928321736072b0627632987163719271b0619731ba907190a94061976097a087b1a5b084a8936072763263718271b451b0519731ba907190a9406197a087b1a5b084a893849376325091987195716371b451b05197316521a1907190a9406197a087b1a5a89376925491509198719571b47192719731a1907190a940713021306120a087a07475a352a3a8939283a273827321738073987197315290927032709740734071307320 box28422_6_gram21_run0_eq (run_from_eq row28422Orientation.signs 32 65 0x216565b352b3b253b38282b15391b2815261b32163a9619795b6b296b1a5b983a6537632b281657163718271b321ba90b3986197a087b296a6b5b1a5a893b0627632957165716371b061b9a0ba90a94061976097a087b1a5a893928321736072b0627632987163719271b0619731ba907190a94061976097a087b1a5b084a8936072763263718271b451b0519731ba907190a9406197a087b1a5b084a893849376325091987195716371b451b05197316521a1907190a9406197a087b1a5a8937692 box28422_6_gram21_run32_eq (run_from_eq row28422Orientation.signs 32 33 0x216565b352b3b253b38282b15391b2815261b32163a9619795b6b296b1a5b983a6537632b281657163718271b321ba90b3986197a087b296a6b5b1a5a893b0627632957165716371b061b9a0ba90a94061976097a087b1a5a893928321736072b0627632987163719271b0619731ba907190a94061976097a087b1a5b084a8936072 box28422_6_gram21_run64_eq (run_from_eq row28422Orientation.signs 32 1 0x216565b352b3b253b38282b15391b2815261b32163a9619795b6b296b1a5b983a6537632b281657163718271b321ba90b3986197a087b296a6b5b1a5a893b0627632 box28422_6_gram21_run96_eq (box28422_6_gram21_run128_eq))))

def box28422_6_gram21 : Tree 12 := .close 129 0x216565b352b3b253b38282b15391b2815261b32163a9619795b6b296b1a5b983a6537632b281657163718271b321ba90b3986197a087b296a6b5b1a5a893b0627632957165716371b061b9a0ba90a94061976097a087b1a5a893928321736072b0627632987163719271b0619731ba907190a94061976097a087b1a5b084a8936072763263718271b451b0519731ba907190a9406197a087b1a5b084a893849376325091987195716371b451b05197316521a1907190a9406197a087b1a5a89376925491509198719571b47192719731a1907190a940713021306120a087a07475a352a3a8939283a273827321738073987197315290927032709740734071307320
private theorem box28422_6_gram21_checked : box28422_6_gram21.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box28422_6_gram21_run (by decide +kernel)

def box28422_6_gram19 : Tree 12 := .split 17 0xb051509175a45491a940a08795a3a893a940a087a893a940a087a893a940a087a893 0 7 (194729570336976) box28422_6_gram20 box28422_6_gram21
private theorem box28422_6_gram19_checked : box28422_6_gram19.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box28422_6_gram19_run box28422_6_gram19_left_eq box28422_6_gram19_right_eq box28422_6_gram20_checked box28422_6_gram21_checked

def box28422_6_gram17 : Tree 12 := .split 10 0x97814231423071302130a9743270974073407320 4 7 (-135606158175733) box28422_6_gram18 box28422_6_gram19
private theorem box28422_6_gram17_checked : box28422_6_gram17.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box28422_6_gram17_run box28422_6_gram17_left_eq box28422_6_gram17_right_eq box28422_6_gram18_checked box28422_6_gram19_checked

def box28422_6_gram13 : Tree 12 := .split 0 0x0 0 7 (183085206186909) box28422_6_gram14 box28422_6_gram17
private theorem box28422_6_gram13_checked : box28422_6_gram13.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box28422_6_gram13_run box28422_6_gram13_left_eq box28422_6_gram13_right_eq box28422_6_gram14_checked box28422_6_gram17_checked

def box28422_6_gram11 : Tree 12 := .split 4 0x9781719097817190 4 7 (-157993295064954) box28422_6_gram12 box28422_6_gram13
private theorem box28422_6_gram11_checked : box28422_6_gram11.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box28422_6_gram11_run box28422_6_gram11_left_eq box28422_6_gram11_right_eq box28422_6_gram12_checked box28422_6_gram13_checked

def box28422_6_gram7 : Tree 12 := .split 1 0x97a4 0 7 (159796477886776) box28422_6_gram8 box28422_6_gram11
theorem box28422_6_gram7_checked : box28422_6_gram7.checkToFrom row28422Orientation.signs (fun _ => false) box28422_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box28422_6_gram7_run box28422_6_gram7_left_eq box28422_6_gram7_right_eq box28422_6_gram8_checked box28422_6_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
