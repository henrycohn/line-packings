module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box08.Bounds

/-! # Gram checks for row 28422 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28422_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram6_left.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box28422_8_gram7_run0 : Option (Grid 12) := box28422_8_gram7_run0Rows.map Grid.ofRows
private theorem box28422_8_gram7_run0_eq : (box28422_8_gram6_left.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_8_gram7_run0 := by decide +kernel

private theorem box28422_8_gram7_run : box28422_8_gram6_left.bind (run row28422Orientation.signs 1 0x97a4) = box28422_8_gram7_run0 :=
  box28422_8_gram7_run0_eq

private def box28422_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram7_run0 0 0 0 7 (160892363325204) false).map Grid.toRows)
private def box28422_8_gram7_left : Option (Grid 12) := box28422_8_gram7_leftRows.map Grid.ofRows
private theorem box28422_8_gram7_left_eq : splitChild? row28422Orientation.signs box28422_8_gram7_run0 0 0 0 7 (160892363325204) false = box28422_8_gram7_left := by decide +kernel

private def box28422_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram7_run0 0 0 0 7 (160892363325204) true).map Grid.toRows)
private def box28422_8_gram7_right : Option (Grid 12) := box28422_8_gram7_rightRows.map Grid.ofRows
private theorem box28422_8_gram7_right_eq : splitChild? row28422Orientation.signs box28422_8_gram7_run0 0 0 0 7 (160892363325204) true = box28422_8_gram7_right := by decide +kernel

private def box28422_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram7_left.bind (run row28422Orientation.signs 2 0x97817130))).map Grid.toRows)
private def box28422_8_gram8_run0 : Option (Grid 12) := box28422_8_gram8_run0Rows.map Grid.ofRows
private theorem box28422_8_gram8_run0_eq : (box28422_8_gram7_left.bind (run row28422Orientation.signs 2 0x97817130)) = box28422_8_gram8_run0 := by decide +kernel

private theorem box28422_8_gram8_run : box28422_8_gram7_left.bind (run row28422Orientation.signs 2 0x97817130) = box28422_8_gram8_run0 :=
  box28422_8_gram8_run0_eq

private def box28422_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram8_run0 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box28422_8_gram8_left : Option (Grid 12) := box28422_8_gram8_leftRows.map Grid.ofRows
private theorem box28422_8_gram8_left_eq : splitChild? row28422Orientation.signs box28422_8_gram8_run0 0 0 4 7 (-160892363325204) false = box28422_8_gram8_left := by decide +kernel

private def box28422_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram8_run0 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box28422_8_gram8_right : Option (Grid 12) := box28422_8_gram8_rightRows.map Grid.ofRows
private theorem box28422_8_gram8_right_eq : splitChild? row28422Orientation.signs box28422_8_gram8_run0 0 0 4 7 (-160892363325204) true = box28422_8_gram8_right := by decide +kernel

private def box28422_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram8_left.bind (run row28422Orientation.signs 25 0x71b5b781b19898a7b1a5ba75718475a3a89384938193719398737391b7817190a940a197a09797a4a0947184a97497817190))).map Grid.toRows)
private def box28422_8_gram9_run0 : Option (Grid 12) := box28422_8_gram9_run0Rows.map Grid.ofRows
private theorem box28422_8_gram9_run0_eq : (box28422_8_gram8_left.bind (run row28422Orientation.signs 25 0x71b5b781b19898a7b1a5ba75718475a3a89384938193719398737391b7817190a940a197a09797a4a0947184a97497817190)) = box28422_8_gram9_run0 := by decide +kernel

private theorem box28422_8_gram9_run : box28422_8_gram8_left.bind (run row28422Orientation.signs 25 0x71b5b781b19898a7b1a5ba75718475a3a89384938193719398737391b7817190a940a197a09797a4a0947184a97497817190) = box28422_8_gram9_run0 :=
  box28422_8_gram9_run0_eq

def box28422_8_gram9 : Tree 12 := .close 25 0x71b5b781b19898a7b1a5ba75718475a3a89384938193719398737391b7817190a940a197a09797a4a0947184a97497817190
private theorem box28422_8_gram9_checked : box28422_8_gram9.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box28422_8_gram9_run (by decide +kernel)

private def box28422_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram8_right.bind (run row28422Orientation.signs 32 0x976595a375a36573769273919571537197a073a092a071909270a9409740a340734063a971a970a9a697a297a197a09775a376927391a09197a0a940a340a09797a471a4a194a094a974719092709740))).map Grid.toRows)
private def box28422_8_gram10_run0 : Option (Grid 12) := box28422_8_gram10_run0Rows.map Grid.ofRows
private theorem box28422_8_gram10_run0_eq : (box28422_8_gram8_right.bind (run row28422Orientation.signs 32 0x976595a375a36573769273919571537197a073a092a071909270a9409740a340734063a971a970a9a697a297a197a09775a376927391a09197a0a940a340a09797a471a4a194a094a974719092709740)) = box28422_8_gram10_run0 := by decide +kernel

private def box28422_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram10_run0.bind (run row28422Orientation.signs 8 0x976595a375a365737692739195715371))).map Grid.toRows)
private def box28422_8_gram10_run32 : Option (Grid 12) := box28422_8_gram10_run32Rows.map Grid.ofRows
private theorem box28422_8_gram10_run32_eq : (box28422_8_gram10_run0.bind (run row28422Orientation.signs 8 0x976595a375a365737692739195715371)) = box28422_8_gram10_run32 := by decide +kernel

private theorem box28422_8_gram10_run : box28422_8_gram8_right.bind (run row28422Orientation.signs 40 0x976595a375a36573769273919571537197a073a092a071909270a9409740a340734063a971a970a9a697a297a197a09775a376927391a09197a0a940a340a09797a471a4a194a094a974719092709740) = box28422_8_gram10_run32 :=
  run_from_eq row28422Orientation.signs 32 8 0x976595a375a36573769273919571537197a073a092a071909270a9409740a340734063a971a970a9a697a297a197a09775a376927391a09197a0a940a340a09797a471a4a194a094a974719092709740 box28422_8_gram10_run0_eq (box28422_8_gram10_run32_eq)

def box28422_8_gram10 : Tree 12 := .close 40 0x976595a375a36573769273919571537197a073a092a071909270a9409740a340734063a971a970a9a697a297a197a09775a376927391a09197a0a940a340a09797a471a4a194a094a974719092709740
private theorem box28422_8_gram10_checked : box28422_8_gram10.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box28422_8_gram10_run (by decide +kernel)

def box28422_8_gram8 : Tree 12 := .split 2 0x97817130 4 7 (-160892363325204) box28422_8_gram9 box28422_8_gram10
private theorem box28422_8_gram8_checked : box28422_8_gram8.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box28422_8_gram8_run box28422_8_gram8_left_eq box28422_8_gram8_right_eq box28422_8_gram9_checked box28422_8_gram10_checked

private def box28422_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram7_right.bind (run row28422Orientation.signs 3 0x978171907184))).map Grid.toRows)
private def box28422_8_gram11_run0 : Option (Grid 12) := box28422_8_gram11_run0Rows.map Grid.ofRows
private theorem box28422_8_gram11_run0_eq : (box28422_8_gram7_right.bind (run row28422Orientation.signs 3 0x978171907184)) = box28422_8_gram11_run0 := by decide +kernel

private theorem box28422_8_gram11_run : box28422_8_gram7_right.bind (run row28422Orientation.signs 3 0x978171907184) = box28422_8_gram11_run0 :=
  box28422_8_gram11_run0_eq

private def box28422_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram11_run0 0 0 4 7 (-157485309082773) false).map Grid.toRows)
private def box28422_8_gram11_left : Option (Grid 12) := box28422_8_gram11_leftRows.map Grid.ofRows
private theorem box28422_8_gram11_left_eq : splitChild? row28422Orientation.signs box28422_8_gram11_run0 0 0 4 7 (-157485309082773) false = box28422_8_gram11_left := by decide +kernel

private def box28422_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram11_run0 0 0 4 7 (-157485309082773) true).map Grid.toRows)
private def box28422_8_gram11_right : Option (Grid 12) := box28422_8_gram11_rightRows.map Grid.ofRows
private theorem box28422_8_gram11_right_eq : splitChild? row28422Orientation.signs box28422_8_gram11_run0 0 0 4 7 (-157485309082773) true = box28422_8_gram11_right := by decide +kernel

private def box28422_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram11_left.bind (run row28422Orientation.signs 32 0xba51ba90a940b198b098a197a097b087b1a5ba7597a4718475a384937391a0917091b7819781748171909780a9409840974084308130a197a09771847084a9748074849397817481987171909740))).map Grid.toRows)
private def box28422_8_gram12_run0 : Option (Grid 12) := box28422_8_gram12_run0Rows.map Grid.ofRows
private theorem box28422_8_gram12_run0_eq : (box28422_8_gram11_left.bind (run row28422Orientation.signs 32 0xba51ba90a940b198b098a197a097b087b1a5ba7597a4718475a384937391a0917091b7819781748171909780a9409840974084308130a197a09771847084a9748074849397817481987171909740)) = box28422_8_gram12_run0 := by decide +kernel

private def box28422_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram12_run0.bind (run row28422Orientation.signs 7 0xba51ba90a940b198b098a197a097))).map Grid.toRows)
private def box28422_8_gram12_run32 : Option (Grid 12) := box28422_8_gram12_run32Rows.map Grid.ofRows
private theorem box28422_8_gram12_run32_eq : (box28422_8_gram12_run0.bind (run row28422Orientation.signs 7 0xba51ba90a940b198b098a197a097)) = box28422_8_gram12_run32 := by decide +kernel

private theorem box28422_8_gram12_run : box28422_8_gram11_left.bind (run row28422Orientation.signs 39 0xba51ba90a940b198b098a197a097b087b1a5ba7597a4718475a384937391a0917091b7819781748171909780a9409840974084308130a197a09771847084a9748074849397817481987171909740) = box28422_8_gram12_run32 :=
  run_from_eq row28422Orientation.signs 32 7 0xba51ba90a940b198b098a197a097b087b1a5ba7597a4718475a384937391a0917091b7819781748171909780a9409840974084308130a197a09771847084a9748074849397817481987171909740 box28422_8_gram12_run0_eq (box28422_8_gram12_run32_eq)

def box28422_8_gram12 : Tree 12 := .close 39 0xba51ba90a940b198b098a197a097b087b1a5ba7597a4718475a384937391a0917091b7819781748171909780a9409840974084308130a197a09771847084a9748074849397817481987171909740
private theorem box28422_8_gram12_checked : box28422_8_gram12.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box28422_8_gram12_run (by decide +kernel)

private theorem box28422_8_gram13_run : box28422_8_gram11_right.bind (run row28422Orientation.signs 0 0x0) = box28422_8_gram11_right :=
  run_from_zero row28422Orientation.signs 0 box28422_8_gram11_right

private def box28422_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram11_right 0 0 0 7 (184002584813056) false).map Grid.toRows)
private def box28422_8_gram13_left : Option (Grid 12) := box28422_8_gram13_leftRows.map Grid.ofRows
private theorem box28422_8_gram13_left_eq : splitChild? row28422Orientation.signs box28422_8_gram11_right 0 0 0 7 (184002584813056) false = box28422_8_gram13_left := by decide +kernel

private def box28422_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram11_right 0 0 0 7 (184002584813056) true).map Grid.toRows)
private def box28422_8_gram13_right : Option (Grid 12) := box28422_8_gram13_rightRows.map Grid.ofRows
private theorem box28422_8_gram13_right_eq : splitChild? row28422Orientation.signs box28422_8_gram11_right 0 0 0 7 (184002584813056) true = box28422_8_gram13_right := by decide +kernel

private def box28422_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram13_left.bind (run row28422Orientation.signs 16 0x75a45491b1a595a3a190a940a097a9402130a097a094a9749781719032707340))).map Grid.toRows)
private def box28422_8_gram14_run0 : Option (Grid 12) := box28422_8_gram14_run0Rows.map Grid.ofRows
private theorem box28422_8_gram14_run0_eq : (box28422_8_gram13_left.bind (run row28422Orientation.signs 16 0x75a45491b1a595a3a190a940a097a9402130a097a094a9749781719032707340)) = box28422_8_gram14_run0 := by decide +kernel

private theorem box28422_8_gram14_run : box28422_8_gram13_left.bind (run row28422Orientation.signs 16 0x75a45491b1a595a3a190a940a097a9402130a097a094a9749781719032707340) = box28422_8_gram14_run0 :=
  box28422_8_gram14_run0_eq

private def box28422_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram14_run0 0 0 4 7 (-136078614716137) false).map Grid.toRows)
private def box28422_8_gram14_left : Option (Grid 12) := box28422_8_gram14_leftRows.map Grid.ofRows
private theorem box28422_8_gram14_left_eq : splitChild? row28422Orientation.signs box28422_8_gram14_run0 0 0 4 7 (-136078614716137) false = box28422_8_gram14_left := by decide +kernel

private def box28422_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram14_run0 0 0 4 7 (-136078614716137) true).map Grid.toRows)
private def box28422_8_gram14_right : Option (Grid 12) := box28422_8_gram14_rightRows.map Grid.ofRows
private theorem box28422_8_gram14_right_eq : splitChild? row28422Orientation.signs box28422_8_gram14_run0 0 0 4 7 (-136078614716137) true = box28422_8_gram14_right := by decide +kernel

private def box28422_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram14_left.bind (run row28422Orientation.signs 32 0x71b5b1a57194b18475a38493b791b781b481ba90b49073907190972098a792b6b296b1a5b084a893b4938493ba91b491b091b981b97198a7b3a5b1a5ba91b781b1a5ba90b084a89384938043b471b451b05192a0a940b39898a7a097b1a5a8938493a2735491509197819571ba90a1907190a94098a7a097b084a8938493a09180919781b471b451b0517190a94098a7a097a8935491a0915091978198719571a1907190a940a09797a471a4a27475a39781423171904270974073407140))).map Grid.toRows)
private def box28422_8_gram15_run0 : Option (Grid 12) := box28422_8_gram15_run0Rows.map Grid.ofRows
private theorem box28422_8_gram15_run0_eq : (box28422_8_gram14_left.bind (run row28422Orientation.signs 32 0x71b5b1a57194b18475a38493b791b781b481ba90b49073907190972098a792b6b296b1a5b084a893b4938493ba91b491b091b981b97198a7b3a5b1a5ba91b781b1a5ba90b084a89384938043b471b451b05192a0a940b39898a7a097b1a5a8938493a2735491509197819571ba90a1907190a94098a7a097b084a8938493a09180919781b471b451b0517190a94098a7a097a8935491a0915091978198719571a1907190a940a09797a471a4a27475a39781423171904270974073407140)) = box28422_8_gram15_run0 := by decide +kernel

private def box28422_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram15_run0.bind (run row28422Orientation.signs 32 0x71b5b1a57194b18475a38493b791b781b481ba90b49073907190972098a792b6b296b1a5b084a893b4938493ba91b491b091b981b97198a7b3a5b1a5ba91b781b1a5ba90b084a89384938043b471b451b05192a0a940b39898a7a097b1a5a8938493a2735491509197819571ba90a1907190a94098a7a097b084a8938493))).map Grid.toRows)
private def box28422_8_gram15_run32 : Option (Grid 12) := box28422_8_gram15_run32Rows.map Grid.ofRows
private theorem box28422_8_gram15_run32_eq : (box28422_8_gram15_run0.bind (run row28422Orientation.signs 32 0x71b5b1a57194b18475a38493b791b781b481ba90b49073907190972098a792b6b296b1a5b084a893b4938493ba91b491b091b981b97198a7b3a5b1a5ba91b781b1a5ba90b084a89384938043b471b451b05192a0a940b39898a7a097b1a5a8938493a2735491509197819571ba90a1907190a94098a7a097b084a8938493)) = box28422_8_gram15_run32 := by decide +kernel

private def box28422_8_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram15_run32.bind (run row28422Orientation.signs 31 0x71b5b1a57194b18475a38493b791b781b481ba90b49073907190972098a792b6b296b1a5b084a893b4938493ba91b491b091b981b97198a7b3a5b1a5ba91))).map Grid.toRows)
private def box28422_8_gram15_run64 : Option (Grid 12) := box28422_8_gram15_run64Rows.map Grid.ofRows
private theorem box28422_8_gram15_run64_eq : (box28422_8_gram15_run32.bind (run row28422Orientation.signs 31 0x71b5b1a57194b18475a38493b791b781b481ba90b49073907190972098a792b6b296b1a5b084a893b4938493ba91b491b091b981b97198a7b3a5b1a5ba91)) = box28422_8_gram15_run64 := by decide +kernel

private theorem box28422_8_gram15_run : box28422_8_gram14_left.bind (run row28422Orientation.signs 95 0x71b5b1a57194b18475a38493b791b781b481ba90b49073907190972098a792b6b296b1a5b084a893b4938493ba91b491b091b981b97198a7b3a5b1a5ba91b781b1a5ba90b084a89384938043b471b451b05192a0a940b39898a7a097b1a5a8938493a2735491509197819571ba90a1907190a94098a7a097b084a8938493a09180919781b471b451b0517190a94098a7a097a8935491a0915091978198719571a1907190a940a09797a471a4a27475a39781423171904270974073407140) = box28422_8_gram15_run64 :=
  run_from_eq row28422Orientation.signs 32 63 0x71b5b1a57194b18475a38493b791b781b481ba90b49073907190972098a792b6b296b1a5b084a893b4938493ba91b491b091b981b97198a7b3a5b1a5ba91b781b1a5ba90b084a89384938043b471b451b05192a0a940b39898a7a097b1a5a8938493a2735491509197819571ba90a1907190a94098a7a097b084a8938493a09180919781b471b451b0517190a94098a7a097a8935491a0915091978198719571a1907190a940a09797a471a4a27475a39781423171904270974073407140 box28422_8_gram15_run0_eq (run_from_eq row28422Orientation.signs 32 31 0x71b5b1a57194b18475a38493b791b781b481ba90b49073907190972098a792b6b296b1a5b084a893b4938493ba91b491b091b981b97198a7b3a5b1a5ba91b781b1a5ba90b084a89384938043b471b451b05192a0a940b39898a7a097b1a5a8938493a2735491509197819571ba90a1907190a94098a7a097b084a8938493 box28422_8_gram15_run32_eq (box28422_8_gram15_run64_eq))

def box28422_8_gram15 : Tree 12 := .close 95 0x71b5b1a57194b18475a38493b791b781b481ba90b49073907190972098a792b6b296b1a5b084a893b4938493ba91b491b091b981b97198a7b3a5b1a5ba91b781b1a5ba90b084a89384938043b471b451b05192a0a940b39898a7a097b1a5a8938493a2735491509197819571ba90a1907190a94098a7a097b084a8938493a09180919781b471b451b0517190a94098a7a097a8935491a0915091978198719571a1907190a940a09797a471a4a27475a39781423171904270974073407140
private theorem box28422_8_gram15_checked : box28422_8_gram15.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box28422_8_gram15_run (by decide +kernel)

private def box28422_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram14_right.bind (run row28422Orientation.signs 32 0x951050a995b665a3a653654354a15041b9a0a6906490a190a94064a963a9a697a097b08454a360727632b471b451b0515041a940a340762063a960a9a697a097b1a57692607254a1a091a940a140a09792703270974073407140))).map Grid.toRows)
private def box28422_8_gram16_run0 : Option (Grid 12) := box28422_8_gram16_run0Rows.map Grid.ofRows
private theorem box28422_8_gram16_run0_eq : (box28422_8_gram14_right.bind (run row28422Orientation.signs 32 0x951050a995b665a3a653654354a15041b9a0a6906490a190a94064a963a9a697a097b08454a360727632b471b451b0515041a940a340762063a960a9a697a097b1a57692607254a1a091a940a140a09792703270974073407140)) = box28422_8_gram16_run0 := by decide +kernel

private def box28422_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram16_run0.bind (run row28422Orientation.signs 13 0x951050a995b665a3a653654354a15041b9a0a6906490a190a940))).map Grid.toRows)
private def box28422_8_gram16_run32 : Option (Grid 12) := box28422_8_gram16_run32Rows.map Grid.ofRows
private theorem box28422_8_gram16_run32_eq : (box28422_8_gram16_run0.bind (run row28422Orientation.signs 13 0x951050a995b665a3a653654354a15041b9a0a6906490a190a940)) = box28422_8_gram16_run32 := by decide +kernel

private theorem box28422_8_gram16_run : box28422_8_gram14_right.bind (run row28422Orientation.signs 45 0x951050a995b665a3a653654354a15041b9a0a6906490a190a94064a963a9a697a097b08454a360727632b471b451b0515041a940a340762063a960a9a697a097b1a57692607254a1a091a940a140a09792703270974073407140) = box28422_8_gram16_run32 :=
  run_from_eq row28422Orientation.signs 32 13 0x951050a995b665a3a653654354a15041b9a0a6906490a190a94064a963a9a697a097b08454a360727632b471b451b0515041a940a340762063a960a9a697a097b1a57692607254a1a091a940a140a09792703270974073407140 box28422_8_gram16_run0_eq (box28422_8_gram16_run32_eq)

def box28422_8_gram16 : Tree 12 := .close 45 0x951050a995b665a3a653654354a15041b9a0a6906490a190a94064a963a9a697a097b08454a360727632b471b451b0515041a940a340762063a960a9a697a097b1a57692607254a1a091a940a140a09792703270974073407140
private theorem box28422_8_gram16_checked : box28422_8_gram16.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box28422_8_gram16_run (by decide +kernel)

def box28422_8_gram14 : Tree 12 := .split 16 0x75a45491b1a595a3a190a940a097a9402130a097a094a9749781719032707340 4 7 (-136078614716137) box28422_8_gram15 box28422_8_gram16
private theorem box28422_8_gram14_checked : box28422_8_gram14.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box28422_8_gram14_run box28422_8_gram14_left_eq box28422_8_gram14_right_eq box28422_8_gram15_checked box28422_8_gram16_checked

private def box28422_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram13_right.bind (run row28422Orientation.signs 10 0x6190423021309283978182703270734071307320))).map Grid.toRows)
private def box28422_8_gram17_run0 : Option (Grid 12) := box28422_8_gram17_run0Rows.map Grid.ofRows
private theorem box28422_8_gram17_run0_eq : (box28422_8_gram13_right.bind (run row28422Orientation.signs 10 0x6190423021309283978182703270734071307320)) = box28422_8_gram17_run0 := by decide +kernel

private theorem box28422_8_gram17_run : box28422_8_gram13_right.bind (run row28422Orientation.signs 10 0x6190423021309283978182703270734071307320) = box28422_8_gram17_run0 :=
  box28422_8_gram17_run0_eq

private def box28422_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram17_run0 0 0 4 7 (-136078614716137) false).map Grid.toRows)
private def box28422_8_gram17_left : Option (Grid 12) := box28422_8_gram17_leftRows.map Grid.ofRows
private theorem box28422_8_gram17_left_eq : splitChild? row28422Orientation.signs box28422_8_gram17_run0 0 0 4 7 (-136078614716137) false = box28422_8_gram17_left := by decide +kernel

private def box28422_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram17_run0 0 0 4 7 (-136078614716137) true).map Grid.toRows)
private def box28422_8_gram17_right : Option (Grid 12) := box28422_8_gram17_rightRows.map Grid.ofRows
private theorem box28422_8_gram17_right_eq : splitChild? row28422Orientation.signs box28422_8_gram17_run0 0 0 4 7 (-136078614716137) true = box28422_8_gram17_right := by decide +kernel

private def box28422_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram17_left.bind (run row28422Orientation.signs 32 0x605252616051504165215021213032106197529652a39283a273217397437143763254919571657154716371927182717621719097407340213032106197719475a382732173974376927032978192717590529071909270327097407340))).map Grid.toRows)
private def box28422_8_gram18_run0 : Option (Grid 12) := box28422_8_gram18_run0Rows.map Grid.ofRows
private theorem box28422_8_gram18_run0_eq : (box28422_8_gram17_left.bind (run row28422Orientation.signs 32 0x605252616051504165215021213032106197529652a39283a273217397437143763254919571657154716371927182717621719097407340213032106197719475a382732173974376927032978192717590529071909270327097407340)) = box28422_8_gram18_run0 := by decide +kernel

private def box28422_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram18_run0.bind (run row28422Orientation.signs 15 0x605252616051504165215021213032106197529652a39283a27321739743))).map Grid.toRows)
private def box28422_8_gram18_run32 : Option (Grid 12) := box28422_8_gram18_run32Rows.map Grid.ofRows
private theorem box28422_8_gram18_run32_eq : (box28422_8_gram18_run0.bind (run row28422Orientation.signs 15 0x605252616051504165215021213032106197529652a39283a27321739743)) = box28422_8_gram18_run32 := by decide +kernel

private theorem box28422_8_gram18_run : box28422_8_gram17_left.bind (run row28422Orientation.signs 47 0x605252616051504165215021213032106197529652a39283a273217397437143763254919571657154716371927182717621719097407340213032106197719475a382732173974376927032978192717590529071909270327097407340) = box28422_8_gram18_run32 :=
  run_from_eq row28422Orientation.signs 32 15 0x605252616051504165215021213032106197529652a39283a273217397437143763254919571657154716371927182717621719097407340213032106197719475a382732173974376927032978192717590529071909270327097407340 box28422_8_gram18_run0_eq (box28422_8_gram18_run32_eq)

def box28422_8_gram18 : Tree 12 := .close 47 0x605252616051504165215021213032106197529652a39283a273217397437143763254919571657154716371927182717621719097407340213032106197719475a382732173974376927032978192717590529071909270327097407340
private theorem box28422_8_gram18_checked : box28422_8_gram18.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box28422_8_gram18_run (by decide +kernel)

private def box28422_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram17_right.bind (run row28422Orientation.signs 4 0xa27495a34231a974))).map Grid.toRows)
private def box28422_8_gram19_run0 : Option (Grid 12) := box28422_8_gram19_run0Rows.map Grid.ofRows
private theorem box28422_8_gram19_run0_eq : (box28422_8_gram17_right.bind (run row28422Orientation.signs 4 0xa27495a34231a974)) = box28422_8_gram19_run0 := by decide +kernel

private theorem box28422_8_gram19_run : box28422_8_gram17_right.bind (run row28422Orientation.signs 4 0xa27495a34231a974) = box28422_8_gram19_run0 :=
  box28422_8_gram19_run0_eq

private def box28422_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram19_run0 0 0 0 7 (195557695556982) false).map Grid.toRows)
private def box28422_8_gram19_left : Option (Grid 12) := box28422_8_gram19_leftRows.map Grid.ofRows
private theorem box28422_8_gram19_left_eq : splitChild? row28422Orientation.signs box28422_8_gram19_run0 0 0 0 7 (195557695556982) false = box28422_8_gram19_left := by decide +kernel

private def box28422_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_8_gram19_run0 0 0 0 7 (195557695556982) true).map Grid.toRows)
private def box28422_8_gram19_right : Option (Grid 12) := box28422_8_gram19_rightRows.map Grid.ofRows
private theorem box28422_8_gram19_right_eq : splitChild? row28422Orientation.signs box28422_8_gram19_run0 0 0 0 7 (195557695556982) true = box28422_8_gram19_right := by decide +kernel

private def box28422_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram19_left.bind (run row28422Orientation.signs 32 0x21b821b7b796b296b1a5b9837632ba91b781b3a5b1a5ba906371b0616197a0976097b1a5607276326371ba90a190a9406197a097b0847642b471b451b05164906097b1a560725491a09150919571649775a39283769275328271a190a9402130a097a97452a384939283a2738073987182715290719092704270327097407340))).map Grid.toRows)
private def box28422_8_gram20_run0 : Option (Grid 12) := box28422_8_gram20_run0Rows.map Grid.ofRows
private theorem box28422_8_gram20_run0_eq : (box28422_8_gram19_left.bind (run row28422Orientation.signs 32 0x21b821b7b796b296b1a5b9837632ba91b781b3a5b1a5ba906371b0616197a0976097b1a5607276326371ba90a190a9406197a097b0847642b471b451b05164906097b1a560725491a09150919571649775a39283769275328271a190a9402130a097a97452a384939283a2738073987182715290719092704270327097407340)) = box28422_8_gram20_run0 := by decide +kernel

private def box28422_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram20_run0.bind (run row28422Orientation.signs 32 0x21b821b7b796b296b1a5b9837632ba91b781b3a5b1a5ba906371b0616197a0976097b1a5607276326371ba90a190a9406197a097b0847642b471b451b0516490))).map Grid.toRows)
private def box28422_8_gram20_run32 : Option (Grid 12) := box28422_8_gram20_run32Rows.map Grid.ofRows
private theorem box28422_8_gram20_run32_eq : (box28422_8_gram20_run0.bind (run row28422Orientation.signs 32 0x21b821b7b796b296b1a5b9837632ba91b781b3a5b1a5ba906371b0616197a0976097b1a5607276326371ba90a190a9406197a097b0847642b471b451b0516490)) = box28422_8_gram20_run32 := by decide +kernel

private theorem box28422_8_gram20_run : box28422_8_gram19_left.bind (run row28422Orientation.signs 64 0x21b821b7b796b296b1a5b9837632ba91b781b3a5b1a5ba906371b0616197a0976097b1a5607276326371ba90a190a9406197a097b0847642b471b451b05164906097b1a560725491a09150919571649775a39283769275328271a190a9402130a097a97452a384939283a2738073987182715290719092704270327097407340) = box28422_8_gram20_run32 :=
  run_from_eq row28422Orientation.signs 32 32 0x21b821b7b796b296b1a5b9837632ba91b781b3a5b1a5ba906371b0616197a0976097b1a5607276326371ba90a190a9406197a097b0847642b471b451b05164906097b1a560725491a09150919571649775a39283769275328271a190a9402130a097a97452a384939283a2738073987182715290719092704270327097407340 box28422_8_gram20_run0_eq (box28422_8_gram20_run32_eq)

def box28422_8_gram20 : Tree 12 := .close 64 0x21b821b7b796b296b1a5b9837632ba91b781b3a5b1a5ba906371b0616197a0976097b1a5607276326371ba90a190a9406197a097b0847642b471b451b05164906097b1a560725491a09150919571649775a39283769275328271a190a9402130a097a97452a384939283a2738073987182715290719092704270327097407340
private theorem box28422_8_gram20_checked : box28422_8_gram20.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box28422_8_gram20_run (by decide +kernel)

private def box28422_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram19_right.bind (run row28422Orientation.signs 32 0x9720921021b8b296b1a5b98392838271b321ba90b296b1a58273b062b061b9a0ba90a9402130321061976097a087b1a5a8939283827321736072b06276329871637192718271b0619731ba907190a9402130321061976097a087b1a5b084a893849321736072b0627632b4329871b47163719731ba90a1907190a9402130321061976097a087b084a893849321737632b4326371b05197317190a940421032106197a087a89321737692509198719571b47192719731a94071302130a097a974a074807475a39283827380739731759032709740734071307320))).map Grid.toRows)
private def box28422_8_gram21_run0 : Option (Grid 12) := box28422_8_gram21_run0Rows.map Grid.ofRows
private theorem box28422_8_gram21_run0_eq : (box28422_8_gram19_right.bind (run row28422Orientation.signs 32 0x9720921021b8b296b1a5b98392838271b321ba90b296b1a58273b062b061b9a0ba90a9402130321061976097a087b1a5a8939283827321736072b06276329871637192718271b0619731ba907190a9402130321061976097a087b1a5b084a893849321736072b0627632b4329871b47163719731ba90a1907190a9402130321061976097a087b084a893849321737632b4326371b05197317190a940421032106197a087a89321737692509198719571b47192719731a94071302130a097a974a074807475a39283827380739731759032709740734071307320)) = box28422_8_gram21_run0 := by decide +kernel

private def box28422_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram21_run0.bind (run row28422Orientation.signs 32 0x9720921021b8b296b1a5b98392838271b321ba90b296b1a58273b062b061b9a0ba90a9402130321061976097a087b1a5a8939283827321736072b06276329871637192718271b0619731ba907190a9402130321061976097a087b1a5b084a893849321736072b0627632b4329871b47163719731ba90a1907190a9402130321061976097a087b084a893849321737632b4326371b05197317190))).map Grid.toRows)
private def box28422_8_gram21_run32 : Option (Grid 12) := box28422_8_gram21_run32Rows.map Grid.ofRows
private theorem box28422_8_gram21_run32_eq : (box28422_8_gram21_run0.bind (run row28422Orientation.signs 32 0x9720921021b8b296b1a5b98392838271b321ba90b296b1a58273b062b061b9a0ba90a9402130321061976097a087b1a5a8939283827321736072b06276329871637192718271b0619731ba907190a9402130321061976097a087b1a5b084a893849321736072b0627632b4329871b47163719731ba90a1907190a9402130321061976097a087b084a893849321737632b4326371b05197317190)) = box28422_8_gram21_run32 := by decide +kernel

private def box28422_8_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram21_run32.bind (run row28422Orientation.signs 32 0x9720921021b8b296b1a5b98392838271b321ba90b296b1a58273b062b061b9a0ba90a9402130321061976097a087b1a5a8939283827321736072b06276329871637192718271b0619731ba907190a9402130321061976097a087))).map Grid.toRows)
private def box28422_8_gram21_run64 : Option (Grid 12) := box28422_8_gram21_run64Rows.map Grid.ofRows
private theorem box28422_8_gram21_run64_eq : (box28422_8_gram21_run32.bind (run row28422Orientation.signs 32 0x9720921021b8b296b1a5b98392838271b321ba90b296b1a58273b062b061b9a0ba90a9402130321061976097a087b1a5a8939283827321736072b06276329871637192718271b0619731ba907190a9402130321061976097a087)) = box28422_8_gram21_run64 := by decide +kernel

private def box28422_8_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_8_gram21_run64.bind (run row28422Orientation.signs 13 0x9720921021b8b296b1a5b98392838271b321ba90b296b1a58273))).map Grid.toRows)
private def box28422_8_gram21_run96 : Option (Grid 12) := box28422_8_gram21_run96Rows.map Grid.ofRows
private theorem box28422_8_gram21_run96_eq : (box28422_8_gram21_run64.bind (run row28422Orientation.signs 13 0x9720921021b8b296b1a5b98392838271b321ba90b296b1a58273)) = box28422_8_gram21_run96 := by decide +kernel

private theorem box28422_8_gram21_run : box28422_8_gram19_right.bind (run row28422Orientation.signs 109 0x9720921021b8b296b1a5b98392838271b321ba90b296b1a58273b062b061b9a0ba90a9402130321061976097a087b1a5a8939283827321736072b06276329871637192718271b0619731ba907190a9402130321061976097a087b1a5b084a893849321736072b0627632b4329871b47163719731ba90a1907190a9402130321061976097a087b084a893849321737632b4326371b05197317190a940421032106197a087a89321737692509198719571b47192719731a94071302130a097a974a074807475a39283827380739731759032709740734071307320) = box28422_8_gram21_run96 :=
  run_from_eq row28422Orientation.signs 32 77 0x9720921021b8b296b1a5b98392838271b321ba90b296b1a58273b062b061b9a0ba90a9402130321061976097a087b1a5a8939283827321736072b06276329871637192718271b0619731ba907190a9402130321061976097a087b1a5b084a893849321736072b0627632b4329871b47163719731ba90a1907190a9402130321061976097a087b084a893849321737632b4326371b05197317190a940421032106197a087a89321737692509198719571b47192719731a94071302130a097a974a074807475a39283827380739731759032709740734071307320 box28422_8_gram21_run0_eq (run_from_eq row28422Orientation.signs 32 45 0x9720921021b8b296b1a5b98392838271b321ba90b296b1a58273b062b061b9a0ba90a9402130321061976097a087b1a5a8939283827321736072b06276329871637192718271b0619731ba907190a9402130321061976097a087b1a5b084a893849321736072b0627632b4329871b47163719731ba90a1907190a9402130321061976097a087b084a893849321737632b4326371b05197317190 box28422_8_gram21_run32_eq (run_from_eq row28422Orientation.signs 32 13 0x9720921021b8b296b1a5b98392838271b321ba90b296b1a58273b062b061b9a0ba90a9402130321061976097a087b1a5a8939283827321736072b06276329871637192718271b0619731ba907190a9402130321061976097a087 box28422_8_gram21_run64_eq (box28422_8_gram21_run96_eq)))

def box28422_8_gram21 : Tree 12 := .close 109 0x9720921021b8b296b1a5b98392838271b321ba90b296b1a58273b062b061b9a0ba90a9402130321061976097a087b1a5a8939283827321736072b06276329871637192718271b0619731ba907190a9402130321061976097a087b1a5b084a893849321736072b0627632b4329871b47163719731ba90a1907190a9402130321061976097a087b084a893849321737632b4326371b05197317190a940421032106197a087a89321737692509198719571b47192719731a94071302130a097a974a074807475a39283827380739731759032709740734071307320
private theorem box28422_8_gram21_checked : box28422_8_gram21.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box28422_8_gram21_run (by decide +kernel)

def box28422_8_gram19 : Tree 12 := .split 4 0xa27495a34231a974 0 7 (195557695556982) box28422_8_gram20 box28422_8_gram21
private theorem box28422_8_gram19_checked : box28422_8_gram19.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box28422_8_gram19_run box28422_8_gram19_left_eq box28422_8_gram19_right_eq box28422_8_gram20_checked box28422_8_gram21_checked

def box28422_8_gram17 : Tree 12 := .split 10 0x6190423021309283978182703270734071307320 4 7 (-136078614716137) box28422_8_gram18 box28422_8_gram19
private theorem box28422_8_gram17_checked : box28422_8_gram17.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box28422_8_gram17_run box28422_8_gram17_left_eq box28422_8_gram17_right_eq box28422_8_gram18_checked box28422_8_gram19_checked

def box28422_8_gram13 : Tree 12 := .split 0 0x0 0 7 (184002584813056) box28422_8_gram14 box28422_8_gram17
private theorem box28422_8_gram13_checked : box28422_8_gram13.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box28422_8_gram13_run box28422_8_gram13_left_eq box28422_8_gram13_right_eq box28422_8_gram14_checked box28422_8_gram17_checked

def box28422_8_gram11 : Tree 12 := .split 3 0x978171907184 4 7 (-157485309082773) box28422_8_gram12 box28422_8_gram13
private theorem box28422_8_gram11_checked : box28422_8_gram11.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box28422_8_gram11_run box28422_8_gram11_left_eq box28422_8_gram11_right_eq box28422_8_gram12_checked box28422_8_gram13_checked

def box28422_8_gram7 : Tree 12 := .split 1 0x97a4 0 7 (160892363325204) box28422_8_gram8 box28422_8_gram11
theorem box28422_8_gram7_checked : box28422_8_gram7.checkToFrom row28422Orientation.signs (fun _ => false) box28422_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box28422_8_gram7_run box28422_8_gram7_left_eq box28422_8_gram7_right_eq box28422_8_gram8_checked box28422_8_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
