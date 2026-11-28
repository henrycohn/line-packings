module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box09.Bounds

/-! # Gram checks for row 28422 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28422_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram6_left.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box28422_9_gram7_run0 : Option (Grid 12) := box28422_9_gram7_run0Rows.map Grid.ofRows
private theorem box28422_9_gram7_run0_eq : (box28422_9_gram6_left.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_9_gram7_run0 := by decide +kernel

private theorem box28422_9_gram7_run : box28422_9_gram6_left.bind (run row28422Orientation.signs 1 0x97a4) = box28422_9_gram7_run0 :=
  box28422_9_gram7_run0_eq

private def box28422_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram7_run0 0 0 0 7 (161441033371359) false).map Grid.toRows)
private def box28422_9_gram7_left : Option (Grid 12) := box28422_9_gram7_leftRows.map Grid.ofRows
private theorem box28422_9_gram7_left_eq : splitChild? row28422Orientation.signs box28422_9_gram7_run0 0 0 0 7 (161441033371359) false = box28422_9_gram7_left := by decide +kernel

private def box28422_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram7_run0 0 0 0 7 (161441033371359) true).map Grid.toRows)
private def box28422_9_gram7_right : Option (Grid 12) := box28422_9_gram7_rightRows.map Grid.ofRows
private theorem box28422_9_gram7_right_eq : splitChild? row28422Orientation.signs box28422_9_gram7_run0 0 0 0 7 (161441033371359) true = box28422_9_gram7_right := by decide +kernel

private def box28422_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram7_left.bind (run row28422Orientation.signs 2 0x97817130))).map Grid.toRows)
private def box28422_9_gram8_run0 : Option (Grid 12) := box28422_9_gram8_run0Rows.map Grid.ofRows
private theorem box28422_9_gram8_run0_eq : (box28422_9_gram7_left.bind (run row28422Orientation.signs 2 0x97817130)) = box28422_9_gram8_run0 := by decide +kernel

private theorem box28422_9_gram8_run : box28422_9_gram7_left.bind (run row28422Orientation.signs 2 0x97817130) = box28422_9_gram8_run0 :=
  box28422_9_gram8_run0_eq

private def box28422_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram8_run0 0 0 4 7 (-161441033371360) false).map Grid.toRows)
private def box28422_9_gram8_left : Option (Grid 12) := box28422_9_gram8_leftRows.map Grid.ofRows
private theorem box28422_9_gram8_left_eq : splitChild? row28422Orientation.signs box28422_9_gram8_run0 0 0 4 7 (-161441033371360) false = box28422_9_gram8_left := by decide +kernel

private def box28422_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram8_run0 0 0 4 7 (-161441033371360) true).map Grid.toRows)
private def box28422_9_gram8_right : Option (Grid 12) := box28422_9_gram8_rightRows.map Grid.ofRows
private theorem box28422_9_gram8_right_eq : splitChild? row28422Orientation.signs box28422_9_gram8_run0 0 0 4 7 (-161441033371360) true = box28422_9_gram8_right := by decide +kernel

private def box28422_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram8_left.bind (run row28422Orientation.signs 15 0xa784a893a940a34098a7a09797817190a940a09797a4a094a97497817190))).map Grid.toRows)
private def box28422_9_gram9_run0 : Option (Grid 12) := box28422_9_gram9_run0Rows.map Grid.ofRows
private theorem box28422_9_gram9_run0_eq : (box28422_9_gram8_left.bind (run row28422Orientation.signs 15 0xa784a893a940a34098a7a09797817190a940a09797a4a094a97497817190)) = box28422_9_gram9_run0 := by decide +kernel

private theorem box28422_9_gram9_run : box28422_9_gram8_left.bind (run row28422Orientation.signs 15 0xa784a893a940a34098a7a09797817190a940a09797a4a094a97497817190) = box28422_9_gram9_run0 :=
  box28422_9_gram9_run0_eq

def box28422_9_gram9 : Tree 12 := .close 15 0xa784a893a940a34098a7a09797817190a940a09797a4a094a97497817190
private theorem box28422_9_gram9_checked : box28422_9_gram9.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box28422_9_gram9_run (by decide +kernel)

private def box28422_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram8_right.bind (run row28422Orientation.signs 32 0x76517190762071a970a9659761976097769571a495a375a37692607295a197a074a073a092a0a19061909270a9409740a34070a9a297a0977391a09197a0a940a09797a4a194a094a97471909740))).map Grid.toRows)
private def box28422_9_gram10_run0 : Option (Grid 12) := box28422_9_gram10_run0Rows.map Grid.ofRows
private theorem box28422_9_gram10_run0_eq : (box28422_9_gram8_right.bind (run row28422Orientation.signs 32 0x76517190762071a970a9659761976097769571a495a375a37692607295a197a074a073a092a0a19061909270a9409740a34070a9a297a0977391a09197a0a940a09797a4a194a094a97471909740)) = box28422_9_gram10_run0 := by decide +kernel

private def box28422_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram10_run0.bind (run row28422Orientation.signs 7 0x76517190762071a970a965976197))).map Grid.toRows)
private def box28422_9_gram10_run32 : Option (Grid 12) := box28422_9_gram10_run32Rows.map Grid.ofRows
private theorem box28422_9_gram10_run32_eq : (box28422_9_gram10_run0.bind (run row28422Orientation.signs 7 0x76517190762071a970a965976197)) = box28422_9_gram10_run32 := by decide +kernel

private theorem box28422_9_gram10_run : box28422_9_gram8_right.bind (run row28422Orientation.signs 39 0x76517190762071a970a9659761976097769571a495a375a37692607295a197a074a073a092a0a19061909270a9409740a34070a9a297a0977391a09197a0a940a09797a4a194a094a97471909740) = box28422_9_gram10_run32 :=
  run_from_eq row28422Orientation.signs 32 7 0x76517190762071a970a9659761976097769571a495a375a37692607295a197a074a073a092a0a19061909270a9409740a34070a9a297a0977391a09197a0a940a09797a4a194a094a97471909740 box28422_9_gram10_run0_eq (box28422_9_gram10_run32_eq)

def box28422_9_gram10 : Tree 12 := .close 39 0x76517190762071a970a9659761976097769571a495a375a37692607295a197a074a073a092a0a19061909270a9409740a34070a9a297a0977391a09197a0a940a09797a4a194a094a97471909740
private theorem box28422_9_gram10_checked : box28422_9_gram10.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box28422_9_gram10_run (by decide +kernel)

def box28422_9_gram8 : Tree 12 := .split 2 0x97817130 4 7 (-161441033371360) box28422_9_gram9 box28422_9_gram10
private theorem box28422_9_gram8_checked : box28422_9_gram8.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box28422_9_gram8_run box28422_9_gram8_left_eq box28422_9_gram8_right_eq box28422_9_gram9_checked box28422_9_gram10_checked

private theorem box28422_9_gram11_run : box28422_9_gram7_right.bind (run row28422Orientation.signs 0 0x0) = box28422_9_gram7_right :=
  run_from_zero row28422Orientation.signs 0 box28422_9_gram7_right

private def box28422_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram7_right 0 0 4 7 (-157205162315560) false).map Grid.toRows)
private def box28422_9_gram11_left : Option (Grid 12) := box28422_9_gram11_leftRows.map Grid.ofRows
private theorem box28422_9_gram11_left_eq : splitChild? row28422Orientation.signs box28422_9_gram7_right 0 0 4 7 (-157205162315560) false = box28422_9_gram11_left := by decide +kernel

private def box28422_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram7_right 0 0 4 7 (-157205162315560) true).map Grid.toRows)
private def box28422_9_gram11_right : Option (Grid 12) := box28422_9_gram11_rightRows.map Grid.ofRows
private theorem box28422_9_gram11_right_eq : splitChild? row28422Orientation.signs box28422_9_gram7_right 0 0 4 7 (-157205162315560) true = box28422_9_gram11_right := by decide +kernel

private def box28422_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram11_left.bind (run row28422Orientation.signs 31 0xba51ba90a940b198b098a197a087b1a5ba7571847084a974a874a17475a3a893b781978174809840734084308130a19470947184a9748074978171909740))).map Grid.toRows)
private def box28422_9_gram12_run0 : Option (Grid 12) := box28422_9_gram12_run0Rows.map Grid.ofRows
private theorem box28422_9_gram12_run0_eq : (box28422_9_gram11_left.bind (run row28422Orientation.signs 31 0xba51ba90a940b198b098a197a087b1a5ba7571847084a974a874a17475a3a893b781978174809840734084308130a19470947184a9748074978171909740)) = box28422_9_gram12_run0 := by decide +kernel

private theorem box28422_9_gram12_run : box28422_9_gram11_left.bind (run row28422Orientation.signs 31 0xba51ba90a940b198b098a197a087b1a5ba7571847084a974a874a17475a3a893b781978174809840734084308130a19470947184a9748074978171909740) = box28422_9_gram12_run0 :=
  box28422_9_gram12_run0_eq

def box28422_9_gram12 : Tree 12 := .close 31 0xba51ba90a940b198b098a197a087b1a5ba7571847084a974a874a17475a3a893b781978174809840734084308130a19470947184a9748074978171909740
private theorem box28422_9_gram12_checked : box28422_9_gram12.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box28422_9_gram12_run (by decide +kernel)

private def box28422_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram11_right.bind (run row28422Orientation.signs 3 0x9781719097a4))).map Grid.toRows)
private def box28422_9_gram13_run0 : Option (Grid 12) := box28422_9_gram13_run0Rows.map Grid.ofRows
private theorem box28422_9_gram13_run0_eq : (box28422_9_gram11_right.bind (run row28422Orientation.signs 3 0x9781719097a4)) = box28422_9_gram13_run0 := by decide +kernel

private theorem box28422_9_gram13_run : box28422_9_gram11_right.bind (run row28422Orientation.signs 3 0x9781719097a4) = box28422_9_gram13_run0 :=
  box28422_9_gram13_run0_eq

private def box28422_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram13_run0 0 0 0 7 (184461637789600) false).map Grid.toRows)
private def box28422_9_gram13_left : Option (Grid 12) := box28422_9_gram13_leftRows.map Grid.ofRows
private theorem box28422_9_gram13_left_eq : splitChild? row28422Orientation.signs box28422_9_gram13_run0 0 0 0 7 (184461637789600) false = box28422_9_gram13_left := by decide +kernel

private def box28422_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram13_run0 0 0 0 7 (184461637789600) true).map Grid.toRows)
private def box28422_9_gram13_right : Option (Grid 12) := box28422_9_gram13_rightRows.map Grid.ofRows
private theorem box28422_9_gram13_right_eq : splitChild? row28422Orientation.signs box28422_9_gram13_run0 0 0 0 7 (184461637789600) true = box28422_9_gram13_right := by decide +kernel

private def box28422_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram13_left.bind (run row28422Orientation.signs 29 0xa09775a45491509195a3a940a097b1a59781a940a140a0977190a940a0979781a041a1907190a9402130a097a094a97497817190327073407130))).map Grid.toRows)
private def box28422_9_gram14_run0 : Option (Grid 12) := box28422_9_gram14_run0Rows.map Grid.ofRows
private theorem box28422_9_gram14_run0_eq : (box28422_9_gram13_left.bind (run row28422Orientation.signs 29 0xa09775a45491509195a3a940a097b1a59781a940a140a0977190a940a0979781a041a1907190a9402130a097a094a97497817190327073407130)) = box28422_9_gram14_run0 := by decide +kernel

private theorem box28422_9_gram14_run : box28422_9_gram13_left.bind (run row28422Orientation.signs 29 0xa09775a45491509195a3a940a097b1a59781a940a140a0977190a940a0979781a041a1907190a9402130a097a094a97497817190327073407130) = box28422_9_gram14_run0 :=
  box28422_9_gram14_run0_eq

private def box28422_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram14_run0 0 0 4 7 (-136302493425219) false).map Grid.toRows)
private def box28422_9_gram14_left : Option (Grid 12) := box28422_9_gram14_leftRows.map Grid.ofRows
private theorem box28422_9_gram14_left_eq : splitChild? row28422Orientation.signs box28422_9_gram14_run0 0 0 4 7 (-136302493425219) false = box28422_9_gram14_left := by decide +kernel

private def box28422_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram14_run0 0 0 4 7 (-136302493425219) true).map Grid.toRows)
private def box28422_9_gram14_right : Option (Grid 12) := box28422_9_gram14_rightRows.map Grid.ofRows
private theorem box28422_9_gram14_right_eq : splitChild? row28422Orientation.signs box28422_9_gram14_run0 0 0 4 7 (-136302493425219) true = box28422_9_gram14_right := by decide +kernel

private def box28422_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram14_left.bind (run row28422Orientation.signs 32 0xb296b1a5b983ba91b3a5b1a5ba91b1a5ba91b1a5ba91b1a592a0ba90b08484939283a27382738043b471b45198a7b1a5a8938493ba90a19098a7a097b084a89384938043549197819571b471b451b051b39898a7b1a5a8938493ba907190a94098a7a097b084a89384935491a091509197819571b471b451a1907190a94098a7a097a8935491a09197819871957171908270a940a09797a471a4a274807475a39781b051423171904270a940974073407140))).map Grid.toRows)
private def box28422_9_gram15_run0 : Option (Grid 12) := box28422_9_gram15_run0Rows.map Grid.ofRows
private theorem box28422_9_gram15_run0_eq : (box28422_9_gram14_left.bind (run row28422Orientation.signs 32 0xb296b1a5b983ba91b3a5b1a5ba91b1a5ba91b1a5ba91b1a592a0ba90b08484939283a27382738043b471b45198a7b1a5a8938493ba90a19098a7a097b084a89384938043549197819571b471b451b051b39898a7b1a5a8938493ba907190a94098a7a097b084a89384935491a091509197819571b471b451a1907190a94098a7a097a8935491a09197819871957171908270a940a09797a471a4a274807475a39781b051423171904270a940974073407140)) = box28422_9_gram15_run0 := by decide +kernel

private def box28422_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram15_run0.bind (run row28422Orientation.signs 32 0xb296b1a5b983ba91b3a5b1a5ba91b1a5ba91b1a5ba91b1a592a0ba90b08484939283a27382738043b471b45198a7b1a5a8938493ba90a19098a7a097b084a89384938043549197819571b471b451b051b39898a7b1a5a8938493ba907190a94098a7a097b084a89384935491a09150919781))).map Grid.toRows)
private def box28422_9_gram15_run32 : Option (Grid 12) := box28422_9_gram15_run32Rows.map Grid.ofRows
private theorem box28422_9_gram15_run32_eq : (box28422_9_gram15_run0.bind (run row28422Orientation.signs 32 0xb296b1a5b983ba91b3a5b1a5ba91b1a5ba91b1a5ba91b1a592a0ba90b08484939283a27382738043b471b45198a7b1a5a8938493ba90a19098a7a097b084a89384938043549197819571b471b451b051b39898a7b1a5a8938493ba907190a94098a7a097b084a89384935491a09150919781)) = box28422_9_gram15_run32 := by decide +kernel

private def box28422_9_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram15_run32.bind (run row28422Orientation.signs 25 0xb296b1a5b983ba91b3a5b1a5ba91b1a5ba91b1a5ba91b1a592a0ba90b08484939283a27382738043b471b45198a7b1a5a893))).map Grid.toRows)
private def box28422_9_gram15_run64 : Option (Grid 12) := box28422_9_gram15_run64Rows.map Grid.ofRows
private theorem box28422_9_gram15_run64_eq : (box28422_9_gram15_run32.bind (run row28422Orientation.signs 25 0xb296b1a5b983ba91b3a5b1a5ba91b1a5ba91b1a5ba91b1a592a0ba90b08484939283a27382738043b471b45198a7b1a5a893)) = box28422_9_gram15_run64 := by decide +kernel

private theorem box28422_9_gram15_run : box28422_9_gram14_left.bind (run row28422Orientation.signs 89 0xb296b1a5b983ba91b3a5b1a5ba91b1a5ba91b1a5ba91b1a592a0ba90b08484939283a27382738043b471b45198a7b1a5a8938493ba90a19098a7a097b084a89384938043549197819571b471b451b051b39898a7b1a5a8938493ba907190a94098a7a097b084a89384935491a091509197819571b471b451a1907190a94098a7a097a8935491a09197819871957171908270a940a09797a471a4a274807475a39781b051423171904270a940974073407140) = box28422_9_gram15_run64 :=
  run_from_eq row28422Orientation.signs 32 57 0xb296b1a5b983ba91b3a5b1a5ba91b1a5ba91b1a5ba91b1a592a0ba90b08484939283a27382738043b471b45198a7b1a5a8938493ba90a19098a7a097b084a89384938043549197819571b471b451b051b39898a7b1a5a8938493ba907190a94098a7a097b084a89384935491a091509197819571b471b451a1907190a94098a7a097a8935491a09197819871957171908270a940a09797a471a4a274807475a39781b051423171904270a940974073407140 box28422_9_gram15_run0_eq (run_from_eq row28422Orientation.signs 32 25 0xb296b1a5b983ba91b3a5b1a5ba91b1a5ba91b1a5ba91b1a592a0ba90b08484939283a27382738043b471b45198a7b1a5a8938493ba90a19098a7a097b084a89384938043549197819571b471b451b051b39898a7b1a5a8938493ba907190a94098a7a097b084a89384935491a09150919781 box28422_9_gram15_run32_eq (box28422_9_gram15_run64_eq))

private def box28422_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram15_run64 0 0 0 7 (172951335580479) false).map Grid.toRows)
private def box28422_9_gram15_left : Option (Grid 12) := box28422_9_gram15_leftRows.map Grid.ofRows
private theorem box28422_9_gram15_left_eq : splitChild? row28422Orientation.signs box28422_9_gram15_run64 0 0 0 7 (172951335580479) false = box28422_9_gram15_left := by decide +kernel

private def box28422_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram15_run64 0 0 0 7 (172951335580479) true).map Grid.toRows)
private def box28422_9_gram15_right : Option (Grid 12) := box28422_9_gram15_rightRows.map Grid.ofRows
private theorem box28422_9_gram15_right_eq : splitChild? row28422Orientation.signs box28422_9_gram15_run64 0 0 0 7 (172951335580479) true = box28422_9_gram15_right := by decide +kernel

private def box28422_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram15_left.bind (run row28422Orientation.signs 28 0x21b882a7b296a296a6b5b1a592a3a893a2732173ba91b981ba51a940a340a1406597a097b17575a37692b781957153717190927097407340))).map Grid.toRows)
private def box28422_9_gram16_run0 : Option (Grid 12) := box28422_9_gram16_run0Rows.map Grid.ofRows
private theorem box28422_9_gram16_run0_eq : (box28422_9_gram15_left.bind (run row28422Orientation.signs 28 0x21b882a7b296a296a6b5b1a592a3a893a2732173ba91b981ba51a940a340a1406597a097b17575a37692b781957153717190927097407340)) = box28422_9_gram16_run0 := by decide +kernel

private theorem box28422_9_gram16_run : box28422_9_gram15_left.bind (run row28422Orientation.signs 28 0x21b882a7b296a296a6b5b1a592a3a893a2732173ba91b981ba51a940a340a1406597a097b17575a37692b781957153717190927097407340) = box28422_9_gram16_run0 :=
  box28422_9_gram16_run0_eq

def box28422_9_gram16 : Tree 12 := .close 28 0x21b882a7b296a296a6b5b1a592a3a893a2732173ba91b981ba51a940a340a1406597a097b17575a37692b781957153717190927097407340
private theorem box28422_9_gram16_checked : box28422_9_gram16.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box28422_9_gram16_run (by decide +kernel)

private def box28422_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram15_right.bind (run row28422Orientation.signs 28 0xb083b382b372b072b73282b1b091b7818270b39898a7b296b175807475a392838273b732b981b78198717190927082703270974073407320))).map Grid.toRows)
private def box28422_9_gram17_run0 : Option (Grid 12) := box28422_9_gram17_run0Rows.map Grid.ofRows
private theorem box28422_9_gram17_run0_eq : (box28422_9_gram15_right.bind (run row28422Orientation.signs 28 0xb083b382b372b072b73282b1b091b7818270b39898a7b296b175807475a392838273b732b981b78198717190927082703270974073407320)) = box28422_9_gram17_run0 := by decide +kernel

private theorem box28422_9_gram17_run : box28422_9_gram15_right.bind (run row28422Orientation.signs 28 0xb083b382b372b072b73282b1b091b7818270b39898a7b296b175807475a392838273b732b981b78198717190927082703270974073407320) = box28422_9_gram17_run0 :=
  box28422_9_gram17_run0_eq

def box28422_9_gram17 : Tree 12 := .close 28 0xb083b382b372b072b73282b1b091b7818270b39898a7b296b175807475a392838273b732b981b78198717190927082703270974073407320
private theorem box28422_9_gram17_checked : box28422_9_gram17.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box28422_9_gram17_run (by decide +kernel)

def box28422_9_gram15 : Tree 12 := .split 89 0xb296b1a5b983ba91b3a5b1a5ba91b1a5ba91b1a5ba91b1a592a0ba90b08484939283a27382738043b471b45198a7b1a5a8938493ba90a19098a7a097b084a89384938043549197819571b471b451b051b39898a7b1a5a8938493ba907190a94098a7a097b084a89384935491a091509197819571b471b451a1907190a94098a7a097a8935491a09197819871957171908270a940a09797a471a4a274807475a39781b051423171904270a940974073407140 0 7 (172951335580479) box28422_9_gram16 box28422_9_gram17
private theorem box28422_9_gram15_checked : box28422_9_gram15.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box28422_9_gram15_run box28422_9_gram15_left_eq box28422_9_gram15_right_eq box28422_9_gram16_checked box28422_9_gram17_checked

private def box28422_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram14_right.bind (run row28422Orientation.signs 32 0x50a995b6b9a565a3a653ba9153915091ba51b9a0a690a190951063a950a995b6b1a5b08465a360727632b471b4515041b9a0ba90a690a940a34063a9a697a097b1a5b0846072763254a1b781b471b451b051ba90a190a940762063a960a9a697a097b1a550a3607254a1a091ba906390a190a940a340a09771a47692b051719092703270a94097407340))).map Grid.toRows)
private def box28422_9_gram18_run0 : Option (Grid 12) := box28422_9_gram18_run0Rows.map Grid.ofRows
private theorem box28422_9_gram18_run0_eq : (box28422_9_gram14_right.bind (run row28422Orientation.signs 32 0x50a995b6b9a565a3a653ba9153915091ba51b9a0a690a190951063a950a995b6b1a5b08465a360727632b471b4515041b9a0ba90a690a940a34063a9a697a097b1a5b0846072763254a1b781b471b451b051ba90a190a940762063a960a9a697a097b1a550a3607254a1a091ba906390a190a940a340a09771a47692b051719092703270a94097407340)) = box28422_9_gram18_run0 := by decide +kernel

private def box28422_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram18_run0.bind (run row28422Orientation.signs 32 0x50a995b6b9a565a3a653ba9153915091ba51b9a0a690a190951063a950a995b6b1a5b08465a360727632b471b4515041b9a0ba90a690a940a34063a9a697a097b1a5b0846072763254a1))).map Grid.toRows)
private def box28422_9_gram18_run32 : Option (Grid 12) := box28422_9_gram18_run32Rows.map Grid.ofRows
private theorem box28422_9_gram18_run32_eq : (box28422_9_gram18_run0.bind (run row28422Orientation.signs 32 0x50a995b6b9a565a3a653ba9153915091ba51b9a0a690a190951063a950a995b6b1a5b08465a360727632b471b4515041b9a0ba90a690a940a34063a9a697a097b1a5b0846072763254a1)) = box28422_9_gram18_run32 := by decide +kernel

private def box28422_9_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram18_run32.bind (run row28422Orientation.signs 5 0x50a995b6b9a565a3a653))).map Grid.toRows)
private def box28422_9_gram18_run64 : Option (Grid 12) := box28422_9_gram18_run64Rows.map Grid.ofRows
private theorem box28422_9_gram18_run64_eq : (box28422_9_gram18_run32.bind (run row28422Orientation.signs 5 0x50a995b6b9a565a3a653)) = box28422_9_gram18_run64 := by decide +kernel

private theorem box28422_9_gram18_run : box28422_9_gram14_right.bind (run row28422Orientation.signs 69 0x50a995b6b9a565a3a653ba9153915091ba51b9a0a690a190951063a950a995b6b1a5b08465a360727632b471b4515041b9a0ba90a690a940a34063a9a697a097b1a5b0846072763254a1b781b471b451b051ba90a190a940762063a960a9a697a097b1a550a3607254a1a091ba906390a190a940a340a09771a47692b051719092703270a94097407340) = box28422_9_gram18_run64 :=
  run_from_eq row28422Orientation.signs 32 37 0x50a995b6b9a565a3a653ba9153915091ba51b9a0a690a190951063a950a995b6b1a5b08465a360727632b471b4515041b9a0ba90a690a940a34063a9a697a097b1a5b0846072763254a1b781b471b451b051ba90a190a940762063a960a9a697a097b1a550a3607254a1a091ba906390a190a940a340a09771a47692b051719092703270a94097407340 box28422_9_gram18_run0_eq (run_from_eq row28422Orientation.signs 32 5 0x50a995b6b9a565a3a653ba9153915091ba51b9a0a690a190951063a950a995b6b1a5b08465a360727632b471b4515041b9a0ba90a690a940a34063a9a697a097b1a5b0846072763254a1 box28422_9_gram18_run32_eq (box28422_9_gram18_run64_eq))

def box28422_9_gram18 : Tree 12 := .close 69 0x50a995b6b9a565a3a653ba9153915091ba51b9a0a690a190951063a950a995b6b1a5b08465a360727632b471b4515041b9a0ba90a690a940a34063a9a697a097b1a5b0846072763254a1b781b471b451b051ba90a190a940762063a960a9a697a097b1a550a3607254a1a091ba906390a190a940a340a09771a47692b051719092703270a94097407340
private theorem box28422_9_gram18_checked : box28422_9_gram18.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box28422_9_gram18_run (by decide +kernel)

def box28422_9_gram14 : Tree 12 := .split 29 0xa09775a45491509195a3a940a097b1a59781a940a140a0977190a940a0979781a041a1907190a9402130a097a094a97497817190327073407130 4 7 (-136302493425219) box28422_9_gram15 box28422_9_gram18
private theorem box28422_9_gram14_checked : box28422_9_gram14.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box28422_9_gram14_run box28422_9_gram14_left_eq box28422_9_gram14_right_eq box28422_9_gram15_checked box28422_9_gram18_checked

private def box28422_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram13_right.bind (run row28422Orientation.signs 12 0x928397817190619042302130978182703270734071307320))).map Grid.toRows)
private def box28422_9_gram19_run0 : Option (Grid 12) := box28422_9_gram19_run0Rows.map Grid.ofRows
private theorem box28422_9_gram19_run0_eq : (box28422_9_gram13_right.bind (run row28422Orientation.signs 12 0x928397817190619042302130978182703270734071307320)) = box28422_9_gram19_run0 := by decide +kernel

private theorem box28422_9_gram19_run : box28422_9_gram13_right.bind (run row28422Orientation.signs 12 0x928397817190619042302130978182703270734071307320) = box28422_9_gram19_run0 :=
  box28422_9_gram19_run0_eq

private def box28422_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram19_run0 0 0 4 7 (-136302493425219) false).map Grid.toRows)
private def box28422_9_gram19_left : Option (Grid 12) := box28422_9_gram19_leftRows.map Grid.ofRows
private theorem box28422_9_gram19_left_eq : splitChild? row28422Orientation.signs box28422_9_gram19_run0 0 0 4 7 (-136302493425219) false = box28422_9_gram19_left := by decide +kernel

private def box28422_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram19_run0 0 0 4 7 (-136302493425219) true).map Grid.toRows)
private def box28422_9_gram19_right : Option (Grid 12) := box28422_9_gram19_rightRows.map Grid.ofRows
private theorem box28422_9_gram19_right_eq : splitChild? row28422Orientation.signs box28422_9_gram19_run0 0 0 4 7 (-136302493425219) true = box28422_9_gram19_right := by decide +kernel

private def box28422_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram19_left.bind (run row28422Orientation.signs 28 0x7196617575a39743714376326571637153717621719032709740734061977194709475a37193217397437692978192717590719097407340))).map Grid.toRows)
private def box28422_9_gram20_run0 : Option (Grid 12) := box28422_9_gram20_run0Rows.map Grid.ofRows
private theorem box28422_9_gram20_run0_eq : (box28422_9_gram19_left.bind (run row28422Orientation.signs 28 0x7196617575a39743714376326571637153717621719032709740734061977194709475a37193217397437692978192717590719097407340)) = box28422_9_gram20_run0 := by decide +kernel

private theorem box28422_9_gram20_run : box28422_9_gram19_left.bind (run row28422Orientation.signs 28 0x7196617575a39743714376326571637153717621719032709740734061977194709475a37193217397437692978192717590719097407340) = box28422_9_gram20_run0 :=
  box28422_9_gram20_run0_eq

def box28422_9_gram20 : Tree 12 := .close 28 0x7196617575a39743714376326571637153717621719032709740734061977194709475a37193217397437692978192717590719097407340
private theorem box28422_9_gram20_checked : box28422_9_gram20.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box28422_9_gram20_run (by decide +kernel)

private def box28422_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram19_right.bind (run row28422Orientation.signs 17 0x52a352a775a4a1949283a27354916190a27495a36072827142317190a97421737140))).map Grid.toRows)
private def box28422_9_gram21_run0 : Option (Grid 12) := box28422_9_gram21_run0Rows.map Grid.ofRows
private theorem box28422_9_gram21_run0_eq : (box28422_9_gram19_right.bind (run row28422Orientation.signs 17 0x52a352a775a4a1949283a27354916190a27495a36072827142317190a97421737140)) = box28422_9_gram21_run0 := by decide +kernel

private theorem box28422_9_gram21_run : box28422_9_gram19_right.bind (run row28422Orientation.signs 17 0x52a352a775a4a1949283a27354916190a27495a36072827142317190a97421737140) = box28422_9_gram21_run0 :=
  box28422_9_gram21_run0_eq

private def box28422_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram21_run0 0 0 0 7 (195971939998720) false).map Grid.toRows)
private def box28422_9_gram21_left : Option (Grid 12) := box28422_9_gram21_leftRows.map Grid.ofRows
private theorem box28422_9_gram21_left_eq : splitChild? row28422Orientation.signs box28422_9_gram21_run0 0 0 0 7 (195971939998720) false = box28422_9_gram21_left := by decide +kernel

private def box28422_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram21_run0 0 0 0 7 (195971939998720) true).map Grid.toRows)
private def box28422_9_gram21_right : Option (Grid 12) := box28422_9_gram21_rightRows.map Grid.ofRows
private theorem box28422_9_gram21_right_eq : splitChild? row28422Orientation.signs box28422_9_gram21_run0 0 0 0 7 (195971939998720) true = box28422_9_gram21_right := by decide +kernel

private def box28422_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram21_left.bind (run row28422Orientation.signs 32 0x21b821b7b796b296b1a5928382b1b781b971ba90b296b1a5b084b983b462b091b781b451b321ba90b296b1a5b983b061ba90b3a5b1a5b062b061b9a0ba906197a0976097b1a56072b0627632a0916371b061ba906490a190a9406197a0976097b1a5607276326371b061ba90a9406197a0976097b1a5b08460727632a0916371b451ba90a9406197a097b1a57642a091ba906490a190a9406497a0976097b08476926072b451b0515041a940928376925491a0919571b47182712130b1a5a974a17475a38493928321738073753298718271719092704270327097407340))).map Grid.toRows)
private def box28422_9_gram22_run0 : Option (Grid 12) := box28422_9_gram22_run0Rows.map Grid.ofRows
private theorem box28422_9_gram22_run0_eq : (box28422_9_gram21_left.bind (run row28422Orientation.signs 32 0x21b821b7b796b296b1a5928382b1b781b971ba90b296b1a5b084b983b462b091b781b451b321ba90b296b1a5b983b061ba90b3a5b1a5b062b061b9a0ba906197a0976097b1a56072b0627632a0916371b061ba906490a190a9406197a0976097b1a5607276326371b061ba90a9406197a0976097b1a5b08460727632a0916371b451ba90a9406197a097b1a57642a091ba906490a190a9406497a0976097b08476926072b451b0515041a940928376925491a0919571b47182712130b1a5a974a17475a38493928321738073753298718271719092704270327097407340)) = box28422_9_gram22_run0 := by decide +kernel

private def box28422_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram22_run0.bind (run row28422Orientation.signs 32 0x21b821b7b796b296b1a5928382b1b781b971ba90b296b1a5b084b983b462b091b781b451b321ba90b296b1a5b983b061ba90b3a5b1a5b062b061b9a0ba906197a0976097b1a56072b0627632a0916371b061ba906490a190a9406197a0976097b1a5607276326371b061ba90a9406197a0976097b1a5b08460727632a0916371b451ba90a9406197a097b1a57642a091ba906490a190a9406497a0976097))).map Grid.toRows)
private def box28422_9_gram22_run32 : Option (Grid 12) := box28422_9_gram22_run32Rows.map Grid.ofRows
private theorem box28422_9_gram22_run32_eq : (box28422_9_gram22_run0.bind (run row28422Orientation.signs 32 0x21b821b7b796b296b1a5928382b1b781b971ba90b296b1a5b084b983b462b091b781b451b321ba90b296b1a5b983b061ba90b3a5b1a5b062b061b9a0ba906197a0976097b1a56072b0627632a0916371b061ba906490a190a9406197a0976097b1a5607276326371b061ba90a9406197a0976097b1a5b08460727632a0916371b451ba90a9406197a097b1a57642a091ba906490a190a9406497a0976097)) = box28422_9_gram22_run32 := by decide +kernel

private def box28422_9_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram22_run32.bind (run row28422Orientation.signs 32 0x21b821b7b796b296b1a5928382b1b781b971ba90b296b1a5b084b983b462b091b781b451b321ba90b296b1a5b983b061ba90b3a5b1a5b062b061b9a0ba906197a0976097b1a56072b0627632a0916371b061ba906490a190a9406197a097))).map Grid.toRows)
private def box28422_9_gram22_run64 : Option (Grid 12) := box28422_9_gram22_run64Rows.map Grid.ofRows
private theorem box28422_9_gram22_run64_eq : (box28422_9_gram22_run32.bind (run row28422Orientation.signs 32 0x21b821b7b796b296b1a5928382b1b781b971ba90b296b1a5b084b983b462b091b781b451b321ba90b296b1a5b983b061ba90b3a5b1a5b062b061b9a0ba906197a0976097b1a56072b0627632a0916371b061ba906490a190a9406197a097)) = box28422_9_gram22_run64 := by decide +kernel

private def box28422_9_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram22_run64.bind (run row28422Orientation.signs 15 0x21b821b7b796b296b1a5928382b1b781b971ba90b296b1a5b084b983b462))).map Grid.toRows)
private def box28422_9_gram22_run96 : Option (Grid 12) := box28422_9_gram22_run96Rows.map Grid.ofRows
private theorem box28422_9_gram22_run96_eq : (box28422_9_gram22_run64.bind (run row28422Orientation.signs 15 0x21b821b7b796b296b1a5928382b1b781b971ba90b296b1a5b084b983b462)) = box28422_9_gram22_run96 := by decide +kernel

private theorem box28422_9_gram22_run : box28422_9_gram21_left.bind (run row28422Orientation.signs 111 0x21b821b7b796b296b1a5928382b1b781b971ba90b296b1a5b084b983b462b091b781b451b321ba90b296b1a5b983b061ba90b3a5b1a5b062b061b9a0ba906197a0976097b1a56072b0627632a0916371b061ba906490a190a9406197a0976097b1a5607276326371b061ba90a9406197a0976097b1a5b08460727632a0916371b451ba90a9406197a097b1a57642a091ba906490a190a9406497a0976097b08476926072b451b0515041a940928376925491a0919571b47182712130b1a5a974a17475a38493928321738073753298718271719092704270327097407340) = box28422_9_gram22_run96 :=
  run_from_eq row28422Orientation.signs 32 79 0x21b821b7b796b296b1a5928382b1b781b971ba90b296b1a5b084b983b462b091b781b451b321ba90b296b1a5b983b061ba90b3a5b1a5b062b061b9a0ba906197a0976097b1a56072b0627632a0916371b061ba906490a190a9406197a0976097b1a5607276326371b061ba90a9406197a0976097b1a5b08460727632a0916371b451ba90a9406197a097b1a57642a091ba906490a190a9406497a0976097b08476926072b451b0515041a940928376925491a0919571b47182712130b1a5a974a17475a38493928321738073753298718271719092704270327097407340 box28422_9_gram22_run0_eq (run_from_eq row28422Orientation.signs 32 47 0x21b821b7b796b296b1a5928382b1b781b971ba90b296b1a5b084b983b462b091b781b451b321ba90b296b1a5b983b061ba90b3a5b1a5b062b061b9a0ba906197a0976097b1a56072b0627632a0916371b061ba906490a190a9406197a0976097b1a5607276326371b061ba90a9406197a0976097b1a5b08460727632a0916371b451ba90a9406197a097b1a57642a091ba906490a190a9406497a0976097 box28422_9_gram22_run32_eq (run_from_eq row28422Orientation.signs 32 15 0x21b821b7b796b296b1a5928382b1b781b971ba90b296b1a5b084b983b462b091b781b451b321ba90b296b1a5b983b061ba90b3a5b1a5b062b061b9a0ba906197a0976097b1a56072b0627632a0916371b061ba906490a190a9406197a097 box28422_9_gram22_run64_eq (box28422_9_gram22_run96_eq)))

def box28422_9_gram22 : Tree 12 := .close 111 0x21b821b7b796b296b1a5928382b1b781b971ba90b296b1a5b084b983b462b091b781b451b321ba90b296b1a5b983b061ba90b3a5b1a5b062b061b9a0ba906197a0976097b1a56072b0627632a0916371b061ba906490a190a9406197a0976097b1a5607276326371b061ba90a9406197a0976097b1a5b08460727632a0916371b451ba90a9406197a097b1a57642a091ba906490a190a9406497a0976097b08476926072b451b0515041a940928376925491a0919571b47182712130b1a5a974a17475a38493928321738073753298718271719092704270327097407340
private theorem box28422_9_gram22_checked : box28422_9_gram22.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box28422_9_gram22_run (by decide +kernel)

private def box28422_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram21_right.bind (run row28422Orientation.signs 32 0x9720921021b8b296b1a5b98392838273b35252615321ba90a190a940213032106197a087b29652a3a893b983928382732173b062b352763263719271b2615261b061973171902130321061976097b1a56072763263719731ba90a190a940213032106197a087b08452a3a89321737632b432b4716371b0517190a9402130421032106197a087b1a5a8932173763250919571637197317621a1907190a940713021306197a097a974a074807475a384939873a273217380739743769292719731759032709740734071307320))).map Grid.toRows)
private def box28422_9_gram23_run0 : Option (Grid 12) := box28422_9_gram23_run0Rows.map Grid.ofRows
private theorem box28422_9_gram23_run0_eq : (box28422_9_gram21_right.bind (run row28422Orientation.signs 32 0x9720921021b8b296b1a5b98392838273b35252615321ba90a190a940213032106197a087b29652a3a893b983928382732173b062b352763263719271b2615261b061973171902130321061976097b1a56072763263719731ba90a190a940213032106197a087b08452a3a89321737632b432b4716371b0517190a9402130421032106197a087b1a5a8932173763250919571637197317621a1907190a940713021306197a097a974a074807475a384939873a273217380739743769292719731759032709740734071307320)) = box28422_9_gram23_run0 := by decide +kernel

private def box28422_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram23_run0.bind (run row28422Orientation.signs 32 0x9720921021b8b296b1a5b98392838273b35252615321ba90a190a940213032106197a087b29652a3a893b983928382732173b062b352763263719271b2615261b061973171902130321061976097b1a56072763263719731ba90a190a940213032106197a087b08452a3a89321737632b432b4716371b0517190a9402130421032106197a087b1a5a8932173))).map Grid.toRows)
private def box28422_9_gram23_run32 : Option (Grid 12) := box28422_9_gram23_run32Rows.map Grid.ofRows
private theorem box28422_9_gram23_run32_eq : (box28422_9_gram23_run0.bind (run row28422Orientation.signs 32 0x9720921021b8b296b1a5b98392838273b35252615321ba90a190a940213032106197a087b29652a3a893b983928382732173b062b352763263719271b2615261b061973171902130321061976097b1a56072763263719731ba90a190a940213032106197a087b08452a3a89321737632b432b4716371b0517190a9402130421032106197a087b1a5a8932173)) = box28422_9_gram23_run32 := by decide +kernel

private def box28422_9_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram23_run32.bind (run row28422Orientation.signs 32 0x9720921021b8b296b1a5b98392838273b35252615321ba90a190a940213032106197a087b29652a3a893b983928382732173b062b352763263719271b2615261b06197317190213032106197))).map Grid.toRows)
private def box28422_9_gram23_run64 : Option (Grid 12) := box28422_9_gram23_run64Rows.map Grid.ofRows
private theorem box28422_9_gram23_run64_eq : (box28422_9_gram23_run32.bind (run row28422Orientation.signs 32 0x9720921021b8b296b1a5b98392838273b35252615321ba90a190a940213032106197a087b29652a3a893b983928382732173b062b352763263719271b2615261b06197317190213032106197)) = box28422_9_gram23_run64 := by decide +kernel

private def box28422_9_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram23_run64.bind (run row28422Orientation.signs 6 0x9720921021b8b296b1a5b983))).map Grid.toRows)
private def box28422_9_gram23_run96 : Option (Grid 12) := box28422_9_gram23_run96Rows.map Grid.ofRows
private theorem box28422_9_gram23_run96_eq : (box28422_9_gram23_run64.bind (run row28422Orientation.signs 6 0x9720921021b8b296b1a5b983)) = box28422_9_gram23_run96 := by decide +kernel

private theorem box28422_9_gram23_run : box28422_9_gram21_right.bind (run row28422Orientation.signs 102 0x9720921021b8b296b1a5b98392838273b35252615321ba90a190a940213032106197a087b29652a3a893b983928382732173b062b352763263719271b2615261b061973171902130321061976097b1a56072763263719731ba90a190a940213032106197a087b08452a3a89321737632b432b4716371b0517190a9402130421032106197a087b1a5a8932173763250919571637197317621a1907190a940713021306197a097a974a074807475a384939873a273217380739743769292719731759032709740734071307320) = box28422_9_gram23_run96 :=
  run_from_eq row28422Orientation.signs 32 70 0x9720921021b8b296b1a5b98392838273b35252615321ba90a190a940213032106197a087b29652a3a893b983928382732173b062b352763263719271b2615261b061973171902130321061976097b1a56072763263719731ba90a190a940213032106197a087b08452a3a89321737632b432b4716371b0517190a9402130421032106197a087b1a5a8932173763250919571637197317621a1907190a940713021306197a097a974a074807475a384939873a273217380739743769292719731759032709740734071307320 box28422_9_gram23_run0_eq (run_from_eq row28422Orientation.signs 32 38 0x9720921021b8b296b1a5b98392838273b35252615321ba90a190a940213032106197a087b29652a3a893b983928382732173b062b352763263719271b2615261b061973171902130321061976097b1a56072763263719731ba90a190a940213032106197a087b08452a3a89321737632b432b4716371b0517190a9402130421032106197a087b1a5a8932173 box28422_9_gram23_run32_eq (run_from_eq row28422Orientation.signs 32 6 0x9720921021b8b296b1a5b98392838273b35252615321ba90a190a940213032106197a087b29652a3a893b983928382732173b062b352763263719271b2615261b06197317190213032106197 box28422_9_gram23_run64_eq (box28422_9_gram23_run96_eq)))

def box28422_9_gram23 : Tree 12 := .close 102 0x9720921021b8b296b1a5b98392838273b35252615321ba90a190a940213032106197a087b29652a3a893b983928382732173b062b352763263719271b2615261b061973171902130321061976097b1a56072763263719731ba90a190a940213032106197a087b08452a3a89321737632b432b4716371b0517190a9402130421032106197a087b1a5a8932173763250919571637197317621a1907190a940713021306197a097a974a074807475a384939873a273217380739743769292719731759032709740734071307320
private theorem box28422_9_gram23_checked : box28422_9_gram23.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box28422_9_gram23_run (by decide +kernel)

def box28422_9_gram21 : Tree 12 := .split 17 0x52a352a775a4a1949283a27354916190a27495a36072827142317190a97421737140 0 7 (195971939998720) box28422_9_gram22 box28422_9_gram23
private theorem box28422_9_gram21_checked : box28422_9_gram21.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box28422_9_gram21_run box28422_9_gram21_left_eq box28422_9_gram21_right_eq box28422_9_gram22_checked box28422_9_gram23_checked

def box28422_9_gram19 : Tree 12 := .split 12 0x928397817190619042302130978182703270734071307320 4 7 (-136302493425219) box28422_9_gram20 box28422_9_gram21
private theorem box28422_9_gram19_checked : box28422_9_gram19.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box28422_9_gram19_run box28422_9_gram19_left_eq box28422_9_gram19_right_eq box28422_9_gram20_checked box28422_9_gram21_checked

def box28422_9_gram13 : Tree 12 := .split 3 0x9781719097a4 0 7 (184461637789600) box28422_9_gram14 box28422_9_gram19
private theorem box28422_9_gram13_checked : box28422_9_gram13.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box28422_9_gram13_run box28422_9_gram13_left_eq box28422_9_gram13_right_eq box28422_9_gram14_checked box28422_9_gram19_checked

def box28422_9_gram11 : Tree 12 := .split 0 0x0 4 7 (-157205162315560) box28422_9_gram12 box28422_9_gram13
private theorem box28422_9_gram11_checked : box28422_9_gram11.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box28422_9_gram11_run box28422_9_gram11_left_eq box28422_9_gram11_right_eq box28422_9_gram12_checked box28422_9_gram13_checked

def box28422_9_gram7 : Tree 12 := .split 1 0x97a4 0 7 (161441033371359) box28422_9_gram8 box28422_9_gram11
theorem box28422_9_gram7_checked : box28422_9_gram7.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box28422_9_gram7_run box28422_9_gram7_left_eq box28422_9_gram7_right_eq box28422_9_gram8_checked box28422_9_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
