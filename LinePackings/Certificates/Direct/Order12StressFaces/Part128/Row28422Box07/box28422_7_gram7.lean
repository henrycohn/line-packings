module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box07.Bounds

/-! # Gram checks for row 28422 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28422_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram6_left.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box28422_7_gram7_run0 : Option (Grid 12) := box28422_7_gram7_run0Rows.map Grid.ofRows
private theorem box28422_7_gram7_run0_eq : (box28422_7_gram6_left.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_7_gram7_run0 := by decide +kernel

private theorem box28422_7_gram7_run : box28422_7_gram6_left.bind (run row28422Orientation.signs 1 0x97a4) = box28422_7_gram7_run0 :=
  box28422_7_gram7_run0_eq

private def box28422_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram7_run0 0 0 0 7 (160344178163677) false).map Grid.toRows)
private def box28422_7_gram7_left : Option (Grid 12) := box28422_7_gram7_leftRows.map Grid.ofRows
private theorem box28422_7_gram7_left_eq : splitChild? row28422Orientation.signs box28422_7_gram7_run0 0 0 0 7 (160344178163677) false = box28422_7_gram7_left := by decide +kernel

private def box28422_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram7_run0 0 0 0 7 (160344178163677) true).map Grid.toRows)
private def box28422_7_gram7_right : Option (Grid 12) := box28422_7_gram7_rightRows.map Grid.ofRows
private theorem box28422_7_gram7_right_eq : splitChild? row28422Orientation.signs box28422_7_gram7_run0 0 0 0 7 (160344178163677) true = box28422_7_gram7_right := by decide +kernel

private def box28422_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram7_left.bind (run row28422Orientation.signs 3 0x978171909781))).map Grid.toRows)
private def box28422_7_gram8_run0 : Option (Grid 12) := box28422_7_gram8_run0Rows.map Grid.ofRows
private theorem box28422_7_gram8_run0_eq : (box28422_7_gram7_left.bind (run row28422Orientation.signs 3 0x978171909781)) = box28422_7_gram8_run0 := by decide +kernel

private theorem box28422_7_gram8_run : box28422_7_gram7_left.bind (run row28422Orientation.signs 3 0x978171909781) = box28422_7_gram8_run0 :=
  box28422_7_gram8_run0_eq

private def box28422_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram8_run0 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box28422_7_gram8_left : Option (Grid 12) := box28422_7_gram8_leftRows.map Grid.ofRows
private theorem box28422_7_gram8_left_eq : splitChild? row28422Orientation.signs box28422_7_gram8_run0 0 0 4 7 (-160344178163677) false = box28422_7_gram8_left := by decide +kernel

private def box28422_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram8_run0 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box28422_7_gram8_right : Option (Grid 12) := box28422_7_gram8_rightRows.map Grid.ofRows
private theorem box28422_7_gram8_right_eq : splitChild? row28422Orientation.signs box28422_7_gram8_run0 0 0 4 7 (-160344178163677) true = box28422_7_gram8_right := by decide +kernel

private def box28422_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram8_left.bind (run row28422Orientation.signs 31 0x71b5718475a37391b78171a9b19898a784a7b1a5ba75718475a3a89384938193987373917190a940a140a197a09797a4a0947184a974b781978171909740))).map Grid.toRows)
private def box28422_7_gram9_run0 : Option (Grid 12) := box28422_7_gram9_run0Rows.map Grid.ofRows
private theorem box28422_7_gram9_run0_eq : (box28422_7_gram8_left.bind (run row28422Orientation.signs 31 0x71b5718475a37391b78171a9b19898a784a7b1a5ba75718475a3a89384938193987373917190a940a140a197a09797a4a0947184a974b781978171909740)) = box28422_7_gram9_run0 := by decide +kernel

private theorem box28422_7_gram9_run : box28422_7_gram8_left.bind (run row28422Orientation.signs 31 0x71b5718475a37391b78171a9b19898a784a7b1a5ba75718475a3a89384938193987373917190a940a140a197a09797a4a0947184a974b781978171909740) = box28422_7_gram9_run0 :=
  box28422_7_gram9_run0_eq

def box28422_7_gram9 : Tree 12 := .close 31 0x71b5718475a37391b78171a9b19898a784a7b1a5ba75718475a3a89384938193987373917190a940a140a197a09797a4a0947184a974b781978171909740
private theorem box28422_7_gram9_checked : box28422_7_gram9.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box28422_7_gram9_run (by decide +kernel)

private def box28422_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram8_right.bind (run row28422Orientation.signs 26 0xba91b981b971ba51a190a940b19898a7a097b1a5ba7575a3a8937391b781987197a0a1907190a940a09771a4a194a094a9749740))).map Grid.toRows)
private def box28422_7_gram10_run0 : Option (Grid 12) := box28422_7_gram10_run0Rows.map Grid.ofRows
private theorem box28422_7_gram10_run0_eq : (box28422_7_gram8_right.bind (run row28422Orientation.signs 26 0xba91b981b971ba51a190a940b19898a7a097b1a5ba7575a3a8937391b781987197a0a1907190a940a09771a4a194a094a9749740)) = box28422_7_gram10_run0 := by decide +kernel

private theorem box28422_7_gram10_run : box28422_7_gram8_right.bind (run row28422Orientation.signs 26 0xba91b981b971ba51a190a940b19898a7a097b1a5ba7575a3a8937391b781987197a0a1907190a940a09771a4a194a094a9749740) = box28422_7_gram10_run0 :=
  box28422_7_gram10_run0_eq

def box28422_7_gram10 : Tree 12 := .close 26 0xba91b981b971ba51a190a940b19898a7a097b1a5ba7575a3a8937391b781987197a0a1907190a940a09771a4a194a094a9749740
private theorem box28422_7_gram10_checked : box28422_7_gram10.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box28422_7_gram10_run (by decide +kernel)

def box28422_7_gram8 : Tree 12 := .split 3 0x978171909781 4 7 (-160344178163677) box28422_7_gram9 box28422_7_gram10
private theorem box28422_7_gram8_checked : box28422_7_gram8.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box28422_7_gram8_run box28422_7_gram8_left_eq box28422_7_gram8_right_eq box28422_7_gram9_checked box28422_7_gram10_checked

private def box28422_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram7_right.bind (run row28422Orientation.signs 2 0x97817190))).map Grid.toRows)
private def box28422_7_gram11_run0 : Option (Grid 12) := box28422_7_gram11_run0Rows.map Grid.ofRows
private theorem box28422_7_gram11_run0_eq : (box28422_7_gram7_right.bind (run row28422Orientation.signs 2 0x97817190)) = box28422_7_gram11_run0 := by decide +kernel

private theorem box28422_7_gram11_run : box28422_7_gram7_right.bind (run row28422Orientation.signs 2 0x97817190) = box28422_7_gram11_run0 :=
  box28422_7_gram11_run0_eq

private def box28422_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram11_run0 0 0 4 7 (-157748877743558) false).map Grid.toRows)
private def box28422_7_gram11_left : Option (Grid 12) := box28422_7_gram11_leftRows.map Grid.ofRows
private theorem box28422_7_gram11_left_eq : splitChild? row28422Orientation.signs box28422_7_gram11_run0 0 0 4 7 (-157748877743558) false = box28422_7_gram11_left := by decide +kernel

private def box28422_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram11_run0 0 0 4 7 (-157748877743558) true).map Grid.toRows)
private def box28422_7_gram11_right : Option (Grid 12) := box28422_7_gram11_rightRows.map Grid.ofRows
private theorem box28422_7_gram11_right_eq : splitChild? row28422Orientation.signs box28422_7_gram11_run0 0 0 4 7 (-157748877743558) true = box28422_7_gram11_right := by decide +kernel

private def box28422_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram11_left.bind (run row28422Orientation.signs 32 0xb962b981b261b25192a0a94098402130b19884a76197a097b1a5ba7575a352a3a893a273527321737692739152917091b781978171906190328092708270a9409840843082308130a197a09797a470947184a9748074849397817481987171909740))).map Grid.toRows)
private def box28422_7_gram12_run0 : Option (Grid 12) := box28422_7_gram12_run0Rows.map Grid.ofRows
private theorem box28422_7_gram12_run0_eq : (box28422_7_gram11_left.bind (run row28422Orientation.signs 32 0xb962b981b261b25192a0a94098402130b19884a76197a097b1a5ba7575a352a3a893a273527321737692739152917091b781978171906190328092708270a9409840843082308130a197a09797a470947184a9748074849397817481987171909740)) = box28422_7_gram12_run0 := by decide +kernel

private def box28422_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram12_run0.bind (run row28422Orientation.signs 17 0xb962b981b261b25192a0a94098402130b19884a76197a097b1a5ba7575a352a3a893))).map Grid.toRows)
private def box28422_7_gram12_run32 : Option (Grid 12) := box28422_7_gram12_run32Rows.map Grid.ofRows
private theorem box28422_7_gram12_run32_eq : (box28422_7_gram12_run0.bind (run row28422Orientation.signs 17 0xb962b981b261b25192a0a94098402130b19884a76197a097b1a5ba7575a352a3a893)) = box28422_7_gram12_run32 := by decide +kernel

private theorem box28422_7_gram12_run : box28422_7_gram11_left.bind (run row28422Orientation.signs 49 0xb962b981b261b25192a0a94098402130b19884a76197a097b1a5ba7575a352a3a893a273527321737692739152917091b781978171906190328092708270a9409840843082308130a197a09797a470947184a9748074849397817481987171909740) = box28422_7_gram12_run32 :=
  run_from_eq row28422Orientation.signs 32 17 0xb962b981b261b25192a0a94098402130b19884a76197a097b1a5ba7575a352a3a893a273527321737692739152917091b781978171906190328092708270a9409840843082308130a197a09797a470947184a9748074849397817481987171909740 box28422_7_gram12_run0_eq (box28422_7_gram12_run32_eq)

def box28422_7_gram12 : Tree 12 := .close 49 0xb962b981b261b25192a0a94098402130b19884a76197a097b1a5ba7575a352a3a893a273527321737692739152917091b781978171906190328092708270a9409840843082308130a197a09797a470947184a9748074849397817481987171909740
private theorem box28422_7_gram12_checked : box28422_7_gram12.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box28422_7_gram12_run (by decide +kernel)

private def box28422_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram11_right.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box28422_7_gram13_run0 : Option (Grid 12) := box28422_7_gram13_run0Rows.map Grid.ofRows
private theorem box28422_7_gram13_run0_eq : (box28422_7_gram11_right.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_7_gram13_run0 := by decide +kernel

private theorem box28422_7_gram13_run : box28422_7_gram11_right.bind (run row28422Orientation.signs 1 0x97a4) = box28422_7_gram13_run0 :=
  box28422_7_gram13_run0_eq

private def box28422_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram13_run0 0 0 0 7 (183543774278826) false).map Grid.toRows)
private def box28422_7_gram13_left : Option (Grid 12) := box28422_7_gram13_leftRows.map Grid.ofRows
private theorem box28422_7_gram13_left_eq : splitChild? row28422Orientation.signs box28422_7_gram13_run0 0 0 0 7 (183543774278826) false = box28422_7_gram13_left := by decide +kernel

private def box28422_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram13_run0 0 0 0 7 (183543774278826) true).map Grid.toRows)
private def box28422_7_gram13_right : Option (Grid 12) := box28422_7_gram13_rightRows.map Grid.ofRows
private theorem box28422_7_gram13_right_eq : splitChild? row28422Orientation.signs box28422_7_gram13_run0 0 0 0 7 (183543774278826) true = box28422_7_gram13_right := by decide +kernel

private def box28422_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram13_left.bind (run row28422Orientation.signs 32 0x75a495a3a893a940a0975491a0915091a940a097a190a940a097a091a190a940a097a940a09795a3a09197817190a940a140a097b1a59781a1907190a940a09771a49781a1907190a9402130a097a094a9749781719032707340))).map Grid.toRows)
private def box28422_7_gram14_run0 : Option (Grid 12) := box28422_7_gram14_run0Rows.map Grid.ofRows
private theorem box28422_7_gram14_run0_eq : (box28422_7_gram13_left.bind (run row28422Orientation.signs 32 0x75a495a3a893a940a0975491a0915091a940a097a190a940a097a091a190a940a097a940a09795a3a09197817190a940a140a097b1a59781a1907190a940a09771a49781a1907190a9402130a097a094a9749781719032707340)) = box28422_7_gram14_run0 := by decide +kernel

private def box28422_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram14_run0.bind (run row28422Orientation.signs 13 0x75a495a3a893a940a0975491a0915091a940a097a190a940a097))).map Grid.toRows)
private def box28422_7_gram14_run32 : Option (Grid 12) := box28422_7_gram14_run32Rows.map Grid.ofRows
private theorem box28422_7_gram14_run32_eq : (box28422_7_gram14_run0.bind (run row28422Orientation.signs 13 0x75a495a3a893a940a0975491a0915091a940a097a190a940a097)) = box28422_7_gram14_run32 := by decide +kernel

private theorem box28422_7_gram14_run : box28422_7_gram13_left.bind (run row28422Orientation.signs 45 0x75a495a3a893a940a0975491a0915091a940a097a190a940a097a091a190a940a097a940a09795a3a09197817190a940a140a097b1a59781a1907190a940a09771a49781a1907190a9402130a097a094a9749781719032707340) = box28422_7_gram14_run32 :=
  run_from_eq row28422Orientation.signs 32 13 0x75a495a3a893a940a0975491a0915091a940a097a190a940a097a091a190a940a097a940a09795a3a09197817190a940a140a097b1a59781a1907190a940a09771a49781a1907190a9402130a097a094a9749781719032707340 box28422_7_gram14_run0_eq (box28422_7_gram14_run32_eq)

private def box28422_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram14_run32 0 0 4 7 (-135846931838468) false).map Grid.toRows)
private def box28422_7_gram14_left : Option (Grid 12) := box28422_7_gram14_leftRows.map Grid.ofRows
private theorem box28422_7_gram14_left_eq : splitChild? row28422Orientation.signs box28422_7_gram14_run32 0 0 4 7 (-135846931838468) false = box28422_7_gram14_left := by decide +kernel

private def box28422_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram14_run32 0 0 4 7 (-135846931838468) true).map Grid.toRows)
private def box28422_7_gram14_right : Option (Grid 12) := box28422_7_gram14_rightRows.map Grid.ofRows
private theorem box28422_7_gram14_right_eq : splitChild? row28422Orientation.signs box28422_7_gram14_run32 0 0 4 7 (-135846931838468) true = box28422_7_gram14_right := by decide +kernel

private def box28422_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram14_left.bind (run row28422Orientation.signs 32 0xb08480b3b4938493b382b072b96298b182b1b791b391b091b781b481b281b971b47192718271b32171902190972021a992b6b296b1a5ba91b981b781b9a092a032a0a940b39898a7a097b1a5b084a893849381939283a273827380439781b471b45132a0ba90a19071908270a94098a7a097b1a5b084a893849381938043549197819571b471b451b051b9a0ba907190a94098a7a097b1a5b084a89384935491a0918091509197819571b471b451b0515041ba907190a94098a7a097b084a8938493a2735491a091809197819571b471b451b051a1907190a94098a7a09797a471a4a27475a3549197814231719042703270974073407140))).map Grid.toRows)
private def box28422_7_gram15_run0 : Option (Grid 12) := box28422_7_gram15_run0Rows.map Grid.ofRows
private theorem box28422_7_gram15_run0_eq : (box28422_7_gram14_left.bind (run row28422Orientation.signs 32 0xb08480b3b4938493b382b072b96298b182b1b791b391b091b781b481b281b971b47192718271b32171902190972021a992b6b296b1a5ba91b981b781b9a092a032a0a940b39898a7a097b1a5b084a893849381939283a273827380439781b471b45132a0ba90a19071908270a94098a7a097b1a5b084a893849381938043549197819571b471b451b051b9a0ba907190a94098a7a097b1a5b084a89384935491a0918091509197819571b471b451b0515041ba907190a94098a7a097b084a8938493a2735491a091809197819571b471b451b051a1907190a94098a7a09797a471a4a27475a3549197814231719042703270974073407140)) = box28422_7_gram15_run0 := by decide +kernel

private def box28422_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram15_run0.bind (run row28422Orientation.signs 32 0xb08480b3b4938493b382b072b96298b182b1b791b391b091b781b481b281b971b47192718271b32171902190972021a992b6b296b1a5ba91b981b781b9a092a032a0a940b39898a7a097b1a5b084a893849381939283a273827380439781b471b45132a0ba90a19071908270a94098a7a097b1a5b084a893849381938043549197819571b471b451b051b9a0ba907190a94098a7a097b1a5b084a89384935491a0918091509197819571b471b451b0515041ba907190a940))).map Grid.toRows)
private def box28422_7_gram15_run32 : Option (Grid 12) := box28422_7_gram15_run32Rows.map Grid.ofRows
private theorem box28422_7_gram15_run32_eq : (box28422_7_gram15_run0.bind (run row28422Orientation.signs 32 0xb08480b3b4938493b382b072b96298b182b1b791b391b091b781b481b281b971b47192718271b32171902190972021a992b6b296b1a5ba91b981b781b9a092a032a0a940b39898a7a097b1a5b084a893849381939283a273827380439781b471b45132a0ba90a19071908270a94098a7a097b1a5b084a893849381938043549197819571b471b451b051b9a0ba907190a94098a7a097b1a5b084a89384935491a0918091509197819571b471b451b0515041ba907190a940)) = box28422_7_gram15_run32 := by decide +kernel

private def box28422_7_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram15_run32.bind (run row28422Orientation.signs 32 0xb08480b3b4938493b382b072b96298b182b1b791b391b091b781b481b281b971b47192718271b32171902190972021a992b6b296b1a5ba91b981b781b9a092a032a0a940b39898a7a097b1a5b084a893849381939283a273827380439781b471b45132a0ba90a19071908270a94098a7a097b1a5b084a893))).map Grid.toRows)
private def box28422_7_gram15_run64 : Option (Grid 12) := box28422_7_gram15_run64Rows.map Grid.ofRows
private theorem box28422_7_gram15_run64_eq : (box28422_7_gram15_run32.bind (run row28422Orientation.signs 32 0xb08480b3b4938493b382b072b96298b182b1b791b391b091b781b481b281b971b47192718271b32171902190972021a992b6b296b1a5ba91b981b781b9a092a032a0a940b39898a7a097b1a5b084a893849381939283a273827380439781b471b45132a0ba90a19071908270a94098a7a097b1a5b084a893)) = box28422_7_gram15_run64 := by decide +kernel

private def box28422_7_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram15_run64.bind (run row28422Orientation.signs 28 0xb08480b3b4938493b382b072b96298b182b1b791b391b091b781b481b281b971b47192718271b32171902190972021a992b6b296b1a5ba91))).map Grid.toRows)
private def box28422_7_gram15_run96 : Option (Grid 12) := box28422_7_gram15_run96Rows.map Grid.ofRows
private theorem box28422_7_gram15_run96_eq : (box28422_7_gram15_run64.bind (run row28422Orientation.signs 28 0xb08480b3b4938493b382b072b96298b182b1b791b391b091b781b481b281b971b47192718271b32171902190972021a992b6b296b1a5ba91)) = box28422_7_gram15_run96 := by decide +kernel

private theorem box28422_7_gram15_run : box28422_7_gram14_left.bind (run row28422Orientation.signs 124 0xb08480b3b4938493b382b072b96298b182b1b791b391b091b781b481b281b971b47192718271b32171902190972021a992b6b296b1a5ba91b981b781b9a092a032a0a940b39898a7a097b1a5b084a893849381939283a273827380439781b471b45132a0ba90a19071908270a94098a7a097b1a5b084a893849381938043549197819571b471b451b051b9a0ba907190a94098a7a097b1a5b084a89384935491a0918091509197819571b471b451b0515041ba907190a94098a7a097b084a8938493a2735491a091809197819571b471b451b051a1907190a94098a7a09797a471a4a27475a3549197814231719042703270974073407140) = box28422_7_gram15_run96 :=
  run_from_eq row28422Orientation.signs 32 92 0xb08480b3b4938493b382b072b96298b182b1b791b391b091b781b481b281b971b47192718271b32171902190972021a992b6b296b1a5ba91b981b781b9a092a032a0a940b39898a7a097b1a5b084a893849381939283a273827380439781b471b45132a0ba90a19071908270a94098a7a097b1a5b084a893849381938043549197819571b471b451b051b9a0ba907190a94098a7a097b1a5b084a89384935491a0918091509197819571b471b451b0515041ba907190a94098a7a097b084a8938493a2735491a091809197819571b471b451b051a1907190a94098a7a09797a471a4a27475a3549197814231719042703270974073407140 box28422_7_gram15_run0_eq (run_from_eq row28422Orientation.signs 32 60 0xb08480b3b4938493b382b072b96298b182b1b791b391b091b781b481b281b971b47192718271b32171902190972021a992b6b296b1a5ba91b981b781b9a092a032a0a940b39898a7a097b1a5b084a893849381939283a273827380439781b471b45132a0ba90a19071908270a94098a7a097b1a5b084a893849381938043549197819571b471b451b051b9a0ba907190a94098a7a097b1a5b084a89384935491a0918091509197819571b471b451b0515041ba907190a940 box28422_7_gram15_run32_eq (run_from_eq row28422Orientation.signs 32 28 0xb08480b3b4938493b382b072b96298b182b1b791b391b091b781b481b281b971b47192718271b32171902190972021a992b6b296b1a5ba91b981b781b9a092a032a0a940b39898a7a097b1a5b084a893849381939283a273827380439781b471b45132a0ba90a19071908270a94098a7a097b1a5b084a893 box28422_7_gram15_run64_eq (box28422_7_gram15_run96_eq)))

def box28422_7_gram15 : Tree 12 := .close 124 0xb08480b3b4938493b382b072b96298b182b1b791b391b091b781b481b281b971b47192718271b32171902190972021a992b6b296b1a5ba91b981b781b9a092a032a0a940b39898a7a097b1a5b084a893849381939283a273827380439781b471b45132a0ba90a19071908270a94098a7a097b1a5b084a893849381938043549197819571b471b451b051b9a0ba907190a94098a7a097b1a5b084a89384935491a0918091509197819571b471b451b0515041ba907190a94098a7a097b084a8938493a2735491a091809197819571b471b451b051a1907190a94098a7a09797a471a4a27475a3549197814231719042703270974073407140
private theorem box28422_7_gram15_checked : box28422_7_gram15.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box28422_7_gram15_run (by decide +kernel)

private def box28422_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram14_right.bind (run row28422Orientation.signs 32 0x951050a9a09795b665a3b9715041a690a940a34063a9a697a097b1a554a37692607254a1a091ba906390a940a340a097927671a4b084a1747692b451b051719092709740))).map Grid.toRows)
private def box28422_7_gram16_run0 : Option (Grid 12) := box28422_7_gram16_run0Rows.map Grid.ofRows
private theorem box28422_7_gram16_run0_eq : (box28422_7_gram14_right.bind (run row28422Orientation.signs 32 0x951050a9a09795b665a3b9715041a690a940a34063a9a697a097b1a554a37692607254a1a091ba906390a940a340a097927671a4b084a1747692b451b051719092709740)) = box28422_7_gram16_run0 := by decide +kernel

private def box28422_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram16_run0.bind (run row28422Orientation.signs 2 0x951050a9))).map Grid.toRows)
private def box28422_7_gram16_run32 : Option (Grid 12) := box28422_7_gram16_run32Rows.map Grid.ofRows
private theorem box28422_7_gram16_run32_eq : (box28422_7_gram16_run0.bind (run row28422Orientation.signs 2 0x951050a9)) = box28422_7_gram16_run32 := by decide +kernel

private theorem box28422_7_gram16_run : box28422_7_gram14_right.bind (run row28422Orientation.signs 34 0x951050a9a09795b665a3b9715041a690a940a34063a9a697a097b1a554a37692607254a1a091ba906390a940a340a097927671a4b084a1747692b451b051719092709740) = box28422_7_gram16_run32 :=
  run_from_eq row28422Orientation.signs 32 2 0x951050a9a09795b665a3b9715041a690a940a34063a9a697a097b1a554a37692607254a1a091ba906390a940a340a097927671a4b084a1747692b451b051719092709740 box28422_7_gram16_run0_eq (box28422_7_gram16_run32_eq)

def box28422_7_gram16 : Tree 12 := .close 34 0x951050a9a09795b665a3b9715041a690a940a34063a9a697a097b1a554a37692607254a1a091ba906390a940a340a097927671a4b084a1747692b451b051719092709740
private theorem box28422_7_gram16_checked : box28422_7_gram16.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box28422_7_gram16_run (by decide +kernel)

def box28422_7_gram14 : Tree 12 := .split 45 0x75a495a3a893a940a0975491a0915091a940a097a190a940a097a091a190a940a097a940a09795a3a09197817190a940a140a097b1a59781a1907190a940a09771a49781a1907190a9402130a097a094a9749781719032707340 4 7 (-135846931838468) box28422_7_gram15 box28422_7_gram16
private theorem box28422_7_gram14_checked : box28422_7_gram14.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box28422_7_gram14_run box28422_7_gram14_left_eq box28422_7_gram14_right_eq box28422_7_gram15_checked box28422_7_gram16_checked

private def box28422_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram13_right.bind (run row28422Orientation.signs 13 0x619097814231423071302130a974978132709740734071307320))).map Grid.toRows)
private def box28422_7_gram17_run0 : Option (Grid 12) := box28422_7_gram17_run0Rows.map Grid.ofRows
private theorem box28422_7_gram17_run0_eq : (box28422_7_gram13_right.bind (run row28422Orientation.signs 13 0x619097814231423071302130a974978132709740734071307320)) = box28422_7_gram17_run0 := by decide +kernel

private theorem box28422_7_gram17_run : box28422_7_gram13_right.bind (run row28422Orientation.signs 13 0x619097814231423071302130a974978132709740734071307320) = box28422_7_gram17_run0 :=
  box28422_7_gram17_run0_eq

private def box28422_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram17_run0 0 0 4 7 (-135846931838468) false).map Grid.toRows)
private def box28422_7_gram17_left : Option (Grid 12) := box28422_7_gram17_leftRows.map Grid.ofRows
private theorem box28422_7_gram17_left_eq : splitChild? row28422Orientation.signs box28422_7_gram17_run0 0 0 4 7 (-135846931838468) false = box28422_7_gram17_left := by decide +kernel

private def box28422_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram17_run0 0 0 4 7 (-135846931838468) true).map Grid.toRows)
private def box28422_7_gram17_right : Option (Grid 12) := box28422_7_gram17_rightRows.map Grid.ofRows
private theorem box28422_7_gram17_right_eq : splitChild? row28422Orientation.signs box28422_7_gram17_run0 0 0 4 7 (-135846931838468) true = box28422_7_gram17_right := by decide +kernel

private def box28422_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram17_left.bind (run row28422Orientation.signs 32 0x7210719621966175718475a384939283657397437632703263715371827173402130321098a76197718475a3a89384932173974376927032987153719271719097407340213032107184a97475a3849392839873827321739743703275907190327097407340))).map Grid.toRows)
private def box28422_7_gram18_run0 : Option (Grid 12) := box28422_7_gram18_run0Rows.map Grid.ofRows
private theorem box28422_7_gram18_run0_eq : (box28422_7_gram17_left.bind (run row28422Orientation.signs 32 0x7210719621966175718475a384939283657397437632703263715371827173402130321098a76197718475a3a89384932173974376927032987153719271719097407340213032107184a97475a3849392839873827321739743703275907190327097407340)) = box28422_7_gram18_run0 := by decide +kernel

private def box28422_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram18_run0.bind (run row28422Orientation.signs 19 0x7210719621966175718475a384939283657397437632703263715371827173402130321098a7))).map Grid.toRows)
private def box28422_7_gram18_run32 : Option (Grid 12) := box28422_7_gram18_run32Rows.map Grid.ofRows
private theorem box28422_7_gram18_run32_eq : (box28422_7_gram18_run0.bind (run row28422Orientation.signs 19 0x7210719621966175718475a384939283657397437632703263715371827173402130321098a7)) = box28422_7_gram18_run32 := by decide +kernel

private theorem box28422_7_gram18_run : box28422_7_gram17_left.bind (run row28422Orientation.signs 51 0x7210719621966175718475a384939283657397437632703263715371827173402130321098a76197718475a3a89384932173974376927032987153719271719097407340213032107184a97475a3849392839873827321739743703275907190327097407340) = box28422_7_gram18_run32 :=
  run_from_eq row28422Orientation.signs 32 19 0x7210719621966175718475a384939283657397437632703263715371827173402130321098a76197718475a3a89384932173974376927032987153719271719097407340213032107184a97475a3849392839873827321739743703275907190327097407340 box28422_7_gram18_run0_eq (box28422_7_gram18_run32_eq)

def box28422_7_gram18 : Tree 12 := .close 51 0x7210719621966175718475a384939283657397437632703263715371827173402130321098a76197718475a3a89384932173974376927032987153719271719097407340213032107184a97475a3849392839873827321739743703275907190327097407340
private theorem box28422_7_gram18_checked : box28422_7_gram18.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box28422_7_gram18_run (by decide +kernel)

private def box28422_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram17_right.bind (run row28422Orientation.signs 22 0x75a4549195a3a940a087a893a190a940a087a893a940a087a893a940a087a893a940a087a893a940a087a893))).map Grid.toRows)
private def box28422_7_gram19_run0 : Option (Grid 12) := box28422_7_gram19_run0Rows.map Grid.ofRows
private theorem box28422_7_gram19_run0_eq : (box28422_7_gram17_right.bind (run row28422Orientation.signs 22 0x75a4549195a3a940a087a893a190a940a087a893a940a087a893a940a087a893a940a087a893a940a087a893)) = box28422_7_gram19_run0 := by decide +kernel

private theorem box28422_7_gram19_run : box28422_7_gram17_right.bind (run row28422Orientation.signs 22 0x75a4549195a3a940a087a893a190a940a087a893a940a087a893a940a087a893a940a087a893a940a087a893) = box28422_7_gram19_run0 :=
  box28422_7_gram19_run0_eq

private def box28422_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram19_run0 0 0 0 7 (195143572336401) false).map Grid.toRows)
private def box28422_7_gram19_left : Option (Grid 12) := box28422_7_gram19_leftRows.map Grid.ofRows
private theorem box28422_7_gram19_left_eq : splitChild? row28422Orientation.signs box28422_7_gram19_run0 0 0 0 7 (195143572336401) false = box28422_7_gram19_left := by decide +kernel

private def box28422_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram19_run0 0 0 0 7 (195143572336401) true).map Grid.toRows)
private def box28422_7_gram19_right : Option (Grid 12) := box28422_7_gram19_rightRows.map Grid.ofRows
private theorem box28422_7_gram19_right_eq : splitChild? row28422Orientation.signs box28422_7_gram19_run0 0 0 0 7 (195143572336401) true = box28422_7_gram19_right := by decide +kernel

private def box28422_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram19_left.bind (run row28422Orientation.signs 32 0x71b5b764b462b1627632b781b481b281b451649063a960a921b6b296a6b5b1a56072b9a0ba90619776326571b061b051b9a0a690a940659763976197a097b1a550a3607276426371ba906490a94064976197a0976097b08476926072b451b05150a392835491a0919571b4718271a94021306120a697a0976097b1a5a974a17475a321737692719092704270327097407340))).map Grid.toRows)
private def box28422_7_gram20_run0 : Option (Grid 12) := box28422_7_gram20_run0Rows.map Grid.ofRows
private theorem box28422_7_gram20_run0_eq : (box28422_7_gram19_left.bind (run row28422Orientation.signs 32 0x71b5b764b462b1627632b781b481b281b451649063a960a921b6b296a6b5b1a56072b9a0ba90619776326571b061b051b9a0a690a940659763976197a097b1a550a3607276426371ba906490a94064976197a0976097b08476926072b451b05150a392835491a0919571b4718271a94021306120a697a0976097b1a5a974a17475a321737692719092704270327097407340)) = box28422_7_gram20_run0 := by decide +kernel

private def box28422_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram20_run0.bind (run row28422Orientation.signs 32 0x71b5b764b462b1627632b781b481b281b451649063a960a921b6b296a6b5b1a56072b9a0ba90619776326571b061b051b9a0a690a940659763976197a097b1a550a3607276426371ba906490a94064976197))).map Grid.toRows)
private def box28422_7_gram20_run32 : Option (Grid 12) := box28422_7_gram20_run32Rows.map Grid.ofRows
private theorem box28422_7_gram20_run32_eq : (box28422_7_gram20_run0.bind (run row28422Orientation.signs 32 0x71b5b764b462b1627632b781b481b281b451649063a960a921b6b296a6b5b1a56072b9a0ba90619776326571b061b051b9a0a690a940659763976197a097b1a550a3607276426371ba906490a94064976197)) = box28422_7_gram20_run32 := by decide +kernel

private def box28422_7_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram20_run32.bind (run row28422Orientation.signs 9 0x71b5b764b462b1627632b781b481b281b451))).map Grid.toRows)
private def box28422_7_gram20_run64 : Option (Grid 12) := box28422_7_gram20_run64Rows.map Grid.ofRows
private theorem box28422_7_gram20_run64_eq : (box28422_7_gram20_run32.bind (run row28422Orientation.signs 9 0x71b5b764b462b1627632b781b481b281b451)) = box28422_7_gram20_run64 := by decide +kernel

private theorem box28422_7_gram20_run : box28422_7_gram19_left.bind (run row28422Orientation.signs 73 0x71b5b764b462b1627632b781b481b281b451649063a960a921b6b296a6b5b1a56072b9a0ba90619776326571b061b051b9a0a690a940659763976197a097b1a550a3607276426371ba906490a94064976197a0976097b08476926072b451b05150a392835491a0919571b4718271a94021306120a697a0976097b1a5a974a17475a321737692719092704270327097407340) = box28422_7_gram20_run64 :=
  run_from_eq row28422Orientation.signs 32 41 0x71b5b764b462b1627632b781b481b281b451649063a960a921b6b296a6b5b1a56072b9a0ba90619776326571b061b051b9a0a690a940659763976197a097b1a550a3607276426371ba906490a94064976197a0976097b08476926072b451b05150a392835491a0919571b4718271a94021306120a697a0976097b1a5a974a17475a321737692719092704270327097407340 box28422_7_gram20_run0_eq (run_from_eq row28422Orientation.signs 32 9 0x71b5b764b462b1627632b781b481b281b451649063a960a921b6b296a6b5b1a56072b9a0ba90619776326571b061b051b9a0a690a940659763976197a097b1a550a3607276426371ba906490a94064976197 box28422_7_gram20_run32_eq (box28422_7_gram20_run64_eq))

def box28422_7_gram20 : Tree 12 := .close 73 0x71b5b764b462b1627632b781b481b281b451649063a960a921b6b296a6b5b1a56072b9a0ba90619776326571b061b051b9a0a690a940659763976197a097b1a550a3607276426371ba906490a94064976197a0976097b08476926072b451b05150a392835491a0919571b4718271a94021306120a697a0976097b1a5a974a17475a321737692719092704270327097407340
private theorem box28422_7_gram20_checked : box28422_7_gram20.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box28422_7_gram20_run (by decide +kernel)

private def box28422_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram19_right.bind (run row28422Orientation.signs 32 0xb062b0525091b281827152616021612021b895b6b296b1a5b983b321ba90b296b1a5b062b061b9a0ba90a94061976097a087b1a5a893928321736072b062763298716571637192718271b061ba90a94061976097a087b1a5a8936072b062763263719731ba90a1907190a94061976097a087b084a8937632b4716371b451b05197317190a9406197a087b1a5a89384937692549150919871957192719731a1907190a94071302130a087a07475a352a3a8939283a27382738073987197315290927032709740734071307320))).map Grid.toRows)
private def box28422_7_gram21_run0 : Option (Grid 12) := box28422_7_gram21_run0Rows.map Grid.ofRows
private theorem box28422_7_gram21_run0_eq : (box28422_7_gram19_right.bind (run row28422Orientation.signs 32 0xb062b0525091b281827152616021612021b895b6b296b1a5b983b321ba90b296b1a5b062b061b9a0ba90a94061976097a087b1a5a893928321736072b062763298716571637192718271b061ba90a94061976097a087b1a5a8936072b062763263719731ba90a1907190a94061976097a087b084a8937632b4716371b451b05197317190a9406197a087b1a5a89384937692549150919871957192719731a1907190a94071302130a087a07475a352a3a8939283a27382738073987197315290927032709740734071307320)) = box28422_7_gram21_run0 := by decide +kernel

private def box28422_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram21_run0.bind (run row28422Orientation.signs 32 0xb062b0525091b281827152616021612021b895b6b296b1a5b983b321ba90b296b1a5b062b061b9a0ba90a94061976097a087b1a5a893928321736072b062763298716571637192718271b061ba90a94061976097a087b1a5a8936072b062763263719731ba90a1907190a94061976097a087b084a8937632b4716371b451b05197317190a9406197a087b1a5))).map Grid.toRows)
private def box28422_7_gram21_run32 : Option (Grid 12) := box28422_7_gram21_run32Rows.map Grid.ofRows
private theorem box28422_7_gram21_run32_eq : (box28422_7_gram21_run0.bind (run row28422Orientation.signs 32 0xb062b0525091b281827152616021612021b895b6b296b1a5b983b321ba90b296b1a5b062b061b9a0ba90a94061976097a087b1a5a893928321736072b062763298716571637192718271b061ba90a94061976097a087b1a5a8936072b062763263719731ba90a1907190a94061976097a087b084a8937632b4716371b451b05197317190a9406197a087b1a5)) = box28422_7_gram21_run32 := by decide +kernel

private def box28422_7_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram21_run32.bind (run row28422Orientation.signs 32 0xb062b0525091b281827152616021612021b895b6b296b1a5b983b321ba90b296b1a5b062b061b9a0ba90a94061976097a087b1a5a893928321736072b062763298716571637192718271b061))).map Grid.toRows)
private def box28422_7_gram21_run64 : Option (Grid 12) := box28422_7_gram21_run64Rows.map Grid.ofRows
private theorem box28422_7_gram21_run64_eq : (box28422_7_gram21_run32.bind (run row28422Orientation.signs 32 0xb062b0525091b281827152616021612021b895b6b296b1a5b983b321ba90b296b1a5b062b061b9a0ba90a94061976097a087b1a5a893928321736072b062763298716571637192718271b061)) = box28422_7_gram21_run64 := by decide +kernel

private def box28422_7_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram21_run64.bind (run row28422Orientation.signs 6 0xb062b0525091b28182715261))).map Grid.toRows)
private def box28422_7_gram21_run96 : Option (Grid 12) := box28422_7_gram21_run96Rows.map Grid.ofRows
private theorem box28422_7_gram21_run96_eq : (box28422_7_gram21_run64.bind (run row28422Orientation.signs 6 0xb062b0525091b28182715261)) = box28422_7_gram21_run96 := by decide +kernel

private theorem box28422_7_gram21_run : box28422_7_gram19_right.bind (run row28422Orientation.signs 102 0xb062b0525091b281827152616021612021b895b6b296b1a5b983b321ba90b296b1a5b062b061b9a0ba90a94061976097a087b1a5a893928321736072b062763298716571637192718271b061ba90a94061976097a087b1a5a8936072b062763263719731ba90a1907190a94061976097a087b084a8937632b4716371b451b05197317190a9406197a087b1a5a89384937692549150919871957192719731a1907190a94071302130a087a07475a352a3a8939283a27382738073987197315290927032709740734071307320) = box28422_7_gram21_run96 :=
  run_from_eq row28422Orientation.signs 32 70 0xb062b0525091b281827152616021612021b895b6b296b1a5b983b321ba90b296b1a5b062b061b9a0ba90a94061976097a087b1a5a893928321736072b062763298716571637192718271b061ba90a94061976097a087b1a5a8936072b062763263719731ba90a1907190a94061976097a087b084a8937632b4716371b451b05197317190a9406197a087b1a5a89384937692549150919871957192719731a1907190a94071302130a087a07475a352a3a8939283a27382738073987197315290927032709740734071307320 box28422_7_gram21_run0_eq (run_from_eq row28422Orientation.signs 32 38 0xb062b0525091b281827152616021612021b895b6b296b1a5b983b321ba90b296b1a5b062b061b9a0ba90a94061976097a087b1a5a893928321736072b062763298716571637192718271b061ba90a94061976097a087b1a5a8936072b062763263719731ba90a1907190a94061976097a087b084a8937632b4716371b451b05197317190a9406197a087b1a5 box28422_7_gram21_run32_eq (run_from_eq row28422Orientation.signs 32 6 0xb062b0525091b281827152616021612021b895b6b296b1a5b983b321ba90b296b1a5b062b061b9a0ba90a94061976097a087b1a5a893928321736072b062763298716571637192718271b061 box28422_7_gram21_run64_eq (box28422_7_gram21_run96_eq)))

def box28422_7_gram21 : Tree 12 := .close 102 0xb062b0525091b281827152616021612021b895b6b296b1a5b983b321ba90b296b1a5b062b061b9a0ba90a94061976097a087b1a5a893928321736072b062763298716571637192718271b061ba90a94061976097a087b1a5a8936072b062763263719731ba90a1907190a94061976097a087b084a8937632b4716371b451b05197317190a9406197a087b1a5a89384937692549150919871957192719731a1907190a94071302130a087a07475a352a3a8939283a27382738073987197315290927032709740734071307320
private theorem box28422_7_gram21_checked : box28422_7_gram21.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box28422_7_gram21_run (by decide +kernel)

def box28422_7_gram19 : Tree 12 := .split 22 0x75a4549195a3a940a087a893a190a940a087a893a940a087a893a940a087a893a940a087a893a940a087a893 0 7 (195143572336401) box28422_7_gram20 box28422_7_gram21
private theorem box28422_7_gram19_checked : box28422_7_gram19.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box28422_7_gram19_run box28422_7_gram19_left_eq box28422_7_gram19_right_eq box28422_7_gram20_checked box28422_7_gram21_checked

def box28422_7_gram17 : Tree 12 := .split 13 0x619097814231423071302130a974978132709740734071307320 4 7 (-135846931838468) box28422_7_gram18 box28422_7_gram19
private theorem box28422_7_gram17_checked : box28422_7_gram17.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box28422_7_gram17_run box28422_7_gram17_left_eq box28422_7_gram17_right_eq box28422_7_gram18_checked box28422_7_gram19_checked

def box28422_7_gram13 : Tree 12 := .split 1 0x97a4 0 7 (183543774278826) box28422_7_gram14 box28422_7_gram17
private theorem box28422_7_gram13_checked : box28422_7_gram13.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box28422_7_gram13_run box28422_7_gram13_left_eq box28422_7_gram13_right_eq box28422_7_gram14_checked box28422_7_gram17_checked

def box28422_7_gram11 : Tree 12 := .split 2 0x97817190 4 7 (-157748877743558) box28422_7_gram12 box28422_7_gram13
private theorem box28422_7_gram11_checked : box28422_7_gram11.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box28422_7_gram11_run box28422_7_gram11_left_eq box28422_7_gram11_right_eq box28422_7_gram12_checked box28422_7_gram13_checked

def box28422_7_gram7 : Tree 12 := .split 1 0x97a4 0 7 (160344178163677) box28422_7_gram8 box28422_7_gram11
theorem box28422_7_gram7_checked : box28422_7_gram7.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box28422_7_gram7_run box28422_7_gram7_left_eq box28422_7_gram7_right_eq box28422_7_gram8_checked box28422_7_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
