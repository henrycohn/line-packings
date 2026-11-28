module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box15.Bounds

/-! # Gram checks for row 28422 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28422_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram41_left.bind (run row28422Orientation.signs 18 0xb1a5a190a940a097a940a097a940a0976390a940a097a940a097a940a097a094a9749740))).map Grid.toRows)
private def box28422_15_gram42_run0 : Option (Grid 12) := box28422_15_gram42_run0Rows.map Grid.ofRows
private theorem box28422_15_gram42_run0_eq : (box28422_15_gram41_left.bind (run row28422Orientation.signs 18 0xb1a5a190a940a097a940a097a940a0976390a940a097a940a097a940a097a094a9749740)) = box28422_15_gram42_run0 := by decide +kernel

private theorem box28422_15_gram42_run : box28422_15_gram41_left.bind (run row28422Orientation.signs 18 0xb1a5a190a940a097a940a097a940a0976390a940a097a940a097a940a097a094a9749740) = box28422_15_gram42_run0 :=
  box28422_15_gram42_run0_eq

private def box28422_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram42_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box28422_15_gram42_left : Option (Grid 12) := box28422_15_gram42_leftRows.map Grid.ofRows
private theorem box28422_15_gram42_left_eq : splitChild? row28422Orientation.signs box28422_15_gram42_run0 0 0 4 7 (-97309804089542) false = box28422_15_gram42_left := by decide +kernel

private def box28422_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram42_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box28422_15_gram42_right : Option (Grid 12) := box28422_15_gram42_rightRows.map Grid.ofRows
private theorem box28422_15_gram42_right_eq : splitChild? row28422Orientation.signs box28422_15_gram42_run0 0 0 4 7 (-97309804089542) true = box28422_15_gram42_right := by decide +kernel

private def box28422_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram42_left.bind (run row28422Orientation.signs 32 0x63a960a9a697763263a9a6977632a940a34063a9a697a0977632a94063a9a697a097a940762060a9a697a09761936072a940a0977692a091a190a940a0979270327097407340))).map Grid.toRows)
private def box28422_15_gram43_run0 : Option (Grid 12) := box28422_15_gram43_run0Rows.map Grid.ofRows
private theorem box28422_15_gram43_run0_eq : (box28422_15_gram42_left.bind (run row28422Orientation.signs 32 0x63a960a9a697763263a9a6977632a940a34063a9a697a0977632a94063a9a697a097a940762060a9a697a09761936072a940a0977692a091a190a940a0979270327097407340)) = box28422_15_gram43_run0 := by decide +kernel

private def box28422_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram43_run0.bind (run row28422Orientation.signs 3 0x63a960a9a697))).map Grid.toRows)
private def box28422_15_gram43_run32 : Option (Grid 12) := box28422_15_gram43_run32Rows.map Grid.ofRows
private theorem box28422_15_gram43_run32_eq : (box28422_15_gram43_run0.bind (run row28422Orientation.signs 3 0x63a960a9a697)) = box28422_15_gram43_run32 := by decide +kernel

private theorem box28422_15_gram43_run : box28422_15_gram42_left.bind (run row28422Orientation.signs 35 0x63a960a9a697763263a9a6977632a940a34063a9a697a0977632a94063a9a697a097a940762060a9a697a09761936072a940a0977692a091a190a940a0979270327097407340) = box28422_15_gram43_run32 :=
  run_from_eq row28422Orientation.signs 32 3 0x63a960a9a697763263a9a6977632a940a34063a9a697a0977632a94063a9a697a097a940762060a9a697a09761936072a940a0977692a091a190a940a0979270327097407340 box28422_15_gram43_run0_eq (box28422_15_gram43_run32_eq)

private def box28422_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram43_run32 0 0 0 7 (175982141581469) false).map Grid.toRows)
private def box28422_15_gram43_left : Option (Grid 12) := box28422_15_gram43_leftRows.map Grid.ofRows
private theorem box28422_15_gram43_left_eq : splitChild? row28422Orientation.signs box28422_15_gram43_run32 0 0 0 7 (175982141581469) false = box28422_15_gram43_left := by decide +kernel

private def box28422_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram43_run32 0 0 0 7 (175982141581469) true).map Grid.toRows)
private def box28422_15_gram43_right : Option (Grid 12) := box28422_15_gram43_rightRows.map Grid.ofRows
private theorem box28422_15_gram43_right_eq : splitChild? row28422Orientation.signs box28422_15_gram43_run32 0 0 0 7 (175982141581469) true = box28422_15_gram43_right := by decide +kernel

private def box28422_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram43_left.bind (run row28422Orientation.signs 32 0x73b8b7a5b3a5ba95b96565a3b983a653b35275915391ba51ba90a690a940a340951063a950a9a09795b652b6b2965296b1a565a3b971b761b061ba515041ba90a690a190a940a340951063a96197a097b796b1a595a354a352a350a36072b062763254a1ba90a690a940a34063a9a697a297a0976097b0876072b0627632b781987171909270327097407340))).map Grid.toRows)
private def box28422_15_gram44_run0 : Option (Grid 12) := box28422_15_gram44_run0Rows.map Grid.ofRows
private theorem box28422_15_gram44_run0_eq : (box28422_15_gram43_left.bind (run row28422Orientation.signs 32 0x73b8b7a5b3a5ba95b96565a3b983a653b35275915391ba51ba90a690a940a340951063a950a9a09795b652b6b2965296b1a565a3b971b761b061ba515041ba90a690a190a940a340951063a96197a097b796b1a595a354a352a350a36072b062763254a1ba90a690a940a34063a9a697a297a0976097b0876072b0627632b781987171909270327097407340)) = box28422_15_gram44_run0 := by decide +kernel

private def box28422_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram44_run0.bind (run row28422Orientation.signs 32 0x73b8b7a5b3a5ba95b96565a3b983a653b35275915391ba51ba90a690a940a340951063a950a9a09795b652b6b2965296b1a565a3b971b761b061ba515041ba90a690a190a940a340951063a9))).map Grid.toRows)
private def box28422_15_gram44_run32 : Option (Grid 12) := box28422_15_gram44_run32Rows.map Grid.ofRows
private theorem box28422_15_gram44_run32_eq : (box28422_15_gram44_run0.bind (run row28422Orientation.signs 32 0x73b8b7a5b3a5ba95b96565a3b983a653b35275915391ba51ba90a690a940a340951063a950a9a09795b652b6b2965296b1a565a3b971b761b061ba515041ba90a690a190a940a340951063a9)) = box28422_15_gram44_run32 := by decide +kernel

private def box28422_15_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram44_run32.bind (run row28422Orientation.signs 6 0x73b8b7a5b3a5ba95b96565a3))).map Grid.toRows)
private def box28422_15_gram44_run64 : Option (Grid 12) := box28422_15_gram44_run64Rows.map Grid.ofRows
private theorem box28422_15_gram44_run64_eq : (box28422_15_gram44_run32.bind (run row28422Orientation.signs 6 0x73b8b7a5b3a5ba95b96565a3)) = box28422_15_gram44_run64 := by decide +kernel

private theorem box28422_15_gram44_run : box28422_15_gram43_left.bind (run row28422Orientation.signs 70 0x73b8b7a5b3a5ba95b96565a3b983a653b35275915391ba51ba90a690a940a340951063a950a9a09795b652b6b2965296b1a565a3b971b761b061ba515041ba90a690a190a940a340951063a96197a097b796b1a595a354a352a350a36072b062763254a1ba90a690a940a34063a9a697a297a0976097b0876072b0627632b781987171909270327097407340) = box28422_15_gram44_run64 :=
  run_from_eq row28422Orientation.signs 32 38 0x73b8b7a5b3a5ba95b96565a3b983a653b35275915391ba51ba90a690a940a340951063a950a9a09795b652b6b2965296b1a565a3b971b761b061ba515041ba90a690a190a940a340951063a96197a097b796b1a595a354a352a350a36072b062763254a1ba90a690a940a34063a9a697a297a0976097b0876072b0627632b781987171909270327097407340 box28422_15_gram44_run0_eq (run_from_eq row28422Orientation.signs 32 6 0x73b8b7a5b3a5ba95b96565a3b983a653b35275915391ba51ba90a690a940a340951063a950a9a09795b652b6b2965296b1a565a3b971b761b061ba515041ba90a690a190a940a340951063a9 box28422_15_gram44_run32_eq (box28422_15_gram44_run64_eq))

def box28422_15_gram44 : Tree 12 := .close 70 0x73b8b7a5b3a5ba95b96565a3b983a653b35275915391ba51ba90a690a940a340951063a950a9a09795b652b6b2965296b1a565a3b971b761b061ba515041ba90a690a190a940a340951063a96197a097b796b1a595a354a352a350a36072b062763254a1ba90a690a940a34063a9a697a297a0976097b0876072b0627632b781987171909270327097407340
private theorem box28422_15_gram44_checked : box28422_15_gram44.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box28422_15_gram44_run (by decide +kernel)

private def box28422_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram43_right.bind (run row28422Orientation.signs 32 0x807484938093807298b182b1b971827121b6b296b1a5a195b9757591b7819571ba51ba90a19075a96197a09795b6b1a565a3b091b971b061ba51ba90a690a190b796b1a56072b0627632b061ba90a940a340951063a9a6976197a0976097b16565a350a36072b0627632b061a690a940a34063a9a6976197a0976097b16565a360727632a690a940a340213063a9a6976197a09760727632987171909270327097407340))).map Grid.toRows)
private def box28422_15_gram45_run0 : Option (Grid 12) := box28422_15_gram45_run0Rows.map Grid.ofRows
private theorem box28422_15_gram45_run0_eq : (box28422_15_gram43_right.bind (run row28422Orientation.signs 32 0x807484938093807298b182b1b971827121b6b296b1a5a195b9757591b7819571ba51ba90a19075a96197a09795b6b1a565a3b091b971b061ba51ba90a690a190b796b1a56072b0627632b061ba90a940a340951063a9a6976197a0976097b16565a350a36072b0627632b061a690a940a34063a9a6976197a0976097b16565a360727632a690a940a340213063a9a6976197a09760727632987171909270327097407340)) = box28422_15_gram45_run0 := by decide +kernel

private def box28422_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram45_run0.bind (run row28422Orientation.signs 32 0x807484938093807298b182b1b971827121b6b296b1a5a195b9757591b7819571ba51ba90a19075a96197a09795b6b1a565a3b091b971b061ba51ba90a690a190b796b1a56072b0627632b061ba90a940a340951063a9a6976197a0976097b16565a350a3))).map Grid.toRows)
private def box28422_15_gram45_run32 : Option (Grid 12) := box28422_15_gram45_run32Rows.map Grid.ofRows
private theorem box28422_15_gram45_run32_eq : (box28422_15_gram45_run0.bind (run row28422Orientation.signs 32 0x807484938093807298b182b1b971827121b6b296b1a5a195b9757591b7819571ba51ba90a19075a96197a09795b6b1a565a3b091b971b061ba51ba90a690a190b796b1a56072b0627632b061ba90a940a340951063a9a6976197a0976097b16565a350a3)) = box28422_15_gram45_run32 := by decide +kernel

private def box28422_15_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram45_run32.bind (run row28422Orientation.signs 18 0x807484938093807298b182b1b971827121b6b296b1a5a195b9757591b7819571ba51ba90))).map Grid.toRows)
private def box28422_15_gram45_run64 : Option (Grid 12) := box28422_15_gram45_run64Rows.map Grid.ofRows
private theorem box28422_15_gram45_run64_eq : (box28422_15_gram45_run32.bind (run row28422Orientation.signs 18 0x807484938093807298b182b1b971827121b6b296b1a5a195b9757591b7819571ba51ba90)) = box28422_15_gram45_run64 := by decide +kernel

private theorem box28422_15_gram45_run : box28422_15_gram43_right.bind (run row28422Orientation.signs 82 0x807484938093807298b182b1b971827121b6b296b1a5a195b9757591b7819571ba51ba90a19075a96197a09795b6b1a565a3b091b971b061ba51ba90a690a190b796b1a56072b0627632b061ba90a940a340951063a9a6976197a0976097b16565a350a36072b0627632b061a690a940a34063a9a6976197a0976097b16565a360727632a690a940a340213063a9a6976197a09760727632987171909270327097407340) = box28422_15_gram45_run64 :=
  run_from_eq row28422Orientation.signs 32 50 0x807484938093807298b182b1b971827121b6b296b1a5a195b9757591b7819571ba51ba90a19075a96197a09795b6b1a565a3b091b971b061ba51ba90a690a190b796b1a56072b0627632b061ba90a940a340951063a9a6976197a0976097b16565a350a36072b0627632b061a690a940a34063a9a6976197a0976097b16565a360727632a690a940a340213063a9a6976197a09760727632987171909270327097407340 box28422_15_gram45_run0_eq (run_from_eq row28422Orientation.signs 32 18 0x807484938093807298b182b1b971827121b6b296b1a5a195b9757591b7819571ba51ba90a19075a96197a09795b6b1a565a3b091b971b061ba51ba90a690a190b796b1a56072b0627632b061ba90a940a340951063a9a6976197a0976097b16565a350a3 box28422_15_gram45_run32_eq (box28422_15_gram45_run64_eq))

def box28422_15_gram45 : Tree 12 := .close 82 0x807484938093807298b182b1b971827121b6b296b1a5a195b9757591b7819571ba51ba90a19075a96197a09795b6b1a565a3b091b971b061ba51ba90a690a190b796b1a56072b0627632b061ba90a940a340951063a9a6976197a0976097b16565a350a36072b0627632b061a690a940a34063a9a6976197a0976097b16565a360727632a690a940a340213063a9a6976197a09760727632987171909270327097407340
private theorem box28422_15_gram45_checked : box28422_15_gram45.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box28422_15_gram45_run (by decide +kernel)

def box28422_15_gram43 : Tree 12 := .split 35 0x63a960a9a697763263a9a6977632a940a34063a9a697a0977632a94063a9a697a097a940762060a9a697a09761936072a940a0977692a091a190a940a0979270327097407340 0 7 (175982141581469) box28422_15_gram44 box28422_15_gram45
private theorem box28422_15_gram43_checked : box28422_15_gram43.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box28422_15_gram43_run box28422_15_gram43_left_eq box28422_15_gram43_right_eq box28422_15_gram44_checked box28422_15_gram45_checked

private def box28422_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram42_right.bind (run row28422Orientation.signs 28 0x63a9a697762060a9a6976072b0627620612060a9a6946493a94063a9a69776926072a0919781a940984081309276a0748074719092709740))).map Grid.toRows)
private def box28422_15_gram46_run0 : Option (Grid 12) := box28422_15_gram46_run0Rows.map Grid.ofRows
private theorem box28422_15_gram46_run0_eq : (box28422_15_gram42_right.bind (run row28422Orientation.signs 28 0x63a9a697762060a9a6976072b0627620612060a9a6946493a94063a9a69776926072a0919781a940984081309276a0748074719092709740)) = box28422_15_gram46_run0 := by decide +kernel

private theorem box28422_15_gram46_run : box28422_15_gram42_right.bind (run row28422Orientation.signs 28 0x63a9a697762060a9a6976072b0627620612060a9a6946493a94063a9a69776926072a0919781a940984081309276a0748074719092709740) = box28422_15_gram46_run0 :=
  box28422_15_gram46_run0_eq

private def box28422_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram46_run0 0 0 0 7 (175982141581469) false).map Grid.toRows)
private def box28422_15_gram46_left : Option (Grid 12) := box28422_15_gram46_leftRows.map Grid.ofRows
private theorem box28422_15_gram46_left_eq : splitChild? row28422Orientation.signs box28422_15_gram46_run0 0 0 0 7 (175982141581469) false = box28422_15_gram46_left := by decide +kernel

private def box28422_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram46_run0 0 0 0 7 (175982141581469) true).map Grid.toRows)
private def box28422_15_gram46_right : Option (Grid 12) := box28422_15_gram46_rightRows.map Grid.ofRows
private theorem box28422_15_gram46_right_eq : splitChild? row28422Orientation.signs box28422_15_gram46_run0 0 0 0 7 (175982141581469) true = box28422_15_gram46_right := by decide +kernel

private def box28422_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram46_left.bind (run row28422Orientation.signs 32 0x61b86197b187b1a5ba6397818671b761a69076907190619063a960a9b398a6976197a097b1a5607297819871b9a0ba90a1907190a940a3408130762060a9a697b087a0748074b7819781987171909740))).map Grid.toRows)
private def box28422_15_gram47_run0 : Option (Grid 12) := box28422_15_gram47_run0Rows.map Grid.ofRows
private theorem box28422_15_gram47_run0_eq : (box28422_15_gram46_left.bind (run row28422Orientation.signs 32 0x61b86197b187b1a5ba6397818671b761a69076907190619063a960a9b398a6976197a097b1a5607297819871b9a0ba90a1907190a940a3408130762060a9a697b087a0748074b7819781987171909740)) = box28422_15_gram47_run0 := by decide +kernel

private def box28422_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram47_run0.bind (run row28422Orientation.signs 8 0x61b86197b187b1a5ba6397818671b761))).map Grid.toRows)
private def box28422_15_gram47_run32 : Option (Grid 12) := box28422_15_gram47_run32Rows.map Grid.ofRows
private theorem box28422_15_gram47_run32_eq : (box28422_15_gram47_run0.bind (run row28422Orientation.signs 8 0x61b86197b187b1a5ba6397818671b761)) = box28422_15_gram47_run32 := by decide +kernel

private theorem box28422_15_gram47_run : box28422_15_gram46_left.bind (run row28422Orientation.signs 40 0x61b86197b187b1a5ba6397818671b761a69076907190619063a960a9b398a6976197a097b1a5607297819871b9a0ba90a1907190a940a3408130762060a9a697b087a0748074b7819781987171909740) = box28422_15_gram47_run32 :=
  run_from_eq row28422Orientation.signs 32 8 0x61b86197b187b1a5ba6397818671b761a69076907190619063a960a9b398a6976197a097b1a5607297819871b9a0ba90a1907190a940a3408130762060a9a697b087a0748074b7819781987171909740 box28422_15_gram47_run0_eq (box28422_15_gram47_run32_eq)

def box28422_15_gram47 : Tree 12 := .close 40 0x61b86197b187b1a5ba6397818671b761a69076907190619063a960a9b398a6976197a097b1a5607297819871b9a0ba90a1907190a940a3408130762060a9a697b087a0748074b7819781987171909740
private theorem box28422_15_gram47_checked : box28422_15_gram47.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box28422_15_gram47_run (by decide +kernel)

private def box28422_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram46_right.bind (run row28422Orientation.signs 32 0x61b86197b187b796b1a58193ba6398718671b761a6907690719061909760a940a34063a9b398a6976197a0976097b16565a3819360729871b921a690769071906190219092709760a940762063a9a0979276b165607465a38193607276329871b261a690649061902190a94063a9a69764976197a09760979276819360727632987171909270327097407340))).map Grid.toRows)
private def box28422_15_gram48_run0 : Option (Grid 12) := box28422_15_gram48_run0Rows.map Grid.ofRows
private theorem box28422_15_gram48_run0_eq : (box28422_15_gram46_right.bind (run row28422Orientation.signs 32 0x61b86197b187b796b1a58193ba6398718671b761a6907690719061909760a940a34063a9b398a6976197a0976097b16565a3819360729871b921a690769071906190219092709760a940762063a9a0979276b165607465a38193607276329871b261a690649061902190a94063a9a69764976197a09760979276819360727632987171909270327097407340)) = box28422_15_gram48_run0 := by decide +kernel

private def box28422_15_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram48_run0.bind (run row28422Orientation.signs 32 0x61b86197b187b796b1a58193ba6398718671b761a6907690719061909760a940a34063a9b398a6976197a0976097b16565a3819360729871b921a690769071906190219092709760a9407620))).map Grid.toRows)
private def box28422_15_gram48_run32 : Option (Grid 12) := box28422_15_gram48_run32Rows.map Grid.ofRows
private theorem box28422_15_gram48_run32_eq : (box28422_15_gram48_run0.bind (run row28422Orientation.signs 32 0x61b86197b187b796b1a58193ba6398718671b761a6907690719061909760a940a34063a9b398a6976197a0976097b16565a3819360729871b921a690769071906190219092709760a9407620)) = box28422_15_gram48_run32 := by decide +kernel

private def box28422_15_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram48_run32.bind (run row28422Orientation.signs 6 0x61b86197b187b796b1a58193))).map Grid.toRows)
private def box28422_15_gram48_run64 : Option (Grid 12) := box28422_15_gram48_run64Rows.map Grid.ofRows
private theorem box28422_15_gram48_run64_eq : (box28422_15_gram48_run32.bind (run row28422Orientation.signs 6 0x61b86197b187b796b1a58193)) = box28422_15_gram48_run64 := by decide +kernel

private theorem box28422_15_gram48_run : box28422_15_gram46_right.bind (run row28422Orientation.signs 70 0x61b86197b187b796b1a58193ba6398718671b761a6907690719061909760a940a34063a9b398a6976197a0976097b16565a3819360729871b921a690769071906190219092709760a940762063a9a0979276b165607465a38193607276329871b261a690649061902190a94063a9a69764976197a09760979276819360727632987171909270327097407340) = box28422_15_gram48_run64 :=
  run_from_eq row28422Orientation.signs 32 38 0x61b86197b187b796b1a58193ba6398718671b761a6907690719061909760a940a34063a9b398a6976197a0976097b16565a3819360729871b921a690769071906190219092709760a940762063a9a0979276b165607465a38193607276329871b261a690649061902190a94063a9a69764976197a09760979276819360727632987171909270327097407340 box28422_15_gram48_run0_eq (run_from_eq row28422Orientation.signs 32 6 0x61b86197b187b796b1a58193ba6398718671b761a6907690719061909760a940a34063a9b398a6976197a0976097b16565a3819360729871b921a690769071906190219092709760a9407620 box28422_15_gram48_run32_eq (box28422_15_gram48_run64_eq))

def box28422_15_gram48 : Tree 12 := .close 70 0x61b86197b187b796b1a58193ba6398718671b761a6907690719061909760a940a34063a9b398a6976197a0976097b16565a3819360729871b921a690769071906190219092709760a940762063a9a0979276b165607465a38193607276329871b261a690649061902190a94063a9a69764976197a09760979276819360727632987171909270327097407340
private theorem box28422_15_gram48_checked : box28422_15_gram48.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box28422_15_gram48_run (by decide +kernel)

def box28422_15_gram46 : Tree 12 := .split 28 0x63a9a697762060a9a6976072b0627620612060a9a6946493a94063a9a69776926072a0919781a940984081309276a0748074719092709740 0 7 (175982141581469) box28422_15_gram47 box28422_15_gram48
private theorem box28422_15_gram46_checked : box28422_15_gram46.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram42_right = true :=
  Tree.checkToFrom_split_eq box28422_15_gram46_run box28422_15_gram46_left_eq box28422_15_gram46_right_eq box28422_15_gram47_checked box28422_15_gram48_checked

def box28422_15_gram42 : Tree 12 := .split 18 0xb1a5a190a940a097a940a097a940a0976390a940a097a940a097a940a097a094a9749740 4 7 (-97309804089542) box28422_15_gram43 box28422_15_gram46
theorem box28422_15_gram42_checked : box28422_15_gram42.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box28422_15_gram42_run box28422_15_gram42_left_eq box28422_15_gram42_right_eq box28422_15_gram43_checked box28422_15_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
