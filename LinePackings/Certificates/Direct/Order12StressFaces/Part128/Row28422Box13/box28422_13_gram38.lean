module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box13.Bounds

/-! # Gram checks for row 28422 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28422_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram30_right.bind (run row28422Orientation.signs 6 0x978171909781719097407120))).map Grid.toRows)
private def box28422_13_gram38_run0 : Option (Grid 12) := box28422_13_gram38_run0Rows.map Grid.ofRows
private theorem box28422_13_gram38_run0_eq : (box28422_13_gram30_right.bind (run row28422Orientation.signs 6 0x978171909781719097407120)) = box28422_13_gram38_run0 := by decide +kernel

private theorem box28422_13_gram38_run : box28422_13_gram30_right.bind (run row28422Orientation.signs 6 0x978171909781719097407120) = box28422_13_gram38_run0 :=
  box28422_13_gram38_run0_eq

private def box28422_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram38_run0 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box28422_13_gram38_left : Option (Grid 12) := box28422_13_gram38_leftRows.map Grid.ofRows
private theorem box28422_13_gram38_left_eq : splitChild? row28422Orientation.signs box28422_13_gram38_run0 0 0 4 7 (-73001715535640) false = box28422_13_gram38_left := by decide +kernel

private def box28422_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram38_run0 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box28422_13_gram38_right : Option (Grid 12) := box28422_13_gram38_rightRows.map Grid.ofRows
private theorem box28422_13_gram38_right_eq : splitChild? row28422Orientation.signs box28422_13_gram38_run0 0 0 4 7 (-73001715535640) true = box28422_13_gram38_right := by decide +kernel

private def box28422_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram38_left.bind (run row28422Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box28422_13_gram39_run0 : Option (Grid 12) := box28422_13_gram39_run0Rows.map Grid.ofRows
private theorem box28422_13_gram39_run0_eq : (box28422_13_gram38_left.bind (run row28422Orientation.signs 1 0x42a7)) = box28422_13_gram39_run0 := by decide +kernel

private theorem box28422_13_gram39_run : box28422_13_gram38_left.bind (run row28422Orientation.signs 1 0x42a7) = box28422_13_gram39_run0 :=
  box28422_13_gram39_run0_eq

private def box28422_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram39_run0 0 0 0 7 (186300274118917) false).map Grid.toRows)
private def box28422_13_gram39_left : Option (Grid 12) := box28422_13_gram39_leftRows.map Grid.ofRows
private theorem box28422_13_gram39_left_eq : splitChild? row28422Orientation.signs box28422_13_gram39_run0 0 0 0 7 (186300274118917) false = box28422_13_gram39_left := by decide +kernel

private def box28422_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram39_run0 0 0 0 7 (186300274118917) true).map Grid.toRows)
private def box28422_13_gram39_right : Option (Grid 12) := box28422_13_gram39_rightRows.map Grid.ofRows
private theorem box28422_13_gram39_right_eq : splitChild? row28422Orientation.signs box28422_13_gram39_run0 0 0 0 7 (186300274118917) true = box28422_13_gram39_right := by decide +kernel

private def box28422_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram39_left.bind (run row28422Orientation.signs 20 0xa097a940a097a940a097b1a5a190a940a0976390a940a097a940a097a940a097a940a097a9749740))).map Grid.toRows)
private def box28422_13_gram40_run0 : Option (Grid 12) := box28422_13_gram40_run0Rows.map Grid.ofRows
private theorem box28422_13_gram40_run0_eq : (box28422_13_gram39_left.bind (run row28422Orientation.signs 20 0xa097a940a097a940a097b1a5a190a940a0976390a940a097a940a097a940a097a940a097a9749740)) = box28422_13_gram40_run0 := by decide +kernel

private theorem box28422_13_gram40_run : box28422_13_gram39_left.bind (run row28422Orientation.signs 20 0xa097a940a097a940a097b1a5a190a940a0976390a940a097a940a097a940a097a940a097a9749740) = box28422_13_gram40_run0 :=
  box28422_13_gram40_run0_eq

private def box28422_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram40_run0 0 0 4 7 (-95661427252296) false).map Grid.toRows)
private def box28422_13_gram40_left : Option (Grid 12) := box28422_13_gram40_leftRows.map Grid.ofRows
private theorem box28422_13_gram40_left_eq : splitChild? row28422Orientation.signs box28422_13_gram40_run0 0 0 4 7 (-95661427252296) false = box28422_13_gram40_left := by decide +kernel

private def box28422_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram40_run0 0 0 4 7 (-95661427252296) true).map Grid.toRows)
private def box28422_13_gram40_right : Option (Grid 12) := box28422_13_gram40_rightRows.map Grid.ofRows
private theorem box28422_13_gram40_right_eq : splitChild? row28422Orientation.signs box28422_13_gram40_run0 0 0 4 7 (-95661427252296) true = box28422_13_gram40_right := by decide +kernel

private def box28422_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram40_left.bind (run row28422Orientation.signs 32 0x90b5b0a550a4b06254915091951060a950a995b6b97565a3a653759153915091b781951075a963a995b6b1a565a3a6535041b9a0ba90a69063a954a350a3a6536072b0627632b0616190a94063a960a96197a097b1a5a65360727632ba9063a9b084a653b062b4516190a940a34063a960a9a097b496b1a5a653654354a1b9a0ba90a6906490a190a940a34063a960a9a6976497a09775a4b08464936072b0627632b451a94063a960a9a697a097763254a1a190a940762063a960a9a697a09776926072a091b471a940a0979276a091b781a190719092703270a94097407340))).map Grid.toRows)
private def box28422_13_gram41_run0 : Option (Grid 12) := box28422_13_gram41_run0Rows.map Grid.ofRows
private theorem box28422_13_gram41_run0_eq : (box28422_13_gram40_left.bind (run row28422Orientation.signs 32 0x90b5b0a550a4b06254915091951060a950a995b6b97565a3a653759153915091b781951075a963a995b6b1a565a3a6535041b9a0ba90a69063a954a350a3a6536072b0627632b0616190a94063a960a96197a097b1a5a65360727632ba9063a9b084a653b062b4516190a940a34063a960a9a097b496b1a5a653654354a1b9a0ba90a6906490a190a940a34063a960a9a6976497a09775a4b08464936072b0627632b451a94063a960a9a697a097763254a1a190a940762063a960a9a697a09776926072a091b471a940a0979276a091b781a190719092703270a94097407340)) = box28422_13_gram41_run0 := by decide +kernel

private def box28422_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram41_run0.bind (run row28422Orientation.signs 32 0x90b5b0a550a4b06254915091951060a950a995b6b97565a3a653759153915091b781951075a963a995b6b1a565a3a6535041b9a0ba90a69063a954a350a3a6536072b0627632b0616190a94063a960a96197a097b1a5a65360727632ba9063a9b084a653b062b4516190a940a34063a960a9a097b496b1a5a653654354a1b9a0ba90a6906490a190a940a34063a960a9a6976497a09775a4b08464936072b062))).map Grid.toRows)
private def box28422_13_gram41_run32 : Option (Grid 12) := box28422_13_gram41_run32Rows.map Grid.ofRows
private theorem box28422_13_gram41_run32_eq : (box28422_13_gram41_run0.bind (run row28422Orientation.signs 32 0x90b5b0a550a4b06254915091951060a950a995b6b97565a3a653759153915091b781951075a963a995b6b1a565a3a6535041b9a0ba90a69063a954a350a3a6536072b0627632b0616190a94063a960a96197a097b1a5a65360727632ba9063a9b084a653b062b4516190a940a34063a960a9a097b496b1a5a653654354a1b9a0ba90a6906490a190a940a34063a960a9a6976497a09775a4b08464936072b062)) = box28422_13_gram41_run32 := by decide +kernel

private def box28422_13_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram41_run32.bind (run row28422Orientation.signs 32 0x90b5b0a550a4b06254915091951060a950a995b6b97565a3a653759153915091b781951075a963a995b6b1a565a3a6535041b9a0ba90a69063a954a350a3a6536072b0627632b0616190a94063a960a96197a097b1a5a65360727632ba9063a9))).map Grid.toRows)
private def box28422_13_gram41_run64 : Option (Grid 12) := box28422_13_gram41_run64Rows.map Grid.ofRows
private theorem box28422_13_gram41_run64_eq : (box28422_13_gram41_run32.bind (run row28422Orientation.signs 32 0x90b5b0a550a4b06254915091951060a950a995b6b97565a3a653759153915091b781951075a963a995b6b1a565a3a6535041b9a0ba90a69063a954a350a3a6536072b0627632b0616190a94063a960a96197a097b1a5a65360727632ba9063a9)) = box28422_13_gram41_run64 := by decide +kernel

private def box28422_13_gram41_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram41_run64.bind (run row28422Orientation.signs 16 0x90b5b0a550a4b06254915091951060a950a995b6b97565a3a653759153915091))).map Grid.toRows)
private def box28422_13_gram41_run96 : Option (Grid 12) := box28422_13_gram41_run96Rows.map Grid.ofRows
private theorem box28422_13_gram41_run96_eq : (box28422_13_gram41_run64.bind (run row28422Orientation.signs 16 0x90b5b0a550a4b06254915091951060a950a995b6b97565a3a653759153915091)) = box28422_13_gram41_run96 := by decide +kernel

private theorem box28422_13_gram41_run : box28422_13_gram40_left.bind (run row28422Orientation.signs 112 0x90b5b0a550a4b06254915091951060a950a995b6b97565a3a653759153915091b781951075a963a995b6b1a565a3a6535041b9a0ba90a69063a954a350a3a6536072b0627632b0616190a94063a960a96197a097b1a5a65360727632ba9063a9b084a653b062b4516190a940a34063a960a9a097b496b1a5a653654354a1b9a0ba90a6906490a190a940a34063a960a9a6976497a09775a4b08464936072b0627632b451a94063a960a9a697a097763254a1a190a940762063a960a9a697a09776926072a091b471a940a0979276a091b781a190719092703270a94097407340) = box28422_13_gram41_run96 :=
  run_from_eq row28422Orientation.signs 32 80 0x90b5b0a550a4b06254915091951060a950a995b6b97565a3a653759153915091b781951075a963a995b6b1a565a3a6535041b9a0ba90a69063a954a350a3a6536072b0627632b0616190a94063a960a96197a097b1a5a65360727632ba9063a9b084a653b062b4516190a940a34063a960a9a097b496b1a5a653654354a1b9a0ba90a6906490a190a940a34063a960a9a6976497a09775a4b08464936072b0627632b451a94063a960a9a697a097763254a1a190a940762063a960a9a697a09776926072a091b471a940a0979276a091b781a190719092703270a94097407340 box28422_13_gram41_run0_eq (run_from_eq row28422Orientation.signs 32 48 0x90b5b0a550a4b06254915091951060a950a995b6b97565a3a653759153915091b781951075a963a995b6b1a565a3a6535041b9a0ba90a69063a954a350a3a6536072b0627632b0616190a94063a960a96197a097b1a5a65360727632ba9063a9b084a653b062b4516190a940a34063a960a9a097b496b1a5a653654354a1b9a0ba90a6906490a190a940a34063a960a9a6976497a09775a4b08464936072b062 box28422_13_gram41_run32_eq (run_from_eq row28422Orientation.signs 32 16 0x90b5b0a550a4b06254915091951060a950a995b6b97565a3a653759153915091b781951075a963a995b6b1a565a3a6535041b9a0ba90a69063a954a350a3a6536072b0627632b0616190a94063a960a96197a097b1a5a65360727632ba9063a9 box28422_13_gram41_run64_eq (box28422_13_gram41_run96_eq)))

def box28422_13_gram41 : Tree 12 := .close 112 0x90b5b0a550a4b06254915091951060a950a995b6b97565a3a653759153915091b781951075a963a995b6b1a565a3a6535041b9a0ba90a69063a954a350a3a6536072b0627632b0616190a94063a960a96197a097b1a5a65360727632ba9063a9b084a653b062b4516190a940a34063a960a9a097b496b1a5a653654354a1b9a0ba90a6906490a190a940a34063a960a9a6976497a09775a4b08464936072b0627632b451a94063a960a9a697a097763254a1a190a940762063a960a9a697a09776926072a091b471a940a0979276a091b781a190719092703270a94097407340
private theorem box28422_13_gram41_checked : box28422_13_gram41.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box28422_13_gram41_run (by decide +kernel)

private def box28422_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram40_right.bind (run row28422Orientation.signs 32 0xb06460b2b462b062b291b091b481b281428192718271b261b061b45164902190b910b198619760979276b1a58493ba636072b06254a1b921a6907690764063a9b398a097b16565a360729871b261b9a0a6906490a1907190619021909270a940a340762063a960a9a6976197a09792767184b084849364936193b4636072b0629781b48198717190a940762063a960a9a6976497a0977184849376926072a0919781a94098308130981092767184a07480748493819376929871719092709740))).map Grid.toRows)
private def box28422_13_gram42_run0 : Option (Grid 12) := box28422_13_gram42_run0Rows.map Grid.ofRows
private theorem box28422_13_gram42_run0_eq : (box28422_13_gram40_right.bind (run row28422Orientation.signs 32 0xb06460b2b462b062b291b091b481b281428192718271b261b061b45164902190b910b198619760979276b1a58493ba636072b06254a1b921a6907690764063a9b398a097b16565a360729871b261b9a0a6906490a1907190619021909270a940a340762063a960a9a6976197a09792767184b084849364936193b4636072b0629781b48198717190a940762063a960a9a6976497a0977184849376926072a0919781a94098308130981092767184a07480748493819376929871719092709740)) = box28422_13_gram42_run0 := by decide +kernel

private def box28422_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram42_run0.bind (run row28422Orientation.signs 32 0xb06460b2b462b062b291b091b481b281428192718271b261b061b45164902190b910b198619760979276b1a58493ba636072b06254a1b921a6907690764063a9b398a097b16565a360729871b261b9a0a6906490a1907190619021909270a940a340762063a960a9a6976197a09792767184b084849364936193b4636072b062))).map Grid.toRows)
private def box28422_13_gram42_run32 : Option (Grid 12) := box28422_13_gram42_run32Rows.map Grid.ofRows
private theorem box28422_13_gram42_run32_eq : (box28422_13_gram42_run0.bind (run row28422Orientation.signs 32 0xb06460b2b462b062b291b091b481b281428192718271b261b061b45164902190b910b198619760979276b1a58493ba636072b06254a1b921a6907690764063a9b398a097b16565a360729871b261b9a0a6906490a1907190619021909270a940a340762063a960a9a6976197a09792767184b084849364936193b4636072b062)) = box28422_13_gram42_run32 := by decide +kernel

private def box28422_13_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram42_run32.bind (run row28422Orientation.signs 32 0xb06460b2b462b062b291b091b481b281428192718271b261b061b45164902190b910b198619760979276b1a58493ba636072b06254a1b921a6907690764063a9))).map Grid.toRows)
private def box28422_13_gram42_run64 : Option (Grid 12) := box28422_13_gram42_run64Rows.map Grid.ofRows
private theorem box28422_13_gram42_run64_eq : (box28422_13_gram42_run32.bind (run row28422Orientation.signs 32 0xb06460b2b462b062b291b091b481b281428192718271b261b061b45164902190b910b198619760979276b1a58493ba636072b06254a1b921a6907690764063a9)) = box28422_13_gram42_run64 := by decide +kernel

private theorem box28422_13_gram42_run : box28422_13_gram40_right.bind (run row28422Orientation.signs 96 0xb06460b2b462b062b291b091b481b281428192718271b261b061b45164902190b910b198619760979276b1a58493ba636072b06254a1b921a6907690764063a9b398a097b16565a360729871b261b9a0a6906490a1907190619021909270a940a340762063a960a9a6976197a09792767184b084849364936193b4636072b0629781b48198717190a940762063a960a9a6976497a0977184849376926072a0919781a94098308130981092767184a07480748493819376929871719092709740) = box28422_13_gram42_run64 :=
  run_from_eq row28422Orientation.signs 32 64 0xb06460b2b462b062b291b091b481b281428192718271b261b061b45164902190b910b198619760979276b1a58493ba636072b06254a1b921a6907690764063a9b398a097b16565a360729871b261b9a0a6906490a1907190619021909270a940a340762063a960a9a6976197a09792767184b084849364936193b4636072b0629781b48198717190a940762063a960a9a6976497a0977184849376926072a0919781a94098308130981092767184a07480748493819376929871719092709740 box28422_13_gram42_run0_eq (run_from_eq row28422Orientation.signs 32 32 0xb06460b2b462b062b291b091b481b281428192718271b261b061b45164902190b910b198619760979276b1a58493ba636072b06254a1b921a6907690764063a9b398a097b16565a360729871b261b9a0a6906490a1907190619021909270a940a340762063a960a9a6976197a09792767184b084849364936193b4636072b062 box28422_13_gram42_run32_eq (box28422_13_gram42_run64_eq))

def box28422_13_gram42 : Tree 12 := .close 96 0xb06460b2b462b062b291b091b481b281428192718271b261b061b45164902190b910b198619760979276b1a58493ba636072b06254a1b921a6907690764063a9b398a097b16565a360729871b261b9a0a6906490a1907190619021909270a940a340762063a960a9a6976197a09792767184b084849364936193b4636072b0629781b48198717190a940762063a960a9a6976497a0977184849376926072a0919781a94098308130981092767184a07480748493819376929871719092709740
private theorem box28422_13_gram42_checked : box28422_13_gram42.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box28422_13_gram42_run (by decide +kernel)

def box28422_13_gram40 : Tree 12 := .split 20 0xa097a940a097a940a097b1a5a190a940a0976390a940a097a940a097a940a097a940a097a9749740 4 7 (-95661427252296) box28422_13_gram41 box28422_13_gram42
private theorem box28422_13_gram40_checked : box28422_13_gram40.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box28422_13_gram40_run box28422_13_gram40_left_eq box28422_13_gram40_right_eq box28422_13_gram41_checked box28422_13_gram42_checked

private def box28422_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram39_right.bind (run row28422Orientation.signs 2 0x63907320))).map Grid.toRows)
private def box28422_13_gram43_run0 : Option (Grid 12) := box28422_13_gram43_run0Rows.map Grid.ofRows
private theorem box28422_13_gram43_run0_eq : (box28422_13_gram39_right.bind (run row28422Orientation.signs 2 0x63907320)) = box28422_13_gram43_run0 := by decide +kernel

private theorem box28422_13_gram43_run : box28422_13_gram39_right.bind (run row28422Orientation.signs 2 0x63907320) = box28422_13_gram43_run0 :=
  box28422_13_gram43_run0_eq

private def box28422_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram43_run0 0 0 4 7 (-95661427252296) false).map Grid.toRows)
private def box28422_13_gram43_left : Option (Grid 12) := box28422_13_gram43_leftRows.map Grid.ofRows
private theorem box28422_13_gram43_left_eq : splitChild? row28422Orientation.signs box28422_13_gram43_run0 0 0 4 7 (-95661427252296) false = box28422_13_gram43_left := by decide +kernel

private def box28422_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram43_run0 0 0 4 7 (-95661427252296) true).map Grid.toRows)
private def box28422_13_gram43_right : Option (Grid 12) := box28422_13_gram43_rightRows.map Grid.ofRows
private theorem box28422_13_gram43_right_eq : splitChild? row28422Orientation.signs box28422_13_gram43_run0 0 0 4 7 (-95661427252296) true = box28422_13_gram43_right := by decide +kernel

private def box28422_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram43_left.bind (run row28422Orientation.signs 4 0x4231213032707340))).map Grid.toRows)
private def box28422_13_gram44_run0 : Option (Grid 12) := box28422_13_gram44_run0Rows.map Grid.ofRows
private theorem box28422_13_gram44_run0_eq : (box28422_13_gram43_left.bind (run row28422Orientation.signs 4 0x4231213032707340)) = box28422_13_gram44_run0 := by decide +kernel

private theorem box28422_13_gram44_run : box28422_13_gram43_left.bind (run row28422Orientation.signs 4 0x4231213032707340) = box28422_13_gram44_run0 :=
  box28422_13_gram44_run0_eq

private def box28422_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram44_run0 0 0 0 7 (197630129977245) false).map Grid.toRows)
private def box28422_13_gram44_left : Option (Grid 12) := box28422_13_gram44_leftRows.map Grid.ofRows
private theorem box28422_13_gram44_left_eq : splitChild? row28422Orientation.signs box28422_13_gram44_run0 0 0 0 7 (197630129977245) false = box28422_13_gram44_left := by decide +kernel

private def box28422_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram44_run0 0 0 0 7 (197630129977245) true).map Grid.toRows)
private def box28422_13_gram44_right : Option (Grid 12) := box28422_13_gram44_rightRows.map Grid.ofRows
private theorem box28422_13_gram44_right_eq : splitChild? row28422Orientation.signs box28422_13_gram44_run0 0 0 0 7 (197630129977245) true = box28422_13_gram44_right := by decide +kernel

private def box28422_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram44_left.bind (run row28422Orientation.signs 23 0x60976072763263a9a697763263a9a6976493a190a94063a9a697a0976193a940a0977692a9749270327097407340))).map Grid.toRows)
private def box28422_13_gram45_run0 : Option (Grid 12) := box28422_13_gram45_run0Rows.map Grid.ofRows
private theorem box28422_13_gram45_run0_eq : (box28422_13_gram44_left.bind (run row28422Orientation.signs 23 0x60976072763263a9a697763263a9a6976493a190a94063a9a697a0976193a940a0977692a9749270327097407340)) = box28422_13_gram45_run0 := by decide +kernel

private theorem box28422_13_gram45_run : box28422_13_gram44_left.bind (run row28422Orientation.signs 23 0x60976072763263a9a697763263a9a6976493a190a94063a9a697a0976193a940a0977692a9749270327097407340) = box28422_13_gram45_run0 :=
  box28422_13_gram45_run0_eq

private def box28422_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram45_run0 0 0 4 7 (-106991283110624) false).map Grid.toRows)
private def box28422_13_gram45_left : Option (Grid 12) := box28422_13_gram45_leftRows.map Grid.ofRows
private theorem box28422_13_gram45_left_eq : splitChild? row28422Orientation.signs box28422_13_gram45_run0 0 0 4 7 (-106991283110624) false = box28422_13_gram45_left := by decide +kernel

private def box28422_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram45_run0 0 0 4 7 (-106991283110624) true).map Grid.toRows)
private def box28422_13_gram45_right : Option (Grid 12) := box28422_13_gram45_rightRows.map Grid.ofRows
private theorem box28422_13_gram45_right_eq : splitChild? row28422Orientation.signs box28422_13_gram45_run0 0 0 4 7 (-106991283110624) true = box28422_13_gram45_right := by decide +kernel

private def box28422_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram45_left.bind (run row28422Orientation.signs 32 0x73b2b382b37282b1b781b28182712130321021b6b2969276b3a5b1a5b9a0ba906197b0627632b061639761976097b16565a360727632a651a690a190a940a340213063976197a07465a360727642a6906490719092704270327097407340))).map Grid.toRows)
private def box28422_13_gram46_run0 : Option (Grid 12) := box28422_13_gram46_run0Rows.map Grid.ofRows
private theorem box28422_13_gram46_run0_eq : (box28422_13_gram45_left.bind (run row28422Orientation.signs 32 0x73b2b382b37282b1b781b28182712130321021b6b2969276b3a5b1a5b9a0ba906197b0627632b061639761976097b16565a360727632a651a690a190a940a340213063976197a07465a360727642a6906490719092704270327097407340)) = box28422_13_gram46_run0 := by decide +kernel

private def box28422_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram46_run0.bind (run row28422Orientation.signs 15 0x73b2b382b37282b1b781b28182712130321021b6b2969276b3a5b1a5b9a0))).map Grid.toRows)
private def box28422_13_gram46_run32 : Option (Grid 12) := box28422_13_gram46_run32Rows.map Grid.ofRows
private theorem box28422_13_gram46_run32_eq : (box28422_13_gram46_run0.bind (run row28422Orientation.signs 15 0x73b2b382b37282b1b781b28182712130321021b6b2969276b3a5b1a5b9a0)) = box28422_13_gram46_run32 := by decide +kernel

private theorem box28422_13_gram46_run : box28422_13_gram45_left.bind (run row28422Orientation.signs 47 0x73b2b382b37282b1b781b28182712130321021b6b2969276b3a5b1a5b9a0ba906197b0627632b061639761976097b16565a360727632a651a690a190a940a340213063976197a07465a360727642a6906490719092704270327097407340) = box28422_13_gram46_run32 :=
  run_from_eq row28422Orientation.signs 32 15 0x73b2b382b37282b1b781b28182712130321021b6b2969276b3a5b1a5b9a0ba906197b0627632b061639761976097b16565a360727632a651a690a190a940a340213063976197a07465a360727642a6906490719092704270327097407340 box28422_13_gram46_run0_eq (box28422_13_gram46_run32_eq)

def box28422_13_gram46 : Tree 12 := .close 47 0x73b2b382b37282b1b781b28182712130321021b6b2969276b3a5b1a5b9a0ba906197b0627632b061639761976097b16565a360727632a651a690a190a940a340213063976197a07465a360727642a6906490719092704270327097407340
private theorem box28422_13_gram46_checked : box28422_13_gram46.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box28422_13_gram46_run (by decide +kernel)

private def box28422_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram45_right.bind (run row28422Orientation.signs 32 0x20b7b097b796b2969276b0a55091b981b781b9715061ba51ba907620609795b6b1a5b061b9a0ba907690a190a9406197a097b16565a381936072b0629871b061a651a6907690a190a940a340639761976097b1a5a174a07465a3819360729871a69076907190927097407340))).map Grid.toRows)
private def box28422_13_gram47_run0 : Option (Grid 12) := box28422_13_gram47_run0Rows.map Grid.ofRows
private theorem box28422_13_gram47_run0_eq : (box28422_13_gram45_right.bind (run row28422Orientation.signs 32 0x20b7b097b796b2969276b0a55091b981b781b9715061ba51ba907620609795b6b1a5b061b9a0ba907690a190a9406197a097b16565a381936072b0629871b061a651a6907690a190a940a340639761976097b1a5a174a07465a3819360729871a69076907190927097407340)) = box28422_13_gram47_run0 := by decide +kernel

private def box28422_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram47_run0.bind (run row28422Orientation.signs 22 0x20b7b097b796b2969276b0a55091b981b781b9715061ba51ba907620609795b6b1a5b061b9a0ba907690a190))).map Grid.toRows)
private def box28422_13_gram47_run32 : Option (Grid 12) := box28422_13_gram47_run32Rows.map Grid.ofRows
private theorem box28422_13_gram47_run32_eq : (box28422_13_gram47_run0.bind (run row28422Orientation.signs 22 0x20b7b097b796b2969276b0a55091b981b781b9715061ba51ba907620609795b6b1a5b061b9a0ba907690a190)) = box28422_13_gram47_run32 := by decide +kernel

private theorem box28422_13_gram47_run : box28422_13_gram45_right.bind (run row28422Orientation.signs 54 0x20b7b097b796b2969276b0a55091b981b781b9715061ba51ba907620609795b6b1a5b061b9a0ba907690a190a9406197a097b16565a381936072b0629871b061a651a6907690a190a940a340639761976097b1a5a174a07465a3819360729871a69076907190927097407340) = box28422_13_gram47_run32 :=
  run_from_eq row28422Orientation.signs 32 22 0x20b7b097b796b2969276b0a55091b981b781b9715061ba51ba907620609795b6b1a5b061b9a0ba907690a190a9406197a097b16565a381936072b0629871b061a651a6907690a190a940a340639761976097b1a5a174a07465a3819360729871a69076907190927097407340 box28422_13_gram47_run0_eq (box28422_13_gram47_run32_eq)

def box28422_13_gram47 : Tree 12 := .close 54 0x20b7b097b796b2969276b0a55091b981b781b9715061ba51ba907620609795b6b1a5b061b9a0ba907690a190a9406197a097b16565a381936072b0629871b061a651a6907690a190a940a340639761976097b1a5a174a07465a3819360729871a69076907190927097407340
private theorem box28422_13_gram47_checked : box28422_13_gram47.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box28422_13_gram47_run (by decide +kernel)

def box28422_13_gram45 : Tree 12 := .split 23 0x60976072763263a9a697763263a9a6976493a190a94063a9a697a0976193a940a0977692a9749270327097407340 4 7 (-106991283110624) box28422_13_gram46 box28422_13_gram47
private theorem box28422_13_gram45_checked : box28422_13_gram45.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram44_left = true :=
  Tree.checkToFrom_split_eq box28422_13_gram45_run box28422_13_gram45_left_eq box28422_13_gram45_right_eq box28422_13_gram46_checked box28422_13_gram47_checked

private def box28422_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram44_right.bind (run row28422Orientation.signs 16 0x61906072509195a37692928382712130a097a974719092703270974073407320))).map Grid.toRows)
private def box28422_13_gram48_run0 : Option (Grid 12) := box28422_13_gram48_run0Rows.map Grid.ofRows
private theorem box28422_13_gram48_run0_eq : (box28422_13_gram44_right.bind (run row28422Orientation.signs 16 0x61906072509195a37692928382712130a097a974719092703270974073407320)) = box28422_13_gram48_run0 := by decide +kernel

private theorem box28422_13_gram48_run : box28422_13_gram44_right.bind (run row28422Orientation.signs 16 0x61906072509195a37692928382712130a097a974719092703270974073407320) = box28422_13_gram48_run0 :=
  box28422_13_gram48_run0_eq

private def box28422_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram48_run0 0 0 4 7 (-106991283110624) false).map Grid.toRows)
private def box28422_13_gram48_left : Option (Grid 12) := box28422_13_gram48_leftRows.map Grid.ofRows
private theorem box28422_13_gram48_left_eq : splitChild? row28422Orientation.signs box28422_13_gram48_run0 0 0 4 7 (-106991283110624) false = box28422_13_gram48_left := by decide +kernel

private def box28422_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram48_run0 0 0 4 7 (-106991283110624) true).map Grid.toRows)
private def box28422_13_gram48_right : Option (Grid 12) := box28422_13_gram48_rightRows.map Grid.ofRows
private theorem box28422_13_gram48_right_eq : splitChild? row28422Orientation.signs box28422_13_gram48_run0 0 0 4 7 (-106991283110624) true = box28422_13_gram48_right := by decide +kernel

private def box28422_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram48_left.bind (run row28422Orientation.signs 32 0xb796b296b1a5b983b321ba90b296b1a5b983b062b091b321ba906097b296b1a57642b0915261b921ba904210b296b1a5b062b0916571b921ba906097b296b1a5b0627642b061b921ba906490321061976097b296b1a5b061b9a0ba90b1a5928382736072b062764292718271b061b9a0ba90649021304210321061976097b1a56072b0627642b061ba90649021304210321061976097b1a56072b0627642ba9064902130421032106097b0846072b0627642b43264902130421032106097607276426490a190a94021304210b398659764976097a074807475a384932173769298719571b4719271759042703270974073407140))).map Grid.toRows)
private def box28422_13_gram49_run0 : Option (Grid 12) := box28422_13_gram49_run0Rows.map Grid.ofRows
private theorem box28422_13_gram49_run0_eq : (box28422_13_gram48_left.bind (run row28422Orientation.signs 32 0xb796b296b1a5b983b321ba90b296b1a5b983b062b091b321ba906097b296b1a57642b0915261b921ba904210b296b1a5b062b0916571b921ba906097b296b1a5b0627642b061b921ba906490321061976097b296b1a5b061b9a0ba90b1a5928382736072b062764292718271b061b9a0ba90649021304210321061976097b1a56072b0627642b061ba90649021304210321061976097b1a56072b0627642ba9064902130421032106097b0846072b0627642b43264902130421032106097607276426490a190a94021304210b398659764976097a074807475a384932173769298719571b4719271759042703270974073407140)) = box28422_13_gram49_run0 := by decide +kernel

private def box28422_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram49_run0.bind (run row28422Orientation.signs 32 0xb796b296b1a5b983b321ba90b296b1a5b983b062b091b321ba906097b296b1a57642b0915261b921ba904210b296b1a5b062b0916571b921ba906097b296b1a5b0627642b061b921ba906490321061976097b296b1a5b061b9a0ba90b1a5928382736072b062764292718271b061b9a0ba90649021304210321061976097b1a56072b0627642b061ba90649021304210321061976097b1a56072b0627642ba9064902130421032106097b0846072b0627642b432))).map Grid.toRows)
private def box28422_13_gram49_run32 : Option (Grid 12) := box28422_13_gram49_run32Rows.map Grid.ofRows
private theorem box28422_13_gram49_run32_eq : (box28422_13_gram49_run0.bind (run row28422Orientation.signs 32 0xb796b296b1a5b983b321ba90b296b1a5b983b062b091b321ba906097b296b1a57642b0915261b921ba904210b296b1a5b062b0916571b921ba906097b296b1a5b0627642b061b921ba906490321061976097b296b1a5b061b9a0ba90b1a5928382736072b062764292718271b061b9a0ba90649021304210321061976097b1a56072b0627642b061ba90649021304210321061976097b1a56072b0627642ba9064902130421032106097b0846072b0627642b432)) = box28422_13_gram49_run32 := by decide +kernel

private def box28422_13_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram49_run32.bind (run row28422Orientation.signs 32 0xb796b296b1a5b983b321ba90b296b1a5b983b062b091b321ba906097b296b1a57642b0915261b921ba904210b296b1a5b062b0916571b921ba906097b296b1a5b0627642b061b921ba906490321061976097b296b1a5b061b9a0ba90b1a5928382736072b062764292718271b061b9a0ba906490))).map Grid.toRows)
private def box28422_13_gram49_run64 : Option (Grid 12) := box28422_13_gram49_run64Rows.map Grid.ofRows
private theorem box28422_13_gram49_run64_eq : (box28422_13_gram49_run32.bind (run row28422Orientation.signs 32 0xb796b296b1a5b983b321ba90b296b1a5b983b062b091b321ba906097b296b1a57642b0915261b921ba904210b296b1a5b062b0916571b921ba906097b296b1a5b0627642b061b921ba906490321061976097b296b1a5b061b9a0ba90b1a5928382736072b062764292718271b061b9a0ba906490)) = box28422_13_gram49_run64 := by decide +kernel

private def box28422_13_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram49_run64.bind (run row28422Orientation.signs 26 0xb796b296b1a5b983b321ba90b296b1a5b983b062b091b321ba906097b296b1a57642b0915261b921ba904210b296b1a5b062b091))).map Grid.toRows)
private def box28422_13_gram49_run96 : Option (Grid 12) := box28422_13_gram49_run96Rows.map Grid.ofRows
private theorem box28422_13_gram49_run96_eq : (box28422_13_gram49_run64.bind (run row28422Orientation.signs 26 0xb796b296b1a5b983b321ba90b296b1a5b983b062b091b321ba906097b296b1a57642b0915261b921ba904210b296b1a5b062b091)) = box28422_13_gram49_run96 := by decide +kernel

private theorem box28422_13_gram49_run : box28422_13_gram48_left.bind (run row28422Orientation.signs 122 0xb796b296b1a5b983b321ba90b296b1a5b983b062b091b321ba906097b296b1a57642b0915261b921ba904210b296b1a5b062b0916571b921ba906097b296b1a5b0627642b061b921ba906490321061976097b296b1a5b061b9a0ba90b1a5928382736072b062764292718271b061b9a0ba90649021304210321061976097b1a56072b0627642b061ba90649021304210321061976097b1a56072b0627642ba9064902130421032106097b0846072b0627642b43264902130421032106097607276426490a190a94021304210b398659764976097a074807475a384932173769298719571b4719271759042703270974073407140) = box28422_13_gram49_run96 :=
  run_from_eq row28422Orientation.signs 32 90 0xb796b296b1a5b983b321ba90b296b1a5b983b062b091b321ba906097b296b1a57642b0915261b921ba904210b296b1a5b062b0916571b921ba906097b296b1a5b0627642b061b921ba906490321061976097b296b1a5b061b9a0ba90b1a5928382736072b062764292718271b061b9a0ba90649021304210321061976097b1a56072b0627642b061ba90649021304210321061976097b1a56072b0627642ba9064902130421032106097b0846072b0627642b43264902130421032106097607276426490a190a94021304210b398659764976097a074807475a384932173769298719571b4719271759042703270974073407140 box28422_13_gram49_run0_eq (run_from_eq row28422Orientation.signs 32 58 0xb796b296b1a5b983b321ba90b296b1a5b983b062b091b321ba906097b296b1a57642b0915261b921ba904210b296b1a5b062b0916571b921ba906097b296b1a5b0627642b061b921ba906490321061976097b296b1a5b061b9a0ba90b1a5928382736072b062764292718271b061b9a0ba90649021304210321061976097b1a56072b0627642b061ba90649021304210321061976097b1a56072b0627642ba9064902130421032106097b0846072b0627642b432 box28422_13_gram49_run32_eq (run_from_eq row28422Orientation.signs 32 26 0xb796b296b1a5b983b321ba90b296b1a5b983b062b091b321ba906097b296b1a57642b0915261b921ba904210b296b1a5b062b0916571b921ba906097b296b1a5b0627642b061b921ba906490321061976097b296b1a5b061b9a0ba90b1a5928382736072b062764292718271b061b9a0ba906490 box28422_13_gram49_run64_eq (box28422_13_gram49_run96_eq)))

private def box28422_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram49_run96 0 0 0 7 (203295057906409) false).map Grid.toRows)
private def box28422_13_gram49_left : Option (Grid 12) := box28422_13_gram49_leftRows.map Grid.ofRows
private theorem box28422_13_gram49_left_eq : splitChild? row28422Orientation.signs box28422_13_gram49_run96 0 0 0 7 (203295057906409) false = box28422_13_gram49_left := by decide +kernel

private def box28422_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram49_run96 0 0 0 7 (203295057906409) true).map Grid.toRows)
private def box28422_13_gram49_right : Option (Grid 12) := box28422_13_gram49_rightRows.map Grid.ofRows
private theorem box28422_13_gram49_right_eq : splitChild? row28422Orientation.signs box28422_13_gram49_run96 0 0 0 7 (203295057906409) true = box28422_13_gram49_right := by decide +kernel

private def box28422_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram49_left.bind (run row28422Orientation.signs 10 0x32b7b387b796b296b981b7819871327097407140))).map Grid.toRows)
private def box28422_13_gram50_run0 : Option (Grid 12) := box28422_13_gram50_run0Rows.map Grid.ofRows
private theorem box28422_13_gram50_run0_eq : (box28422_13_gram49_left.bind (run row28422Orientation.signs 10 0x32b7b387b796b296b981b7819871327097407140)) = box28422_13_gram50_run0 := by decide +kernel

private theorem box28422_13_gram50_run : box28422_13_gram49_left.bind (run row28422Orientation.signs 10 0x32b7b387b796b296b981b7819871327097407140) = box28422_13_gram50_run0 :=
  box28422_13_gram50_run0_eq

def box28422_13_gram50 : Tree 12 := .close 10 0x32b7b387b796b296b981b7819871327097407140
private theorem box28422_13_gram50_checked : box28422_13_gram50.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box28422_13_gram50_run (by decide +kernel)

private def box28422_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram49_right.bind (run row28422Orientation.signs 21 0x327575b352b352a3b783b283a2738273b763b382b3727632b78163718271b721b3213270734071307320))).map Grid.toRows)
private def box28422_13_gram51_run0 : Option (Grid 12) := box28422_13_gram51_run0Rows.map Grid.ofRows
private theorem box28422_13_gram51_run0_eq : (box28422_13_gram49_right.bind (run row28422Orientation.signs 21 0x327575b352b352a3b783b283a2738273b763b382b3727632b78163718271b721b3213270734071307320)) = box28422_13_gram51_run0 := by decide +kernel

private theorem box28422_13_gram51_run : box28422_13_gram49_right.bind (run row28422Orientation.signs 21 0x327575b352b352a3b783b283a2738273b763b382b3727632b78163718271b721b3213270734071307320) = box28422_13_gram51_run0 :=
  box28422_13_gram51_run0_eq

def box28422_13_gram51 : Tree 12 := .close 21 0x327575b352b352a3b783b283a2738273b763b382b3727632b78163718271b721b3213270734071307320
private theorem box28422_13_gram51_checked : box28422_13_gram51.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box28422_13_gram51_run (by decide +kernel)

def box28422_13_gram49 : Tree 12 := .split 122 0xb796b296b1a5b983b321ba90b296b1a5b983b062b091b321ba906097b296b1a57642b0915261b921ba904210b296b1a5b062b0916571b921ba906097b296b1a5b0627642b061b921ba906490321061976097b296b1a5b061b9a0ba90b1a5928382736072b062764292718271b061b9a0ba90649021304210321061976097b1a56072b0627642b061ba90649021304210321061976097b1a56072b0627642ba9064902130421032106097b0846072b0627642b43264902130421032106097607276426490a190a94021304210b398659764976097a074807475a384932173769298719571b4719271759042703270974073407140 0 7 (203295057906409) box28422_13_gram50 box28422_13_gram51
private theorem box28422_13_gram49_checked : box28422_13_gram49.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram48_left = true :=
  Tree.checkToFrom_split_eq box28422_13_gram49_run box28422_13_gram49_left_eq box28422_13_gram49_right_eq box28422_13_gram50_checked box28422_13_gram51_checked

private def box28422_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram48_right.bind (run row28422Orientation.signs 32 0x706276b1b781b1a5ba9060977642b971b06164906197b1a56072ba90b0627642b061649061976097b796b1a5607276426490a190a94064976097a074427097407140))).map Grid.toRows)
private def box28422_13_gram52_run0 : Option (Grid 12) := box28422_13_gram52_run0Rows.map Grid.ofRows
private theorem box28422_13_gram52_run0_eq : (box28422_13_gram48_right.bind (run row28422Orientation.signs 32 0x706276b1b781b1a5ba9060977642b971b06164906197b1a56072ba90b0627642b061649061976097b796b1a5607276426490a190a94064976097a074427097407140)) = box28422_13_gram52_run0 := by decide +kernel

private def box28422_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram52_run0.bind (run row28422Orientation.signs 1 0x7062))).map Grid.toRows)
private def box28422_13_gram52_run32 : Option (Grid 12) := box28422_13_gram52_run32Rows.map Grid.ofRows
private theorem box28422_13_gram52_run32_eq : (box28422_13_gram52_run0.bind (run row28422Orientation.signs 1 0x7062)) = box28422_13_gram52_run32 := by decide +kernel

private theorem box28422_13_gram52_run : box28422_13_gram48_right.bind (run row28422Orientation.signs 33 0x706276b1b781b1a5ba9060977642b971b06164906197b1a56072ba90b0627642b061649061976097b796b1a5607276426490a190a94064976097a074427097407140) = box28422_13_gram52_run32 :=
  run_from_eq row28422Orientation.signs 32 1 0x706276b1b781b1a5ba9060977642b971b06164906197b1a56072ba90b0627642b061649061976097b796b1a5607276426490a190a94064976097a074427097407140 box28422_13_gram52_run0_eq (box28422_13_gram52_run32_eq)

def box28422_13_gram52 : Tree 12 := .close 33 0x706276b1b781b1a5ba9060977642b971b06164906197b1a56072ba90b0627642b061649061976097b796b1a5607276426490a190a94064976097a074427097407140
private theorem box28422_13_gram52_checked : box28422_13_gram52.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box28422_13_gram52_run (by decide +kernel)

def box28422_13_gram48 : Tree 12 := .split 16 0x61906072509195a37692928382712130a097a974719092703270974073407320 4 7 (-106991283110624) box28422_13_gram49 box28422_13_gram52
private theorem box28422_13_gram48_checked : box28422_13_gram48.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram44_right = true :=
  Tree.checkToFrom_split_eq box28422_13_gram48_run box28422_13_gram48_left_eq box28422_13_gram48_right_eq box28422_13_gram49_checked box28422_13_gram52_checked

def box28422_13_gram44 : Tree 12 := .split 4 0x4231213032707340 0 7 (197630129977245) box28422_13_gram45 box28422_13_gram48
private theorem box28422_13_gram44_checked : box28422_13_gram44.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box28422_13_gram44_run box28422_13_gram44_left_eq box28422_13_gram44_right_eq box28422_13_gram45_checked box28422_13_gram48_checked

private def box28422_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram43_right.bind (run row28422Orientation.signs 18 0x649361934231a94063a9a697a0747692a9402130a0979276a974a0749270327097407340))).map Grid.toRows)
private def box28422_13_gram53_run0 : Option (Grid 12) := box28422_13_gram53_run0Rows.map Grid.ofRows
private theorem box28422_13_gram53_run0_eq : (box28422_13_gram43_right.bind (run row28422Orientation.signs 18 0x649361934231a94063a9a697a0747692a9402130a0979276a974a0749270327097407340)) = box28422_13_gram53_run0 := by decide +kernel

private theorem box28422_13_gram53_run : box28422_13_gram43_right.bind (run row28422Orientation.signs 18 0x649361934231a94063a9a697a0747692a9402130a0979276a974a0749270327097407340) = box28422_13_gram53_run0 :=
  box28422_13_gram53_run0_eq

private def box28422_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram53_run0 0 0 0 7 (197630129977245) false).map Grid.toRows)
private def box28422_13_gram53_left : Option (Grid 12) := box28422_13_gram53_leftRows.map Grid.ofRows
private theorem box28422_13_gram53_left_eq : splitChild? row28422Orientation.signs box28422_13_gram53_run0 0 0 0 7 (197630129977245) false = box28422_13_gram53_left := by decide +kernel

private def box28422_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram53_run0 0 0 0 7 (197630129977245) true).map Grid.toRows)
private def box28422_13_gram53_right : Option (Grid 12) := box28422_13_gram53_rightRows.map Grid.ofRows
private theorem box28422_13_gram53_right_eq : splitChild? row28422Orientation.signs box28422_13_gram53_run0 0 0 0 7 (197630129977245) true = box28422_13_gram53_right := by decide +kernel

private def box28422_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram53_left.bind (run row28422Orientation.signs 19 0x62909260609792766072769060727690762060976072763263a9a69776424270327097407340))).map Grid.toRows)
private def box28422_13_gram54_run0 : Option (Grid 12) := box28422_13_gram54_run0Rows.map Grid.ofRows
private theorem box28422_13_gram54_run0_eq : (box28422_13_gram53_left.bind (run row28422Orientation.signs 19 0x62909260609792766072769060727690762060976072763263a9a69776424270327097407340)) = box28422_13_gram54_run0 := by decide +kernel

private theorem box28422_13_gram54_run : box28422_13_gram53_left.bind (run row28422Orientation.signs 19 0x62909260609792766072769060727690762060976072763263a9a69776424270327097407340) = box28422_13_gram54_run0 :=
  box28422_13_gram54_run0_eq

def box28422_13_gram54 : Tree 12 := .close 19 0x62909260609792766072769060727690762060976072763263a9a69776424270327097407340
private theorem box28422_13_gram54_checked : box28422_13_gram54.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box28422_13_gram54_run (by decide +kernel)

private def box28422_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram53_right.bind (run row28422Orientation.signs 32 0x706276b1b7817190976061976097b187b796b1a5819360729871b761ba907690a19071909760a9406197a0976097b1a5819360729871b061ba907690a19071909760a9406197a0976097b1a581936072b0629871b0617690a19071909760a9406197a0976097b1a5607276906072763263a9a69760977632a190a94063a9a697a097769271909270327097407340))).map Grid.toRows)
private def box28422_13_gram55_run0 : Option (Grid 12) := box28422_13_gram55_run0Rows.map Grid.ofRows
private theorem box28422_13_gram55_run0_eq : (box28422_13_gram53_right.bind (run row28422Orientation.signs 32 0x706276b1b7817190976061976097b187b796b1a5819360729871b761ba907690a19071909760a9406197a0976097b1a5819360729871b061ba907690a19071909760a9406197a0976097b1a581936072b0629871b0617690a19071909760a9406197a0976097b1a5607276906072763263a9a69760977632a190a94063a9a697a097769271909270327097407340)) = box28422_13_gram55_run0 := by decide +kernel

private def box28422_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram55_run0.bind (run row28422Orientation.signs 32 0x706276b1b7817190976061976097b187b796b1a5819360729871b761ba907690a19071909760a9406197a0976097b1a5819360729871b061ba907690a19071909760a9406197a0976097b1a58193))).map Grid.toRows)
private def box28422_13_gram55_run32 : Option (Grid 12) := box28422_13_gram55_run32Rows.map Grid.ofRows
private theorem box28422_13_gram55_run32_eq : (box28422_13_gram55_run0.bind (run row28422Orientation.signs 32 0x706276b1b7817190976061976097b187b796b1a5819360729871b761ba907690a19071909760a9406197a0976097b1a5819360729871b061ba907690a19071909760a9406197a0976097b1a58193)) = box28422_13_gram55_run32 := by decide +kernel

private def box28422_13_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram55_run32.bind (run row28422Orientation.signs 7 0x706276b1b7817190976061976097))).map Grid.toRows)
private def box28422_13_gram55_run64 : Option (Grid 12) := box28422_13_gram55_run64Rows.map Grid.ofRows
private theorem box28422_13_gram55_run64_eq : (box28422_13_gram55_run32.bind (run row28422Orientation.signs 7 0x706276b1b7817190976061976097)) = box28422_13_gram55_run64 := by decide +kernel

private theorem box28422_13_gram55_run : box28422_13_gram53_right.bind (run row28422Orientation.signs 71 0x706276b1b7817190976061976097b187b796b1a5819360729871b761ba907690a19071909760a9406197a0976097b1a5819360729871b061ba907690a19071909760a9406197a0976097b1a581936072b0629871b0617690a19071909760a9406197a0976097b1a5607276906072763263a9a69760977632a190a94063a9a697a097769271909270327097407340) = box28422_13_gram55_run64 :=
  run_from_eq row28422Orientation.signs 32 39 0x706276b1b7817190976061976097b187b796b1a5819360729871b761ba907690a19071909760a9406197a0976097b1a5819360729871b061ba907690a19071909760a9406197a0976097b1a581936072b0629871b0617690a19071909760a9406197a0976097b1a5607276906072763263a9a69760977632a190a94063a9a697a097769271909270327097407340 box28422_13_gram55_run0_eq (run_from_eq row28422Orientation.signs 32 7 0x706276b1b7817190976061976097b187b796b1a5819360729871b761ba907690a19071909760a9406197a0976097b1a5819360729871b061ba907690a19071909760a9406197a0976097b1a58193 box28422_13_gram55_run32_eq (box28422_13_gram55_run64_eq))

def box28422_13_gram55 : Tree 12 := .close 71 0x706276b1b7817190976061976097b187b796b1a5819360729871b761ba907690a19071909760a9406197a0976097b1a5819360729871b061ba907690a19071909760a9406197a0976097b1a581936072b0629871b0617690a19071909760a9406197a0976097b1a5607276906072763263a9a69760977632a190a94063a9a697a097769271909270327097407340
private theorem box28422_13_gram55_checked : box28422_13_gram55.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box28422_13_gram55_run (by decide +kernel)

def box28422_13_gram53 : Tree 12 := .split 18 0x649361934231a94063a9a697a0747692a9402130a0979276a974a0749270327097407340 0 7 (197630129977245) box28422_13_gram54 box28422_13_gram55
private theorem box28422_13_gram53_checked : box28422_13_gram53.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram43_right = true :=
  Tree.checkToFrom_split_eq box28422_13_gram53_run box28422_13_gram53_left_eq box28422_13_gram53_right_eq box28422_13_gram54_checked box28422_13_gram55_checked

def box28422_13_gram43 : Tree 12 := .split 2 0x63907320 4 7 (-95661427252296) box28422_13_gram44 box28422_13_gram53
private theorem box28422_13_gram43_checked : box28422_13_gram43.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box28422_13_gram43_run box28422_13_gram43_left_eq box28422_13_gram43_right_eq box28422_13_gram44_checked box28422_13_gram53_checked

def box28422_13_gram39 : Tree 12 := .split 1 0x42a7 0 7 (186300274118917) box28422_13_gram40 box28422_13_gram43
private theorem box28422_13_gram39_checked : box28422_13_gram39.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box28422_13_gram39_run box28422_13_gram39_left_eq box28422_13_gram39_right_eq box28422_13_gram40_checked box28422_13_gram43_checked

private def box28422_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram38_right.bind (run row28422Orientation.signs 32 0x409660946472607276427091978174814281827164907190219064974297609792767184769264726072978192814281987182717190219092709740813092767184807484937091978198717190429771847692978171909740))).map Grid.toRows)
private def box28422_13_gram56_run0 : Option (Grid 12) := box28422_13_gram56_run0Rows.map Grid.ofRows
private theorem box28422_13_gram56_run0_eq : (box28422_13_gram38_right.bind (run row28422Orientation.signs 32 0x409660946472607276427091978174814281827164907190219064974297609792767184769264726072978192814281987182717190219092709740813092767184807484937091978198717190429771847692978171909740)) = box28422_13_gram56_run0 := by decide +kernel

private def box28422_13_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram56_run0.bind (run row28422Orientation.signs 13 0x4096609464726072764270919781748142818271649071902190))).map Grid.toRows)
private def box28422_13_gram56_run32 : Option (Grid 12) := box28422_13_gram56_run32Rows.map Grid.ofRows
private theorem box28422_13_gram56_run32_eq : (box28422_13_gram56_run0.bind (run row28422Orientation.signs 13 0x4096609464726072764270919781748142818271649071902190)) = box28422_13_gram56_run32 := by decide +kernel

private theorem box28422_13_gram56_run : box28422_13_gram38_right.bind (run row28422Orientation.signs 45 0x409660946472607276427091978174814281827164907190219064974297609792767184769264726072978192814281987182717190219092709740813092767184807484937091978198717190429771847692978171909740) = box28422_13_gram56_run32 :=
  run_from_eq row28422Orientation.signs 32 13 0x409660946472607276427091978174814281827164907190219064974297609792767184769264726072978192814281987182717190219092709740813092767184807484937091978198717190429771847692978171909740 box28422_13_gram56_run0_eq (box28422_13_gram56_run32_eq)

def box28422_13_gram56 : Tree 12 := .close 45 0x409660946472607276427091978174814281827164907190219064974297609792767184769264726072978192814281987182717190219092709740813092767184807484937091978198717190429771847692978171909740
private theorem box28422_13_gram56_checked : box28422_13_gram56.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box28422_13_gram56_run (by decide +kernel)

def box28422_13_gram38 : Tree 12 := .split 6 0x978171909781719097407120 4 7 (-73001715535640) box28422_13_gram39 box28422_13_gram56
theorem box28422_13_gram38_checked : box28422_13_gram38.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box28422_13_gram38_run box28422_13_gram38_left_eq box28422_13_gram38_right_eq box28422_13_gram39_checked box28422_13_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
