module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box13.Bounds

/-! # Gram checks for row 26397 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26397_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram26_left.bind (run row26397Orientation.signs 4 0x5293a297a7849274))).map Grid.toRows)
private def box26397_13_gram27_run0 : Option (Grid 12) := box26397_13_gram27_run0Rows.map Grid.ofRows
private theorem box26397_13_gram27_run0_eq : (box26397_13_gram26_left.bind (run row26397Orientation.signs 4 0x5293a297a7849274)) = box26397_13_gram27_run0 := by decide +kernel

private theorem box26397_13_gram27_run : box26397_13_gram26_left.bind (run row26397Orientation.signs 4 0x5293a297a7849274) = box26397_13_gram27_run0 :=
  box26397_13_gram27_run0_eq

private def box26397_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram27_run0 0 0 2 4 (-121468412159136) false).map Grid.toRows)
private def box26397_13_gram27_left : Option (Grid 12) := box26397_13_gram27_leftRows.map Grid.ofRows
private theorem box26397_13_gram27_left_eq : splitChild? row26397Orientation.signs box26397_13_gram27_run0 0 0 2 4 (-121468412159136) false = box26397_13_gram27_left := by decide +kernel

private def box26397_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram27_run0 0 0 2 4 (-121468412159136) true).map Grid.toRows)
private def box26397_13_gram27_right : Option (Grid 12) := box26397_13_gram27_rightRows.map Grid.ofRows
private theorem box26397_13_gram27_right_eq : splitChild? row26397Orientation.signs box26397_13_gram27_run0 0 0 2 4 (-121468412159136) true = box26397_13_gram27_right := by decide +kernel

private def box26397_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram27_left.bind (run row26397Orientation.signs 32 0x54105021a1b5ba97b9a898b7ba74b974b9645293b04375327132a490b387b4767364a0427581b471984163409140a2939042713290416394719460949674927473647642a4325432913232402140))).map Grid.toRows)
private def box26397_13_gram28_run0 : Option (Grid 12) := box26397_13_gram28_run0Rows.map Grid.ofRows
private theorem box26397_13_gram28_run0_eq : (box26397_13_gram27_left.bind (run row26397Orientation.signs 32 0x54105021a1b5ba97b9a898b7ba74b974b9645293b04375327132a490b387b4767364a0427581b471984163409140a2939042713290416394719460949674927473647642a4325432913232402140)) = box26397_13_gram28_run0 := by decide +kernel

private def box26397_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram28_run0.bind (run row26397Orientation.signs 7 0x54105021a1b5ba97b9a898b7ba74))).map Grid.toRows)
private def box26397_13_gram28_run32 : Option (Grid 12) := box26397_13_gram28_run32Rows.map Grid.ofRows
private theorem box26397_13_gram28_run32_eq : (box26397_13_gram28_run0.bind (run row26397Orientation.signs 7 0x54105021a1b5ba97b9a898b7ba74)) = box26397_13_gram28_run32 := by decide +kernel

private theorem box26397_13_gram28_run : box26397_13_gram27_left.bind (run row26397Orientation.signs 39 0x54105021a1b5ba97b9a898b7ba74b974b9645293b04375327132a490b387b4767364a0427581b471984163409140a2939042713290416394719460949674927473647642a4325432913232402140) = box26397_13_gram28_run32 :=
  run_from_eq row26397Orientation.signs 32 7 0x54105021a1b5ba97b9a898b7ba74b974b9645293b04375327132a490b387b4767364a0427581b471984163409140a2939042713290416394719460949674927473647642a4325432913232402140 box26397_13_gram28_run0_eq (box26397_13_gram28_run32_eq)

private def box26397_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram28_run32 0 0 4 7 (-106991283110624) false).map Grid.toRows)
private def box26397_13_gram28_left : Option (Grid 12) := box26397_13_gram28_leftRows.map Grid.ofRows
private theorem box26397_13_gram28_left_eq : splitChild? row26397Orientation.signs box26397_13_gram28_run32 0 0 4 7 (-106991283110624) false = box26397_13_gram28_left := by decide +kernel

private def box26397_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram28_run32 0 0 4 7 (-106991283110624) true).map Grid.toRows)
private def box26397_13_gram28_right : Option (Grid 12) := box26397_13_gram28_rightRows.map Grid.ofRows
private theorem box26397_13_gram28_right_eq : splitChild? row26397Orientation.signs box26397_13_gram28_run32 0 0 4 7 (-106991283110624) true = box26397_13_gram28_right := by decide +kernel

private def box26397_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram28_left.bind (run row26397Orientation.signs 32 0xb431b340b140b410b3a9b0a9a3b8ba97b387b176b9a5b1a5a0b4b0a4a794a194a094a784b974917461747364a093b043a043904271329541a490b340934063409140a4b884b7ba97b387b476b07663943294219470946094a78496749274b0749074736476427042))).map Grid.toRows)
private def box26397_13_gram29_run0 : Option (Grid 12) := box26397_13_gram29_run0Rows.map Grid.ofRows
private theorem box26397_13_gram29_run0_eq : (box26397_13_gram28_left.bind (run row26397Orientation.signs 32 0xb431b340b140b410b3a9b0a9a3b8ba97b387b176b9a5b1a5a0b4b0a4a794a194a094a784b974917461747364a093b043a043904271329541a490b340934063409140a4b884b7ba97b387b476b07663943294219470946094a78496749274b0749074736476427042)) = box26397_13_gram29_run0 := by decide +kernel

private def box26397_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram29_run0.bind (run row26397Orientation.signs 20 0xb431b340b140b410b3a9b0a9a3b8ba97b387b176b9a5b1a5a0b4b0a4a794a194a094a784b9749174))).map Grid.toRows)
private def box26397_13_gram29_run32 : Option (Grid 12) := box26397_13_gram29_run32Rows.map Grid.ofRows
private theorem box26397_13_gram29_run32_eq : (box26397_13_gram29_run0.bind (run row26397Orientation.signs 20 0xb431b340b140b410b3a9b0a9a3b8ba97b387b176b9a5b1a5a0b4b0a4a794a194a094a784b9749174)) = box26397_13_gram29_run32 := by decide +kernel

private theorem box26397_13_gram29_run : box26397_13_gram28_left.bind (run row26397Orientation.signs 52 0xb431b340b140b410b3a9b0a9a3b8ba97b387b176b9a5b1a5a0b4b0a4a794a194a094a784b974917461747364a093b043a043904271329541a490b340934063409140a4b884b7ba97b387b476b07663943294219470946094a78496749274b0749074736476427042) = box26397_13_gram29_run32 :=
  run_from_eq row26397Orientation.signs 32 20 0xb431b340b140b410b3a9b0a9a3b8ba97b387b176b9a5b1a5a0b4b0a4a794a194a094a784b974917461747364a093b043a043904271329541a490b340934063409140a4b884b7ba97b387b476b07663943294219470946094a78496749274b0749074736476427042 box26397_13_gram29_run0_eq (box26397_13_gram29_run32_eq)

def box26397_13_gram29 : Tree 12 := .close 52 0xb431b340b140b410b3a9b0a9a3b8ba97b387b176b9a5b1a5a0b4b0a4a794a194a094a784b974917461747364a093b043a043904271329541a490b340934063409140a4b884b7ba97b387b476b07663943294219470946094a78496749274b0749074736476427042
private theorem box26397_13_gram29_checked : box26397_13_gram29.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram29_run (by decide +kernel)

private def box26397_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram28_right.bind (run row26397Orientation.signs 32 0x90b690b4b0a4b094b951b041a4909540b176b1a5a194a09491746174a093a043a042904271325471a4b884b7ba97b476759471946094b9749674927473647642))).map Grid.toRows)
private def box26397_13_gram30_run0 : Option (Grid 12) := box26397_13_gram30_run0Rows.map Grid.ofRows
private theorem box26397_13_gram30_run0_eq : (box26397_13_gram28_right.bind (run row26397Orientation.signs 32 0x90b690b4b0a4b094b951b041a4909540b176b1a5a194a09491746174a093a043a042904271325471a4b884b7ba97b476759471946094b9749674927473647642)) = box26397_13_gram30_run0 := by decide +kernel

private theorem box26397_13_gram30_run : box26397_13_gram28_right.bind (run row26397Orientation.signs 32 0x90b690b4b0a4b094b951b041a4909540b176b1a5a194a09491746174a093a043a042904271325471a4b884b7ba97b476759471946094b9749674927473647642) = box26397_13_gram30_run0 :=
  box26397_13_gram30_run0_eq

def box26397_13_gram30 : Tree 12 := .close 32 0x90b690b4b0a4b094b951b041a4909540b176b1a5a194a09491746174a093a043a042904271325471a4b884b7ba97b476759471946094b9749674927473647642
private theorem box26397_13_gram30_checked : box26397_13_gram30.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram30_run (by decide +kernel)

def box26397_13_gram28 : Tree 12 := .split 39 0x54105021a1b5ba97b9a898b7ba74b974b9645293b04375327132a490b387b4767364a0427581b471984163409140a2939042713290416394719460949674927473647642a4325432913232402140 4 7 (-106991283110624) box26397_13_gram29 box26397_13_gram30
private theorem box26397_13_gram28_checked : box26397_13_gram28.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram28_run box26397_13_gram28_left_eq box26397_13_gram28_right_eq box26397_13_gram29_checked box26397_13_gram30_checked

private def box26397_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram27_right.bind (run row26397Orientation.signs 18 0xb964b476b471713290417120b165719421947094736490429132a6976394967492747642))).map Grid.toRows)
private def box26397_13_gram31_run0 : Option (Grid 12) := box26397_13_gram31_run0Rows.map Grid.ofRows
private theorem box26397_13_gram31_run0_eq : (box26397_13_gram27_right.bind (run row26397Orientation.signs 18 0xb964b476b471713290417120b165719421947094736490429132a6976394967492747642)) = box26397_13_gram31_run0 := by decide +kernel

private theorem box26397_13_gram31_run : box26397_13_gram27_right.bind (run row26397Orientation.signs 18 0xb964b476b471713290417120b165719421947094736490429132a6976394967492747642) = box26397_13_gram31_run0 :=
  box26397_13_gram31_run0_eq

private def box26397_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram31_run0 0 0 4 7 (-106991283110624) false).map Grid.toRows)
private def box26397_13_gram31_left : Option (Grid 12) := box26397_13_gram31_leftRows.map Grid.ofRows
private theorem box26397_13_gram31_left_eq : splitChild? row26397Orientation.signs box26397_13_gram31_run0 0 0 4 7 (-106991283110624) false = box26397_13_gram31_left := by decide +kernel

private def box26397_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram31_run0 0 0 4 7 (-106991283110624) true).map Grid.toRows)
private def box26397_13_gram31_right : Option (Grid 12) := box26397_13_gram31_rightRows.map Grid.ofRows
private theorem box26397_13_gram31_right_eq : splitChild? row26397Orientation.signs box26397_13_gram31_run0 0 0 4 7 (-106991283110624) true = box26397_13_gram31_right := by decide +kernel

private def box26397_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram31_left.bind (run row26397Orientation.signs 32 0xa0b6b096a096b076a6b5a06576b165b150b16571b761b051b0415021a69075b9b7a8b1a5a794a784b974a043a0427532a1327132a490614075b9a6b8a4b8ba97b497a1b5b9a57364a2935293a253b04393426342a0426042953284328671827132403210ba97b9a5b974a2935293ba7360729042704295327132b32121403210b387b476719421947094a7849674b2749274736476428471))).map Grid.toRows)
private def box26397_13_gram32_run0 : Option (Grid 12) := box26397_13_gram32_run0Rows.map Grid.ofRows
private theorem box26397_13_gram32_run0_eq : (box26397_13_gram31_left.bind (run row26397Orientation.signs 32 0xa0b6b096a096b076a6b5a06576b165b150b16571b761b051b0415021a69075b9b7a8b1a5a794a784b974a043a0427532a1327132a490614075b9a6b8a4b8ba97b497a1b5b9a57364a2935293a253b04393426342a0426042953284328671827132403210ba97b9a5b974a2935293ba7360729042704295327132b32121403210b387b476719421947094a7849674b2749274736476428471)) = box26397_13_gram32_run0 := by decide +kernel

private def box26397_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram32_run0.bind (run row26397Orientation.signs 32 0xa0b6b096a096b076a6b5a06576b165b150b16571b761b051b0415021a69075b9b7a8b1a5a794a784b974a043a0427532a1327132a490614075b9a6b8a4b8ba97b497a1b5b9a57364a2935293a253b04393426342a0426042))).map Grid.toRows)
private def box26397_13_gram32_run32 : Option (Grid 12) := box26397_13_gram32_run32Rows.map Grid.ofRows
private theorem box26397_13_gram32_run32_eq : (box26397_13_gram32_run0.bind (run row26397Orientation.signs 32 0xa0b6b096a096b076a6b5a06576b165b150b16571b761b051b0415021a69075b9b7a8b1a5a794a784b974a043a0427532a1327132a490614075b9a6b8a4b8ba97b497a1b5b9a57364a2935293a253b04393426342a0426042)) = box26397_13_gram32_run32 := by decide +kernel

private def box26397_13_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram32_run32.bind (run row26397Orientation.signs 12 0xa0b6b096a096b076a6b5a06576b165b150b16571b761b051))).map Grid.toRows)
private def box26397_13_gram32_run64 : Option (Grid 12) := box26397_13_gram32_run64Rows.map Grid.ofRows
private theorem box26397_13_gram32_run64_eq : (box26397_13_gram32_run32.bind (run row26397Orientation.signs 12 0xa0b6b096a096b076a6b5a06576b165b150b16571b761b051)) = box26397_13_gram32_run64 := by decide +kernel

private theorem box26397_13_gram32_run : box26397_13_gram31_left.bind (run row26397Orientation.signs 76 0xa0b6b096a096b076a6b5a06576b165b150b16571b761b051b0415021a69075b9b7a8b1a5a794a784b974a043a0427532a1327132a490614075b9a6b8a4b8ba97b497a1b5b9a57364a2935293a253b04393426342a0426042953284328671827132403210ba97b9a5b974a2935293ba7360729042704295327132b32121403210b387b476719421947094a7849674b2749274736476428471) = box26397_13_gram32_run64 :=
  run_from_eq row26397Orientation.signs 32 44 0xa0b6b096a096b076a6b5a06576b165b150b16571b761b051b0415021a69075b9b7a8b1a5a794a784b974a043a0427532a1327132a490614075b9a6b8a4b8ba97b497a1b5b9a57364a2935293a253b04393426342a0426042953284328671827132403210ba97b9a5b974a2935293ba7360729042704295327132b32121403210b387b476719421947094a7849674b2749274736476428471 box26397_13_gram32_run0_eq (run_from_eq row26397Orientation.signs 32 12 0xa0b6b096a096b076a6b5a06576b165b150b16571b761b051b0415021a69075b9b7a8b1a5a794a784b974a043a0427532a1327132a490614075b9a6b8a4b8ba97b497a1b5b9a57364a2935293a253b04393426342a0426042 box26397_13_gram32_run32_eq (box26397_13_gram32_run64_eq))

def box26397_13_gram32 : Tree 12 := .close 76 0xa0b6b096a096b076a6b5a06576b165b150b16571b761b051b0415021a69075b9b7a8b1a5a794a784b974a043a0427532a1327132a490614075b9a6b8a4b8ba97b497a1b5b9a57364a2935293a253b04393426342a0426042953284328671827132403210ba97b9a5b974a2935293ba7360729042704295327132b32121403210b387b476719421947094a7849674b2749274736476428471
private theorem box26397_13_gram32_checked : box26397_13_gram32.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram32_run (by decide +kernel)

private def box26397_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram31_right.bind (run row26397Orientation.signs 32 0xba97b1a5b960b061ba97b1a5b9a898b7ba97a1b5b960b061b1a5a13298419174a29352938273a2537132ba97a1b57364326463406140b9a8ba97b076ba746042a4906072a0427042b9a898b77094ba74b9749874b274b0749074a29352939042321084b7a497b4762194967492747642))).map Grid.toRows)
private def box26397_13_gram33_run0 : Option (Grid 12) := box26397_13_gram33_run0Rows.map Grid.ofRows
private theorem box26397_13_gram33_run0_eq : (box26397_13_gram31_right.bind (run row26397Orientation.signs 32 0xba97b1a5b960b061ba97b1a5b9a898b7ba97a1b5b960b061b1a5a13298419174a29352938273a2537132ba97a1b57364326463406140b9a8ba97b076ba746042a4906072a0427042b9a898b77094ba74b9749874b274b0749074a29352939042321084b7a497b4762194967492747642)) = box26397_13_gram33_run0 := by decide +kernel

private def box26397_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram33_run0.bind (run row26397Orientation.signs 24 0xba97b1a5b960b061ba97b1a5b9a898b7ba97a1b5b960b061b1a5a13298419174a29352938273a2537132ba97a1b57364))).map Grid.toRows)
private def box26397_13_gram33_run32 : Option (Grid 12) := box26397_13_gram33_run32Rows.map Grid.ofRows
private theorem box26397_13_gram33_run32_eq : (box26397_13_gram33_run0.bind (run row26397Orientation.signs 24 0xba97b1a5b960b061ba97b1a5b9a898b7ba97a1b5b960b061b1a5a13298419174a29352938273a2537132ba97a1b57364)) = box26397_13_gram33_run32 := by decide +kernel

private theorem box26397_13_gram33_run : box26397_13_gram31_right.bind (run row26397Orientation.signs 56 0xba97b1a5b960b061ba97b1a5b9a898b7ba97a1b5b960b061b1a5a13298419174a29352938273a2537132ba97a1b57364326463406140b9a8ba97b076ba746042a4906072a0427042b9a898b77094ba74b9749874b274b0749074a29352939042321084b7a497b4762194967492747642) = box26397_13_gram33_run32 :=
  run_from_eq row26397Orientation.signs 32 24 0xba97b1a5b960b061ba97b1a5b9a898b7ba97a1b5b960b061b1a5a13298419174a29352938273a2537132ba97a1b57364326463406140b9a8ba97b076ba746042a4906072a0427042b9a898b77094ba74b9749874b274b0749074a29352939042321084b7a497b4762194967492747642 box26397_13_gram33_run0_eq (box26397_13_gram33_run32_eq)

private def box26397_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram33_run32 0 0 2 4 (-113533621313308) false).map Grid.toRows)
private def box26397_13_gram33_left : Option (Grid 12) := box26397_13_gram33_leftRows.map Grid.ofRows
private theorem box26397_13_gram33_left_eq : splitChild? row26397Orientation.signs box26397_13_gram33_run32 0 0 2 4 (-113533621313308) false = box26397_13_gram33_left := by decide +kernel

private def box26397_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram33_run32 0 0 2 4 (-113533621313308) true).map Grid.toRows)
private def box26397_13_gram33_right : Option (Grid 12) := box26397_13_gram33_rightRows.map Grid.ofRows
private theorem box26397_13_gram33_right_eq : splitChild? row26397Orientation.signs box26397_13_gram33_run32 0 0 2 4 (-113533621313308) true = box26397_13_gram33_right := by decide +kernel

private def box26397_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram33_left.bind (run row26397Orientation.signs 32 0xa176a6b5a1b561b5a794ba93659393429532713265b1b951b321a490b9609540634032409140614054103210a4b884b7b476b376b276b176b076b1a59674927473647642b342a0429042704260425432a132713250b1b261b06150212140))).map Grid.toRows)
private def box26397_13_gram34_run0 : Option (Grid 12) := box26397_13_gram34_run0Rows.map Grid.ofRows
private theorem box26397_13_gram34_run0_eq : (box26397_13_gram33_left.bind (run row26397Orientation.signs 32 0xa176a6b5a1b561b5a794ba93659393429532713265b1b951b321a490b9609540634032409140614054103210a4b884b7b476b376b276b176b076b1a59674927473647642b342a0429042704260425432a132713250b1b261b06150212140)) = box26397_13_gram34_run0 := by decide +kernel

private def box26397_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram34_run0.bind (run row26397Orientation.signs 15 0xa176a6b5a1b561b5a794ba93659393429532713265b1b951b321a490b960))).map Grid.toRows)
private def box26397_13_gram34_run32 : Option (Grid 12) := box26397_13_gram34_run32Rows.map Grid.ofRows
private theorem box26397_13_gram34_run32_eq : (box26397_13_gram34_run0.bind (run row26397Orientation.signs 15 0xa176a6b5a1b561b5a794ba93659393429532713265b1b951b321a490b960)) = box26397_13_gram34_run32 := by decide +kernel

private theorem box26397_13_gram34_run : box26397_13_gram33_left.bind (run row26397Orientation.signs 47 0xa176a6b5a1b561b5a794ba93659393429532713265b1b951b321a490b9609540634032409140614054103210a4b884b7b476b376b276b176b076b1a59674927473647642b342a0429042704260425432a132713250b1b261b06150212140) = box26397_13_gram34_run32 :=
  run_from_eq row26397Orientation.signs 32 15 0xa176a6b5a1b561b5a794ba93659393429532713265b1b951b321a490b9609540634032409140614054103210a4b884b7b476b376b276b176b076b1a59674927473647642b342a0429042704260425432a132713250b1b261b06150212140 box26397_13_gram34_run0_eq (box26397_13_gram34_run32_eq)

def box26397_13_gram34 : Tree 12 := .close 47 0xa176a6b5a1b561b5a794ba93659393429532713265b1b951b321a490b9609540634032409140614054103210a4b884b7b476b376b276b176b076b1a59674927473647642b342a0429042704260425432a132713250b1b261b06150212140
private theorem box26397_13_gram34_checked : box26397_13_gram34.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram34_run (by decide +kernel)

private def box26397_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram33_right.bind (run row26397Orientation.signs 21 0x60a5a094a042904265b150b1b0616140a4b8b476a6b5b1a59274a6936593764260428432a13265b13240))).map Grid.toRows)
private def box26397_13_gram35_run0 : Option (Grid 12) := box26397_13_gram35_run0Rows.map Grid.ofRows
private theorem box26397_13_gram35_run0_eq : (box26397_13_gram33_right.bind (run row26397Orientation.signs 21 0x60a5a094a042904265b150b1b0616140a4b8b476a6b5b1a59274a6936593764260428432a13265b13240)) = box26397_13_gram35_run0 := by decide +kernel

private theorem box26397_13_gram35_run : box26397_13_gram33_right.bind (run row26397Orientation.signs 21 0x60a5a094a042904265b150b1b0616140a4b8b476a6b5b1a59274a6936593764260428432a13265b13240) = box26397_13_gram35_run0 :=
  box26397_13_gram35_run0_eq

def box26397_13_gram35 : Tree 12 := .close 21 0x60a5a094a042904265b150b1b0616140a4b8b476a6b5b1a59274a6936593764260428432a13265b13240
private theorem box26397_13_gram35_checked : box26397_13_gram35.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram35_run (by decide +kernel)

def box26397_13_gram33 : Tree 12 := .split 56 0xba97b1a5b960b061ba97b1a5b9a898b7ba97a1b5b960b061b1a5a13298419174a29352938273a2537132ba97a1b57364326463406140b9a8ba97b076ba746042a4906072a0427042b9a898b77094ba74b9749874b274b0749074a29352939042321084b7a497b4762194967492747642 2 4 (-113533621313308) box26397_13_gram34 box26397_13_gram35
private theorem box26397_13_gram33_checked : box26397_13_gram33.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram31_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram33_run box26397_13_gram33_left_eq box26397_13_gram33_right_eq box26397_13_gram34_checked box26397_13_gram35_checked

def box26397_13_gram31 : Tree 12 := .split 18 0xb964b476b471713290417120b165719421947094736490429132a6976394967492747642 4 7 (-106991283110624) box26397_13_gram32 box26397_13_gram33
private theorem box26397_13_gram31_checked : box26397_13_gram31.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram31_run box26397_13_gram31_left_eq box26397_13_gram31_right_eq box26397_13_gram32_checked box26397_13_gram33_checked

def box26397_13_gram27 : Tree 12 := .split 4 0x5293a297a7849274 2 4 (-121468412159136) box26397_13_gram28 box26397_13_gram31
theorem box26397_13_gram27_checked : box26397_13_gram27.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram27_run box26397_13_gram27_left_eq box26397_13_gram27_right_eq box26397_13_gram28_checked box26397_13_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
