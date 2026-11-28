module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram2312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2311_left.bind (run row27686Orientation.signs 18 0x61a5a65363525273765332a075a363725371a031321075a3a2732173a072a37170312130))).map Grid.toRows)
private def box27686_27_gram2312_run0 : Option (Grid 12) := box27686_27_gram2312_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2312_run0_eq : (box27686_27_gram2311_left.bind (run row27686Orientation.signs 18 0x61a5a65363525273765332a075a363725371a031321075a3a2732173a072a37170312130)) = box27686_27_gram2312_run0 := by decide +kernel

private theorem box27686_27_gram2312_run : box27686_27_gram2311_left.bind (run row27686Orientation.signs 18 0x61a5a65363525273765332a075a363725371a031321075a3a2732173a072a37170312130) = box27686_27_gram2312_run0 :=
  box27686_27_gram2312_run0_eq

private def box27686_27_gram2312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2312_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram2312_left : Option (Grid 12) := box27686_27_gram2312_leftRows.map Grid.ofRows
private theorem box27686_27_gram2312_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2312_run0 0 0 1 10 (152481891742644) false = box27686_27_gram2312_left := by decide +kernel

private def box27686_27_gram2312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2312_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram2312_right : Option (Grid 12) := box27686_27_gram2312_rightRows.map Grid.ofRows
private theorem box27686_27_gram2312_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2312_run0 0 0 1 10 (152481891742644) true = box27686_27_gram2312_right := by decide +kernel

private def box27686_27_gram2313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2312_left.bind (run row27686Orientation.signs 3 0x43a754a1a471))).map Grid.toRows)
private def box27686_27_gram2313_run0 : Option (Grid 12) := box27686_27_gram2313_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2313_run0_eq : (box27686_27_gram2312_left.bind (run row27686Orientation.signs 3 0x43a754a1a471)) = box27686_27_gram2313_run0 := by decide +kernel

private theorem box27686_27_gram2313_run : box27686_27_gram2312_left.bind (run row27686Orientation.signs 3 0x43a754a1a471) = box27686_27_gram2313_run0 :=
  box27686_27_gram2313_run0_eq

private def box27686_27_gram2313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2313_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram2313_left : Option (Grid 12) := box27686_27_gram2313_leftRows.map Grid.ofRows
private theorem box27686_27_gram2313_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2313_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram2313_left := by decide +kernel

private def box27686_27_gram2313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2313_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram2313_right : Option (Grid 12) := box27686_27_gram2313_rightRows.map Grid.ofRows
private theorem box27686_27_gram2313_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2313_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram2313_right := by decide +kernel

private def box27686_27_gram2314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2313_left.bind (run row27686Orientation.signs 3 0x914375a1a471))).map Grid.toRows)
private def box27686_27_gram2314_run0 : Option (Grid 12) := box27686_27_gram2314_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2314_run0_eq : (box27686_27_gram2313_left.bind (run row27686Orientation.signs 3 0x914375a1a471)) = box27686_27_gram2314_run0 := by decide +kernel

private theorem box27686_27_gram2314_run : box27686_27_gram2313_left.bind (run row27686Orientation.signs 3 0x914375a1a471) = box27686_27_gram2314_run0 :=
  box27686_27_gram2314_run0_eq

private def box27686_27_gram2314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2314_run0 0 0 3 7 (49972887551607) false).map Grid.toRows)
private def box27686_27_gram2314_left : Option (Grid 12) := box27686_27_gram2314_leftRows.map Grid.ofRows
private theorem box27686_27_gram2314_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2314_run0 0 0 3 7 (49972887551607) false = box27686_27_gram2314_left := by decide +kernel

private def box27686_27_gram2314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2314_run0 0 0 3 7 (49972887551607) true).map Grid.toRows)
private def box27686_27_gram2314_right : Option (Grid 12) := box27686_27_gram2314_rightRows.map Grid.ofRows
private theorem box27686_27_gram2314_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2314_run0 0 0 3 7 (49972887551607) true = box27686_27_gram2314_right := by decide +kernel

private def box27686_27_gram2315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2314_left.bind (run row27686Orientation.signs 32 0xa27382738173217332a0a94061a590a3a273a07387a15371705132a0a94075a390a3a2738173a073507353717051a62132a0a940957475a3a27321735073914387a153717051403132a043a787a375a3a273a0735073a072a3715371437197317031))).map Grid.toRows)
private def box27686_27_gram2315_run0 : Option (Grid 12) := box27686_27_gram2315_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2315_run0_eq : (box27686_27_gram2314_left.bind (run row27686Orientation.signs 32 0xa27382738173217332a0a94061a590a3a273a07387a15371705132a0a94075a390a3a2738173a073507353717051a62132a0a940957475a3a27321735073914387a153717051403132a043a787a375a3a273a0735073a072a3715371437197317031)) = box27686_27_gram2315_run0 := by decide +kernel

private def box27686_27_gram2315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2315_run0.bind (run row27686Orientation.signs 17 0xa27382738173217332a0a94061a590a3a273a07387a15371705132a0a94075a390a3))).map Grid.toRows)
private def box27686_27_gram2315_run32 : Option (Grid 12) := box27686_27_gram2315_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2315_run32_eq : (box27686_27_gram2315_run0.bind (run row27686Orientation.signs 17 0xa27382738173217332a0a94061a590a3a273a07387a15371705132a0a94075a390a3)) = box27686_27_gram2315_run32 := by decide +kernel

private theorem box27686_27_gram2315_run : box27686_27_gram2314_left.bind (run row27686Orientation.signs 49 0xa27382738173217332a0a94061a590a3a273a07387a15371705132a0a94075a390a3a2738173a073507353717051a62132a0a940957475a3a27321735073914387a153717051403132a043a787a375a3a273a0735073a072a3715371437197317031) = box27686_27_gram2315_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa27382738173217332a0a94061a590a3a273a07387a15371705132a0a94075a390a3a2738173a073507353717051a62132a0a940957475a3a27321735073914387a153717051403132a043a787a375a3a273a0735073a072a3715371437197317031 box27686_27_gram2315_run0_eq (box27686_27_gram2315_run32_eq)

private def box27686_27_gram2315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2315_run32 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram2315_left : Option (Grid 12) := box27686_27_gram2315_leftRows.map Grid.ofRows
private theorem box27686_27_gram2315_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2315_run32 0 0 1 10 (146834082333351) false = box27686_27_gram2315_left := by decide +kernel

private def box27686_27_gram2315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2315_run32 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram2315_right : Option (Grid 12) := box27686_27_gram2315_rightRows.map Grid.ofRows
private theorem box27686_27_gram2315_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2315_run32 0 0 1 10 (146834082333351) true = box27686_27_gram2315_right := by decide +kernel

private def box27686_27_gram2316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2315_left.bind (run row27686Orientation.signs 32 0x92a032a0a940914084a761a590a3a2732173a051a621862132a0a94090a38573a27321735073a051705132a0a9405073a0517051507353717051403143a7507375a1a471))).map Grid.toRows)
private def box27686_27_gram2316_run0 : Option (Grid 12) := box27686_27_gram2316_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2316_run0_eq : (box27686_27_gram2315_left.bind (run row27686Orientation.signs 32 0x92a032a0a940914084a761a590a3a2732173a051a621862132a0a94090a38573a27321735073a051705132a0a9405073a0517051507353717051403143a7507375a1a471)) = box27686_27_gram2316_run0 := by decide +kernel

private def box27686_27_gram2316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2316_run0.bind (run row27686Orientation.signs 2 0x92a032a0))).map Grid.toRows)
private def box27686_27_gram2316_run32 : Option (Grid 12) := box27686_27_gram2316_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2316_run32_eq : (box27686_27_gram2316_run0.bind (run row27686Orientation.signs 2 0x92a032a0)) = box27686_27_gram2316_run32 := by decide +kernel

private theorem box27686_27_gram2316_run : box27686_27_gram2315_left.bind (run row27686Orientation.signs 34 0x92a032a0a940914084a761a590a3a2732173a051a621862132a0a94090a38573a27321735073a051705132a0a9405073a0517051507353717051403143a7507375a1a471) = box27686_27_gram2316_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x92a032a0a940914084a761a590a3a2732173a051a621862132a0a94090a38573a27321735073a051705132a0a9405073a0517051507353717051403143a7507375a1a471 box27686_27_gram2316_run0_eq (box27686_27_gram2316_run32_eq)

private def box27686_27_gram2316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2316_run32 0 0 1 7 (-45009775797126) false).map Grid.toRows)
private def box27686_27_gram2316_left : Option (Grid 12) := box27686_27_gram2316_leftRows.map Grid.ofRows
private theorem box27686_27_gram2316_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2316_run32 0 0 1 7 (-45009775797126) false = box27686_27_gram2316_left := by decide +kernel

private def box27686_27_gram2316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2316_run32 0 0 1 7 (-45009775797126) true).map Grid.toRows)
private def box27686_27_gram2316_right : Option (Grid 12) := box27686_27_gram2316_rightRows.map Grid.ofRows
private theorem box27686_27_gram2316_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2316_run32 0 0 1 7 (-45009775797126) true = box27686_27_gram2316_right := by decide +kernel

private def box27686_27_gram2317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2316_left.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a5b175b794b193b573817398a2b79296719731a6218621762192a0a94086b998b6b29696756175b794b384a2732173a07398539753954391439043a072b16275a19671a4715471a371537143717051973170317621))).map Grid.toRows)
private def box27686_27_gram2317_run0 : Option (Grid 12) := box27686_27_gram2317_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2317_run0_eq : (box27686_27_gram2316_left.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a5b175b794b193b573817398a2b79296719731a6218621762192a0a94086b998b6b29696756175b794b384a2732173a07398539753954391439043a072b16275a19671a4715471a371537143717051973170317621)) = box27686_27_gram2317_run0 := by decide +kernel

private def box27686_27_gram2317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2317_run0.bind (run row27686Orientation.signs 16 0x61b8b19898b681b6b17661a5b175b794b193b573817398a2b79296719731a621))).map Grid.toRows)
private def box27686_27_gram2317_run32 : Option (Grid 12) := box27686_27_gram2317_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2317_run32_eq : (box27686_27_gram2317_run0.bind (run row27686Orientation.signs 16 0x61b8b19898b681b6b17661a5b175b794b193b573817398a2b79296719731a621)) = box27686_27_gram2317_run32 := by decide +kernel

private theorem box27686_27_gram2317_run : box27686_27_gram2316_left.bind (run row27686Orientation.signs 48 0x61b8b19898b681b6b17661a5b175b794b193b573817398a2b79296719731a6218621762192a0a94086b998b6b29696756175b794b384a2732173a07398539753954391439043a072b16275a19671a4715471a371537143717051973170317621) = box27686_27_gram2317_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x61b8b19898b681b6b17661a5b175b794b193b573817398a2b79296719731a6218621762192a0a94086b998b6b29696756175b794b384a2732173a07398539753954391439043a072b16275a19671a4715471a371537143717051973170317621 box27686_27_gram2317_run0_eq (box27686_27_gram2317_run32_eq)

def box27686_27_gram2317 : Tree 12 := .close 48 0x61b8b19898b681b6b17661a5b175b794b193b573817398a2b79296719731a6218621762192a0a94086b998b6b29696756175b794b384a2732173a07398539753954391439043a072b16275a19671a4715471a371537143717051973170317621
private theorem box27686_27_gram2317_checked : box27686_27_gram2317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2316_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2317_run (by decide +kernel)

private def box27686_27_gram2318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2316_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598a282a1967197318621762192a0a94086b998b66175a27381732173a0739853954391439043a07287a175a154a19671a471a37153714371973170317621))).map Grid.toRows)
private def box27686_27_gram2318_run0 : Option (Grid 12) := box27686_27_gram2318_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2318_run0_eq : (box27686_27_gram2316_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598a282a1967197318621762192a0a94086b998b66175a27381732173a0739853954391439043a07287a175a154a19671a471a37153714371973170317621)) = box27686_27_gram2318_run0 := by decide +kernel

private def box27686_27_gram2318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2318_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6))).map Grid.toRows)
private def box27686_27_gram2318_run32 : Option (Grid 12) := box27686_27_gram2318_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2318_run32_eq : (box27686_27_gram2318_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6)) = box27686_27_gram2318_run32 := by decide +kernel

private theorem box27686_27_gram2318_run : box27686_27_gram2316_right.bind (run row27686Orientation.signs 36 0x63b996b8b39898b6637598a282a1967197318621762192a0a94086b998b66175a27381732173a0739853954391439043a07287a175a154a19671a471a37153714371973170317621) = box27686_27_gram2318_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x63b996b8b39898b6637598a282a1967197318621762192a0a94086b998b66175a27381732173a0739853954391439043a07287a175a154a19671a471a37153714371973170317621 box27686_27_gram2318_run0_eq (box27686_27_gram2318_run32_eq)

def box27686_27_gram2318 : Tree 12 := .close 36 0x63b996b8b39898b6637598a282a1967197318621762192a0a94086b998b66175a27381732173a0739853954391439043a07287a175a154a19671a471a37153714371973170317621
private theorem box27686_27_gram2318_checked : box27686_27_gram2318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2316_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2318_run (by decide +kernel)

def box27686_27_gram2316 : Tree 12 := .split 34 0x92a032a0a940914084a761a590a3a2732173a051a621862132a0a94090a38573a27321735073a051705132a0a9405073a0517051507353717051403143a7507375a1a471 1 7 (-45009775797126) box27686_27_gram2317 box27686_27_gram2318
private theorem box27686_27_gram2316_checked : box27686_27_gram2316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2315_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2316_run box27686_27_gram2316_left_eq box27686_27_gram2316_right_eq box27686_27_gram2317_checked box27686_27_gram2318_checked

private def box27686_27_gram2319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2315_right.bind (run row27686Orientation.signs 32 0x917661a5769596759765957491746174975497a396a375a364935493a673a9639563a65396537653a3829562a632763282616341643132a06490a94086b963b996b8b39898b661a592a390a3a2738273217398a281a26072605282a196716471705197315031a6218621762192a032a0a940914086b998b661a590a3a2738273527381732173507397539543914387a19671537170519731a0314031a6218621762132a0a9409840914084a743a761a587a390a380a3a2738173807350739753954387a175a154a182a1a471a371a031a621))).map Grid.toRows)
private def box27686_27_gram2319_run0 : Option (Grid 12) := box27686_27_gram2319_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2319_run0_eq : (box27686_27_gram2315_right.bind (run row27686Orientation.signs 32 0x917661a5769596759765957491746174975497a396a375a364935493a673a9639563a65396537653a3829562a632763282616341643132a06490a94086b963b996b8b39898b661a592a390a3a2738273217398a281a26072605282a196716471705197315031a6218621762192a032a0a940914086b998b661a590a3a2738273527381732173507397539543914387a19671537170519731a0314031a6218621762132a0a9409840914084a743a761a587a390a380a3a2738173807350739753954387a175a154a182a1a471a371a031a621)) = box27686_27_gram2319_run0 := by decide +kernel

private def box27686_27_gram2319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2319_run0.bind (run row27686Orientation.signs 32 0x917661a5769596759765957491746174975497a396a375a364935493a673a9639563a65396537653a3829562a632763282616341643132a06490a94086b963b996b8b39898b661a592a390a3a2738273217398a281a26072605282a196716471705197315031a6218621762192a032a0a940914086b998b661a590a3a2738273527381732173507397539543914387a19671))).map Grid.toRows)
private def box27686_27_gram2319_run32 : Option (Grid 12) := box27686_27_gram2319_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2319_run32_eq : (box27686_27_gram2319_run0.bind (run row27686Orientation.signs 32 0x917661a5769596759765957491746174975497a396a375a364935493a673a9639563a65396537653a3829562a632763282616341643132a06490a94086b963b996b8b39898b661a592a390a3a2738273217398a281a26072605282a196716471705197315031a6218621762192a032a0a940914086b998b661a590a3a2738273527381732173507397539543914387a19671)) = box27686_27_gram2319_run32 := by decide +kernel

private def box27686_27_gram2319_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2319_run32.bind (run row27686Orientation.signs 32 0x917661a5769596759765957491746174975497a396a375a364935493a673a9639563a65396537653a3829562a632763282616341643132a06490a94086b963b996b8b39898b661a592a390a3a27382732173))).map Grid.toRows)
private def box27686_27_gram2319_run64 : Option (Grid 12) := box27686_27_gram2319_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2319_run64_eq : (box27686_27_gram2319_run32.bind (run row27686Orientation.signs 32 0x917661a5769596759765957491746174975497a396a375a364935493a673a9639563a65396537653a3829562a632763282616341643132a06490a94086b963b996b8b39898b661a592a390a3a27382732173)) = box27686_27_gram2319_run64 := by decide +kernel

private def box27686_27_gram2319_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2319_run64.bind (run row27686Orientation.signs 9 0x917661a57695967597659574917461749754))).map Grid.toRows)
private def box27686_27_gram2319_run96 : Option (Grid 12) := box27686_27_gram2319_run96Rows.map Grid.ofRows
private theorem box27686_27_gram2319_run96_eq : (box27686_27_gram2319_run64.bind (run row27686Orientation.signs 9 0x917661a57695967597659574917461749754)) = box27686_27_gram2319_run96 := by decide +kernel

private theorem box27686_27_gram2319_run : box27686_27_gram2315_right.bind (run row27686Orientation.signs 105 0x917661a5769596759765957491746174975497a396a375a364935493a673a9639563a65396537653a3829562a632763282616341643132a06490a94086b963b996b8b39898b661a592a390a3a2738273217398a281a26072605282a196716471705197315031a6218621762192a032a0a940914086b998b661a590a3a2738273527381732173507397539543914387a19671537170519731a0314031a6218621762132a0a9409840914084a743a761a587a390a380a3a2738173807350739753954387a175a154a182a1a471a371a031a621) = box27686_27_gram2319_run96 :=
  run_from_eq row27686Orientation.signs 32 73 0x917661a5769596759765957491746174975497a396a375a364935493a673a9639563a65396537653a3829562a632763282616341643132a06490a94086b963b996b8b39898b661a592a390a3a2738273217398a281a26072605282a196716471705197315031a6218621762192a032a0a940914086b998b661a590a3a2738273527381732173507397539543914387a19671537170519731a0314031a6218621762132a0a9409840914084a743a761a587a390a380a3a2738173807350739753954387a175a154a182a1a471a371a031a621 box27686_27_gram2319_run0_eq (run_from_eq row27686Orientation.signs 32 41 0x917661a5769596759765957491746174975497a396a375a364935493a673a9639563a65396537653a3829562a632763282616341643132a06490a94086b963b996b8b39898b661a592a390a3a2738273217398a281a26072605282a196716471705197315031a6218621762192a032a0a940914086b998b661a590a3a2738273527381732173507397539543914387a19671 box27686_27_gram2319_run32_eq (run_from_eq row27686Orientation.signs 32 9 0x917661a5769596759765957491746174975497a396a375a364935493a673a9639563a65396537653a3829562a632763282616341643132a06490a94086b963b996b8b39898b661a592a390a3a27382732173 box27686_27_gram2319_run64_eq (box27686_27_gram2319_run96_eq)))

def box27686_27_gram2319 : Tree 12 := .close 105 0x917661a5769596759765957491746174975497a396a375a364935493a673a9639563a65396537653a3829562a632763282616341643132a06490a94086b963b996b8b39898b661a592a390a3a2738273217398a281a26072605282a196716471705197315031a6218621762192a032a0a940914086b998b661a590a3a2738273527381732173507397539543914387a19671537170519731a0314031a6218621762132a0a9409840914084a743a761a587a390a380a3a2738173807350739753954387a175a154a182a1a471a371a031a621
private theorem box27686_27_gram2319_checked : box27686_27_gram2319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2315_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2319_run (by decide +kernel)

def box27686_27_gram2315 : Tree 12 := .split 49 0xa27382738173217332a0a94061a590a3a273a07387a15371705132a0a94075a390a3a2738173a073507353717051a62132a0a940957475a3a27321735073914387a153717051403132a043a787a375a3a273a0735073a072a3715371437197317031 1 10 (146834082333351) box27686_27_gram2316 box27686_27_gram2319
private theorem box27686_27_gram2315_checked : box27686_27_gram2315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2314_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2315_run box27686_27_gram2315_left_eq box27686_27_gram2315_right_eq box27686_27_gram2316_checked box27686_27_gram2319_checked

private def box27686_27_gram2320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2314_right.bind (run row27686Orientation.signs 28 0x8273217332a0a94061a590a3a273a0737051a62132a0a940a2732173a0735073403132a0957487a3a2739143a072a3715371437197317031))).map Grid.toRows)
private def box27686_27_gram2320_run0 : Option (Grid 12) := box27686_27_gram2320_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2320_run0_eq : (box27686_27_gram2314_right.bind (run row27686Orientation.signs 28 0x8273217332a0a94061a590a3a273a0737051a62132a0a940a2732173a0735073403132a0957487a3a2739143a072a3715371437197317031)) = box27686_27_gram2320_run0 := by decide +kernel

private theorem box27686_27_gram2320_run : box27686_27_gram2314_right.bind (run row27686Orientation.signs 28 0x8273217332a0a94061a590a3a273a0737051a62132a0a940a2732173a0735073403132a0957487a3a2739143a072a3715371437197317031) = box27686_27_gram2320_run0 :=
  box27686_27_gram2320_run0_eq

private def box27686_27_gram2320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2320_run0 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram2320_left : Option (Grid 12) := box27686_27_gram2320_leftRows.map Grid.ofRows
private theorem box27686_27_gram2320_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2320_run0 0 0 1 10 (146834082333351) false = box27686_27_gram2320_left := by decide +kernel

private def box27686_27_gram2320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2320_run0 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram2320_right : Option (Grid 12) := box27686_27_gram2320_rightRows.map Grid.ofRows
private theorem box27686_27_gram2320_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2320_run0 0 0 1 10 (146834082333351) true = box27686_27_gram2320_right := by decide +kernel

private def box27686_27_gram2321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2320_left.bind (run row27686Orientation.signs 15 0x32a0914084a7857387a15371a051862161a58173507387a175a182a1a621))).map Grid.toRows)
private def box27686_27_gram2321_run0 : Option (Grid 12) := box27686_27_gram2321_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2321_run0_eq : (box27686_27_gram2320_left.bind (run row27686Orientation.signs 15 0x32a0914084a7857387a15371a051862161a58173507387a175a182a1a621)) = box27686_27_gram2321_run0 := by decide +kernel

private theorem box27686_27_gram2321_run : box27686_27_gram2320_left.bind (run row27686Orientation.signs 15 0x32a0914084a7857387a15371a051862161a58173507387a175a182a1a621) = box27686_27_gram2321_run0 :=
  box27686_27_gram2321_run0_eq

private def box27686_27_gram2321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2321_run0 0 0 1 7 (-45009775797126) false).map Grid.toRows)
private def box27686_27_gram2321_left : Option (Grid 12) := box27686_27_gram2321_leftRows.map Grid.ofRows
private theorem box27686_27_gram2321_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2321_run0 0 0 1 7 (-45009775797126) false = box27686_27_gram2321_left := by decide +kernel

private def box27686_27_gram2321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2321_run0 0 0 1 7 (-45009775797126) true).map Grid.toRows)
private def box27686_27_gram2321_right : Option (Grid 12) := box27686_27_gram2321_rightRows.map Grid.ofRows
private theorem box27686_27_gram2321_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2321_run0 0 0 1 7 (-45009775797126) true = box27686_27_gram2321_right := by decide +kernel

private def box27686_27_gram2322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2321_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b17661a5b175b794b193b573817398a2b79287a1967182619731a6218621762192a0a94086b998b6b29696756175b794b38487a392a3a27381732173a07398539753954391439043a072b16275a19671a4715471a371537143717051973170317621))).map Grid.toRows)
private def box27686_27_gram2322_run0 : Option (Grid 12) := box27686_27_gram2322_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2322_run0_eq : (box27686_27_gram2321_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b17661a5b175b794b193b573817398a2b79287a1967182619731a6218621762192a0a94086b998b6b29696756175b794b38487a392a3a27381732173a07398539753954391439043a072b16275a19671a4715471a371537143717051973170317621)) = box27686_27_gram2322_run0 := by decide +kernel

private def box27686_27_gram2322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2322_run0.bind (run row27686Orientation.signs 20 0x61b8b19898b6b17661a5b175b794b193b573817398a2b79287a1967182619731a6218621762192a0))).map Grid.toRows)
private def box27686_27_gram2322_run32 : Option (Grid 12) := box27686_27_gram2322_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2322_run32_eq : (box27686_27_gram2322_run0.bind (run row27686Orientation.signs 20 0x61b8b19898b6b17661a5b175b794b193b573817398a2b79287a1967182619731a6218621762192a0)) = box27686_27_gram2322_run32 := by decide +kernel

private theorem box27686_27_gram2322_run : box27686_27_gram2321_left.bind (run row27686Orientation.signs 52 0x61b8b19898b6b17661a5b175b794b193b573817398a2b79287a1967182619731a6218621762192a0a94086b998b6b29696756175b794b38487a392a3a27381732173a07398539753954391439043a072b16275a19671a4715471a371537143717051973170317621) = box27686_27_gram2322_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x61b8b19898b6b17661a5b175b794b193b573817398a2b79287a1967182619731a6218621762192a0a94086b998b6b29696756175b794b38487a392a3a27381732173a07398539753954391439043a072b16275a19671a4715471a371537143717051973170317621 box27686_27_gram2322_run0_eq (box27686_27_gram2322_run32_eq)

def box27686_27_gram2322 : Tree 12 := .close 52 0x61b8b19898b6b17661a5b175b794b193b573817398a2b79287a1967182619731a6218621762192a0a94086b998b6b29696756175b794b38487a392a3a27381732173a07398539753954391439043a072b16275a19671a4715471a371537143717051973170317621
private theorem box27686_27_gram2322_checked : box27686_27_gram2322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2321_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2322_run (by decide +kernel)

private def box27686_27_gram2323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2321_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598a282a1967197318621762192a0a94086b921a798b69675617590a3a2738173a0739853975395439143a07287a175a154a1a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_27_gram2323_run0 : Option (Grid 12) := box27686_27_gram2323_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2323_run0_eq : (box27686_27_gram2321_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598a282a1967197318621762192a0a94086b921a798b69675617590a3a2738173a0739853975395439143a07287a175a154a1a4715471a3715371437170317621)) = box27686_27_gram2323_run0 := by decide +kernel

private def box27686_27_gram2323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2323_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b66375))).map Grid.toRows)
private def box27686_27_gram2323_run32 : Option (Grid 12) := box27686_27_gram2323_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2323_run32_eq : (box27686_27_gram2323_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b66375)) = box27686_27_gram2323_run32 := by decide +kernel

private theorem box27686_27_gram2323_run : box27686_27_gram2321_right.bind (run row27686Orientation.signs 37 0x63b996b8b39898b6637598a282a1967197318621762192a0a94086b921a798b69675617590a3a2738173a0739853975395439143a07287a175a154a1a4715471a3715371437170317621) = box27686_27_gram2323_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b6637598a282a1967197318621762192a0a94086b921a798b69675617590a3a2738173a0739853975395439143a07287a175a154a1a4715471a3715371437170317621 box27686_27_gram2323_run0_eq (box27686_27_gram2323_run32_eq)

def box27686_27_gram2323 : Tree 12 := .close 37 0x63b996b8b39898b6637598a282a1967197318621762192a0a94086b921a798b69675617590a3a2738173a0739853975395439143a07287a175a154a1a4715471a3715371437170317621
private theorem box27686_27_gram2323_checked : box27686_27_gram2323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2321_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2323_run (by decide +kernel)

def box27686_27_gram2321 : Tree 12 := .split 15 0x32a0914084a7857387a15371a051862161a58173507387a175a182a1a621 1 7 (-45009775797126) box27686_27_gram2322 box27686_27_gram2323
private theorem box27686_27_gram2321_checked : box27686_27_gram2321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2320_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2321_run box27686_27_gram2321_left_eq box27686_27_gram2321_right_eq box27686_27_gram2322_checked box27686_27_gram2323_checked

private def box27686_27_gram2324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2320_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a398a28261a6218621632192a032a0a94086b963b996b8b39821a798b661a590a3a2738273217398a281a2a07282a19671a05170515031a6218621762192a032a0a94086b921a798b661a597a390a3a27382738173217397539543914398a287a182a1967153719731a0314031a6218621762192a032a0a940914043a721a761a587a390a3a27381739753954387a175a154a182a1a471a371a031a621))).map Grid.toRows)
private def box27686_27_gram2324_run0 : Option (Grid 12) := box27686_27_gram2324_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2324_run0_eq : (box27686_27_gram2320_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a398a28261a6218621632192a032a0a94086b963b996b8b39821a798b661a590a3a2738273217398a281a2a07282a19671a05170515031a6218621762192a032a0a94086b921a798b661a597a390a3a27382738173217397539543914398a287a182a1967153719731a0314031a6218621762192a032a0a940914043a721a761a587a390a3a27381739753954387a175a154a182a1a471a371a031a621)) = box27686_27_gram2324_run0 := by decide +kernel

private def box27686_27_gram2324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2324_run0.bind (run row27686Orientation.signs 32 0x63a996b898b696a398a28261a6218621632192a032a0a94086b963b996b8b39821a798b661a590a3a2738273217398a281a2a07282a19671a05170515031a6218621762192a032a0a94086b921a798b661a597a390a3a273827381732173975395439143))).map Grid.toRows)
private def box27686_27_gram2324_run32 : Option (Grid 12) := box27686_27_gram2324_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2324_run32_eq : (box27686_27_gram2324_run0.bind (run row27686Orientation.signs 32 0x63a996b898b696a398a28261a6218621632192a032a0a94086b963b996b8b39821a798b661a590a3a2738273217398a281a2a07282a19671a05170515031a6218621762192a032a0a94086b921a798b661a597a390a3a273827381732173975395439143)) = box27686_27_gram2324_run32 := by decide +kernel

private def box27686_27_gram2324_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2324_run32.bind (run row27686Orientation.signs 18 0x63a996b898b696a398a28261a6218621632192a032a0a94086b963b996b8b39821a798b6))).map Grid.toRows)
private def box27686_27_gram2324_run64 : Option (Grid 12) := box27686_27_gram2324_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2324_run64_eq : (box27686_27_gram2324_run32.bind (run row27686Orientation.signs 18 0x63a996b898b696a398a28261a6218621632192a032a0a94086b963b996b8b39821a798b6)) = box27686_27_gram2324_run64 := by decide +kernel

private theorem box27686_27_gram2324_run : box27686_27_gram2320_right.bind (run row27686Orientation.signs 82 0x63a996b898b696a398a28261a6218621632192a032a0a94086b963b996b8b39821a798b661a590a3a2738273217398a281a2a07282a19671a05170515031a6218621762192a032a0a94086b921a798b661a597a390a3a27382738173217397539543914398a287a182a1967153719731a0314031a6218621762192a032a0a940914043a721a761a587a390a3a27381739753954387a175a154a182a1a471a371a031a621) = box27686_27_gram2324_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x63a996b898b696a398a28261a6218621632192a032a0a94086b963b996b8b39821a798b661a590a3a2738273217398a281a2a07282a19671a05170515031a6218621762192a032a0a94086b921a798b661a597a390a3a27382738173217397539543914398a287a182a1967153719731a0314031a6218621762192a032a0a940914043a721a761a587a390a3a27381739753954387a175a154a182a1a471a371a031a621 box27686_27_gram2324_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x63a996b898b696a398a28261a6218621632192a032a0a94086b963b996b8b39821a798b661a590a3a2738273217398a281a2a07282a19671a05170515031a6218621762192a032a0a94086b921a798b661a597a390a3a273827381732173975395439143 box27686_27_gram2324_run32_eq (box27686_27_gram2324_run64_eq))

def box27686_27_gram2324 : Tree 12 := .close 82 0x63a996b898b696a398a28261a6218621632192a032a0a94086b963b996b8b39821a798b661a590a3a2738273217398a281a2a07282a19671a05170515031a6218621762192a032a0a94086b921a798b661a597a390a3a27382738173217397539543914398a287a182a1967153719731a0314031a6218621762192a032a0a940914043a721a761a587a390a3a27381739753954387a175a154a182a1a471a371a031a621
private theorem box27686_27_gram2324_checked : box27686_27_gram2324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2320_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2324_run (by decide +kernel)

def box27686_27_gram2320 : Tree 12 := .split 28 0x8273217332a0a94061a590a3a273a0737051a62132a0a940a2732173a0735073403132a0957487a3a2739143a072a3715371437197317031 1 10 (146834082333351) box27686_27_gram2321 box27686_27_gram2324
private theorem box27686_27_gram2320_checked : box27686_27_gram2320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2314_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2320_run box27686_27_gram2320_left_eq box27686_27_gram2320_right_eq box27686_27_gram2321_checked box27686_27_gram2324_checked

def box27686_27_gram2314 : Tree 12 := .split 3 0x914375a1a471 3 7 (49972887551607) box27686_27_gram2315 box27686_27_gram2320
private theorem box27686_27_gram2314_checked : box27686_27_gram2314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2313_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2314_run box27686_27_gram2314_left_eq box27686_27_gram2314_right_eq box27686_27_gram2315_checked box27686_27_gram2320_checked

private def box27686_27_gram2325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2313_right.bind (run row27686Orientation.signs 32 0xa15221a752b6b29492a3b593b34232a0b490a940954042a7b265b06590a3b593b083a2736052b571b794b384b184957452739753b781503142a032a0a940954084a790a3b493b193a27387a15371503132a0a940b384957475a380a3a2738173914380a1537153415041a031403184a743a787a375a3a07287a1a4715471a3715371437175417031))).map Grid.toRows)
private def box27686_27_gram2325_run0 : Option (Grid 12) := box27686_27_gram2325_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2325_run0_eq : (box27686_27_gram2313_right.bind (run row27686Orientation.signs 32 0xa15221a752b6b29492a3b593b34232a0b490a940954042a7b265b06590a3b593b083a2736052b571b794b384b184957452739753b781503142a032a0a940954084a790a3b493b193a27387a15371503132a0a940b384957475a380a3a2738173914380a1537153415041a031403184a743a787a375a3a07287a1a4715471a3715371437175417031)) = box27686_27_gram2325_run0 := by decide +kernel

private def box27686_27_gram2325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2325_run0.bind (run row27686Orientation.signs 32 0xa15221a752b6b29492a3b593b34232a0b490a940954042a7b265b06590a3b593b083a2736052b571b794b384b184957452739753b781503142a032a0a940954084a790a3b493b193))).map Grid.toRows)
private def box27686_27_gram2325_run32 : Option (Grid 12) := box27686_27_gram2325_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2325_run32_eq : (box27686_27_gram2325_run0.bind (run row27686Orientation.signs 32 0xa15221a752b6b29492a3b593b34232a0b490a940954042a7b265b06590a3b593b083a2736052b571b794b384b184957452739753b781503142a032a0a940954084a790a3b493b193)) = box27686_27_gram2325_run32 := by decide +kernel

private def box27686_27_gram2325_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2325_run32.bind (run row27686Orientation.signs 4 0xa15221a752b6b294))).map Grid.toRows)
private def box27686_27_gram2325_run64 : Option (Grid 12) := box27686_27_gram2325_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2325_run64_eq : (box27686_27_gram2325_run32.bind (run row27686Orientation.signs 4 0xa15221a752b6b294)) = box27686_27_gram2325_run64 := by decide +kernel

private theorem box27686_27_gram2325_run : box27686_27_gram2313_right.bind (run row27686Orientation.signs 68 0xa15221a752b6b29492a3b593b34232a0b490a940954042a7b265b06590a3b593b083a2736052b571b794b384b184957452739753b781503142a032a0a940954084a790a3b493b193a27387a15371503132a0a940b384957475a380a3a2738173914380a1537153415041a031403184a743a787a375a3a07287a1a4715471a3715371437175417031) = box27686_27_gram2325_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xa15221a752b6b29492a3b593b34232a0b490a940954042a7b265b06590a3b593b083a2736052b571b794b384b184957452739753b781503142a032a0a940954084a790a3b493b193a27387a15371503132a0a940b384957475a380a3a2738173914380a1537153415041a031403184a743a787a375a3a07287a1a4715471a3715371437175417031 box27686_27_gram2325_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xa15221a752b6b29492a3b593b34232a0b490a940954042a7b265b06590a3b593b083a2736052b571b794b384b184957452739753b781503142a032a0a940954084a790a3b493b193 box27686_27_gram2325_run32_eq (box27686_27_gram2325_run64_eq))

def box27686_27_gram2325 : Tree 12 := .close 68 0xa15221a752b6b29492a3b593b34232a0b490a940954042a7b265b06590a3b593b083a2736052b571b794b384b184957452739753b781503142a032a0a940954084a790a3b493b193a27387a15371503132a0a940b384957475a380a3a2738173914380a1537153415041a031403184a743a787a375a3a07287a1a4715471a3715371437175417031
private theorem box27686_27_gram2325_checked : box27686_27_gram2325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2313_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2325_run (by decide +kernel)

def box27686_27_gram2313 : Tree 12 := .split 3 0x43a754a1a471 1 7 (-39416545444152) box27686_27_gram2314 box27686_27_gram2325
private theorem box27686_27_gram2313_checked : box27686_27_gram2313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2312_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2313_run box27686_27_gram2313_left_eq box27686_27_gram2313_right_eq box27686_27_gram2314_checked box27686_27_gram2325_checked

private def box27686_27_gram2326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2312_right.bind (run row27686Orientation.signs 32 0x21b6b17661a5b265b29492a3b573a273b173a132b781b371b761a6217621a32142a032a0b490a94042a721a761a5b175b06587a375a321a390a350a3b193b083b573a273914381a2a072607280a1b781a4717051a03150314031a6217621a321602132a0a94043a721a76175b794b384b18497a375a391a371a321a390a380a3b493b193a27382735073914381a270a2a07287a1a371537170515341a03150314031762132a0a94084a743a781a721a7b38487a375a371a321a350a3a2738273a07287a1a4715471a37153715341a0317031403132a084a743a781a787a375a371a3a27387a154a1a471a371a031))).map Grid.toRows)
private def box27686_27_gram2326_run0 : Option (Grid 12) := box27686_27_gram2326_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2326_run0_eq : (box27686_27_gram2312_right.bind (run row27686Orientation.signs 32 0x21b6b17661a5b265b29492a3b573a273b173a132b781b371b761a6217621a32142a032a0b490a94042a721a761a5b175b06587a375a321a390a350a3b193b083b573a273914381a2a072607280a1b781a4717051a03150314031a6217621a321602132a0a94043a721a76175b794b384b18497a375a391a371a321a390a380a3b493b193a27382735073914381a270a2a07287a1a371537170515341a03150314031762132a0a94084a743a781a721a7b38487a375a371a321a350a3a2738273a07287a1a4715471a37153715341a0317031403132a084a743a781a787a375a371a3a27387a154a1a471a371a031)) = box27686_27_gram2326_run0 := by decide +kernel

private def box27686_27_gram2326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2326_run0.bind (run row27686Orientation.signs 32 0x21b6b17661a5b265b29492a3b573a273b173a132b781b371b761a6217621a32142a032a0b490a94042a721a761a5b175b06587a375a321a390a350a3b193b083b573a273914381a2a072607280a1b781a4717051a03150314031a6217621a321602132a0a94043a721a76175b794b384b18497a375a391a371a321a390a380a3b493b193a27382735073914381a270a2a07287a1a371537170515341a03150314031762132a0a94084a743a781a7))).map Grid.toRows)
private def box27686_27_gram2326_run32 : Option (Grid 12) := box27686_27_gram2326_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2326_run32_eq : (box27686_27_gram2326_run0.bind (run row27686Orientation.signs 32 0x21b6b17661a5b265b29492a3b573a273b173a132b781b371b761a6217621a32142a032a0b490a94042a721a761a5b175b06587a375a321a390a350a3b193b083b573a273914381a2a072607280a1b781a4717051a03150314031a6217621a321602132a0a94043a721a76175b794b384b18497a375a391a371a321a390a380a3b493b193a27382735073914381a270a2a07287a1a371537170515341a03150314031762132a0a94084a743a781a7)) = box27686_27_gram2326_run32 := by decide +kernel

private def box27686_27_gram2326_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2326_run32.bind (run row27686Orientation.signs 32 0x21b6b17661a5b265b29492a3b573a273b173a132b781b371b761a6217621a32142a032a0b490a94042a721a761a5b175b06587a375a321a390a350a3b193b083b573a273914381a2a072607280a1b781a4717051a03150314031a6217621a321602132a0a94043a721a76175b794))).map Grid.toRows)
private def box27686_27_gram2326_run64 : Option (Grid 12) := box27686_27_gram2326_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2326_run64_eq : (box27686_27_gram2326_run32.bind (run row27686Orientation.signs 32 0x21b6b17661a5b265b29492a3b573a273b173a132b781b371b761a6217621a32142a032a0b490a94042a721a761a5b175b06587a375a321a390a350a3b193b083b573a273914381a2a072607280a1b781a4717051a03150314031a6217621a321602132a0a94043a721a76175b794)) = box27686_27_gram2326_run64 := by decide +kernel

private def box27686_27_gram2326_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2326_run64.bind (run row27686Orientation.signs 23 0x21b6b17661a5b265b29492a3b573a273b173a132b781b371b761a6217621a32142a032a0b490a94042a721a761a5))).map Grid.toRows)
private def box27686_27_gram2326_run96 : Option (Grid 12) := box27686_27_gram2326_run96Rows.map Grid.ofRows
private theorem box27686_27_gram2326_run96_eq : (box27686_27_gram2326_run64.bind (run row27686Orientation.signs 23 0x21b6b17661a5b265b29492a3b573a273b173a132b781b371b761a6217621a32142a032a0b490a94042a721a761a5)) = box27686_27_gram2326_run96 := by decide +kernel

private theorem box27686_27_gram2326_run : box27686_27_gram2312_right.bind (run row27686Orientation.signs 119 0x21b6b17661a5b265b29492a3b573a273b173a132b781b371b761a6217621a32142a032a0b490a94042a721a761a5b175b06587a375a321a390a350a3b193b083b573a273914381a2a072607280a1b781a4717051a03150314031a6217621a321602132a0a94043a721a76175b794b384b18497a375a391a371a321a390a380a3b493b193a27382735073914381a270a2a07287a1a371537170515341a03150314031762132a0a94084a743a781a721a7b38487a375a371a321a350a3a2738273a07287a1a4715471a37153715341a0317031403132a084a743a781a787a375a371a3a27387a154a1a471a371a031) = box27686_27_gram2326_run96 :=
  run_from_eq row27686Orientation.signs 32 87 0x21b6b17661a5b265b29492a3b573a273b173a132b781b371b761a6217621a32142a032a0b490a94042a721a761a5b175b06587a375a321a390a350a3b193b083b573a273914381a2a072607280a1b781a4717051a03150314031a6217621a321602132a0a94043a721a76175b794b384b18497a375a391a371a321a390a380a3b493b193a27382735073914381a270a2a07287a1a371537170515341a03150314031762132a0a94084a743a781a721a7b38487a375a371a321a350a3a2738273a07287a1a4715471a37153715341a0317031403132a084a743a781a787a375a371a3a27387a154a1a471a371a031 box27686_27_gram2326_run0_eq (run_from_eq row27686Orientation.signs 32 55 0x21b6b17661a5b265b29492a3b573a273b173a132b781b371b761a6217621a32142a032a0b490a94042a721a761a5b175b06587a375a321a390a350a3b193b083b573a273914381a2a072607280a1b781a4717051a03150314031a6217621a321602132a0a94043a721a76175b794b384b18497a375a391a371a321a390a380a3b493b193a27382735073914381a270a2a07287a1a371537170515341a03150314031762132a0a94084a743a781a7 box27686_27_gram2326_run32_eq (run_from_eq row27686Orientation.signs 32 23 0x21b6b17661a5b265b29492a3b573a273b173a132b781b371b761a6217621a32142a032a0b490a94042a721a761a5b175b06587a375a321a390a350a3b193b083b573a273914381a2a072607280a1b781a4717051a03150314031a6217621a321602132a0a94043a721a76175b794 box27686_27_gram2326_run64_eq (box27686_27_gram2326_run96_eq)))

def box27686_27_gram2326 : Tree 12 := .close 119 0x21b6b17661a5b265b29492a3b573a273b173a132b781b371b761a6217621a32142a032a0b490a94042a721a761a5b175b06587a375a321a390a350a3b193b083b573a273914381a2a072607280a1b781a4717051a03150314031a6217621a321602132a0a94043a721a76175b794b384b18497a375a391a371a321a390a380a3b493b193a27382735073914381a270a2a07287a1a371537170515341a03150314031762132a0a94084a743a781a721a7b38487a375a371a321a350a3a2738273a07287a1a4715471a37153715341a0317031403132a084a743a781a787a375a371a3a27387a154a1a471a371a031
private theorem box27686_27_gram2326_checked : box27686_27_gram2326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2312_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2326_run (by decide +kernel)

def box27686_27_gram2312 : Tree 12 := .split 18 0x61a5a65363525273765332a075a363725371a031321075a3a2732173a072a37170312130 1 10 (152481891742644) box27686_27_gram2313 box27686_27_gram2326
theorem box27686_27_gram2312_checked : box27686_27_gram2312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2311_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2312_run box27686_27_gram2312_left_eq box27686_27_gram2312_right_eq box27686_27_gram2313_checked box27686_27_gram2326_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
