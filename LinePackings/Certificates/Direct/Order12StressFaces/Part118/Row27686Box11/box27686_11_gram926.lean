module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram914_right.bind (run row27686Orientation.signs 4 0x954175a154a1a471))).map Grid.toRows)
private def box27686_11_gram926_run0 : Option (Grid 12) := box27686_11_gram926_run0Rows.map Grid.ofRows
private theorem box27686_11_gram926_run0_eq : (box27686_11_gram914_right.bind (run row27686Orientation.signs 4 0x954175a154a1a471)) = box27686_11_gram926_run0 := by decide +kernel

private theorem box27686_11_gram926_run : box27686_11_gram914_right.bind (run row27686Orientation.signs 4 0x954175a154a1a471) = box27686_11_gram926_run0 :=
  box27686_11_gram926_run0_eq

private def box27686_11_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram926_run0 0 0 3 7 (49902999851959) false).map Grid.toRows)
private def box27686_11_gram926_left : Option (Grid 12) := box27686_11_gram926_leftRows.map Grid.ofRows
private theorem box27686_11_gram926_left_eq : splitChild? row27686Orientation.signs box27686_11_gram926_run0 0 0 3 7 (49902999851959) false = box27686_11_gram926_left := by decide +kernel

private def box27686_11_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram926_run0 0 0 3 7 (49902999851959) true).map Grid.toRows)
private def box27686_11_gram926_right : Option (Grid 12) := box27686_11_gram926_rightRows.map Grid.ofRows
private theorem box27686_11_gram926_right_eq : splitChild? row27686Orientation.signs box27686_11_gram926_run0 0 0 3 7 (49902999851959) true = box27686_11_gram926_right := by decide +kernel

private def box27686_11_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram926_left.bind (run row27686Orientation.signs 19 0x5273321021736372213032102173765363722130321021732130321043a72173a37153713270))).map Grid.toRows)
private def box27686_11_gram927_run0 : Option (Grid 12) := box27686_11_gram927_run0Rows.map Grid.ofRows
private theorem box27686_11_gram927_run0_eq : (box27686_11_gram926_left.bind (run row27686Orientation.signs 19 0x5273321021736372213032102173765363722130321021732130321043a72173a37153713270)) = box27686_11_gram927_run0 := by decide +kernel

private theorem box27686_11_gram927_run : box27686_11_gram926_left.bind (run row27686Orientation.signs 19 0x5273321021736372213032102173765363722130321021732130321043a72173a37153713270) = box27686_11_gram927_run0 :=
  box27686_11_gram927_run0_eq

private def box27686_11_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram927_run0 0 0 1 7 (-54488759318378) false).map Grid.toRows)
private def box27686_11_gram927_left : Option (Grid 12) := box27686_11_gram927_leftRows.map Grid.ofRows
private theorem box27686_11_gram927_left_eq : splitChild? row27686Orientation.signs box27686_11_gram927_run0 0 0 1 7 (-54488759318378) false = box27686_11_gram927_left := by decide +kernel

private def box27686_11_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram927_run0 0 0 1 7 (-54488759318378) true).map Grid.toRows)
private def box27686_11_gram927_right : Option (Grid 12) := box27686_11_gram927_rightRows.map Grid.ofRows
private theorem box27686_11_gram927_right_eq : splitChild? row27686Orientation.signs box27686_11_gram927_run0 0 0 1 7 (-54488759318378) true = box27686_11_gram927_right := by decide +kernel

private def box27686_11_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram927_left.bind (run row27686Orientation.signs 32 0x61a5a2732173974197319031a62191403210a27321735041321061a52173a65376539143904363525471537150314031327043a787a35273a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_11_gram928_run0 : Option (Grid 12) := box27686_11_gram928_run0Rows.map Grid.ofRows
private theorem box27686_11_gram928_run0_eq : (box27686_11_gram927_left.bind (run row27686Orientation.signs 32 0x61a5a2732173974197319031a62191403210a27321735041321061a52173a65376539143904363525471537150314031327043a787a35273a07275a1a471a371537143717031)) = box27686_11_gram928_run0 := by decide +kernel

private def box27686_11_gram928_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram928_run0.bind (run row27686Orientation.signs 3 0x61a5a2732173))).map Grid.toRows)
private def box27686_11_gram928_run32 : Option (Grid 12) := box27686_11_gram928_run32Rows.map Grid.ofRows
private theorem box27686_11_gram928_run32_eq : (box27686_11_gram928_run0.bind (run row27686Orientation.signs 3 0x61a5a2732173)) = box27686_11_gram928_run32 := by decide +kernel

private theorem box27686_11_gram928_run : box27686_11_gram927_left.bind (run row27686Orientation.signs 35 0x61a5a2732173974197319031a62191403210a27321735041321061a52173a65376539143904363525471537150314031327043a787a35273a07275a1a471a371537143717031) = box27686_11_gram928_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x61a5a2732173974197319031a62191403210a27321735041321061a52173a65376539143904363525471537150314031327043a787a35273a07275a1a471a371537143717031 box27686_11_gram928_run0_eq (box27686_11_gram928_run32_eq)

private def box27686_11_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram928_run32 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram928_left : Option (Grid 12) := box27686_11_gram928_leftRows.map Grid.ofRows
private theorem box27686_11_gram928_left_eq : splitChild? row27686Orientation.signs box27686_11_gram928_run32 0 0 1 10 (147729214248674) false = box27686_11_gram928_left := by decide +kernel

private def box27686_11_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram928_run32 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram928_right : Option (Grid 12) := box27686_11_gram928_rightRows.map Grid.ofRows
private theorem box27686_11_gram928_right_eq : splitChild? row27686Orientation.signs box27686_11_gram928_run32 0 0 1 10 (147729214248674) true = box27686_11_gram928_right := by decide +kernel

private def box27686_11_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram928_left.bind (run row27686Orientation.signs 32 0x96b898b6967197419731862176219840914086b961a590a38493827321738073914382a196718471a3414031a621762132a0a940984084a743a761a587a380a3a2732173807387a1a471a371a051a341a6213210))).map Grid.toRows)
private def box27686_11_gram929_run0 : Option (Grid 12) := box27686_11_gram929_run0Rows.map Grid.ofRows
private theorem box27686_11_gram929_run0_eq : (box27686_11_gram928_left.bind (run row27686Orientation.signs 32 0x96b898b6967197419731862176219840914086b961a590a38493827321738073914382a196718471a3414031a621762132a0a940984084a743a761a587a380a3a2732173807387a1a471a371a051a341a6213210)) = box27686_11_gram929_run0 := by decide +kernel

private def box27686_11_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram929_run0.bind (run row27686Orientation.signs 10 0x96b898b6967197419731862176219840914086b9))).map Grid.toRows)
private def box27686_11_gram929_run32 : Option (Grid 12) := box27686_11_gram929_run32Rows.map Grid.ofRows
private theorem box27686_11_gram929_run32_eq : (box27686_11_gram929_run0.bind (run row27686Orientation.signs 10 0x96b898b6967197419731862176219840914086b9)) = box27686_11_gram929_run32 := by decide +kernel

private theorem box27686_11_gram929_run : box27686_11_gram928_left.bind (run row27686Orientation.signs 42 0x96b898b6967197419731862176219840914086b961a590a38493827321738073914382a196718471a3414031a621762132a0a940984084a743a761a587a380a3a2732173807387a1a471a371a051a341a6213210) = box27686_11_gram929_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x96b898b6967197419731862176219840914086b961a590a38493827321738073914382a196718471a3414031a621762132a0a940984084a743a761a587a380a3a2732173807387a1a471a371a051a341a6213210 box27686_11_gram929_run0_eq (box27686_11_gram929_run32_eq)

def box27686_11_gram929 : Tree 12 := .close 42 0x96b898b6967197419731862176219840914086b961a590a38493827321738073914382a196718471a3414031a621762132a0a940984084a743a761a587a380a3a2732173807387a1a471a371a051a341a6213210
private theorem box27686_11_gram929_checked : box27686_11_gram929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram928_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram929_run (by decide +kernel)

private def box27686_11_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram928_right.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b6649260529671a651a0519741973150318621762192a042a0a9409840914086b984a761a587a392a390a3a2738273527321738073914382a196715371a0519741a34150414031a621762132a0a9409840914084a743a742a761a5a67587a3a273807387a175a154a1a471a371a051a6213210))).map Grid.toRows)
private def box27686_11_gram930_run0 : Option (Grid 12) := box27686_11_gram930_run0Rows.map Grid.ofRows
private theorem box27686_11_gram930_run0_eq : (box27686_11_gram928_right.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b6649260529671a651a0519741973150318621762192a042a0a9409840914086b984a761a587a392a390a3a2738273527321738073914382a196715371a0519741a34150414031a621762132a0a9409840914084a743a742a761a5a67587a3a273807387a175a154a1a471a371a051a6213210)) = box27686_11_gram930_run0 := by decide +kernel

private def box27686_11_gram930_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram930_run0.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b6649260529671a651a0519741973150318621762192a042a0a9409840914086b984a761a587a392a390a3a273827352732173))).map Grid.toRows)
private def box27686_11_gram930_run32 : Option (Grid 12) := box27686_11_gram930_run32Rows.map Grid.ofRows
private theorem box27686_11_gram930_run32_eq : (box27686_11_gram930_run0.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b6649260529671a651a0519741973150318621762192a042a0a9409840914086b984a761a587a392a390a3a273827352732173)) = box27686_11_gram930_run32 := by decide +kernel

private theorem box27686_11_gram930_run : box27686_11_gram928_right.bind (run row27686Orientation.signs 64 0x6431649063b960a996b8b39898b6649260529671a651a0519741973150318621762192a042a0a9409840914086b984a761a587a392a390a3a2738273527321738073914382a196715371a0519741a34150414031a621762132a0a9409840914084a743a742a761a5a67587a3a273807387a175a154a1a471a371a051a6213210) = box27686_11_gram930_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x6431649063b960a996b8b39898b6649260529671a651a0519741973150318621762192a042a0a9409840914086b984a761a587a392a390a3a2738273527321738073914382a196715371a0519741a34150414031a621762132a0a9409840914084a743a742a761a5a67587a3a273807387a175a154a1a471a371a051a6213210 box27686_11_gram930_run0_eq (box27686_11_gram930_run32_eq)

def box27686_11_gram930 : Tree 12 := .close 64 0x6431649063b960a996b8b39898b6649260529671a651a0519741973150318621762192a042a0a9409840914086b984a761a587a392a390a3a2738273527321738073914382a196715371a0519741a34150414031a621762132a0a9409840914084a743a742a761a5a67587a3a273807387a175a154a1a471a371a051a6213210
private theorem box27686_11_gram930_checked : box27686_11_gram930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram928_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram930_run (by decide +kernel)

def box27686_11_gram928 : Tree 12 := .split 35 0x61a5a2732173974197319031a62191403210a27321735041321061a52173a65376539143904363525471537150314031327043a787a35273a07275a1a471a371537143717031 1 10 (147729214248674) box27686_11_gram929 box27686_11_gram930
private theorem box27686_11_gram928_checked : box27686_11_gram928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram927_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram928_run box27686_11_gram928_left_eq box27686_11_gram928_right_eq box27686_11_gram929_checked box27686_11_gram930_checked

private def box27686_11_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram927_right.bind (run row27686Orientation.signs 32 0x6175a273827321737051504190315031762191403210617575a32173762132102130321061a5217376536352547153714031a62132a02130321061a587a375a3a27352732173a073a6539143a072635287a1a371537143717031))).map Grid.toRows)
private def box27686_11_gram931_run0 : Option (Grid 12) := box27686_11_gram931_run0Rows.map Grid.ofRows
private theorem box27686_11_gram931_run0_eq : (box27686_11_gram927_right.bind (run row27686Orientation.signs 32 0x6175a273827321737051504190315031762191403210617575a32173762132102130321061a5217376536352547153714031a62132a02130321061a587a375a3a27352732173a073a6539143a072635287a1a371537143717031)) = box27686_11_gram931_run0 := by decide +kernel

private def box27686_11_gram931_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram931_run0.bind (run row27686Orientation.signs 13 0x6175a273827321737051504190315031762191403210617575a3))).map Grid.toRows)
private def box27686_11_gram931_run32 : Option (Grid 12) := box27686_11_gram931_run32Rows.map Grid.ofRows
private theorem box27686_11_gram931_run32_eq : (box27686_11_gram931_run0.bind (run row27686Orientation.signs 13 0x6175a273827321737051504190315031762191403210617575a3)) = box27686_11_gram931_run32 := by decide +kernel

private theorem box27686_11_gram931_run : box27686_11_gram927_right.bind (run row27686Orientation.signs 45 0x6175a273827321737051504190315031762191403210617575a32173762132102130321061a5217376536352547153714031a62132a02130321061a587a375a3a27352732173a073a6539143a072635287a1a371537143717031) = box27686_11_gram931_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x6175a273827321737051504190315031762191403210617575a32173762132102130321061a5217376536352547153714031a62132a02130321061a587a375a3a27352732173a073a6539143a072635287a1a371537143717031 box27686_11_gram931_run0_eq (box27686_11_gram931_run32_eq)

private def box27686_11_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram931_run32 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram931_left : Option (Grid 12) := box27686_11_gram931_leftRows.map Grid.ofRows
private theorem box27686_11_gram931_left_eq : splitChild? row27686Orientation.signs box27686_11_gram931_run32 0 0 1 10 (147729214248674) false = box27686_11_gram931_left := by decide +kernel

private def box27686_11_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram931_run32 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram931_right : Option (Grid 12) := box27686_11_gram931_rightRows.map Grid.ofRows
private theorem box27686_11_gram931_right_eq : splitChild? row27686Orientation.signs box27686_11_gram931_run32 0 0 1 10 (147729214248674) true = box27686_11_gram931_right := by decide +kernel

private def box27686_11_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram931_left.bind (run row27686Orientation.signs 32 0x81b6b17661a56175b79497a375a3b193a983b783a6537653a382b16287327632826132a0a940984086b963b9b39884a798b6b29661a590a3a273873296718261a05197419731a6218621762192a032a0a9409840914086b998b661a5637590a3a27382732173a073807350739143967153718261705197314031a62186217621a94098409140321084a743a761a587a3a27382732173a0738073507387a175a1a471a3718261a62186213210))).map Grid.toRows)
private def box27686_11_gram932_run0 : Option (Grid 12) := box27686_11_gram932_run0Rows.map Grid.ofRows
private theorem box27686_11_gram932_run0_eq : (box27686_11_gram931_left.bind (run row27686Orientation.signs 32 0x81b6b17661a56175b79497a375a3b193a983b783a6537653a382b16287327632826132a0a940984086b963b9b39884a798b6b29661a590a3a273873296718261a05197419731a6218621762192a032a0a9409840914086b998b661a5637590a3a27382732173a073807350739143967153718261705197314031a62186217621a94098409140321084a743a761a587a3a27382732173a0738073507387a175a1a471a3718261a62186213210)) = box27686_11_gram932_run0 := by decide +kernel

private def box27686_11_gram932_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram932_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a56175b79497a375a3b193a983b783a6537653a382b16287327632826132a0a940984086b963b9b39884a798b6b29661a590a3a273873296718261a05197419731a6218621762192a032a0a9409840914086b998b661a5637590a3a27382732173a07380735073))).map Grid.toRows)
private def box27686_11_gram932_run32 : Option (Grid 12) := box27686_11_gram932_run32Rows.map Grid.ofRows
private theorem box27686_11_gram932_run32_eq : (box27686_11_gram932_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a56175b79497a375a3b193a983b783a6537653a382b16287327632826132a0a940984086b963b9b39884a798b6b29661a590a3a273873296718261a05197419731a6218621762192a032a0a9409840914086b998b661a5637590a3a27382732173a07380735073)) = box27686_11_gram932_run32 := by decide +kernel

private def box27686_11_gram932_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram932_run32.bind (run row27686Orientation.signs 22 0x81b6b17661a56175b79497a375a3b193a983b783a6537653a382b16287327632826132a0a940984086b963b9))).map Grid.toRows)
private def box27686_11_gram932_run64 : Option (Grid 12) := box27686_11_gram932_run64Rows.map Grid.ofRows
private theorem box27686_11_gram932_run64_eq : (box27686_11_gram932_run32.bind (run row27686Orientation.signs 22 0x81b6b17661a56175b79497a375a3b193a983b783a6537653a382b16287327632826132a0a940984086b963b9)) = box27686_11_gram932_run64 := by decide +kernel

private theorem box27686_11_gram932_run : box27686_11_gram931_left.bind (run row27686Orientation.signs 86 0x81b6b17661a56175b79497a375a3b193a983b783a6537653a382b16287327632826132a0a940984086b963b9b39884a798b6b29661a590a3a273873296718261a05197419731a6218621762192a032a0a9409840914086b998b661a5637590a3a27382732173a073807350739143967153718261705197314031a62186217621a94098409140321084a743a761a587a3a27382732173a0738073507387a175a1a471a3718261a62186213210) = box27686_11_gram932_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x81b6b17661a56175b79497a375a3b193a983b783a6537653a382b16287327632826132a0a940984086b963b9b39884a798b6b29661a590a3a273873296718261a05197419731a6218621762192a032a0a9409840914086b998b661a5637590a3a27382732173a073807350739143967153718261705197314031a62186217621a94098409140321084a743a761a587a3a27382732173a0738073507387a175a1a471a3718261a62186213210 box27686_11_gram932_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x81b6b17661a56175b79497a375a3b193a983b783a6537653a382b16287327632826132a0a940984086b963b9b39884a798b6b29661a590a3a273873296718261a05197419731a6218621762192a032a0a9409840914086b998b661a5637590a3a27382732173a07380735073 box27686_11_gram932_run32_eq (box27686_11_gram932_run64_eq))

def box27686_11_gram932 : Tree 12 := .close 86 0x81b6b17661a56175b79497a375a3b193a983b783a6537653a382b16287327632826132a0a940984086b963b9b39884a798b6b29661a590a3a273873296718261a05197419731a6218621762192a032a0a9409840914086b998b661a5637590a3a27382732173a073807350739143967153718261705197314031a62186217621a94098409140321084a743a761a587a3a27382732173a0738073507387a175a1a471a3718261a62186213210
private theorem box27686_11_gram932_checked : box27686_11_gram932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram931_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram932_run (by decide +kernel)

private def box27686_11_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram931_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637586217621984086b998b661a590a382732173807382a1967170519731a6218621762132a0a940984084a7617587a380a3a2738273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_11_gram933_run0 : Option (Grid 12) := box27686_11_gram933_run0Rows.map Grid.ofRows
private theorem box27686_11_gram933_run0_eq : (box27686_11_gram931_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637586217621984086b998b661a590a382732173807382a1967170519731a6218621762132a0a940984084a7617587a380a3a2738273a073807387a175a1a471a371)) = box27686_11_gram933_run0 := by decide +kernel

private def box27686_11_gram933_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram933_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b66375))).map Grid.toRows)
private def box27686_11_gram933_run32 : Option (Grid 12) := box27686_11_gram933_run32Rows.map Grid.ofRows
private theorem box27686_11_gram933_run32_eq : (box27686_11_gram933_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b66375)) = box27686_11_gram933_run32 := by decide +kernel

private theorem box27686_11_gram933_run : box27686_11_gram931_right.bind (run row27686Orientation.signs 37 0x63b996b8b39898b6637586217621984086b998b661a590a382732173807382a1967170519731a6218621762132a0a940984084a7617587a380a3a2738273a073807387a175a1a471a371) = box27686_11_gram933_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b6637586217621984086b998b661a590a382732173807382a1967170519731a6218621762132a0a940984084a7617587a380a3a2738273a073807387a175a1a471a371 box27686_11_gram933_run0_eq (box27686_11_gram933_run32_eq)

def box27686_11_gram933 : Tree 12 := .close 37 0x63b996b8b39898b6637586217621984086b998b661a590a382732173807382a1967170519731a6218621762132a0a940984084a7617587a380a3a2738273a073807387a175a1a471a371
private theorem box27686_11_gram933_checked : box27686_11_gram933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram931_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram933_run (by decide +kernel)

def box27686_11_gram931 : Tree 12 := .split 45 0x6175a273827321737051504190315031762191403210617575a32173762132102130321061a5217376536352547153714031a62132a02130321061a587a375a3a27352732173a073a6539143a072635287a1a371537143717031 1 10 (147729214248674) box27686_11_gram932 box27686_11_gram933
private theorem box27686_11_gram931_checked : box27686_11_gram931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram927_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram931_run box27686_11_gram931_left_eq box27686_11_gram931_right_eq box27686_11_gram932_checked box27686_11_gram933_checked

def box27686_11_gram927 : Tree 12 := .split 19 0x5273321021736372213032102173765363722130321021732130321043a72173a37153713270 1 7 (-54488759318378) box27686_11_gram928 box27686_11_gram931
private theorem box27686_11_gram927_checked : box27686_11_gram927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram926_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram927_run box27686_11_gram927_left_eq box27686_11_gram927_right_eq box27686_11_gram928_checked box27686_11_gram931_checked

private def box27686_11_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram926_right.bind (run row27686Orientation.signs 5 0x6372327043a7a3717031))).map Grid.toRows)
private def box27686_11_gram934_run0 : Option (Grid 12) := box27686_11_gram934_run0Rows.map Grid.ofRows
private theorem box27686_11_gram934_run0_eq : (box27686_11_gram926_right.bind (run row27686Orientation.signs 5 0x6372327043a7a3717031)) = box27686_11_gram934_run0 := by decide +kernel

private theorem box27686_11_gram934_run : box27686_11_gram926_right.bind (run row27686Orientation.signs 5 0x6372327043a7a3717031) = box27686_11_gram934_run0 :=
  box27686_11_gram934_run0_eq

private def box27686_11_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram934_run0 0 0 1 7 (-54488759318378) false).map Grid.toRows)
private def box27686_11_gram934_left : Option (Grid 12) := box27686_11_gram934_leftRows.map Grid.ofRows
private theorem box27686_11_gram934_left_eq : splitChild? row27686Orientation.signs box27686_11_gram934_run0 0 0 1 7 (-54488759318378) false = box27686_11_gram934_left := by decide +kernel

private def box27686_11_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram934_run0 0 0 1 7 (-54488759318378) true).map Grid.toRows)
private def box27686_11_gram934_right : Option (Grid 12) := box27686_11_gram934_rightRows.map Grid.ofRows
private theorem box27686_11_gram934_right_eq : splitChild? row27686Orientation.signs box27686_11_gram934_run0 0 0 1 7 (-54488759318378) true = box27686_11_gram934_right := by decide +kernel

private def box27686_11_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram934_left.bind (run row27686Orientation.signs 16 0x635250315273217363725371504197314031327076539143a07275a143717031))).map Grid.toRows)
private def box27686_11_gram935_run0 : Option (Grid 12) := box27686_11_gram935_run0Rows.map Grid.ofRows
private theorem box27686_11_gram935_run0_eq : (box27686_11_gram934_left.bind (run row27686Orientation.signs 16 0x635250315273217363725371504197314031327076539143a07275a143717031)) = box27686_11_gram935_run0 := by decide +kernel

private theorem box27686_11_gram935_run : box27686_11_gram934_left.bind (run row27686Orientation.signs 16 0x635250315273217363725371504197314031327076539143a07275a143717031) = box27686_11_gram935_run0 :=
  box27686_11_gram935_run0_eq

private def box27686_11_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram935_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram935_left : Option (Grid 12) := box27686_11_gram935_leftRows.map Grid.ofRows
private theorem box27686_11_gram935_left_eq : splitChild? row27686Orientation.signs box27686_11_gram935_run0 0 0 1 10 (147729214248674) false = box27686_11_gram935_left := by decide +kernel

private def box27686_11_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram935_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram935_right : Option (Grid 12) := box27686_11_gram935_rightRows.map Grid.ofRows
private theorem box27686_11_gram935_right_eq : splitChild? row27686Orientation.signs box27686_11_gram935_run0 0 0 1 10 (147729214248674) true = box27686_11_gram935_right := by decide +kernel

private def box27686_11_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram935_left.bind (run row27686Orientation.signs 32 0x96b898b6967186217621984086b996b861a5819382738073967184719731a621862198409740914061a587a38493a273827380739143904376a28471a3414031a621984084a743a761a587a380a3a273a65387a182a1a471a371a051))).map Grid.toRows)
private def box27686_11_gram936_run0 : Option (Grid 12) := box27686_11_gram936_run0Rows.map Grid.ofRows
private theorem box27686_11_gram936_run0_eq : (box27686_11_gram935_left.bind (run row27686Orientation.signs 32 0x96b898b6967186217621984086b996b861a5819382738073967184719731a621862198409740914061a587a38493a273827380739143904376a28471a3414031a621984084a743a761a587a380a3a273a65387a182a1a471a371a051)) = box27686_11_gram936_run0 := by decide +kernel

private def box27686_11_gram936_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram936_run0.bind (run row27686Orientation.signs 14 0x96b898b6967186217621984086b996b861a581938273807396718471))).map Grid.toRows)
private def box27686_11_gram936_run32 : Option (Grid 12) := box27686_11_gram936_run32Rows.map Grid.ofRows
private theorem box27686_11_gram936_run32_eq : (box27686_11_gram936_run0.bind (run row27686Orientation.signs 14 0x96b898b6967186217621984086b996b861a581938273807396718471)) = box27686_11_gram936_run32 := by decide +kernel

private theorem box27686_11_gram936_run : box27686_11_gram935_left.bind (run row27686Orientation.signs 46 0x96b898b6967186217621984086b996b861a5819382738073967184719731a621862198409740914061a587a38493a273827380739143904376a28471a3414031a621984084a743a761a587a380a3a273a65387a182a1a471a371a051) = box27686_11_gram936_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x96b898b6967186217621984086b996b861a5819382738073967184719731a621862198409740914061a587a38493a273827380739143904376a28471a3414031a621984084a743a761a587a380a3a273a65387a182a1a471a371a051 box27686_11_gram936_run0_eq (box27686_11_gram936_run32_eq)

def box27686_11_gram936 : Tree 12 := .close 46 0x96b898b6967186217621984086b996b861a5819382738073967184719731a621862198409740914061a587a38493a273827380739143904376a28471a3414031a621984084a743a761a587a380a3a273a65387a182a1a471a371a051
private theorem box27686_11_gram936_checked : box27686_11_gram936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram935_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram936_run (by decide +kernel)

private def box27686_11_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram935_right.bind (run row27686Orientation.signs 32 0x9761763163b996b8b39898b661a59671a621862176219840974086b921a761a5967590a380a3a2738273217382a196719571a05197315031a621762132a0a94098409740914021a761a590a3a27321738073765391435371a05150414031a62132a0a94084a743a721a761a5a67587a3a273a65387a175a154a1a471a371a051))).map Grid.toRows)
private def box27686_11_gram937_run0 : Option (Grid 12) := box27686_11_gram937_run0Rows.map Grid.ofRows
private theorem box27686_11_gram937_run0_eq : (box27686_11_gram935_right.bind (run row27686Orientation.signs 32 0x9761763163b996b8b39898b661a59671a621862176219840974086b921a761a5967590a380a3a2738273217382a196719571a05197315031a621762132a0a94098409740914021a761a590a3a27321738073765391435371a05150414031a62132a0a94084a743a721a761a5a67587a3a273a65387a175a154a1a471a371a051)) = box27686_11_gram937_run0 := by decide +kernel

private def box27686_11_gram937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram937_run0.bind (run row27686Orientation.signs 32 0x9761763163b996b8b39898b661a59671a621862176219840974086b921a761a5967590a380a3a2738273217382a196719571a05197315031a621762132a0a940))).map Grid.toRows)
private def box27686_11_gram937_run32 : Option (Grid 12) := box27686_11_gram937_run32Rows.map Grid.ofRows
private theorem box27686_11_gram937_run32_eq : (box27686_11_gram937_run0.bind (run row27686Orientation.signs 32 0x9761763163b996b8b39898b661a59671a621862176219840974086b921a761a5967590a380a3a2738273217382a196719571a05197315031a621762132a0a940)) = box27686_11_gram937_run32 := by decide +kernel

private theorem box27686_11_gram937_run : box27686_11_gram935_right.bind (run row27686Orientation.signs 64 0x9761763163b996b8b39898b661a59671a621862176219840974086b921a761a5967590a380a3a2738273217382a196719571a05197315031a621762132a0a94098409740914021a761a590a3a27321738073765391435371a05150414031a62132a0a94084a743a721a761a5a67587a3a273a65387a175a154a1a471a371a051) = box27686_11_gram937_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x9761763163b996b8b39898b661a59671a621862176219840974086b921a761a5967590a380a3a2738273217382a196719571a05197315031a621762132a0a94098409740914021a761a590a3a27321738073765391435371a05150414031a62132a0a94084a743a721a761a5a67587a3a273a65387a175a154a1a471a371a051 box27686_11_gram937_run0_eq (box27686_11_gram937_run32_eq)

def box27686_11_gram937 : Tree 12 := .close 64 0x9761763163b996b8b39898b661a59671a621862176219840974086b921a761a5967590a380a3a2738273217382a196719571a05197315031a621762132a0a94098409740914021a761a590a3a27321738073765391435371a05150414031a62132a0a94084a743a721a761a5a67587a3a273a65387a175a154a1a471a371a051
private theorem box27686_11_gram937_checked : box27686_11_gram937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram935_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram937_run (by decide +kernel)

def box27686_11_gram935 : Tree 12 := .split 16 0x635250315273217363725371504197314031327076539143a07275a143717031 1 10 (147729214248674) box27686_11_gram936 box27686_11_gram937
private theorem box27686_11_gram935_checked : box27686_11_gram935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram934_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram935_run box27686_11_gram935_left_eq box27686_11_gram935_right_eq box27686_11_gram936_checked box27686_11_gram937_checked

private def box27686_11_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram934_right.bind (run row27686Orientation.signs 32 0x762182732173705132a06175a273a07350737051762132a0a27332a061a5a273a07350737051504197315031a62132a061a5a2732173a6537653635254715371403132a06320321087a3a27352732173a0739143a072607275a1a371537143717031))).map Grid.toRows)
private def box27686_11_gram938_run0 : Option (Grid 12) := box27686_11_gram938_run0Rows.map Grid.ofRows
private theorem box27686_11_gram938_run0_eq : (box27686_11_gram934_right.bind (run row27686Orientation.signs 32 0x762182732173705132a06175a273a07350737051762132a0a27332a061a5a273a07350737051504197315031a62132a061a5a2732173a6537653635254715371403132a06320321087a3a27352732173a0739143a072607275a1a371537143717031)) = box27686_11_gram938_run0 := by decide +kernel

private def box27686_11_gram938_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram938_run0.bind (run row27686Orientation.signs 17 0x762182732173705132a06175a273a07350737051762132a0a27332a061a5a273a073))).map Grid.toRows)
private def box27686_11_gram938_run32 : Option (Grid 12) := box27686_11_gram938_run32Rows.map Grid.ofRows
private theorem box27686_11_gram938_run32_eq : (box27686_11_gram938_run0.bind (run row27686Orientation.signs 17 0x762182732173705132a06175a273a07350737051762132a0a27332a061a5a273a073)) = box27686_11_gram938_run32 := by decide +kernel

private theorem box27686_11_gram938_run : box27686_11_gram934_right.bind (run row27686Orientation.signs 49 0x762182732173705132a06175a273a07350737051762132a0a27332a061a5a273a07350737051504197315031a62132a061a5a2732173a6537653635254715371403132a06320321087a3a27352732173a0739143a072607275a1a371537143717031) = box27686_11_gram938_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x762182732173705132a06175a273a07350737051762132a0a27332a061a5a273a07350737051504197315031a62132a061a5a2732173a6537653635254715371403132a06320321087a3a27352732173a0739143a072607275a1a371537143717031 box27686_11_gram938_run0_eq (box27686_11_gram938_run32_eq)

private def box27686_11_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram938_run32 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram938_left : Option (Grid 12) := box27686_11_gram938_leftRows.map Grid.ofRows
private theorem box27686_11_gram938_left_eq : splitChild? row27686Orientation.signs box27686_11_gram938_run32 0 0 1 10 (147729214248674) false = box27686_11_gram938_left := by decide +kernel

private def box27686_11_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram938_run32 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram938_right : Option (Grid 12) := box27686_11_gram938_rightRows.map Grid.ofRows
private theorem box27686_11_gram938_right_eq : splitChild? row27686Orientation.signs box27686_11_gram938_run32 0 0 1 10 (147729214248674) true = box27686_11_gram938_right := by decide +kernel

private def box27686_11_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram938_left.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a0738073a38287329671826197318621762132a09840914086b998b661a5a27382732173a0739143a671967186717051403132a0984084a743a7617587a380a3a273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_11_gram939_run0 : Option (Grid 12) := box27686_11_gram939_run0Rows.map Grid.ofRows
private theorem box27686_11_gram939_run0_eq : (box27686_11_gram938_left.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a0738073a38287329671826197318621762132a09840914086b998b661a5a27382732173a0739143a671967186717051403132a0984084a743a7617587a380a3a273a073807387a175a1a471a371)) = box27686_11_gram939_run0 := by decide +kernel

private def box27686_11_gram939_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram939_run0.bind (run row27686Orientation.signs 12 0x409884a798b687a380a3a0738073a3828732967182619731))).map Grid.toRows)
private def box27686_11_gram939_run32 : Option (Grid 12) := box27686_11_gram939_run32Rows.map Grid.ofRows
private theorem box27686_11_gram939_run32_eq : (box27686_11_gram939_run0.bind (run row27686Orientation.signs 12 0x409884a798b687a380a3a0738073a3828732967182619731)) = box27686_11_gram939_run32 := by decide +kernel

private theorem box27686_11_gram939_run : box27686_11_gram938_left.bind (run row27686Orientation.signs 44 0x409884a798b687a380a3a0738073a38287329671826197318621762132a09840914086b998b661a5a27382732173a0739143a671967186717051403132a0984084a743a7617587a380a3a273a073807387a175a1a471a371) = box27686_11_gram939_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x409884a798b687a380a3a0738073a38287329671826197318621762132a09840914086b998b661a5a27382732173a0739143a671967186717051403132a0984084a743a7617587a380a3a273a073807387a175a1a471a371 box27686_11_gram939_run0_eq (box27686_11_gram939_run32_eq)

def box27686_11_gram939 : Tree 12 := .close 44 0x409884a798b687a380a3a0738073a38287329671826197318621762132a09840914086b998b661a5a27382732173a0739143a671967186717051403132a0984084a743a7617587a380a3a273a073807387a175a1a471a371
private theorem box27686_11_gram939_checked : box27686_11_gram939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram938_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram939_run (by decide +kernel)

private def box27686_11_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram938_right.bind (run row27686Orientation.signs 32 0x63a996b898b66375a983a382a3729671867182619731a621762132a0a9409840914086b984a721a798b661a587a390a380a3a27382732173a073a3729671537170519731a6218621762132a0a9409840914084a782a721a7617587a380a3a273a07387a175a180a1a471a371))).map Grid.toRows)
private def box27686_11_gram940_run0 : Option (Grid 12) := box27686_11_gram940_run0Rows.map Grid.ofRows
private theorem box27686_11_gram940_run0_eq : (box27686_11_gram938_right.bind (run row27686Orientation.signs 32 0x63a996b898b66375a983a382a3729671867182619731a621762132a0a9409840914086b984a721a798b661a587a390a380a3a27382732173a073a3729671537170519731a6218621762132a0a9409840914084a782a721a7617587a380a3a273a07387a175a180a1a471a371)) = box27686_11_gram940_run0 := by decide +kernel

private def box27686_11_gram940_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram940_run0.bind (run row27686Orientation.signs 22 0x63a996b898b66375a983a382a3729671867182619731a621762132a0a9409840914086b984a721a798b661a5))).map Grid.toRows)
private def box27686_11_gram940_run32 : Option (Grid 12) := box27686_11_gram940_run32Rows.map Grid.ofRows
private theorem box27686_11_gram940_run32_eq : (box27686_11_gram940_run0.bind (run row27686Orientation.signs 22 0x63a996b898b66375a983a382a3729671867182619731a621762132a0a9409840914086b984a721a798b661a5)) = box27686_11_gram940_run32 := by decide +kernel

private theorem box27686_11_gram940_run : box27686_11_gram938_right.bind (run row27686Orientation.signs 54 0x63a996b898b66375a983a382a3729671867182619731a621762132a0a9409840914086b984a721a798b661a587a390a380a3a27382732173a073a3729671537170519731a6218621762132a0a9409840914084a782a721a7617587a380a3a273a07387a175a180a1a471a371) = box27686_11_gram940_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x63a996b898b66375a983a382a3729671867182619731a621762132a0a9409840914086b984a721a798b661a587a390a380a3a27382732173a073a3729671537170519731a6218621762132a0a9409840914084a782a721a7617587a380a3a273a07387a175a180a1a471a371 box27686_11_gram940_run0_eq (box27686_11_gram940_run32_eq)

def box27686_11_gram940 : Tree 12 := .close 54 0x63a996b898b66375a983a382a3729671867182619731a621762132a0a9409840914086b984a721a798b661a587a390a380a3a27382732173a073a3729671537170519731a6218621762132a0a9409840914084a782a721a7617587a380a3a273a07387a175a180a1a471a371
private theorem box27686_11_gram940_checked : box27686_11_gram940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram938_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram940_run (by decide +kernel)

def box27686_11_gram938 : Tree 12 := .split 49 0x762182732173705132a06175a273a07350737051762132a0a27332a061a5a273a07350737051504197315031a62132a061a5a2732173a6537653635254715371403132a06320321087a3a27352732173a0739143a072607275a1a371537143717031 1 10 (147729214248674) box27686_11_gram939 box27686_11_gram940
private theorem box27686_11_gram938_checked : box27686_11_gram938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram934_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram938_run box27686_11_gram938_left_eq box27686_11_gram938_right_eq box27686_11_gram939_checked box27686_11_gram940_checked

def box27686_11_gram934 : Tree 12 := .split 5 0x6372327043a7a3717031 1 7 (-54488759318378) box27686_11_gram935 box27686_11_gram938
private theorem box27686_11_gram934_checked : box27686_11_gram934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram926_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram934_run box27686_11_gram934_left_eq box27686_11_gram934_right_eq box27686_11_gram935_checked box27686_11_gram938_checked

def box27686_11_gram926 : Tree 12 := .split 4 0x954175a154a1a471 3 7 (49902999851959) box27686_11_gram927 box27686_11_gram934
theorem box27686_11_gram926_checked : box27686_11_gram926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram914_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram926_run box27686_11_gram926_left_eq box27686_11_gram926_right_eq box27686_11_gram927_checked box27686_11_gram934_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
