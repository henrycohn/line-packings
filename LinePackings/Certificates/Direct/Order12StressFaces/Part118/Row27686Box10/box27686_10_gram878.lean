module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram868_right.bind (run row27686Orientation.signs 3 0x87a175a1a471))).map Grid.toRows)
private def box27686_10_gram878_run0 : Option (Grid 12) := box27686_10_gram878_run0Rows.map Grid.ofRows
private theorem box27686_10_gram878_run0_eq : (box27686_10_gram868_right.bind (run row27686Orientation.signs 3 0x87a175a1a471)) = box27686_10_gram878_run0 := by decide +kernel

private theorem box27686_10_gram878_run : box27686_10_gram868_right.bind (run row27686Orientation.signs 3 0x87a175a1a471) = box27686_10_gram878_run0 :=
  box27686_10_gram878_run0_eq

private def box27686_10_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram878_run0 0 0 3 7 (49537980528146) false).map Grid.toRows)
private def box27686_10_gram878_left : Option (Grid 12) := box27686_10_gram878_leftRows.map Grid.ofRows
private theorem box27686_10_gram878_left_eq : splitChild? row27686Orientation.signs box27686_10_gram878_run0 0 0 3 7 (49537980528146) false = box27686_10_gram878_left := by decide +kernel

private def box27686_10_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram878_run0 0 0 3 7 (49537980528146) true).map Grid.toRows)
private def box27686_10_gram878_right : Option (Grid 12) := box27686_10_gram878_rightRows.map Grid.ofRows
private theorem box27686_10_gram878_right_eq : splitChild? row27686Orientation.signs box27686_10_gram878_run0 0 0 3 7 (49537980528146) true = box27686_10_gram878_right := by decide +kernel

private def box27686_10_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram878_left.bind (run row27686Orientation.signs 18 0x5273217321303210217363722130321021732130321043a7217376536372a37153713270))).map Grid.toRows)
private def box27686_10_gram879_run0 : Option (Grid 12) := box27686_10_gram879_run0Rows.map Grid.ofRows
private theorem box27686_10_gram879_run0_eq : (box27686_10_gram878_left.bind (run row27686Orientation.signs 18 0x5273217321303210217363722130321021732130321043a7217376536372a37153713270)) = box27686_10_gram879_run0 := by decide +kernel

private theorem box27686_10_gram879_run : box27686_10_gram878_left.bind (run row27686Orientation.signs 18 0x5273217321303210217363722130321021732130321043a7217376536372a37153713270) = box27686_10_gram879_run0 :=
  box27686_10_gram879_run0_eq

private def box27686_10_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram879_run0 0 0 1 7 (-54015346685616) false).map Grid.toRows)
private def box27686_10_gram879_left : Option (Grid 12) := box27686_10_gram879_leftRows.map Grid.ofRows
private theorem box27686_10_gram879_left_eq : splitChild? row27686Orientation.signs box27686_10_gram879_run0 0 0 1 7 (-54015346685616) false = box27686_10_gram879_left := by decide +kernel

private def box27686_10_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram879_run0 0 0 1 7 (-54015346685616) true).map Grid.toRows)
private def box27686_10_gram879_right : Option (Grid 12) := box27686_10_gram879_rightRows.map Grid.ofRows
private theorem box27686_10_gram879_right_eq : splitChild? row27686Orientation.signs box27686_10_gram879_run0 0 0 1 7 (-54015346685616) true = box27686_10_gram879_right := by decide +kernel

private def box27686_10_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram879_left.bind (run row27686Orientation.signs 32 0x61a5a2732173a621321061a5217332102173974197319031a6219140321061a58493a273217390319840914032102173504190319140321021738073a653765391439043635254717051504150314031321084a743a787a3217375a1a4715471a3715371437170313210))).map Grid.toRows)
private def box27686_10_gram880_run0 : Option (Grid 12) := box27686_10_gram880_run0Rows.map Grid.ofRows
private theorem box27686_10_gram880_run0_eq : (box27686_10_gram879_left.bind (run row27686Orientation.signs 32 0x61a5a2732173a621321061a5217332102173974197319031a6219140321061a58493a273217390319840914032102173504190319140321021738073a653765391439043635254717051504150314031321084a743a787a3217375a1a4715471a3715371437170313210)) = box27686_10_gram880_run0 := by decide +kernel

private def box27686_10_gram880_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram880_run0.bind (run row27686Orientation.signs 21 0x61a5a2732173a621321061a5217332102173974197319031a6219140321061a58493a273217390319840))).map Grid.toRows)
private def box27686_10_gram880_run32 : Option (Grid 12) := box27686_10_gram880_run32Rows.map Grid.ofRows
private theorem box27686_10_gram880_run32_eq : (box27686_10_gram880_run0.bind (run row27686Orientation.signs 21 0x61a5a2732173a621321061a5217332102173974197319031a6219140321061a58493a273217390319840)) = box27686_10_gram880_run32 := by decide +kernel

private theorem box27686_10_gram880_run : box27686_10_gram879_left.bind (run row27686Orientation.signs 53 0x61a5a2732173a621321061a5217332102173974197319031a6219140321061a58493a273217390319840914032102173504190319140321021738073a653765391439043635254717051504150314031321084a743a787a3217375a1a4715471a3715371437170313210) = box27686_10_gram880_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x61a5a2732173a621321061a5217332102173974197319031a6219140321061a58493a273217390319840914032102173504190319140321021738073a653765391439043635254717051504150314031321084a743a787a3217375a1a4715471a3715371437170313210 box27686_10_gram880_run0_eq (box27686_10_gram880_run32_eq)

private def box27686_10_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram880_run32 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram880_left : Option (Grid 12) := box27686_10_gram880_leftRows.map Grid.ofRows
private theorem box27686_10_gram880_left_eq : splitChild? row27686Orientation.signs box27686_10_gram880_run32 0 0 1 10 (147433459880093) false = box27686_10_gram880_left := by decide +kernel

private def box27686_10_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram880_run32 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram880_right : Option (Grid 12) := box27686_10_gram880_rightRows.map Grid.ofRows
private theorem box27686_10_gram880_right_eq : splitChild? row27686Orientation.signs box27686_10_gram880_run32 0 0 1 10 (147433459880093) true = box27686_10_gram880_right := by decide +kernel

private def box27686_10_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram880_left.bind (run row27686Orientation.signs 32 0xa283a2738273a382826132a086b998b661a587a3a27382738173217396718671a051a34150414031a621762132a0984084a743a761a587a380a3a2732173807387a154a1a471a371a051a341a6213210))).map Grid.toRows)
private def box27686_10_gram881_run0 : Option (Grid 12) := box27686_10_gram881_run0Rows.map Grid.ofRows
private theorem box27686_10_gram881_run0_eq : (box27686_10_gram880_left.bind (run row27686Orientation.signs 32 0xa283a2738273a382826132a086b998b661a587a3a27382738173217396718671a051a34150414031a621762132a0984084a743a761a587a380a3a2732173807387a154a1a471a371a051a341a6213210)) = box27686_10_gram881_run0 := by decide +kernel

private def box27686_10_gram881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram881_run0.bind (run row27686Orientation.signs 8 0xa283a2738273a382826132a086b998b6))).map Grid.toRows)
private def box27686_10_gram881_run32 : Option (Grid 12) := box27686_10_gram881_run32Rows.map Grid.ofRows
private theorem box27686_10_gram881_run32_eq : (box27686_10_gram881_run0.bind (run row27686Orientation.signs 8 0xa283a2738273a382826132a086b998b6)) = box27686_10_gram881_run32 := by decide +kernel

private theorem box27686_10_gram881_run : box27686_10_gram880_left.bind (run row27686Orientation.signs 40 0xa283a2738273a382826132a086b998b661a587a3a27382738173217396718671a051a34150414031a621762132a0984084a743a761a587a380a3a2732173807387a154a1a471a371a051a341a6213210) = box27686_10_gram881_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa283a2738273a382826132a086b998b661a587a3a27382738173217396718671a051a34150414031a621762132a0984084a743a761a587a380a3a2732173807387a154a1a471a371a051a341a6213210 box27686_10_gram881_run0_eq (box27686_10_gram881_run32_eq)

def box27686_10_gram881 : Tree 12 := .close 40 0xa283a2738273a382826132a086b998b661a587a3a27382738173217396718671a051a34150414031a621762132a0984084a743a761a587a380a3a2732173807387a154a1a471a371a051a341a6213210
private theorem box27686_10_gram881_checked : box27686_10_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram880_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram881_run (by decide +kernel)

private def box27686_10_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram880_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967197419731862176219840914086b998b690a38273217380739143967140318621762132a0a940984084a743a761a5a67587a3a2738273807387a175a182a1a471a051a341a621))).map Grid.toRows)
private def box27686_10_gram882_run0 : Option (Grid 12) := box27686_10_gram882_run0Rows.map Grid.ofRows
private theorem box27686_10_gram882_run0_eq : (box27686_10_gram880_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967197419731862176219840914086b998b690a38273217380739143967140318621762132a0a940984084a743a761a5a67587a3a2738273807387a175a182a1a471a051a341a621)) = box27686_10_gram882_run0 := by decide +kernel

private def box27686_10_gram882_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram882_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b663759671974197318621))).map Grid.toRows)
private def box27686_10_gram882_run32 : Option (Grid 12) := box27686_10_gram882_run32Rows.map Grid.ofRows
private theorem box27686_10_gram882_run32_eq : (box27686_10_gram882_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b663759671974197318621)) = box27686_10_gram882_run32 := by decide +kernel

private theorem box27686_10_gram882_run : box27686_10_gram880_right.bind (run row27686Orientation.signs 41 0x63b996b8b39898b66375967197419731862176219840914086b998b690a38273217380739143967140318621762132a0a940984084a743a761a5a67587a3a2738273807387a175a182a1a471a051a341a621) = box27686_10_gram882_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b66375967197419731862176219840914086b998b690a38273217380739143967140318621762132a0a940984084a743a761a5a67587a3a2738273807387a175a182a1a471a051a341a621 box27686_10_gram882_run0_eq (box27686_10_gram882_run32_eq)

def box27686_10_gram882 : Tree 12 := .close 41 0x63b996b8b39898b66375967197419731862176219840914086b998b690a38273217380739143967140318621762132a0a940984084a743a761a5a67587a3a2738273807387a175a182a1a471a051a341a621
private theorem box27686_10_gram882_checked : box27686_10_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram880_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram882_run (by decide +kernel)

def box27686_10_gram880 : Tree 12 := .split 53 0x61a5a2732173a621321061a5217332102173974197319031a6219140321061a58493a273217390319840914032102173504190319140321021738073a653765391439043635254717051504150314031321084a743a787a3217375a1a4715471a3715371437170313210 1 10 (147433459880093) box27686_10_gram881 box27686_10_gram882
private theorem box27686_10_gram880_checked : box27686_10_gram880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram879_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram880_run box27686_10_gram880_left_eq box27686_10_gram880_right_eq box27686_10_gram881_checked box27686_10_gram882_checked

private def box27686_10_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram879_right.bind (run row27686Orientation.signs 32 0x7051504150317621a940213032106175a273827321735471537176212130321061a54031a6212130321061a5a97487a375a3a2732173a073a65376539143a072635287a1a37153714371973170313210))).map Grid.toRows)
private def box27686_10_gram883_run0 : Option (Grid 12) := box27686_10_gram883_run0Rows.map Grid.ofRows
private theorem box27686_10_gram883_run0_eq : (box27686_10_gram879_right.bind (run row27686Orientation.signs 32 0x7051504150317621a940213032106175a273827321735471537176212130321061a54031a6212130321061a5a97487a375a3a2732173a073a65376539143a072635287a1a37153714371973170313210)) = box27686_10_gram883_run0 := by decide +kernel

private def box27686_10_gram883_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram883_run0.bind (run row27686Orientation.signs 8 0x7051504150317621a940213032106175))).map Grid.toRows)
private def box27686_10_gram883_run32 : Option (Grid 12) := box27686_10_gram883_run32Rows.map Grid.ofRows
private theorem box27686_10_gram883_run32_eq : (box27686_10_gram883_run0.bind (run row27686Orientation.signs 8 0x7051504150317621a940213032106175)) = box27686_10_gram883_run32 := by decide +kernel

private theorem box27686_10_gram883_run : box27686_10_gram879_right.bind (run row27686Orientation.signs 40 0x7051504150317621a940213032106175a273827321735471537176212130321061a54031a6212130321061a5a97487a375a3a2732173a073a65376539143a072635287a1a37153714371973170313210) = box27686_10_gram883_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x7051504150317621a940213032106175a273827321735471537176212130321061a54031a6212130321061a5a97487a375a3a2732173a073a65376539143a072635287a1a37153714371973170313210 box27686_10_gram883_run0_eq (box27686_10_gram883_run32_eq)

private def box27686_10_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram883_run32 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram883_left : Option (Grid 12) := box27686_10_gram883_leftRows.map Grid.ofRows
private theorem box27686_10_gram883_left_eq : splitChild? row27686Orientation.signs box27686_10_gram883_run32 0 0 1 10 (147433459880093) false = box27686_10_gram883_left := by decide +kernel

private def box27686_10_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram883_run32 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram883_right : Option (Grid 12) := box27686_10_gram883_rightRows.map Grid.ofRows
private theorem box27686_10_gram883_right_eq : splitChild? row27686Orientation.signs box27686_10_gram883_run32 0 0 1 10 (147433459880093) true = box27686_10_gram883_right := by decide +kernel

private def box27686_10_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram883_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b690a3a38260529671647182619741973150318621a9409840914086b998b661a590a382735273a07380739143967153718261705197314031a6218621a9409840914084a743a761a587a3a273a0738073507387a175a1a471a3718261a6218621))).map Grid.toRows)
private def box27686_10_gram884_run0 : Option (Grid 12) := box27686_10_gram884_run0Rows.map Grid.ofRows
private theorem box27686_10_gram884_run0_eq : (box27686_10_gram883_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b690a3a38260529671647182619741973150318621a9409840914086b998b661a590a382735273a07380739143967153718261705197314031a6218621a9409840914084a743a761a587a3a273a0738073507387a175a1a471a3718261a6218621)) = box27686_10_gram884_run0 := by decide +kernel

private def box27686_10_gram884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram884_run0.bind (run row27686Orientation.signs 22 0x6431649063b996b8b39898b690a3a38260529671647182619741973150318621a9409840914086b998b661a5))).map Grid.toRows)
private def box27686_10_gram884_run32 : Option (Grid 12) := box27686_10_gram884_run32Rows.map Grid.ofRows
private theorem box27686_10_gram884_run32_eq : (box27686_10_gram884_run0.bind (run row27686Orientation.signs 22 0x6431649063b996b8b39898b690a3a38260529671647182619741973150318621a9409840914086b998b661a5)) = box27686_10_gram884_run32 := by decide +kernel

private theorem box27686_10_gram884_run : box27686_10_gram883_left.bind (run row27686Orientation.signs 54 0x6431649063b996b8b39898b690a3a38260529671647182619741973150318621a9409840914086b998b661a590a382735273a07380739143967153718261705197314031a6218621a9409840914084a743a761a587a3a273a0738073507387a175a1a471a3718261a6218621) = box27686_10_gram884_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x6431649063b996b8b39898b690a3a38260529671647182619741973150318621a9409840914086b998b661a590a382735273a07380739143967153718261705197314031a6218621a9409840914084a743a761a587a3a273a0738073507387a175a1a471a3718261a6218621 box27686_10_gram884_run0_eq (box27686_10_gram884_run32_eq)

def box27686_10_gram884 : Tree 12 := .close 54 0x6431649063b996b8b39898b690a3a38260529671647182619741973150318621a9409840914086b998b661a590a382735273a07380739143967153718261705197314031a6218621a9409840914084a743a761a587a3a273a0738073507387a175a1a471a3718261a6218621
private theorem box27686_10_gram884_checked : box27686_10_gram884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram883_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram884_run (by decide +kernel)

private def box27686_10_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram883_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a3a382967182618621762132a086b998b661a5a2738273217396719731a621862132a09840914084a7617587a390a380a3a27387a175a182a180a1a471a371a051))).map Grid.toRows)
private def box27686_10_gram885_run0 : Option (Grid 12) := box27686_10_gram885_run0Rows.map Grid.ofRows
private theorem box27686_10_gram885_run0_eq : (box27686_10_gram883_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a3a382967182618621762132a086b998b661a5a2738273217396719731a621862132a09840914084a7617587a390a380a3a27387a175a182a180a1a471a371a051)) = box27686_10_gram885_run0 := by decide +kernel

private def box27686_10_gram885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram885_run0.bind (run row27686Orientation.signs 5 0x63b8b39898b6637575a3))).map Grid.toRows)
private def box27686_10_gram885_run32 : Option (Grid 12) := box27686_10_gram885_run32Rows.map Grid.ofRows
private theorem box27686_10_gram885_run32_eq : (box27686_10_gram885_run0.bind (run row27686Orientation.signs 5 0x63b8b39898b6637575a3)) = box27686_10_gram885_run32 := by decide +kernel

private theorem box27686_10_gram885_run : box27686_10_gram883_right.bind (run row27686Orientation.signs 37 0x63b8b39898b6637575a3a382967182618621762132a086b998b661a5a2738273217396719731a621862132a09840914084a7617587a390a380a3a27387a175a182a180a1a471a371a051) = box27686_10_gram885_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b8b39898b6637575a3a382967182618621762132a086b998b661a5a2738273217396719731a621862132a09840914084a7617587a390a380a3a27387a175a182a180a1a471a371a051 box27686_10_gram885_run0_eq (box27686_10_gram885_run32_eq)

def box27686_10_gram885 : Tree 12 := .close 37 0x63b8b39898b6637575a3a382967182618621762132a086b998b661a5a2738273217396719731a621862132a09840914084a7617587a390a380a3a27387a175a182a180a1a471a371a051
private theorem box27686_10_gram885_checked : box27686_10_gram885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram883_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram885_run (by decide +kernel)

def box27686_10_gram883 : Tree 12 := .split 40 0x7051504150317621a940213032106175a273827321735471537176212130321061a54031a6212130321061a5a97487a375a3a2732173a073a65376539143a072635287a1a37153714371973170313210 1 10 (147433459880093) box27686_10_gram884 box27686_10_gram885
private theorem box27686_10_gram883_checked : box27686_10_gram883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram879_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram883_run box27686_10_gram883_left_eq box27686_10_gram883_right_eq box27686_10_gram884_checked box27686_10_gram885_checked

def box27686_10_gram879 : Tree 12 := .split 18 0x5273217321303210217363722130321021732130321043a7217376536372a37153713270 1 7 (-54015346685616) box27686_10_gram880 box27686_10_gram883
private theorem box27686_10_gram879_checked : box27686_10_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram878_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram879_run box27686_10_gram879_left_eq box27686_10_gram879_right_eq box27686_10_gram880_checked box27686_10_gram883_checked

private def box27686_10_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram878_right.bind (run row27686Orientation.signs 4 0x327043a7a3717031))).map Grid.toRows)
private def box27686_10_gram886_run0 : Option (Grid 12) := box27686_10_gram886_run0Rows.map Grid.ofRows
private theorem box27686_10_gram886_run0_eq : (box27686_10_gram878_right.bind (run row27686Orientation.signs 4 0x327043a7a3717031)) = box27686_10_gram886_run0 := by decide +kernel

private theorem box27686_10_gram886_run : box27686_10_gram878_right.bind (run row27686Orientation.signs 4 0x327043a7a3717031) = box27686_10_gram886_run0 :=
  box27686_10_gram886_run0_eq

private def box27686_10_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram886_run0 0 0 1 7 (-54015346685616) false).map Grid.toRows)
private def box27686_10_gram886_left : Option (Grid 12) := box27686_10_gram886_leftRows.map Grid.ofRows
private theorem box27686_10_gram886_left_eq : splitChild? row27686Orientation.signs box27686_10_gram886_run0 0 0 1 7 (-54015346685616) false = box27686_10_gram886_left := by decide +kernel

private def box27686_10_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram886_run0 0 0 1 7 (-54015346685616) true).map Grid.toRows)
private def box27686_10_gram886_right : Option (Grid 12) := box27686_10_gram886_rightRows.map Grid.ofRows
private theorem box27686_10_gram886_right_eq : splitChild? row27686Orientation.signs box27686_10_gram886_run0 0 0 1 7 (-54015346685616) true = box27686_10_gram886_right := by decide +kernel

private def box27686_10_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram886_left.bind (run row27686Orientation.signs 32 0x61a5a621762161a5a62161a5849376a2a62161a59031a62198409740914061a597319031a62161a5a621914061a5a6536352a273527321738073914390436372537150414031327084a743a787a3a07275a1a4715471a37143717031))).map Grid.toRows)
private def box27686_10_gram887_run0 : Option (Grid 12) := box27686_10_gram887_run0Rows.map Grid.ofRows
private theorem box27686_10_gram887_run0_eq : (box27686_10_gram886_left.bind (run row27686Orientation.signs 32 0x61a5a621762161a5a62161a5849376a2a62161a59031a62198409740914061a597319031a62161a5a621914061a5a6536352a273527321738073914390436372537150414031327084a743a787a3a07275a1a4715471a37143717031)) = box27686_10_gram887_run0 := by decide +kernel

private def box27686_10_gram887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram887_run0.bind (run row27686Orientation.signs 14 0x61a5a621762161a5a62161a5849376a2a62161a59031a62198409740))).map Grid.toRows)
private def box27686_10_gram887_run32 : Option (Grid 12) := box27686_10_gram887_run32Rows.map Grid.ofRows
private theorem box27686_10_gram887_run32_eq : (box27686_10_gram887_run0.bind (run row27686Orientation.signs 14 0x61a5a621762161a5a62161a5849376a2a62161a59031a62198409740)) = box27686_10_gram887_run32 := by decide +kernel

private theorem box27686_10_gram887_run : box27686_10_gram886_left.bind (run row27686Orientation.signs 46 0x61a5a621762161a5a62161a5849376a2a62161a59031a62198409740914061a597319031a62161a5a621914061a5a6536352a273527321738073914390436372537150414031327084a743a787a3a07275a1a4715471a37143717031) = box27686_10_gram887_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x61a5a621762161a5a62161a5849376a2a62161a59031a62198409740914061a597319031a62161a5a621914061a5a6536352a273527321738073914390436372537150414031327084a743a787a3a07275a1a4715471a37143717031 box27686_10_gram887_run0_eq (box27686_10_gram887_run32_eq)

private def box27686_10_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram887_run32 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram887_left : Option (Grid 12) := box27686_10_gram887_leftRows.map Grid.ofRows
private theorem box27686_10_gram887_left_eq : splitChild? row27686Orientation.signs box27686_10_gram887_run32 0 0 1 10 (147433459880093) false = box27686_10_gram887_left := by decide +kernel

private def box27686_10_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram887_run32 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram887_right : Option (Grid 12) := box27686_10_gram887_rightRows.map Grid.ofRows
private theorem box27686_10_gram887_right_eq : splitChild? row27686Orientation.signs box27686_10_gram887_run32 0 0 1 10 (147433459880093) true = box27686_10_gram887_right := by decide +kernel

private def box27686_10_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram887_left.bind (run row27686Orientation.signs 31 0x81628132826132a086b996b898b661a5a273827396718671a051a34150414031a621984084a743a761a587a380a3a273807387a154a1a471a371a051a621))).map Grid.toRows)
private def box27686_10_gram888_run0 : Option (Grid 12) := box27686_10_gram888_run0Rows.map Grid.ofRows
private theorem box27686_10_gram888_run0_eq : (box27686_10_gram887_left.bind (run row27686Orientation.signs 31 0x81628132826132a086b996b898b661a5a273827396718671a051a34150414031a621984084a743a761a587a380a3a273807387a154a1a471a371a051a621)) = box27686_10_gram888_run0 := by decide +kernel

private theorem box27686_10_gram888_run : box27686_10_gram887_left.bind (run row27686Orientation.signs 31 0x81628132826132a086b996b898b661a5a273827396718671a051a34150414031a621984084a743a761a587a380a3a273807387a154a1a471a371a051a621) = box27686_10_gram888_run0 :=
  box27686_10_gram888_run0_eq

def box27686_10_gram888 : Tree 12 := .close 31 0x81628132826132a086b996b898b661a5a273827396718671a051a34150414031a621984084a743a761a587a380a3a273807387a154a1a471a371a051a621
private theorem box27686_10_gram888_checked : box27686_10_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram887_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram888_run (by decide +kernel)

private def box27686_10_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram887_right.bind (run row27686Orientation.signs 32 0x976197317631914063b996b8b39898b661a59671a651a621862176219840974086b961a590a3a273827321738073914396714031a621762132a0a940984084a743a7617587a3a273807387a175a182a1a471a371a651a051))).map Grid.toRows)
private def box27686_10_gram889_run0 : Option (Grid 12) := box27686_10_gram889_run0Rows.map Grid.ofRows
private theorem box27686_10_gram889_run0_eq : (box27686_10_gram887_right.bind (run row27686Orientation.signs 32 0x976197317631914063b996b8b39898b661a59671a651a621862176219840974086b961a590a3a273827321738073914396714031a621762132a0a940984084a743a7617587a3a273807387a175a182a1a471a371a651a051)) = box27686_10_gram889_run0 := by decide +kernel

private def box27686_10_gram889_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram889_run0.bind (run row27686Orientation.signs 12 0x976197317631914063b996b8b39898b661a59671a651a621))).map Grid.toRows)
private def box27686_10_gram889_run32 : Option (Grid 12) := box27686_10_gram889_run32Rows.map Grid.ofRows
private theorem box27686_10_gram889_run32_eq : (box27686_10_gram889_run0.bind (run row27686Orientation.signs 12 0x976197317631914063b996b8b39898b661a59671a651a621)) = box27686_10_gram889_run32 := by decide +kernel

private theorem box27686_10_gram889_run : box27686_10_gram887_right.bind (run row27686Orientation.signs 44 0x976197317631914063b996b8b39898b661a59671a651a621862176219840974086b961a590a3a273827321738073914396714031a621762132a0a940984084a743a7617587a3a273807387a175a182a1a471a371a651a051) = box27686_10_gram889_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x976197317631914063b996b8b39898b661a59671a651a621862176219840974086b961a590a3a273827321738073914396714031a621762132a0a940984084a743a7617587a3a273807387a175a182a1a471a371a651a051 box27686_10_gram889_run0_eq (box27686_10_gram889_run32_eq)

def box27686_10_gram889 : Tree 12 := .close 44 0x976197317631914063b996b8b39898b661a59671a651a621862176219840974086b961a590a3a273827321738073914396714031a621762132a0a940984084a743a7617587a3a273807387a175a182a1a471a371a651a051
private theorem box27686_10_gram889_checked : box27686_10_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram887_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram889_run (by decide +kernel)

def box27686_10_gram887 : Tree 12 := .split 46 0x61a5a621762161a5a62161a5849376a2a62161a59031a62198409740914061a597319031a62161a5a621914061a5a6536352a273527321738073914390436372537150414031327084a743a787a3a07275a1a4715471a37143717031 1 10 (147433459880093) box27686_10_gram888 box27686_10_gram889
private theorem box27686_10_gram887_checked : box27686_10_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram886_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram887_run box27686_10_gram887_left_eq box27686_10_gram887_right_eq box27686_10_gram888_checked box27686_10_gram889_checked

private def box27686_10_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram886_right.bind (run row27686Orientation.signs 32 0x762161752173762132a061a5a2738273a07380737051504197315031a62132a061a5a2732173a653765363525471403132a06320321087a3a27352732173a0739143a072607275a1a371537143717031))).map Grid.toRows)
private def box27686_10_gram890_run0 : Option (Grid 12) := box27686_10_gram890_run0Rows.map Grid.ofRows
private theorem box27686_10_gram890_run0_eq : (box27686_10_gram886_right.bind (run row27686Orientation.signs 32 0x762161752173762132a061a5a2738273a07380737051504197315031a62132a061a5a2732173a653765363525471403132a06320321087a3a27352732173a0739143a072607275a1a371537143717031)) = box27686_10_gram890_run0 := by decide +kernel

private def box27686_10_gram890_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram890_run0.bind (run row27686Orientation.signs 8 0x762161752173762132a061a5a2738273))).map Grid.toRows)
private def box27686_10_gram890_run32 : Option (Grid 12) := box27686_10_gram890_run32Rows.map Grid.ofRows
private theorem box27686_10_gram890_run32_eq : (box27686_10_gram890_run0.bind (run row27686Orientation.signs 8 0x762161752173762132a061a5a2738273)) = box27686_10_gram890_run32 := by decide +kernel

private theorem box27686_10_gram890_run : box27686_10_gram886_right.bind (run row27686Orientation.signs 40 0x762161752173762132a061a5a2738273a07380737051504197315031a62132a061a5a2732173a653765363525471403132a06320321087a3a27352732173a0739143a072607275a1a371537143717031) = box27686_10_gram890_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x762161752173762132a061a5a2738273a07380737051504197315031a62132a061a5a2732173a653765363525471403132a06320321087a3a27352732173a0739143a072607275a1a371537143717031 box27686_10_gram890_run0_eq (box27686_10_gram890_run32_eq)

private def box27686_10_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram890_run32 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram890_left : Option (Grid 12) := box27686_10_gram890_leftRows.map Grid.ofRows
private theorem box27686_10_gram890_left_eq : splitChild? row27686Orientation.signs box27686_10_gram890_run32 0 0 1 10 (147433459880093) false = box27686_10_gram890_left := by decide +kernel

private def box27686_10_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram890_run32 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram890_right : Option (Grid 12) := box27686_10_gram890_rightRows.map Grid.ofRows
private theorem box27686_10_gram890_right_eq : splitChild? row27686Orientation.signs box27686_10_gram890_run32 0 0 1 10 (147433459880093) true = box27686_10_gram890_right := by decide +kernel

private def box27686_10_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram890_left.bind (run row27686Orientation.signs 18 0x8162826186b996b898b6827396718671984084a7617587a380a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_10_gram891_run0 : Option (Grid 12) := box27686_10_gram891_run0Rows.map Grid.ofRows
private theorem box27686_10_gram891_run0_eq : (box27686_10_gram890_left.bind (run row27686Orientation.signs 18 0x8162826186b996b898b6827396718671984084a7617587a380a3a07387a175a1a471a371)) = box27686_10_gram891_run0 := by decide +kernel

private theorem box27686_10_gram891_run : box27686_10_gram890_left.bind (run row27686Orientation.signs 18 0x8162826186b996b898b6827396718671984084a7617587a380a3a07387a175a1a471a371) = box27686_10_gram891_run0 :=
  box27686_10_gram891_run0_eq

def box27686_10_gram891 : Tree 12 := .close 18 0x8162826186b996b898b6827396718671984084a7617587a380a3a07387a175a1a471a371
private theorem box27686_10_gram891_checked : box27686_10_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram890_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram891_run (by decide +kernel)

private def box27686_10_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram890_right.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a382a3728732967186718261a0515031762182a032a0a940984086b984a721a798b661a587a380a3a2732173a073a3729671537170519731a6218621762132a09840914084a782a721a7617587a3a273a07387a175a180a1a471a371))).map Grid.toRows)
private def box27686_10_gram892_run0 : Option (Grid 12) := box27686_10_gram892_run0Rows.map Grid.ofRows
private theorem box27686_10_gram892_run0_eq : (box27686_10_gram890_right.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a382a3728732967186718261a0515031762182a032a0a940984086b984a721a798b661a587a380a3a2732173a073a3729671537170519731a6218621762132a09840914084a782a721a7617587a3a273a07387a175a180a1a471a371)) = box27686_10_gram892_run0 := by decide +kernel

private def box27686_10_gram892_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram892_run0.bind (run row27686Orientation.signs 20 0x409884a798b687a390a380a3a382a3728732967186718261a0515031762182a032a0a940984086b9))).map Grid.toRows)
private def box27686_10_gram892_run32 : Option (Grid 12) := box27686_10_gram892_run32Rows.map Grid.ofRows
private theorem box27686_10_gram892_run32_eq : (box27686_10_gram892_run0.bind (run row27686Orientation.signs 20 0x409884a798b687a390a380a3a382a3728732967186718261a0515031762182a032a0a940984086b9)) = box27686_10_gram892_run32 := by decide +kernel

private theorem box27686_10_gram892_run : box27686_10_gram890_right.bind (run row27686Orientation.signs 52 0x409884a798b687a390a380a3a382a3728732967186718261a0515031762182a032a0a940984086b984a721a798b661a587a380a3a2732173a073a3729671537170519731a6218621762132a09840914084a782a721a7617587a3a273a07387a175a180a1a471a371) = box27686_10_gram892_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x409884a798b687a390a380a3a382a3728732967186718261a0515031762182a032a0a940984086b984a721a798b661a587a380a3a2732173a073a3729671537170519731a6218621762132a09840914084a782a721a7617587a3a273a07387a175a180a1a471a371 box27686_10_gram892_run0_eq (box27686_10_gram892_run32_eq)

def box27686_10_gram892 : Tree 12 := .close 52 0x409884a798b687a390a380a3a382a3728732967186718261a0515031762182a032a0a940984086b984a721a798b661a587a380a3a2732173a073a3729671537170519731a6218621762132a09840914084a782a721a7617587a3a273a07387a175a180a1a471a371
private theorem box27686_10_gram892_checked : box27686_10_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram890_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram892_run (by decide +kernel)

def box27686_10_gram890 : Tree 12 := .split 40 0x762161752173762132a061a5a2738273a07380737051504197315031a62132a061a5a2732173a653765363525471403132a06320321087a3a27352732173a0739143a072607275a1a371537143717031 1 10 (147433459880093) box27686_10_gram891 box27686_10_gram892
private theorem box27686_10_gram890_checked : box27686_10_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram886_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram890_run box27686_10_gram890_left_eq box27686_10_gram890_right_eq box27686_10_gram891_checked box27686_10_gram892_checked

def box27686_10_gram886 : Tree 12 := .split 4 0x327043a7a3717031 1 7 (-54015346685616) box27686_10_gram887 box27686_10_gram890
private theorem box27686_10_gram886_checked : box27686_10_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram878_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram886_run box27686_10_gram886_left_eq box27686_10_gram886_right_eq box27686_10_gram887_checked box27686_10_gram890_checked

def box27686_10_gram878 : Tree 12 := .split 3 0x87a175a1a471 3 7 (49537980528146) box27686_10_gram879 box27686_10_gram886
theorem box27686_10_gram878_checked : box27686_10_gram878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram868_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram878_run box27686_10_gram878_left_eq box27686_10_gram878_right_eq box27686_10_gram879_checked box27686_10_gram886_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
