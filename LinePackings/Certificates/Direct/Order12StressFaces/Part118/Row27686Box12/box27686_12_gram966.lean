module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram954_right.bind (run row27686Orientation.signs 5 0x954187a175a154a1a471))).map Grid.toRows)
private def box27686_12_gram966_run0 : Option (Grid 12) := box27686_12_gram966_run0Rows.map Grid.ofRows
private theorem box27686_12_gram966_run0_eq : (box27686_12_gram954_right.bind (run row27686Orientation.signs 5 0x954187a175a154a1a471)) = box27686_12_gram966_run0 := by decide +kernel

private theorem box27686_12_gram966_run : box27686_12_gram954_right.bind (run row27686Orientation.signs 5 0x954187a175a154a1a471) = box27686_12_gram966_run0 :=
  box27686_12_gram966_run0_eq

private def box27686_12_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram966_run0 0 0 3 7 (50268882868830) false).map Grid.toRows)
private def box27686_12_gram966_left : Option (Grid 12) := box27686_12_gram966_leftRows.map Grid.ofRows
private theorem box27686_12_gram966_left_eq : splitChild? row27686Orientation.signs box27686_12_gram966_run0 0 0 3 7 (50268882868830) false = box27686_12_gram966_left := by decide +kernel

private def box27686_12_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram966_run0 0 0 3 7 (50268882868830) true).map Grid.toRows)
private def box27686_12_gram966_right : Option (Grid 12) := box27686_12_gram966_rightRows.map Grid.ofRows
private theorem box27686_12_gram966_right_eq : splitChild? row27686Orientation.signs box27686_12_gram966_run0 0 0 3 7 (50268882868830) true = box27686_12_gram966_right := by decide +kernel

private def box27686_12_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram966_left.bind (run row27686Orientation.signs 8 0x2173213032102173213043a7a3713270))).map Grid.toRows)
private def box27686_12_gram967_run0 : Option (Grid 12) := box27686_12_gram967_run0Rows.map Grid.ofRows
private theorem box27686_12_gram967_run0_eq : (box27686_12_gram966_left.bind (run row27686Orientation.signs 8 0x2173213032102173213043a7a3713270)) = box27686_12_gram967_run0 := by decide +kernel

private theorem box27686_12_gram967_run : box27686_12_gram966_left.bind (run row27686Orientation.signs 8 0x2173213032102173213043a7a3713270) = box27686_12_gram967_run0 :=
  box27686_12_gram967_run0_eq

private def box27686_12_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram967_run0 0 0 1 7 (-54962565919903) false).map Grid.toRows)
private def box27686_12_gram967_left : Option (Grid 12) := box27686_12_gram967_leftRows.map Grid.ofRows
private theorem box27686_12_gram967_left_eq : splitChild? row27686Orientation.signs box27686_12_gram967_run0 0 0 1 7 (-54962565919903) false = box27686_12_gram967_left := by decide +kernel

private def box27686_12_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram967_run0 0 0 1 7 (-54962565919903) true).map Grid.toRows)
private def box27686_12_gram967_right : Option (Grid 12) := box27686_12_gram967_rightRows.map Grid.ofRows
private theorem box27686_12_gram967_right_eq : splitChild? row27686Orientation.signs box27686_12_gram967_run0 0 0 1 7 (-54962565919903) true = box27686_12_gram967_right := by decide +kernel

private def box27686_12_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram967_left.bind (run row27686Orientation.signs 32 0x762161a5849376a29741a621a940984061a59031a621914061a5a0515041a62161a5a27321738073a653914363525471537150314031327084a743a787a352736372a07275a1a471a3715371437170313210))).map Grid.toRows)
private def box27686_12_gram968_run0 : Option (Grid 12) := box27686_12_gram968_run0Rows.map Grid.ofRows
private theorem box27686_12_gram968_run0_eq : (box27686_12_gram967_left.bind (run row27686Orientation.signs 32 0x762161a5849376a29741a621a940984061a59031a621914061a5a0515041a62161a5a27321738073a653914363525471537150314031327084a743a787a352736372a07275a1a471a3715371437170313210)) = box27686_12_gram968_run0 := by decide +kernel

private def box27686_12_gram968_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram968_run0.bind (run row27686Orientation.signs 9 0x762161a5849376a29741a621a940984061a5))).map Grid.toRows)
private def box27686_12_gram968_run32 : Option (Grid 12) := box27686_12_gram968_run32Rows.map Grid.ofRows
private theorem box27686_12_gram968_run32_eq : (box27686_12_gram968_run0.bind (run row27686Orientation.signs 9 0x762161a5849376a29741a621a940984061a5)) = box27686_12_gram968_run32 := by decide +kernel

private theorem box27686_12_gram968_run : box27686_12_gram967_left.bind (run row27686Orientation.signs 41 0x762161a5849376a29741a621a940984061a59031a621914061a5a0515041a62161a5a27321738073a653914363525471537150314031327084a743a787a352736372a07275a1a471a3715371437170313210) = box27686_12_gram968_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x762161a5849376a29741a621a940984061a59031a621914061a5a0515041a62161a5a27321738073a653914363525471537150314031327084a743a787a352736372a07275a1a471a3715371437170313210 box27686_12_gram968_run0_eq (box27686_12_gram968_run32_eq)

private def box27686_12_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram968_run32 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram968_left : Option (Grid 12) := box27686_12_gram968_leftRows.map Grid.ofRows
private theorem box27686_12_gram968_left_eq : splitChild? row27686Orientation.signs box27686_12_gram968_run32 0 0 1 10 (148025120143701) false = box27686_12_gram968_left := by decide +kernel

private def box27686_12_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram968_run32 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram968_right : Option (Grid 12) := box27686_12_gram968_rightRows.map Grid.ofRows
private theorem box27686_12_gram968_right_eq : splitChild? row27686Orientation.signs box27686_12_gram968_run32 0 0 1 10 (148025120143701) true = box27686_12_gram968_right := by decide +kernel

private def box27686_12_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram968_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a58273967197419731a6218621762132a09840914086b984a761a587a390a38493a27382732173807391439671a3414031a62132a0a940984084a743a761a587a380a3a27387a182a1a471a371a051a341a621))).map Grid.toRows)
private def box27686_12_gram969_run0 : Option (Grid 12) := box27686_12_gram969_run0Rows.map Grid.ofRows
private theorem box27686_12_gram969_run0_eq : (box27686_12_gram968_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a58273967197419731a6218621762132a09840914086b984a761a587a390a38493a27382732173807391439671a3414031a62132a0a940984084a743a761a587a380a3a27387a182a1a471a371a051a341a621)) = box27686_12_gram969_run0 := by decide +kernel

private def box27686_12_gram969_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram969_run0.bind (run row27686Orientation.signs 15 0x8162826186b996b898b661a58273967197419731a6218621762132a09840))).map Grid.toRows)
private def box27686_12_gram969_run32 : Option (Grid 12) := box27686_12_gram969_run32Rows.map Grid.ofRows
private theorem box27686_12_gram969_run32_eq : (box27686_12_gram969_run0.bind (run row27686Orientation.signs 15 0x8162826186b996b898b661a58273967197419731a6218621762132a09840)) = box27686_12_gram969_run32 := by decide +kernel

private theorem box27686_12_gram969_run : box27686_12_gram968_left.bind (run row27686Orientation.signs 47 0x8162826186b996b898b661a58273967197419731a6218621762132a09840914086b984a761a587a390a38493a27382732173807391439671a3414031a62132a0a940984084a743a761a587a380a3a27387a182a1a471a371a051a341a621) = box27686_12_gram969_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x8162826186b996b898b661a58273967197419731a6218621762132a09840914086b984a761a587a390a38493a27382732173807391439671a3414031a62132a0a940984084a743a761a587a380a3a27387a182a1a471a371a051a341a621 box27686_12_gram969_run0_eq (box27686_12_gram969_run32_eq)

def box27686_12_gram969 : Tree 12 := .close 47 0x8162826186b996b898b661a58273967197419731a6218621762132a09840914086b984a761a587a390a38493a27382732173807391439671a3414031a62132a0a940984084a743a761a587a380a3a27387a182a1a471a371a051a341a621
private theorem box27686_12_gram969_checked : box27686_12_gram969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram968_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram969_run (by decide +kernel)

private def box27686_12_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram968_right.bind (run row27686Orientation.signs 32 0x976176317621914063b996b8b39898b661a590a321739671a65197419731a6218621762132a0a9409840914086b984a761a587a390a3a27382732173807391439671a0519741a341504197314031a62132a0a9409840914084a743a7a675617587a390a380a3a273807387a175a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_12_gram970_run0 : Option (Grid 12) := box27686_12_gram970_run0Rows.map Grid.ofRows
private theorem box27686_12_gram970_run0_eq : (box27686_12_gram968_right.bind (run row27686Orientation.signs 32 0x976176317621914063b996b8b39898b661a590a321739671a65197419731a6218621762132a0a9409840914086b984a761a587a390a3a27382732173807391439671a0519741a341504197314031a62132a0a9409840914084a743a7a675617587a390a380a3a273807387a175a154a182a1a471a371a051)) = box27686_12_gram970_run0 := by decide +kernel

private def box27686_12_gram970_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram970_run0.bind (run row27686Orientation.signs 28 0x976176317621914063b996b8b39898b661a590a321739671a65197419731a6218621762132a0a9409840914086b984a761a587a390a3a273))).map Grid.toRows)
private def box27686_12_gram970_run32 : Option (Grid 12) := box27686_12_gram970_run32Rows.map Grid.ofRows
private theorem box27686_12_gram970_run32_eq : (box27686_12_gram970_run0.bind (run row27686Orientation.signs 28 0x976176317621914063b996b8b39898b661a590a321739671a65197419731a6218621762132a0a9409840914086b984a761a587a390a3a273)) = box27686_12_gram970_run32 := by decide +kernel

private theorem box27686_12_gram970_run : box27686_12_gram968_right.bind (run row27686Orientation.signs 60 0x976176317621914063b996b8b39898b661a590a321739671a65197419731a6218621762132a0a9409840914086b984a761a587a390a3a27382732173807391439671a0519741a341504197314031a62132a0a9409840914084a743a7a675617587a390a380a3a273807387a175a154a182a1a471a371a051) = box27686_12_gram970_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x976176317621914063b996b8b39898b661a590a321739671a65197419731a6218621762132a0a9409840914086b984a761a587a390a3a27382732173807391439671a0519741a341504197314031a62132a0a9409840914084a743a7a675617587a390a380a3a273807387a175a154a182a1a471a371a051 box27686_12_gram970_run0_eq (box27686_12_gram970_run32_eq)

def box27686_12_gram970 : Tree 12 := .close 60 0x976176317621914063b996b8b39898b661a590a321739671a65197419731a6218621762132a0a9409840914086b984a761a587a390a3a27382732173807391439671a0519741a341504197314031a62132a0a9409840914084a743a7a675617587a390a380a3a273807387a175a154a182a1a471a371a051
private theorem box27686_12_gram970_checked : box27686_12_gram970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram968_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram970_run (by decide +kernel)

def box27686_12_gram968 : Tree 12 := .split 41 0x762161a5849376a29741a621a940984061a59031a621914061a5a0515041a62161a5a27321738073a653914363525471537150314031327084a743a787a352736372a07275a1a471a3715371437170313210 1 10 (148025120143701) box27686_12_gram969 box27686_12_gram970
private theorem box27686_12_gram968_checked : box27686_12_gram968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram967_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram968_run box27686_12_gram968_left_eq box27686_12_gram968_right_eq box27686_12_gram969_checked box27686_12_gram970_checked

private def box27686_12_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram967_right.bind (run row27686Orientation.signs 32 0x6175a2732173762132102173321021737051504197315031a9409140321075a361a52173a6537653635254715371403132a06320a97487a375a3a2735273a0739143a072607275a1a471a3715371437170313210))).map Grid.toRows)
private def box27686_12_gram971_run0 : Option (Grid 12) := box27686_12_gram971_run0Rows.map Grid.ofRows
private theorem box27686_12_gram971_run0_eq : (box27686_12_gram967_right.bind (run row27686Orientation.signs 32 0x6175a2732173762132102173321021737051504197315031a9409140321075a361a52173a6537653635254715371403132a06320a97487a375a3a2735273a0739143a072607275a1a471a3715371437170313210)) = box27686_12_gram971_run0 := by decide +kernel

private def box27686_12_gram971_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram971_run0.bind (run row27686Orientation.signs 10 0x6175a27321737621321021733210217370515041))).map Grid.toRows)
private def box27686_12_gram971_run32 : Option (Grid 12) := box27686_12_gram971_run32Rows.map Grid.ofRows
private theorem box27686_12_gram971_run32_eq : (box27686_12_gram971_run0.bind (run row27686Orientation.signs 10 0x6175a27321737621321021733210217370515041)) = box27686_12_gram971_run32 := by decide +kernel

private theorem box27686_12_gram971_run : box27686_12_gram967_right.bind (run row27686Orientation.signs 42 0x6175a2732173762132102173321021737051504197315031a9409140321075a361a52173a6537653635254715371403132a06320a97487a375a3a2735273a0739143a072607275a1a471a3715371437170313210) = box27686_12_gram971_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x6175a2732173762132102173321021737051504197315031a9409140321075a361a52173a6537653635254715371403132a06320a97487a375a3a2735273a0739143a072607275a1a471a3715371437170313210 box27686_12_gram971_run0_eq (box27686_12_gram971_run32_eq)

private def box27686_12_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram971_run32 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram971_left : Option (Grid 12) := box27686_12_gram971_leftRows.map Grid.ofRows
private theorem box27686_12_gram971_left_eq : splitChild? row27686Orientation.signs box27686_12_gram971_run32 0 0 1 10 (148025120143701) false = box27686_12_gram971_left := by decide +kernel

private def box27686_12_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram971_run32 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram971_right : Option (Grid 12) := box27686_12_gram971_rightRows.map Grid.ofRows
private theorem box27686_12_gram971_right_eq : splitChild? row27686Orientation.signs box27686_12_gram971_run32 0 0 1 10 (148025120143701) true = box27686_12_gram971_right := by decide +kernel

private def box27686_12_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram971_left.bind (run row27686Orientation.signs 32 0x76535362763232a063b996b8b39898b66375a2735273a073a38296718261974197318621762132a09840914086b998b661a590a382732173807396718261a051705197315031a6218621762132a0a9409840914086b998b661a590a382732173a0738073914396715371826170514031a62186217621a9409840321084a743a761a587a3a27382732173a0738073507387a175a182a1a471a371a6213210))).map Grid.toRows)
private def box27686_12_gram972_run0 : Option (Grid 12) := box27686_12_gram972_run0Rows.map Grid.ofRows
private theorem box27686_12_gram972_run0_eq : (box27686_12_gram971_left.bind (run row27686Orientation.signs 32 0x76535362763232a063b996b8b39898b66375a2735273a073a38296718261974197318621762132a09840914086b998b661a590a382732173807396718261a051705197315031a6218621762132a0a9409840914086b998b661a590a382732173a0738073914396715371826170514031a62186217621a9409840321084a743a761a587a3a27382732173a0738073507387a175a182a1a471a371a6213210)) = box27686_12_gram972_run0 := by decide +kernel

private def box27686_12_gram972_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram972_run0.bind (run row27686Orientation.signs 32 0x76535362763232a063b996b8b39898b66375a2735273a073a38296718261974197318621762132a09840914086b998b661a590a382732173807396718261a051705197315031a6218621762132a0a9409840914086b998b661a590a38273))).map Grid.toRows)
private def box27686_12_gram972_run32 : Option (Grid 12) := box27686_12_gram972_run32Rows.map Grid.ofRows
private theorem box27686_12_gram972_run32_eq : (box27686_12_gram972_run0.bind (run row27686Orientation.signs 32 0x76535362763232a063b996b8b39898b66375a2735273a073a38296718261974197318621762132a09840914086b998b661a590a382732173807396718261a051705197315031a6218621762132a0a9409840914086b998b661a590a38273)) = box27686_12_gram972_run32 := by decide +kernel

private def box27686_12_gram972_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram972_run32.bind (run row27686Orientation.signs 15 0x76535362763232a063b996b8b39898b66375a2735273a073a38296718261))).map Grid.toRows)
private def box27686_12_gram972_run64 : Option (Grid 12) := box27686_12_gram972_run64Rows.map Grid.ofRows
private theorem box27686_12_gram972_run64_eq : (box27686_12_gram972_run32.bind (run row27686Orientation.signs 15 0x76535362763232a063b996b8b39898b66375a2735273a073a38296718261)) = box27686_12_gram972_run64 := by decide +kernel

private theorem box27686_12_gram972_run : box27686_12_gram971_left.bind (run row27686Orientation.signs 79 0x76535362763232a063b996b8b39898b66375a2735273a073a38296718261974197318621762132a09840914086b998b661a590a382732173807396718261a051705197315031a6218621762132a0a9409840914086b998b661a590a382732173a0738073914396715371826170514031a62186217621a9409840321084a743a761a587a3a27382732173a0738073507387a175a182a1a471a371a6213210) = box27686_12_gram972_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x76535362763232a063b996b8b39898b66375a2735273a073a38296718261974197318621762132a09840914086b998b661a590a382732173807396718261a051705197315031a6218621762132a0a9409840914086b998b661a590a382732173a0738073914396715371826170514031a62186217621a9409840321084a743a761a587a3a27382732173a0738073507387a175a182a1a471a371a6213210 box27686_12_gram972_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x76535362763232a063b996b8b39898b66375a2735273a073a38296718261974197318621762132a09840914086b998b661a590a382732173807396718261a051705197315031a6218621762132a0a9409840914086b998b661a590a38273 box27686_12_gram972_run32_eq (box27686_12_gram972_run64_eq))

def box27686_12_gram972 : Tree 12 := .close 79 0x76535362763232a063b996b8b39898b66375a2735273a073a38296718261974197318621762132a09840914086b998b661a590a382732173807396718261a051705197315031a6218621762132a0a9409840914086b998b661a590a382732173a0738073914396715371826170514031a62186217621a9409840321084a743a761a587a3a27382732173a0738073507387a175a182a1a471a371a6213210
private theorem box27686_12_gram972_checked : box27686_12_gram972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram971_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram972_run (by decide +kernel)

private def box27686_12_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram971_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984086b998b661a5827321738073967170519731a6218621762132a09840914084a7617587a390a380a3a27382732173a073807387a175a182a1a471a37176213210))).map Grid.toRows)
private def box27686_12_gram973_run0 : Option (Grid 12) := box27686_12_gram973_run0Rows.map Grid.ofRows
private theorem box27686_12_gram973_run0_eq : (box27686_12_gram971_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984086b998b661a5827321738073967170519731a6218621762132a09840914084a7617587a390a380a3a27382732173a073807387a175a182a1a471a37176213210)) = box27686_12_gram973_run0 := by decide +kernel

private def box27686_12_gram973_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram973_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b663759671862176219840))).map Grid.toRows)
private def box27686_12_gram973_run32 : Option (Grid 12) := box27686_12_gram973_run32Rows.map Grid.ofRows
private theorem box27686_12_gram973_run32_eq : (box27686_12_gram973_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b663759671862176219840)) = box27686_12_gram973_run32 := by decide +kernel

private theorem box27686_12_gram973_run : box27686_12_gram971_right.bind (run row27686Orientation.signs 41 0x63b996b8b39898b66375967186217621984086b998b661a5827321738073967170519731a6218621762132a09840914084a7617587a390a380a3a27382732173a073807387a175a182a1a471a37176213210) = box27686_12_gram973_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b66375967186217621984086b998b661a5827321738073967170519731a6218621762132a09840914084a7617587a390a380a3a27382732173a073807387a175a182a1a471a37176213210 box27686_12_gram973_run0_eq (box27686_12_gram973_run32_eq)

def box27686_12_gram973 : Tree 12 := .close 41 0x63b996b8b39898b66375967186217621984086b998b661a5827321738073967170519731a6218621762132a09840914084a7617587a390a380a3a27382732173a073807387a175a182a1a471a37176213210
private theorem box27686_12_gram973_checked : box27686_12_gram973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram971_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram973_run (by decide +kernel)

def box27686_12_gram971 : Tree 12 := .split 42 0x6175a2732173762132102173321021737051504197315031a9409140321075a361a52173a6537653635254715371403132a06320a97487a375a3a2735273a0739143a072607275a1a471a3715371437170313210 1 10 (148025120143701) box27686_12_gram972 box27686_12_gram973
private theorem box27686_12_gram971_checked : box27686_12_gram971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram967_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram971_run box27686_12_gram971_left_eq box27686_12_gram971_right_eq box27686_12_gram972_checked box27686_12_gram973_checked

def box27686_12_gram967 : Tree 12 := .split 8 0x2173213032102173213043a7a3713270 1 7 (-54962565919903) box27686_12_gram968 box27686_12_gram971
private theorem box27686_12_gram967_checked : box27686_12_gram967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram966_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram967_run box27686_12_gram967_left_eq box27686_12_gram967_right_eq box27686_12_gram968_checked box27686_12_gram971_checked

private def box27686_12_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram966_right.bind (run row27686Orientation.signs 4 0x43a76372a3713270))).map Grid.toRows)
private def box27686_12_gram974_run0 : Option (Grid 12) := box27686_12_gram974_run0Rows.map Grid.ofRows
private theorem box27686_12_gram974_run0_eq : (box27686_12_gram966_right.bind (run row27686Orientation.signs 4 0x43a76372a3713270)) = box27686_12_gram974_run0 := by decide +kernel

private theorem box27686_12_gram974_run : box27686_12_gram966_right.bind (run row27686Orientation.signs 4 0x43a76372a3713270) = box27686_12_gram974_run0 :=
  box27686_12_gram974_run0_eq

private def box27686_12_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram974_run0 0 0 1 7 (-54962565919903) false).map Grid.toRows)
private def box27686_12_gram974_left : Option (Grid 12) := box27686_12_gram974_leftRows.map Grid.ofRows
private theorem box27686_12_gram974_left_eq : splitChild? row27686Orientation.signs box27686_12_gram974_run0 0 0 1 7 (-54962565919903) false = box27686_12_gram974_left := by decide +kernel

private def box27686_12_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram974_run0 0 0 1 7 (-54962565919903) true).map Grid.toRows)
private def box27686_12_gram974_right : Option (Grid 12) := box27686_12_gram974_rightRows.map Grid.ofRows
private theorem box27686_12_gram974_right_eq : splitChild? row27686Orientation.signs box27686_12_gram974_run0 0 0 1 7 (-54962565919903) true = box27686_12_gram974_right := by decide +kernel

private def box27686_12_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram974_left.bind (run row27686Orientation.signs 16 0x63525031527321736372537150414031327076539143a07275a1537143717031))).map Grid.toRows)
private def box27686_12_gram975_run0 : Option (Grid 12) := box27686_12_gram975_run0Rows.map Grid.ofRows
private theorem box27686_12_gram975_run0_eq : (box27686_12_gram974_left.bind (run row27686Orientation.signs 16 0x63525031527321736372537150414031327076539143a07275a1537143717031)) = box27686_12_gram975_run0 := by decide +kernel

private theorem box27686_12_gram975_run : box27686_12_gram974_left.bind (run row27686Orientation.signs 16 0x63525031527321736372537150414031327076539143a07275a1537143717031) = box27686_12_gram975_run0 :=
  box27686_12_gram975_run0_eq

private def box27686_12_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram975_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram975_left : Option (Grid 12) := box27686_12_gram975_leftRows.map Grid.ofRows
private theorem box27686_12_gram975_left_eq : splitChild? row27686Orientation.signs box27686_12_gram975_run0 0 0 1 10 (148025120143701) false = box27686_12_gram975_left := by decide +kernel

private def box27686_12_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram975_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram975_right : Option (Grid 12) := box27686_12_gram975_rightRows.map Grid.ofRows
private theorem box27686_12_gram975_right_eq : splitChild? row27686Orientation.signs box27686_12_gram975_run0 0 0 1 10 (148025120143701) true = box27686_12_gram975_right := by decide +kernel

private def box27686_12_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram975_left.bind (run row27686Orientation.signs 32 0x7183817381628732826186b996b898b661a59671a62186217621974061a5819382739731a6219840914084a761a587a384938073765391439043a3414031a621984084a743a761a587a3a2738073a65387a182a1a471a371))).map Grid.toRows)
private def box27686_12_gram976_run0 : Option (Grid 12) := box27686_12_gram976_run0Rows.map Grid.ofRows
private theorem box27686_12_gram976_run0_eq : (box27686_12_gram975_left.bind (run row27686Orientation.signs 32 0x7183817381628732826186b996b898b661a59671a62186217621974061a5819382739731a6219840914084a761a587a384938073765391439043a3414031a621984084a743a761a587a3a2738073a65387a182a1a471a371)) = box27686_12_gram976_run0 := by decide +kernel

private def box27686_12_gram976_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram976_run0.bind (run row27686Orientation.signs 12 0x7183817381628732826186b996b898b661a59671a6218621))).map Grid.toRows)
private def box27686_12_gram976_run32 : Option (Grid 12) := box27686_12_gram976_run32Rows.map Grid.ofRows
private theorem box27686_12_gram976_run32_eq : (box27686_12_gram976_run0.bind (run row27686Orientation.signs 12 0x7183817381628732826186b996b898b661a59671a6218621)) = box27686_12_gram976_run32 := by decide +kernel

private theorem box27686_12_gram976_run : box27686_12_gram975_left.bind (run row27686Orientation.signs 44 0x7183817381628732826186b996b898b661a59671a62186217621974061a5819382739731a6219840914084a761a587a384938073765391439043a3414031a621984084a743a761a587a3a2738073a65387a182a1a471a371) = box27686_12_gram976_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x7183817381628732826186b996b898b661a59671a62186217621974061a5819382739731a6219840914084a761a587a384938073765391439043a3414031a621984084a743a761a587a3a2738073a65387a182a1a471a371 box27686_12_gram976_run0_eq (box27686_12_gram976_run32_eq)

def box27686_12_gram976 : Tree 12 := .close 44 0x7183817381628732826186b996b898b661a59671a62186217621974061a5819382739731a6219840914084a761a587a384938073765391439043a3414031a621984084a743a761a587a3a2738073a65387a182a1a471a371
private theorem box27686_12_gram976_checked : box27686_12_gram976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram975_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram976_run (by decide +kernel)

private def box27686_12_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram975_right.bind (run row27686Orientation.signs 32 0xa16561949164a6936493a983a382637182616431762186b963b996b8b39898b661a521739671a6519731a6218621762132a0a94098409740914086b921a761a5967590a380a3a2738273217382a19671957164716451a05197315031a621762132a0a94098409740914021a761a590a3a27321738073a6537653914363525371a05150419731403132a0a94084a743a7a67587a3a273527387a175a154a1a471a371a051))).map Grid.toRows)
private def box27686_12_gram977_run0 : Option (Grid 12) := box27686_12_gram977_run0Rows.map Grid.ofRows
private theorem box27686_12_gram977_run0_eq : (box27686_12_gram975_right.bind (run row27686Orientation.signs 32 0xa16561949164a6936493a983a382637182616431762186b963b996b8b39898b661a521739671a6519731a6218621762132a0a94098409740914086b921a761a5967590a380a3a2738273217382a19671957164716451a05197315031a621762132a0a94098409740914021a761a590a3a27321738073a6537653914363525371a05150419731403132a0a94084a743a7a67587a3a273527387a175a154a1a471a371a051)) = box27686_12_gram977_run0 := by decide +kernel

private def box27686_12_gram977_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram977_run0.bind (run row27686Orientation.signs 32 0xa16561949164a6936493a983a382637182616431762186b963b996b8b39898b661a521739671a6519731a6218621762132a0a94098409740914086b921a761a5967590a380a3a2738273217382a19671957164716451a05197315031a621762132a0a940))).map Grid.toRows)
private def box27686_12_gram977_run32 : Option (Grid 12) := box27686_12_gram977_run32Rows.map Grid.ofRows
private theorem box27686_12_gram977_run32_eq : (box27686_12_gram977_run0.bind (run row27686Orientation.signs 32 0xa16561949164a6936493a983a382637182616431762186b963b996b8b39898b661a521739671a6519731a6218621762132a0a94098409740914086b921a761a5967590a380a3a2738273217382a19671957164716451a05197315031a621762132a0a940)) = box27686_12_gram977_run32 := by decide +kernel

private def box27686_12_gram977_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram977_run32.bind (run row27686Orientation.signs 18 0xa16561949164a6936493a983a382637182616431762186b963b996b8b39898b661a52173))).map Grid.toRows)
private def box27686_12_gram977_run64 : Option (Grid 12) := box27686_12_gram977_run64Rows.map Grid.ofRows
private theorem box27686_12_gram977_run64_eq : (box27686_12_gram977_run32.bind (run row27686Orientation.signs 18 0xa16561949164a6936493a983a382637182616431762186b963b996b8b39898b661a52173)) = box27686_12_gram977_run64 := by decide +kernel

private theorem box27686_12_gram977_run : box27686_12_gram975_right.bind (run row27686Orientation.signs 82 0xa16561949164a6936493a983a382637182616431762186b963b996b8b39898b661a521739671a6519731a6218621762132a0a94098409740914086b921a761a5967590a380a3a2738273217382a19671957164716451a05197315031a621762132a0a94098409740914021a761a590a3a27321738073a6537653914363525371a05150419731403132a0a94084a743a7a67587a3a273527387a175a154a1a471a371a051) = box27686_12_gram977_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0xa16561949164a6936493a983a382637182616431762186b963b996b8b39898b661a521739671a6519731a6218621762132a0a94098409740914086b921a761a5967590a380a3a2738273217382a19671957164716451a05197315031a621762132a0a94098409740914021a761a590a3a27321738073a6537653914363525371a05150419731403132a0a94084a743a7a67587a3a273527387a175a154a1a471a371a051 box27686_12_gram977_run0_eq (run_from_eq row27686Orientation.signs 32 18 0xa16561949164a6936493a983a382637182616431762186b963b996b8b39898b661a521739671a6519731a6218621762132a0a94098409740914086b921a761a5967590a380a3a2738273217382a19671957164716451a05197315031a621762132a0a940 box27686_12_gram977_run32_eq (box27686_12_gram977_run64_eq))

def box27686_12_gram977 : Tree 12 := .close 82 0xa16561949164a6936493a983a382637182616431762186b963b996b8b39898b661a521739671a6519731a6218621762132a0a94098409740914086b921a761a5967590a380a3a2738273217382a19671957164716451a05197315031a621762132a0a94098409740914021a761a590a3a27321738073a6537653914363525371a05150419731403132a0a94084a743a7a67587a3a273527387a175a154a1a471a371a051
private theorem box27686_12_gram977_checked : box27686_12_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram975_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram977_run (by decide +kernel)

def box27686_12_gram975 : Tree 12 := .split 16 0x63525031527321736372537150414031327076539143a07275a1537143717031 1 10 (148025120143701) box27686_12_gram976 box27686_12_gram977
private theorem box27686_12_gram975_checked : box27686_12_gram975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram974_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram975_run box27686_12_gram975_left_eq box27686_12_gram975_right_eq box27686_12_gram976_checked box27686_12_gram977_checked

private def box27686_12_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram974_right.bind (run row27686Orientation.signs 32 0x61757051762161752173762132a061a5a273827321735073a6537653635232a09140a27352735371974197315031403132a06320321087a3a2732173a0739143a072607287a175a1a371537143717031))).map Grid.toRows)
private def box27686_12_gram978_run0 : Option (Grid 12) := box27686_12_gram978_run0Rows.map Grid.ofRows
private theorem box27686_12_gram978_run0_eq : (box27686_12_gram974_right.bind (run row27686Orientation.signs 32 0x61757051762161752173762132a061a5a273827321735073a6537653635232a09140a27352735371974197315031403132a06320321087a3a2732173a0739143a072607287a175a1a371537143717031)) = box27686_12_gram978_run0 := by decide +kernel

private def box27686_12_gram978_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram978_run0.bind (run row27686Orientation.signs 8 0x61757051762161752173762132a061a5))).map Grid.toRows)
private def box27686_12_gram978_run32 : Option (Grid 12) := box27686_12_gram978_run32Rows.map Grid.ofRows
private theorem box27686_12_gram978_run32_eq : (box27686_12_gram978_run0.bind (run row27686Orientation.signs 8 0x61757051762161752173762132a061a5)) = box27686_12_gram978_run32 := by decide +kernel

private theorem box27686_12_gram978_run : box27686_12_gram974_right.bind (run row27686Orientation.signs 40 0x61757051762161752173762132a061a5a273827321735073a6537653635232a09140a27352735371974197315031403132a06320321087a3a2732173a0739143a072607287a175a1a371537143717031) = box27686_12_gram978_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x61757051762161752173762132a061a5a273827321735073a6537653635232a09140a27352735371974197315031403132a06320321087a3a2732173a0739143a072607287a175a1a371537143717031 box27686_12_gram978_run0_eq (box27686_12_gram978_run32_eq)

private def box27686_12_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram978_run32 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram978_left : Option (Grid 12) := box27686_12_gram978_leftRows.map Grid.ofRows
private theorem box27686_12_gram978_left_eq : splitChild? row27686Orientation.signs box27686_12_gram978_run32 0 0 1 10 (148025120143701) false = box27686_12_gram978_left := by decide +kernel

private def box27686_12_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram978_run32 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram978_right : Option (Grid 12) := box27686_12_gram978_rightRows.map Grid.ofRows
private theorem box27686_12_gram978_right_eq : splitChild? row27686Orientation.signs box27686_12_gram978_run32 0 0 1 10 (148025120143701) true = box27686_12_gram978_right := by decide +kernel

private def box27686_12_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram978_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b6617575a390a3a38260529671647182618621762132a0a940984086b998b6617590a3a27382735273217396718261a051973150318621762132a0a9409840914086b998b690a382732173a0738073914396715371826170514031862132a0a940984084a743a7617587a3a273a073807387a175a1a471a37182618621))).map Grid.toRows)
private def box27686_12_gram979_run0 : Option (Grid 12) := box27686_12_gram979_run0Rows.map Grid.ofRows
private theorem box27686_12_gram979_run0_eq : (box27686_12_gram978_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b6617575a390a3a38260529671647182618621762132a0a940984086b998b6617590a3a27382735273217396718261a051973150318621762132a0a9409840914086b998b690a382732173a0738073914396715371826170514031862132a0a940984084a743a7617587a3a273a073807387a175a1a471a37182618621)) = box27686_12_gram979_run0 := by decide +kernel

private def box27686_12_gram979_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram979_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b6617575a390a3a38260529671647182618621762132a0a940984086b998b6617590a3a27382735273217396718261a051973150318621762132a0a940))).map Grid.toRows)
private def box27686_12_gram979_run32 : Option (Grid 12) := box27686_12_gram979_run32Rows.map Grid.ofRows
private theorem box27686_12_gram979_run32_eq : (box27686_12_gram979_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b6617575a390a3a38260529671647182618621762132a0a940984086b998b6617590a3a27382735273217396718261a051973150318621762132a0a940)) = box27686_12_gram979_run32 := by decide +kernel

private def box27686_12_gram979_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram979_run32.bind (run row27686Orientation.signs 4 0x6431649063b996b8))).map Grid.toRows)
private def box27686_12_gram979_run64 : Option (Grid 12) := box27686_12_gram979_run64Rows.map Grid.ofRows
private theorem box27686_12_gram979_run64_eq : (box27686_12_gram979_run32.bind (run row27686Orientation.signs 4 0x6431649063b996b8)) = box27686_12_gram979_run64 := by decide +kernel

private theorem box27686_12_gram979_run : box27686_12_gram978_left.bind (run row27686Orientation.signs 68 0x6431649063b996b8b39898b6617575a390a3a38260529671647182618621762132a0a940984086b998b6617590a3a27382735273217396718261a051973150318621762132a0a9409840914086b998b690a382732173a0738073914396715371826170514031862132a0a940984084a743a7617587a3a273a073807387a175a1a471a37182618621) = box27686_12_gram979_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x6431649063b996b8b39898b6617575a390a3a38260529671647182618621762132a0a940984086b998b6617590a3a27382735273217396718261a051973150318621762132a0a9409840914086b998b690a382732173a0738073914396715371826170514031862132a0a940984084a743a7617587a3a273a073807387a175a1a471a37182618621 box27686_12_gram979_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x6431649063b996b8b39898b6617575a390a3a38260529671647182618621762132a0a940984086b998b6617590a3a27382735273217396718261a051973150318621762132a0a940 box27686_12_gram979_run32_eq (box27686_12_gram979_run64_eq))

def box27686_12_gram979 : Tree 12 := .close 68 0x6431649063b996b8b39898b6617575a390a3a38260529671647182618621762132a0a940984086b998b6617590a3a27382735273217396718261a051973150318621762132a0a9409840914086b998b690a382732173a0738073914396715371826170514031862132a0a940984084a743a7617587a3a273a073807387a175a1a471a37182618621
private theorem box27686_12_gram979_checked : box27686_12_gram979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram978_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram979_run (by decide +kernel)

private def box27686_12_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram978_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a590a396716471a621862176216021a940984086b984a721a798b661a587a390a3a27382732173a0738073a37282a1967170519731a621862132a0a940984084a782a721a7617587a380a3a273a07387a175a180a1a471a371))).map Grid.toRows)
private def box27686_12_gram980_run0 : Option (Grid 12) := box27686_12_gram980_run0Rows.map Grid.ofRows
private theorem box27686_12_gram980_run0_eq : (box27686_12_gram978_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a590a396716471a621862176216021a940984086b984a721a798b661a587a390a3a27382732173a0738073a37282a1967170519731a621862132a0a940984084a782a721a7617587a380a3a273a07387a175a180a1a471a371)) = box27686_12_gram980_run0 := by decide +kernel

private def box27686_12_gram980_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram980_run0.bind (run row27686Orientation.signs 19 0x6431649063b996b8b39898b661a590a396716471a621862176216021a940984086b984a721a7))).map Grid.toRows)
private def box27686_12_gram980_run32 : Option (Grid 12) := box27686_12_gram980_run32Rows.map Grid.ofRows
private theorem box27686_12_gram980_run32_eq : (box27686_12_gram980_run0.bind (run row27686Orientation.signs 19 0x6431649063b996b8b39898b661a590a396716471a621862176216021a940984086b984a721a7)) = box27686_12_gram980_run32 := by decide +kernel

private theorem box27686_12_gram980_run : box27686_12_gram978_right.bind (run row27686Orientation.signs 51 0x6431649063b996b8b39898b661a590a396716471a621862176216021a940984086b984a721a798b661a587a390a3a27382732173a0738073a37282a1967170519731a621862132a0a940984084a782a721a7617587a380a3a273a07387a175a180a1a471a371) = box27686_12_gram980_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x6431649063b996b8b39898b661a590a396716471a621862176216021a940984086b984a721a798b661a587a390a3a27382732173a0738073a37282a1967170519731a621862132a0a940984084a782a721a7617587a380a3a273a07387a175a180a1a471a371 box27686_12_gram980_run0_eq (box27686_12_gram980_run32_eq)

def box27686_12_gram980 : Tree 12 := .close 51 0x6431649063b996b8b39898b661a590a396716471a621862176216021a940984086b984a721a798b661a587a390a3a27382732173a0738073a37282a1967170519731a621862132a0a940984084a782a721a7617587a380a3a273a07387a175a180a1a471a371
private theorem box27686_12_gram980_checked : box27686_12_gram980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram978_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram980_run (by decide +kernel)

def box27686_12_gram978 : Tree 12 := .split 40 0x61757051762161752173762132a061a5a273827321735073a6537653635232a09140a27352735371974197315031403132a06320321087a3a2732173a0739143a072607287a175a1a371537143717031 1 10 (148025120143701) box27686_12_gram979 box27686_12_gram980
private theorem box27686_12_gram978_checked : box27686_12_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram974_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram978_run box27686_12_gram978_left_eq box27686_12_gram978_right_eq box27686_12_gram979_checked box27686_12_gram980_checked

def box27686_12_gram974 : Tree 12 := .split 4 0x43a76372a3713270 1 7 (-54962565919903) box27686_12_gram975 box27686_12_gram978
private theorem box27686_12_gram974_checked : box27686_12_gram974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram966_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram974_run box27686_12_gram974_left_eq box27686_12_gram974_right_eq box27686_12_gram975_checked box27686_12_gram978_checked

def box27686_12_gram966 : Tree 12 := .split 5 0x954187a175a154a1a471 3 7 (50268882868830) box27686_12_gram967 box27686_12_gram974
theorem box27686_12_gram966_checked : box27686_12_gram966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram954_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram966_run box27686_12_gram966_left_eq box27686_12_gram966_right_eq box27686_12_gram967_checked box27686_12_gram974_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
