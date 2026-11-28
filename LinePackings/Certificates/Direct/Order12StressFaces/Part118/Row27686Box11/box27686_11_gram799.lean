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
private def box27686_11_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram789_right.bind (run row27686Orientation.signs 3 0x75a1a941a341))).map Grid.toRows)
private def box27686_11_gram799_run0 : Option (Grid 12) := box27686_11_gram799_run0Rows.map Grid.ofRows
private theorem box27686_11_gram799_run0_eq : (box27686_11_gram789_right.bind (run row27686Orientation.signs 3 0x75a1a941a341)) = box27686_11_gram799_run0 := by decide +kernel

private theorem box27686_11_gram799_run : box27686_11_gram789_right.bind (run row27686Orientation.signs 3 0x75a1a941a341) = box27686_11_gram799_run0 :=
  box27686_11_gram799_run0_eq

private def box27686_11_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram799_run0 0 0 3 7 (25887384663013) false).map Grid.toRows)
private def box27686_11_gram799_left : Option (Grid 12) := box27686_11_gram799_leftRows.map Grid.ofRows
private theorem box27686_11_gram799_left_eq : splitChild? row27686Orientation.signs box27686_11_gram799_run0 0 0 3 7 (25887384663013) false = box27686_11_gram799_left := by decide +kernel

private def box27686_11_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram799_run0 0 0 3 7 (25887384663013) true).map Grid.toRows)
private def box27686_11_gram799_right : Option (Grid 12) := box27686_11_gram799_rightRows.map Grid.ofRows
private theorem box27686_11_gram799_right_eq : splitChild? row27686Orientation.signs box27686_11_gram799_run0 0 0 3 7 (25887384663013) true = box27686_11_gram799_right := by decide +kernel

private theorem box27686_11_gram800_run : box27686_11_gram799_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram799_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram799_left

private def box27686_11_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram799_left 0 0 1 7 (-77798873050952) false).map Grid.toRows)
private def box27686_11_gram800_left : Option (Grid 12) := box27686_11_gram800_leftRows.map Grid.ofRows
private theorem box27686_11_gram800_left_eq : splitChild? row27686Orientation.signs box27686_11_gram799_left 0 0 1 7 (-77798873050952) false = box27686_11_gram800_left := by decide +kernel

private def box27686_11_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram799_left 0 0 1 7 (-77798873050952) true).map Grid.toRows)
private def box27686_11_gram800_right : Option (Grid 12) := box27686_11_gram800_rightRows.map Grid.ofRows
private theorem box27686_11_gram800_right_eq : splitChild? row27686Orientation.signs box27686_11_gram799_left 0 0 1 7 (-77798873050952) true = box27686_11_gram800_right := by decide +kernel

private def box27686_11_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram800_left.bind (run row27686Orientation.signs 14 0x87a3849321736372809197315031403132709143a471537143717031))).map Grid.toRows)
private def box27686_11_gram801_run0 : Option (Grid 12) := box27686_11_gram801_run0Rows.map Grid.ofRows
private theorem box27686_11_gram801_run0_eq : (box27686_11_gram800_left.bind (run row27686Orientation.signs 14 0x87a3849321736372809197315031403132709143a471537143717031)) = box27686_11_gram801_run0 := by decide +kernel

private theorem box27686_11_gram801_run : box27686_11_gram800_left.bind (run row27686Orientation.signs 14 0x87a3849321736372809197315031403132709143a471537143717031) = box27686_11_gram801_run0 :=
  box27686_11_gram801_run0_eq

private def box27686_11_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram801_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram801_left : Option (Grid 12) := box27686_11_gram801_leftRows.map Grid.ofRows
private theorem box27686_11_gram801_left_eq : splitChild? row27686Orientation.signs box27686_11_gram801_run0 0 0 1 10 (147729214248674) false = box27686_11_gram801_left := by decide +kernel

private def box27686_11_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram801_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram801_right : Option (Grid 12) := box27686_11_gram801_rightRows.map Grid.ofRows
private theorem box27686_11_gram801_right_eq : splitChild? row27686Orientation.signs box27686_11_gram801_run0 0 0 1 10 (147729214248674) true = box27686_11_gram801_right := by decide +kernel

private def box27686_11_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram801_left.bind (run row27686Orientation.signs 32 0x529696a5a693956296719571a621632192a0a9409740914096b861a590a398737692a05187415031a6218621974061a597a387a392a38493a983a2738273527381735073a65363525371a341a940984084a787a380a35273a07387a175a1a471a371a341))).map Grid.toRows)
private def box27686_11_gram802_run0 : Option (Grid 12) := box27686_11_gram802_run0Rows.map Grid.ofRows
private theorem box27686_11_gram802_run0_eq : (box27686_11_gram801_left.bind (run row27686Orientation.signs 32 0x529696a5a693956296719571a621632192a0a9409740914096b861a590a398737692a05187415031a6218621974061a597a387a392a38493a983a2738273527381735073a65363525371a341a940984084a787a380a35273a07387a175a1a471a371a341)) = box27686_11_gram802_run0 := by decide +kernel

private def box27686_11_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram802_run0.bind (run row27686Orientation.signs 18 0x529696a5a693956296719571a621632192a0a9409740914096b861a590a398737692a051))).map Grid.toRows)
private def box27686_11_gram802_run32 : Option (Grid 12) := box27686_11_gram802_run32Rows.map Grid.ofRows
private theorem box27686_11_gram802_run32_eq : (box27686_11_gram802_run0.bind (run row27686Orientation.signs 18 0x529696a5a693956296719571a621632192a0a9409740914096b861a590a398737692a051)) = box27686_11_gram802_run32 := by decide +kernel

private theorem box27686_11_gram802_run : box27686_11_gram801_left.bind (run row27686Orientation.signs 50 0x529696a5a693956296719571a621632192a0a9409740914096b861a590a398737692a05187415031a6218621974061a597a387a392a38493a983a2738273527381735073a65363525371a341a940984084a787a380a35273a07387a175a1a471a371a341) = box27686_11_gram802_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x529696a5a693956296719571a621632192a0a9409740914096b861a590a398737692a05187415031a6218621974061a597a387a392a38493a983a2738273527381735073a65363525371a341a940984084a787a380a35273a07387a175a1a471a371a341 box27686_11_gram802_run0_eq (box27686_11_gram802_run32_eq)

def box27686_11_gram802 : Tree 12 := .close 50 0x529696a5a693956296719571a621632192a0a9409740914096b861a590a398737692a05187415031a6218621974061a597a387a392a38493a983a2738273527381735073a65363525371a341a940984084a787a380a35273a07387a175a1a471a371a341
private theorem box27686_11_gram802_checked : box27686_11_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram801_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram802_run (by decide +kernel)

private def box27686_11_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram801_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a621862176219740914061a590a39873a2738273217376a2a62132a0a9409840974061a587a38493a273a0738073a65363525371a051a341984084a7a67587a352738073507387a175a182a1a471a341))).map Grid.toRows)
private def box27686_11_gram803_run0 : Option (Grid 12) := box27686_11_gram803_run0Rows.map Grid.ofRows
private theorem box27686_11_gram803_run0_eq : (box27686_11_gram801_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a621862176219740914061a590a39873a2738273217376a2a62132a0a9409840974061a587a38493a273a0738073a65363525371a051a341984084a7a67587a352738073507387a175a182a1a471a341)) = box27686_11_gram803_run0 := by decide +kernel

private def box27686_11_gram803_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram803_run0.bind (run row27686Orientation.signs 14 0x869186b996b898b661a59671a621862176219740914061a590a39873))).map Grid.toRows)
private def box27686_11_gram803_run32 : Option (Grid 12) := box27686_11_gram803_run32Rows.map Grid.ofRows
private theorem box27686_11_gram803_run32_eq : (box27686_11_gram803_run0.bind (run row27686Orientation.signs 14 0x869186b996b898b661a59671a621862176219740914061a590a39873)) = box27686_11_gram803_run32 := by decide +kernel

private theorem box27686_11_gram803_run : box27686_11_gram801_right.bind (run row27686Orientation.signs 46 0x869186b996b898b661a59671a621862176219740914061a590a39873a2738273217376a2a62132a0a9409840974061a587a38493a273a0738073a65363525371a051a341984084a7a67587a352738073507387a175a182a1a471a341) = box27686_11_gram803_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x869186b996b898b661a59671a621862176219740914061a590a39873a2738273217376a2a62132a0a9409840974061a587a38493a273a0738073a65363525371a051a341984084a7a67587a352738073507387a175a182a1a471a341 box27686_11_gram803_run0_eq (box27686_11_gram803_run32_eq)

def box27686_11_gram803 : Tree 12 := .close 46 0x869186b996b898b661a59671a621862176219740914061a590a39873a2738273217376a2a62132a0a9409840974061a587a38493a273a0738073a65363525371a051a341984084a7a67587a352738073507387a175a182a1a471a341
private theorem box27686_11_gram803_checked : box27686_11_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram801_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram803_run (by decide +kernel)

def box27686_11_gram801 : Tree 12 := .split 14 0x87a3849321736372809197315031403132709143a471537143717031 1 10 (147729214248674) box27686_11_gram802 box27686_11_gram803
private theorem box27686_11_gram801_checked : box27686_11_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram800_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram801_run box27686_11_gram801_left_eq box27686_11_gram801_right_eq box27686_11_gram802_checked box27686_11_gram803_checked

private def box27686_11_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram800_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a621321061a5a27321733210217332102173321021738493984032108493217380735073a65376536352a94098406320321084a787a375a352732173a0738073a34150314031327087a39143607287a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_11_gram804_run0 : Option (Grid 12) := box27686_11_gram804_run0Rows.map Grid.ofRows
private theorem box27686_11_gram804_run0_eq : (box27686_11_gram800_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a621321061a5a27321733210217332102173321021738493984032108493217380735073a65376536352a94098406320321084a787a375a352732173a0738073a34150314031327087a39143607287a175a1a471a371537143717031)) = box27686_11_gram804_run0 := by decide +kernel

private def box27686_11_gram804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram804_run0.bind (run row27686Orientation.signs 17 0x61a5a2732173a621321061a5a2732173321021733210217332102173849398403210))).map Grid.toRows)
private def box27686_11_gram804_run32 : Option (Grid 12) := box27686_11_gram804_run32Rows.map Grid.ofRows
private theorem box27686_11_gram804_run32_eq : (box27686_11_gram804_run0.bind (run row27686Orientation.signs 17 0x61a5a2732173a621321061a5a2732173321021733210217332102173849398403210)) = box27686_11_gram804_run32 := by decide +kernel

private theorem box27686_11_gram804_run : box27686_11_gram800_right.bind (run row27686Orientation.signs 49 0x61a5a2732173a621321061a5a27321733210217332102173321021738493984032108493217380735073a65376536352a94098406320321084a787a375a352732173a0738073a34150314031327087a39143607287a175a1a471a371537143717031) = box27686_11_gram804_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x61a5a2732173a621321061a5a27321733210217332102173321021738493984032108493217380735073a65376536352a94098406320321084a787a375a352732173a0738073a34150314031327087a39143607287a175a1a471a371537143717031 box27686_11_gram804_run0_eq (box27686_11_gram804_run32_eq)

private def box27686_11_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram804_run32 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram804_left : Option (Grid 12) := box27686_11_gram804_leftRows.map Grid.ofRows
private theorem box27686_11_gram804_left_eq : splitChild? row27686Orientation.signs box27686_11_gram804_run32 0 0 1 10 (147729214248674) false = box27686_11_gram804_left := by decide +kernel

private def box27686_11_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram804_run32 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram804_right : Option (Grid 12) := box27686_11_gram804_rightRows.map Grid.ofRows
private theorem box27686_11_gram804_right_eq : splitChild? row27686Orientation.signs box27686_11_gram804_run32 0 0 1 10 (147729214248674) true = box27686_11_gram804_right := by decide +kernel

private def box27686_11_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram804_left.bind (run row27686Orientation.signs 32 0x63a996b863a898b6a983a382967182619741a62186216321a94098409740914086b998b661a590a38493a983a27382738073967184718261a0519741a341a62186217621a940984097409140321084a761a587a390a3a983a273827321738073507387a175a182a1a471a371a051a341a6213210))).map Grid.toRows)
private def box27686_11_gram805_run0 : Option (Grid 12) := box27686_11_gram805_run0Rows.map Grid.ofRows
private theorem box27686_11_gram805_run0_eq : (box27686_11_gram804_left.bind (run row27686Orientation.signs 32 0x63a996b863a898b6a983a382967182619741a62186216321a94098409740914086b998b661a590a38493a983a27382738073967184718261a0519741a341a62186217621a940984097409140321084a761a587a390a3a983a273827321738073507387a175a182a1a471a371a051a341a6213210)) = box27686_11_gram805_run0 := by decide +kernel

private def box27686_11_gram805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram805_run0.bind (run row27686Orientation.signs 26 0x63a996b863a898b6a983a382967182619741a62186216321a94098409740914086b998b661a590a38493a983a273827380739671))).map Grid.toRows)
private def box27686_11_gram805_run32 : Option (Grid 12) := box27686_11_gram805_run32Rows.map Grid.ofRows
private theorem box27686_11_gram805_run32_eq : (box27686_11_gram805_run0.bind (run row27686Orientation.signs 26 0x63a996b863a898b6a983a382967182619741a62186216321a94098409740914086b998b661a590a38493a983a273827380739671)) = box27686_11_gram805_run32 := by decide +kernel

private theorem box27686_11_gram805_run : box27686_11_gram804_left.bind (run row27686Orientation.signs 58 0x63a996b863a898b6a983a382967182619741a62186216321a94098409740914086b998b661a590a38493a983a27382738073967184718261a0519741a341a62186217621a940984097409140321084a761a587a390a3a983a273827321738073507387a175a182a1a471a371a051a341a6213210) = box27686_11_gram805_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x63a996b863a898b6a983a382967182619741a62186216321a94098409740914086b998b661a590a38493a983a27382738073967184718261a0519741a341a62186217621a940984097409140321084a761a587a390a3a983a273827321738073507387a175a182a1a471a371a051a341a6213210 box27686_11_gram805_run0_eq (box27686_11_gram805_run32_eq)

def box27686_11_gram805 : Tree 12 := .close 58 0x63a996b863a898b6a983a382967182619741a62186216321a94098409740914086b998b661a590a38493a983a27382738073967184718261a0519741a341a62186217621a940984097409140321084a761a587a390a3a983a273827321738073507387a175a182a1a471a371a051a341a6213210
private theorem box27686_11_gram805_checked : box27686_11_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram804_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram805_run (by decide +kernel)

private def box27686_11_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram804_right.bind (run row27686Orientation.signs 32 0x63b8b39898b663a5a693a38296718261974186217621632132a0a9409840914086b998b661a5a27382732173807396718471a0519741a34197314031a6218621762132a09840914084a743a761a587a390a3a2738273a0738073507387a175a182a1a471a051a341a621))).map Grid.toRows)
private def box27686_11_gram806_run0 : Option (Grid 12) := box27686_11_gram806_run0Rows.map Grid.ofRows
private theorem box27686_11_gram806_run0_eq : (box27686_11_gram804_right.bind (run row27686Orientation.signs 32 0x63b8b39898b663a5a693a38296718261974186217621632132a0a9409840914086b998b661a5a27382732173807396718471a0519741a34197314031a6218621762132a09840914084a743a761a587a390a3a2738273a0738073507387a175a182a1a471a051a341a621)) = box27686_11_gram806_run0 := by decide +kernel

private def box27686_11_gram806_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram806_run0.bind (run row27686Orientation.signs 21 0x63b8b39898b663a5a693a38296718261974186217621632132a0a9409840914086b998b661a5a2738273))).map Grid.toRows)
private def box27686_11_gram806_run32 : Option (Grid 12) := box27686_11_gram806_run32Rows.map Grid.ofRows
private theorem box27686_11_gram806_run32_eq : (box27686_11_gram806_run0.bind (run row27686Orientation.signs 21 0x63b8b39898b663a5a693a38296718261974186217621632132a0a9409840914086b998b661a5a2738273)) = box27686_11_gram806_run32 := by decide +kernel

private theorem box27686_11_gram806_run : box27686_11_gram804_right.bind (run row27686Orientation.signs 53 0x63b8b39898b663a5a693a38296718261974186217621632132a0a9409840914086b998b661a5a27382732173807396718471a0519741a34197314031a6218621762132a09840914084a743a761a587a390a3a2738273a0738073507387a175a182a1a471a051a341a621) = box27686_11_gram806_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b8b39898b663a5a693a38296718261974186217621632132a0a9409840914086b998b661a5a27382732173807396718471a0519741a34197314031a6218621762132a09840914084a743a761a587a390a3a2738273a0738073507387a175a182a1a471a051a341a621 box27686_11_gram806_run0_eq (box27686_11_gram806_run32_eq)

def box27686_11_gram806 : Tree 12 := .close 53 0x63b8b39898b663a5a693a38296718261974186217621632132a0a9409840914086b998b661a5a27382732173807396718471a0519741a34197314031a6218621762132a09840914084a743a761a587a390a3a2738273a0738073507387a175a182a1a471a051a341a621
private theorem box27686_11_gram806_checked : box27686_11_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram804_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram806_run (by decide +kernel)

def box27686_11_gram804 : Tree 12 := .split 49 0x61a5a2732173a621321061a5a27321733210217332102173321021738493984032108493217380735073a65376536352a94098406320321084a787a375a352732173a0738073a34150314031327087a39143607287a175a1a471a371537143717031 1 10 (147729214248674) box27686_11_gram805 box27686_11_gram806
private theorem box27686_11_gram804_checked : box27686_11_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram800_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram804_run box27686_11_gram804_left_eq box27686_11_gram804_right_eq box27686_11_gram805_checked box27686_11_gram806_checked

def box27686_11_gram800 : Tree 12 := .split 0 0x0 1 7 (-77798873050952) box27686_11_gram801 box27686_11_gram804
private theorem box27686_11_gram800_checked : box27686_11_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram799_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram800_run box27686_11_gram800_left_eq box27686_11_gram800_right_eq box27686_11_gram801_checked box27686_11_gram804_checked

private def box27686_11_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram799_right.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_11_gram807_run0 : Option (Grid 12) := box27686_11_gram807_run0Rows.map Grid.ofRows
private theorem box27686_11_gram807_run0_eq : (box27686_11_gram799_right.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_11_gram807_run0 := by decide +kernel

private theorem box27686_11_gram807_run : box27686_11_gram799_right.bind (run row27686Orientation.signs 1 0x87a3) = box27686_11_gram807_run0 :=
  box27686_11_gram807_run0_eq

private def box27686_11_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram807_run0 0 0 1 7 (-77798873050952) false).map Grid.toRows)
private def box27686_11_gram807_left : Option (Grid 12) := box27686_11_gram807_leftRows.map Grid.ofRows
private theorem box27686_11_gram807_left_eq : splitChild? row27686Orientation.signs box27686_11_gram807_run0 0 0 1 7 (-77798873050952) false = box27686_11_gram807_left := by decide +kernel

private def box27686_11_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram807_run0 0 0 1 7 (-77798873050952) true).map Grid.toRows)
private def box27686_11_gram807_right : Option (Grid 12) := box27686_11_gram807_rightRows.map Grid.ofRows
private theorem box27686_11_gram807_right_eq : splitChild? row27686Orientation.signs box27686_11_gram807_run0 0 0 1 7 (-77798873050952) true = box27686_11_gram807_right := by decide +kernel

private def box27686_11_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram807_left.bind (run row27686Orientation.signs 27 0x879398408493847184a78793a9409840974084a787a38493217363725371a3419731403132709810a073807350739143a47143717031))).map Grid.toRows)
private def box27686_11_gram808_run0 : Option (Grid 12) := box27686_11_gram808_run0Rows.map Grid.ofRows
private theorem box27686_11_gram808_run0_eq : (box27686_11_gram807_left.bind (run row27686Orientation.signs 27 0x879398408493847184a78793a9409840974084a787a38493217363725371a3419731403132709810a073807350739143a47143717031)) = box27686_11_gram808_run0 := by decide +kernel

private theorem box27686_11_gram808_run : box27686_11_gram807_left.bind (run row27686Orientation.signs 27 0x879398408493847184a78793a9409840974084a787a38493217363725371a3419731403132709810a073807350739143a47143717031) = box27686_11_gram808_run0 :=
  box27686_11_gram808_run0_eq

private def box27686_11_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram808_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram808_left : Option (Grid 12) := box27686_11_gram808_leftRows.map Grid.ofRows
private theorem box27686_11_gram808_left_eq : splitChild? row27686Orientation.signs box27686_11_gram808_run0 0 0 1 10 (147729214248674) false = box27686_11_gram808_left := by decide +kernel

private def box27686_11_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram808_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram808_right : Option (Grid 12) := box27686_11_gram808_rightRows.map Grid.ofRows
private theorem box27686_11_gram808_right_eq : splitChild? row27686Orientation.signs box27686_11_gram808_run0 0 0 1 10 (147729214248674) true = box27686_11_gram808_right := by decide +kernel

private def box27686_11_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram808_left.bind (run row27686Orientation.signs 32 0x86919871967197618621762186b996b861a59174978398739671a6218621974086b961a5917487a382a390a3819397839873a2738273a6537692967263525371a34192a0a9409740914097a387a392a390a3a983a2735273a07375a1a471a371a051a341))).map Grid.toRows)
private def box27686_11_gram809_run0 : Option (Grid 12) := box27686_11_gram809_run0Rows.map Grid.ofRows
private theorem box27686_11_gram809_run0_eq : (box27686_11_gram808_left.bind (run row27686Orientation.signs 32 0x86919871967197618621762186b996b861a59174978398739671a6218621974086b961a5917487a382a390a3819397839873a2738273a6537692967263525371a34192a0a9409740914097a387a392a390a3a983a2735273a07375a1a471a371a051a341)) = box27686_11_gram809_run0 := by decide +kernel

private def box27686_11_gram809_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram809_run0.bind (run row27686Orientation.signs 18 0x86919871967197618621762186b996b861a59174978398739671a6218621974086b961a5))).map Grid.toRows)
private def box27686_11_gram809_run32 : Option (Grid 12) := box27686_11_gram809_run32Rows.map Grid.ofRows
private theorem box27686_11_gram809_run32_eq : (box27686_11_gram809_run0.bind (run row27686Orientation.signs 18 0x86919871967197618621762186b996b861a59174978398739671a6218621974086b961a5)) = box27686_11_gram809_run32 := by decide +kernel

private theorem box27686_11_gram809_run : box27686_11_gram808_left.bind (run row27686Orientation.signs 50 0x86919871967197618621762186b996b861a59174978398739671a6218621974086b961a5917487a382a390a3819397839873a2738273a6537692967263525371a34192a0a9409740914097a387a392a390a3a983a2735273a07375a1a471a371a051a341) = box27686_11_gram809_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x86919871967197618621762186b996b861a59174978398739671a6218621974086b961a5917487a382a390a3819397839873a2738273a6537692967263525371a34192a0a9409740914097a387a392a390a3a983a2735273a07375a1a471a371a051a341 box27686_11_gram809_run0_eq (box27686_11_gram809_run32_eq)

def box27686_11_gram809 : Tree 12 := .close 50 0x86919871967197618621762186b996b861a59174978398739671a6218621974086b961a5917487a382a390a3819397839873a2738273a6537692967263525371a34192a0a9409740914097a387a392a390a3a983a2735273a07375a1a471a371a051a341
private theorem box27686_11_gram809_checked : box27686_11_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram808_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram809_run (by decide +kernel)

private def box27686_11_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram808_right.bind (run row27686Orientation.signs 32 0x7062769160916081976186b996b898b661a598739671a651a621862176219740914061a582a390a3a27382732173914376a2a05150314031a62132a0a94043a761a587a390a3a2732173a073a65363525371a34132a0a940a675a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_11_gram810_run0 : Option (Grid 12) := box27686_11_gram810_run0Rows.map Grid.ofRows
private theorem box27686_11_gram810_run0_eq : (box27686_11_gram808_right.bind (run row27686Orientation.signs 32 0x7062769160916081976186b996b898b661a598739671a651a621862176219740914061a582a390a3a27382732173914376a2a05150314031a62132a0a94043a761a587a390a3a2732173a073a65363525371a34132a0a940a675a2735273a07375a1a471a051a341)) = box27686_11_gram810_run0 := by decide +kernel

private def box27686_11_gram810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram810_run0.bind (run row27686Orientation.signs 20 0x7062769160916081976186b996b898b661a598739671a651a621862176219740914061a582a390a3))).map Grid.toRows)
private def box27686_11_gram810_run32 : Option (Grid 12) := box27686_11_gram810_run32Rows.map Grid.ofRows
private theorem box27686_11_gram810_run32_eq : (box27686_11_gram810_run0.bind (run row27686Orientation.signs 20 0x7062769160916081976186b996b898b661a598739671a651a621862176219740914061a582a390a3)) = box27686_11_gram810_run32 := by decide +kernel

private theorem box27686_11_gram810_run : box27686_11_gram808_right.bind (run row27686Orientation.signs 52 0x7062769160916081976186b996b898b661a598739671a651a621862176219740914061a582a390a3a27382732173914376a2a05150314031a62132a0a94043a761a587a390a3a2732173a073a65363525371a34132a0a940a675a2735273a07375a1a471a051a341) = box27686_11_gram810_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x7062769160916081976186b996b898b661a598739671a651a621862176219740914061a582a390a3a27382732173914376a2a05150314031a62132a0a94043a761a587a390a3a2732173a073a65363525371a34132a0a940a675a2735273a07375a1a471a051a341 box27686_11_gram810_run0_eq (box27686_11_gram810_run32_eq)

def box27686_11_gram810 : Tree 12 := .close 52 0x7062769160916081976186b996b898b661a598739671a651a621862176219740914061a582a390a3a27382732173914376a2a05150314031a62132a0a94043a761a587a390a3a2732173a073a65363525371a34132a0a940a675a2735273a07375a1a471a051a341
private theorem box27686_11_gram810_checked : box27686_11_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram808_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram810_run (by decide +kernel)

def box27686_11_gram808 : Tree 12 := .split 27 0x879398408493847184a78793a9409840974084a787a38493217363725371a3419731403132709810a073807350739143a47143717031 1 10 (147729214248674) box27686_11_gram809 box27686_11_gram810
private theorem box27686_11_gram808_checked : box27686_11_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram807_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram808_run box27686_11_gram808_left_eq box27686_11_gram808_right_eq box27686_11_gram809_checked box27686_11_gram810_checked

private def box27686_11_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram807_right.bind (run row27686Orientation.signs 32 0x762176a25031a62161a5a62161a58493a621984061a582738073a6536352a94084a787a3a27352732173a073507363725371a341973140313270914375a1a47143717031))).map Grid.toRows)
private def box27686_11_gram811_run0 : Option (Grid 12) := box27686_11_gram811_run0Rows.map Grid.ofRows
private theorem box27686_11_gram811_run0_eq : (box27686_11_gram807_right.bind (run row27686Orientation.signs 32 0x762176a25031a62161a5a62161a58493a621984061a582738073a6536352a94084a787a3a27352732173a073507363725371a341973140313270914375a1a47143717031)) = box27686_11_gram811_run0 := by decide +kernel

private def box27686_11_gram811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram811_run0.bind (run row27686Orientation.signs 2 0x762176a2))).map Grid.toRows)
private def box27686_11_gram811_run32 : Option (Grid 12) := box27686_11_gram811_run32Rows.map Grid.ofRows
private theorem box27686_11_gram811_run32_eq : (box27686_11_gram811_run0.bind (run row27686Orientation.signs 2 0x762176a2)) = box27686_11_gram811_run32 := by decide +kernel

private theorem box27686_11_gram811_run : box27686_11_gram807_right.bind (run row27686Orientation.signs 34 0x762176a25031a62161a5a62161a58493a621984061a582738073a6536352a94084a787a3a27352732173a073507363725371a341973140313270914375a1a47143717031) = box27686_11_gram811_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x762176a25031a62161a5a62161a58493a621984061a582738073a6536352a94084a787a3a27352732173a073507363725371a341973140313270914375a1a47143717031 box27686_11_gram811_run0_eq (box27686_11_gram811_run32_eq)

private def box27686_11_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram811_run32 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram811_left : Option (Grid 12) := box27686_11_gram811_leftRows.map Grid.ofRows
private theorem box27686_11_gram811_left_eq : splitChild? row27686Orientation.signs box27686_11_gram811_run32 0 0 1 10 (147729214248674) false = box27686_11_gram811_left := by decide +kernel

private def box27686_11_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram811_run32 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram811_right : Option (Grid 12) := box27686_11_gram811_rightRows.map Grid.ofRows
private theorem box27686_11_gram811_right_eq : splitChild? row27686Orientation.signs box27686_11_gram811_run32 0 0 1 10 (147729214248674) true = box27686_11_gram811_right := by decide +kernel

private def box27686_11_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram811_left.bind (run row27686Orientation.signs 32 0x108381738073807281628732826186b961a598738273817321739671a62132a098409740914084a761a587a390a380a3a983a273a073a471a371a051a341a621))).map Grid.toRows)
private def box27686_11_gram812_run0 : Option (Grid 12) := box27686_11_gram812_run0Rows.map Grid.ofRows
private theorem box27686_11_gram812_run0_eq : (box27686_11_gram811_left.bind (run row27686Orientation.signs 32 0x108381738073807281628732826186b961a598738273817321739671a62132a098409740914084a761a587a390a380a3a983a273a073a471a371a051a341a621)) = box27686_11_gram812_run0 := by decide +kernel

private theorem box27686_11_gram812_run : box27686_11_gram811_left.bind (run row27686Orientation.signs 32 0x108381738073807281628732826186b961a598738273817321739671a62132a098409740914084a761a587a390a380a3a983a273a073a471a371a051a341a621) = box27686_11_gram812_run0 :=
  box27686_11_gram812_run0_eq

def box27686_11_gram812 : Tree 12 := .close 32 0x108381738073807281628732826186b961a598738273817321739671a62132a098409740914084a761a587a390a380a3a983a273a073a471a371a051a341a621
private theorem box27686_11_gram812_checked : box27686_11_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram811_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram812_run (by decide +kernel)

private def box27686_11_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram811_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69873873296718261973186217621632198409740914086b998b661a58273217380739143967184714031a621862132a098409740914084a743a761a587a390a3a273a073807387a182a1a471a651a051a341a621))).map Grid.toRows)
private def box27686_11_gram813_run0 : Option (Grid 12) := box27686_11_gram813_run0Rows.map Grid.ofRows
private theorem box27686_11_gram813_run0_eq : (box27686_11_gram811_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69873873296718261973186217621632198409740914086b998b661a58273217380739143967184714031a621862132a098409740914084a743a761a587a390a3a273a073807387a182a1a471a651a051a341a621)) = box27686_11_gram813_run0 := by decide +kernel

private def box27686_11_gram813_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram813_run0.bind (run row27686Orientation.signs 13 0x63b8b39898b69873873296718261973186217621632198409740))).map Grid.toRows)
private def box27686_11_gram813_run32 : Option (Grid 12) := box27686_11_gram813_run32Rows.map Grid.ofRows
private theorem box27686_11_gram813_run32_eq : (box27686_11_gram813_run0.bind (run row27686Orientation.signs 13 0x63b8b39898b69873873296718261973186217621632198409740)) = box27686_11_gram813_run32 := by decide +kernel

private theorem box27686_11_gram813_run : box27686_11_gram811_right.bind (run row27686Orientation.signs 45 0x63b8b39898b69873873296718261973186217621632198409740914086b998b661a58273217380739143967184714031a621862132a098409740914084a743a761a587a390a3a273a073807387a182a1a471a651a051a341a621) = box27686_11_gram813_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b8b39898b69873873296718261973186217621632198409740914086b998b661a58273217380739143967184714031a621862132a098409740914084a743a761a587a390a3a273a073807387a182a1a471a651a051a341a621 box27686_11_gram813_run0_eq (box27686_11_gram813_run32_eq)

def box27686_11_gram813 : Tree 12 := .close 45 0x63b8b39898b69873873296718261973186217621632198409740914086b998b661a58273217380739143967184714031a621862132a098409740914084a743a761a587a390a3a273a073807387a182a1a471a651a051a341a621
private theorem box27686_11_gram813_checked : box27686_11_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram811_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram813_run (by decide +kernel)

def box27686_11_gram811 : Tree 12 := .split 34 0x762176a25031a62161a5a62161a58493a621984061a582738073a6536352a94084a787a3a27352732173a073507363725371a341973140313270914375a1a47143717031 1 10 (147729214248674) box27686_11_gram812 box27686_11_gram813
private theorem box27686_11_gram811_checked : box27686_11_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram807_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram811_run box27686_11_gram811_left_eq box27686_11_gram811_right_eq box27686_11_gram812_checked box27686_11_gram813_checked

def box27686_11_gram807 : Tree 12 := .split 1 0x87a3 1 7 (-77798873050952) box27686_11_gram808 box27686_11_gram811
private theorem box27686_11_gram807_checked : box27686_11_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram799_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram807_run box27686_11_gram807_left_eq box27686_11_gram807_right_eq box27686_11_gram808_checked box27686_11_gram811_checked

def box27686_11_gram799 : Tree 12 := .split 3 0x75a1a941a341 3 7 (25887384663013) box27686_11_gram800 box27686_11_gram807
theorem box27686_11_gram799_checked : box27686_11_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram789_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram799_run box27686_11_gram799_left_eq box27686_11_gram799_right_eq box27686_11_gram800_checked box27686_11_gram807_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
