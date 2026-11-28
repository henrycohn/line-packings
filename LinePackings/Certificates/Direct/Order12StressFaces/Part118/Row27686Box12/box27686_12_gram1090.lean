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
private def box27686_12_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1072_right.bind (run row27686Orientation.signs 2 0x61a5a471))).map Grid.toRows)
private def box27686_12_gram1090_run0 : Option (Grid 12) := box27686_12_gram1090_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1090_run0_eq : (box27686_12_gram1072_right.bind (run row27686Orientation.signs 2 0x61a5a471)) = box27686_12_gram1090_run0 := by decide +kernel

private theorem box27686_12_gram1090_run : box27686_12_gram1072_right.bind (run row27686Orientation.signs 2 0x61a5a471) = box27686_12_gram1090_run0 :=
  box27686_12_gram1090_run0_eq

private def box27686_12_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1090_run0 0 0 3 7 (74256626509560) false).map Grid.toRows)
private def box27686_12_gram1090_left : Option (Grid 12) := box27686_12_gram1090_leftRows.map Grid.ofRows
private theorem box27686_12_gram1090_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1090_run0 0 0 3 7 (74256626509560) false = box27686_12_gram1090_left := by decide +kernel

private def box27686_12_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1090_run0 0 0 3 7 (74256626509560) true).map Grid.toRows)
private def box27686_12_gram1090_right : Option (Grid 12) := box27686_12_gram1090_rightRows.map Grid.ofRows
private theorem box27686_12_gram1090_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1090_run0 0 0 3 7 (74256626509560) true = box27686_12_gram1090_right := by decide +kernel

private def box27686_12_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1090_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031))).map Grid.toRows)
private def box27686_12_gram1091_run0 : Option (Grid 12) := box27686_12_gram1091_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1091_run0_eq : (box27686_12_gram1090_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031)) = box27686_12_gram1091_run0 := by decide +kernel

private theorem box27686_12_gram1091_run : box27686_12_gram1090_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031) = box27686_12_gram1091_run0 :=
  box27686_12_gram1091_run0_eq

private def box27686_12_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1091_run0 0 0 1 7 (-54962565919903) false).map Grid.toRows)
private def box27686_12_gram1091_left : Option (Grid 12) := box27686_12_gram1091_leftRows.map Grid.ofRows
private theorem box27686_12_gram1091_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1091_run0 0 0 1 7 (-54962565919903) false = box27686_12_gram1091_left := by decide +kernel

private def box27686_12_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1091_run0 0 0 1 7 (-54962565919903) true).map Grid.toRows)
private def box27686_12_gram1091_right : Option (Grid 12) := box27686_12_gram1091_rightRows.map Grid.ofRows
private theorem box27686_12_gram1091_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1091_run0 0 0 1 7 (-54962565919903) true = box27686_12_gram1091_right := by decide +kernel

private def box27686_12_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1091_left.bind (run row27686Orientation.signs 13 0x637276a25031a2735371327050739143a07275a1a37143717031))).map Grid.toRows)
private def box27686_12_gram1092_run0 : Option (Grid 12) := box27686_12_gram1092_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1092_run0_eq : (box27686_12_gram1091_left.bind (run row27686Orientation.signs 13 0x637276a25031a2735371327050739143a07275a1a37143717031)) = box27686_12_gram1092_run0 := by decide +kernel

private theorem box27686_12_gram1092_run : box27686_12_gram1091_left.bind (run row27686Orientation.signs 13 0x637276a25031a2735371327050739143a07275a1a37143717031) = box27686_12_gram1092_run0 :=
  box27686_12_gram1092_run0_eq

private def box27686_12_gram1092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1092_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram1092_left : Option (Grid 12) := box27686_12_gram1092_leftRows.map Grid.ofRows
private theorem box27686_12_gram1092_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1092_run0 0 0 1 10 (148025120143701) false = box27686_12_gram1092_left := by decide +kernel

private def box27686_12_gram1092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1092_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram1092_right : Option (Grid 12) := box27686_12_gram1092_rightRows.map Grid.ofRows
private theorem box27686_12_gram1092_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1092_run0 0 0 1 10 (148025120143701) true = box27686_12_gram1092_right := by decide +kernel

private def box27686_12_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1092_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b661758193967186217621984061a581938471a621984061a581938471a62184a021a0984061a58493a65376536352a0519741503191408273527380739143904353714031984084a743a787a3a273807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_12_gram1093_run0 : Option (Grid 12) := box27686_12_gram1093_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1093_run0_eq : (box27686_12_gram1092_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b661758193967186217621984061a581938471a621984061a581938471a62184a021a0984061a58493a65376536352a0519741503191408273527380739143904353714031984084a743a787a3a273807387a175a182a1a471a371)) = box27686_12_gram1093_run0 := by decide +kernel

private def box27686_12_gram1093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1093_run0.bind (run row27686Orientation.signs 19 0x70627681608186b996b898b661758193967186217621984061a581938471a621984061a58193))).map Grid.toRows)
private def box27686_12_gram1093_run32 : Option (Grid 12) := box27686_12_gram1093_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1093_run32_eq : (box27686_12_gram1093_run0.bind (run row27686Orientation.signs 19 0x70627681608186b996b898b661758193967186217621984061a581938471a621984061a58193)) = box27686_12_gram1093_run32 := by decide +kernel

private theorem box27686_12_gram1093_run : box27686_12_gram1092_left.bind (run row27686Orientation.signs 51 0x70627681608186b996b898b661758193967186217621984061a581938471a621984061a581938471a62184a021a0984061a58493a65376536352a0519741503191408273527380739143904353714031984084a743a787a3a273807387a175a182a1a471a371) = box27686_12_gram1093_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x70627681608186b996b898b661758193967186217621984061a581938471a621984061a581938471a62184a021a0984061a58493a65376536352a0519741503191408273527380739143904353714031984084a743a787a3a273807387a175a182a1a471a371 box27686_12_gram1093_run0_eq (box27686_12_gram1093_run32_eq)

def box27686_12_gram1093 : Tree 12 := .close 51 0x70627681608186b996b898b661758193967186217621984061a581938471a621984061a581938471a62184a021a0984061a58493a65376536352a0519741503191408273527380739143904353714031984084a743a787a3a273807387a175a182a1a471a371
private theorem box27686_12_gram1093_checked : box27686_12_gram1093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1092_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1093_run (by decide +kernel)

private def box27686_12_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1092_right.bind (run row27686Orientation.signs 32 0x31949164649363716431762163b996b8b39898b661a52173a6719671a6518621762132a098409740914086b921a798b661a590a3a27382732173a671967164718261a6518621762132a0a94098409740914021a761a590a380a3a2738273217370a282a1a0515031a62132a0a94021a761a5a27321738073a65391439043635253719741403132a084a743a732a7a67587a3a273527387a175a1a471a371a051))).map Grid.toRows)
private def box27686_12_gram1094_run0 : Option (Grid 12) := box27686_12_gram1094_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1094_run0_eq : (box27686_12_gram1092_right.bind (run row27686Orientation.signs 32 0x31949164649363716431762163b996b8b39898b661a52173a6719671a6518621762132a098409740914086b921a798b661a590a3a27382732173a671967164718261a6518621762132a0a94098409740914021a761a590a380a3a2738273217370a282a1a0515031a62132a0a94021a761a5a27321738073a65391439043635253719741403132a084a743a732a7a67587a3a273527387a175a1a471a371a051)) = box27686_12_gram1094_run0 := by decide +kernel

private def box27686_12_gram1094_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1094_run0.bind (run row27686Orientation.signs 32 0x31949164649363716431762163b996b8b39898b661a52173a6719671a6518621762132a098409740914086b921a798b661a590a3a27382732173a671967164718261a6518621762132a0a94098409740914021a761a590a380a3a27382732173))).map Grid.toRows)
private def box27686_12_gram1094_run32 : Option (Grid 12) := box27686_12_gram1094_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1094_run32_eq : (box27686_12_gram1094_run0.bind (run row27686Orientation.signs 32 0x31949164649363716431762163b996b8b39898b661a52173a6719671a6518621762132a098409740914086b921a798b661a590a3a27382732173a671967164718261a6518621762132a0a94098409740914021a761a590a380a3a27382732173)) = box27686_12_gram1094_run32 := by decide +kernel

private def box27686_12_gram1094_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1094_run32.bind (run row27686Orientation.signs 16 0x31949164649363716431762163b996b8b39898b661a52173a6719671a6518621))).map Grid.toRows)
private def box27686_12_gram1094_run64 : Option (Grid 12) := box27686_12_gram1094_run64Rows.map Grid.ofRows
private theorem box27686_12_gram1094_run64_eq : (box27686_12_gram1094_run32.bind (run row27686Orientation.signs 16 0x31949164649363716431762163b996b8b39898b661a52173a6719671a6518621)) = box27686_12_gram1094_run64 := by decide +kernel

private theorem box27686_12_gram1094_run : box27686_12_gram1092_right.bind (run row27686Orientation.signs 80 0x31949164649363716431762163b996b8b39898b661a52173a6719671a6518621762132a098409740914086b921a798b661a590a3a27382732173a671967164718261a6518621762132a0a94098409740914021a761a590a380a3a2738273217370a282a1a0515031a62132a0a94021a761a5a27321738073a65391439043635253719741403132a084a743a732a7a67587a3a273527387a175a1a471a371a051) = box27686_12_gram1094_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x31949164649363716431762163b996b8b39898b661a52173a6719671a6518621762132a098409740914086b921a798b661a590a3a27382732173a671967164718261a6518621762132a0a94098409740914021a761a590a380a3a2738273217370a282a1a0515031a62132a0a94021a761a5a27321738073a65391439043635253719741403132a084a743a732a7a67587a3a273527387a175a1a471a371a051 box27686_12_gram1094_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x31949164649363716431762163b996b8b39898b661a52173a6719671a6518621762132a098409740914086b921a798b661a590a3a27382732173a671967164718261a6518621762132a0a94098409740914021a761a590a380a3a27382732173 box27686_12_gram1094_run32_eq (box27686_12_gram1094_run64_eq))

def box27686_12_gram1094 : Tree 12 := .close 80 0x31949164649363716431762163b996b8b39898b661a52173a6719671a6518621762132a098409740914086b921a798b661a590a3a27382732173a671967164718261a6518621762132a0a94098409740914021a761a590a380a3a2738273217370a282a1a0515031a62132a0a94021a761a5a27321738073a65391439043635253719741403132a084a743a732a7a67587a3a273527387a175a1a471a371a051
private theorem box27686_12_gram1094_checked : box27686_12_gram1094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1092_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1094_run (by decide +kernel)

def box27686_12_gram1092 : Tree 12 := .split 13 0x637276a25031a2735371327050739143a07275a1a37143717031 1 10 (148025120143701) box27686_12_gram1093 box27686_12_gram1094
private theorem box27686_12_gram1092_checked : box27686_12_gram1092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1091_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1092_run box27686_12_gram1092_left_eq box27686_12_gram1092_right_eq box27686_12_gram1093_checked box27686_12_gram1094_checked

private def box27686_12_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1091_right.bind (run row27686Orientation.signs 32 0x6175a2732173a372762132a0a94021a761a5a2732173a07376a2a372a62132a061a5a273a653a372635270519741503132a06320a2735273217353719731403132a0a273a07350739143a072607275a1a471a37143717031))).map Grid.toRows)
private def box27686_12_gram1095_run0 : Option (Grid 12) := box27686_12_gram1095_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1095_run0_eq : (box27686_12_gram1091_right.bind (run row27686Orientation.signs 32 0x6175a2732173a372762132a0a94021a761a5a2732173a07376a2a372a62132a061a5a273a653a372635270519741503132a06320a2735273217353719731403132a0a273a07350739143a072607275a1a471a37143717031)) = box27686_12_gram1095_run0 := by decide +kernel

private def box27686_12_gram1095_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1095_run0.bind (run row27686Orientation.signs 12 0x6175a2732173a372762132a0a94021a761a5a2732173a073))).map Grid.toRows)
private def box27686_12_gram1095_run32 : Option (Grid 12) := box27686_12_gram1095_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1095_run32_eq : (box27686_12_gram1095_run0.bind (run row27686Orientation.signs 12 0x6175a2732173a372762132a0a94021a761a5a2732173a073)) = box27686_12_gram1095_run32 := by decide +kernel

private theorem box27686_12_gram1095_run : box27686_12_gram1091_right.bind (run row27686Orientation.signs 44 0x6175a2732173a372762132a0a94021a761a5a2732173a07376a2a372a62132a061a5a273a653a372635270519741503132a06320a2735273217353719731403132a0a273a07350739143a072607275a1a471a37143717031) = box27686_12_gram1095_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x6175a2732173a372762132a0a94021a761a5a2732173a07376a2a372a62132a061a5a273a653a372635270519741503132a06320a2735273217353719731403132a0a273a07350739143a072607275a1a471a37143717031 box27686_12_gram1095_run0_eq (box27686_12_gram1095_run32_eq)

private def box27686_12_gram1095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1095_run32 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram1095_left : Option (Grid 12) := box27686_12_gram1095_leftRows.map Grid.ofRows
private theorem box27686_12_gram1095_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1095_run32 0 0 1 10 (148025120143701) false = box27686_12_gram1095_left := by decide +kernel

private def box27686_12_gram1095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1095_run32 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram1095_right : Option (Grid 12) := box27686_12_gram1095_rightRows.map Grid.ofRows
private theorem box27686_12_gram1095_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1095_run32 0 0 1 10 (148025120143701) true = box27686_12_gram1095_right := by decide +kernel

private def box27686_12_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1095_left.bind (run row27686Orientation.signs 25 0xa283a273a382826132a086b996b821a798b661a5a2738273a67196718671984084a7617587a380a387a175a1a471a3717621))).map Grid.toRows)
private def box27686_12_gram1096_run0 : Option (Grid 12) := box27686_12_gram1096_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1096_run0_eq : (box27686_12_gram1095_left.bind (run row27686Orientation.signs 25 0xa283a273a382826132a086b996b821a798b661a5a2738273a67196718671984084a7617587a380a387a175a1a471a3717621)) = box27686_12_gram1096_run0 := by decide +kernel

private theorem box27686_12_gram1096_run : box27686_12_gram1095_left.bind (run row27686Orientation.signs 25 0xa283a273a382826132a086b996b821a798b661a5a2738273a67196718671984084a7617587a380a387a175a1a471a3717621) = box27686_12_gram1096_run0 :=
  box27686_12_gram1096_run0_eq

def box27686_12_gram1096 : Tree 12 := .close 25 0xa283a273a382826132a086b996b821a798b661a5a2738273a67196718671984084a7617587a380a387a175a1a471a3717621
private theorem box27686_12_gram1096_checked : box27686_12_gram1096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1095_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1096_run (by decide +kernel)

private def box27686_12_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1095_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68675637587a38573a37296718671857153717621a32132a09840974091402130321084a732a721a7617587a390a380a3a273a073a37287a175a180a1a471a371762132a0))).map Grid.toRows)
private def box27686_12_gram1097_run0 : Option (Grid 12) := box27686_12_gram1097_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1097_run0_eq : (box27686_12_gram1095_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68675637587a38573a37296718671857153717621a32132a09840974091402130321084a732a721a7617587a390a380a3a273a073a37287a175a180a1a471a371762132a0)) = box27686_12_gram1097_run0 := by decide +kernel

private def box27686_12_gram1097_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1097_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b686756375))).map Grid.toRows)
private def box27686_12_gram1097_run32 : Option (Grid 12) := box27686_12_gram1097_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1097_run32_eq : (box27686_12_gram1097_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b686756375)) = box27686_12_gram1097_run32 := by decide +kernel

private theorem box27686_12_gram1097_run : box27686_12_gram1095_right.bind (run row27686Orientation.signs 38 0x63b996b8b39898b68675637587a38573a37296718671857153717621a32132a09840974091402130321084a732a721a7617587a390a380a3a273a073a37287a175a180a1a471a371762132a0) = box27686_12_gram1097_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63b996b8b39898b68675637587a38573a37296718671857153717621a32132a09840974091402130321084a732a721a7617587a390a380a3a273a073a37287a175a180a1a471a371762132a0 box27686_12_gram1097_run0_eq (box27686_12_gram1097_run32_eq)

def box27686_12_gram1097 : Tree 12 := .close 38 0x63b996b8b39898b68675637587a38573a37296718671857153717621a32132a09840974091402130321084a732a721a7617587a390a380a3a273a073a37287a175a180a1a471a371762132a0
private theorem box27686_12_gram1097_checked : box27686_12_gram1097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1095_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1097_run (by decide +kernel)

def box27686_12_gram1095 : Tree 12 := .split 44 0x6175a2732173a372762132a0a94021a761a5a2732173a07376a2a372a62132a061a5a273a653a372635270519741503132a06320a2735273217353719731403132a0a273a07350739143a072607275a1a471a37143717031 1 10 (148025120143701) box27686_12_gram1096 box27686_12_gram1097
private theorem box27686_12_gram1095_checked : box27686_12_gram1095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1091_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1095_run box27686_12_gram1095_left_eq box27686_12_gram1095_right_eq box27686_12_gram1096_checked box27686_12_gram1097_checked

def box27686_12_gram1091 : Tree 12 := .split 4 0x327043a7a3717031 1 7 (-54962565919903) box27686_12_gram1092 box27686_12_gram1095
private theorem box27686_12_gram1091_checked : box27686_12_gram1091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1090_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1091_run box27686_12_gram1091_left_eq box27686_12_gram1091_right_eq box27686_12_gram1092_checked box27686_12_gram1095_checked

private def box27686_12_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1090_right.bind (run row27686Orientation.signs 3 0x923043a7a371))).map Grid.toRows)
private def box27686_12_gram1098_run0 : Option (Grid 12) := box27686_12_gram1098_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1098_run0_eq : (box27686_12_gram1090_right.bind (run row27686Orientation.signs 3 0x923043a7a371)) = box27686_12_gram1098_run0 := by decide +kernel

private theorem box27686_12_gram1098_run : box27686_12_gram1090_right.bind (run row27686Orientation.signs 3 0x923043a7a371) = box27686_12_gram1098_run0 :=
  box27686_12_gram1098_run0_eq

private def box27686_12_gram1098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1098_run0 0 0 1 7 (-54962565919903) false).map Grid.toRows)
private def box27686_12_gram1098_left : Option (Grid 12) := box27686_12_gram1098_leftRows.map Grid.ofRows
private theorem box27686_12_gram1098_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1098_run0 0 0 1 7 (-54962565919903) false = box27686_12_gram1098_left := by decide +kernel

private def box27686_12_gram1098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1098_run0 0 0 1 7 (-54962565919903) true).map Grid.toRows)
private def box27686_12_gram1098_right : Option (Grid 12) := box27686_12_gram1098_rightRows.map Grid.ofRows
private theorem box27686_12_gram1098_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1098_run0 0 0 1 7 (-54962565919903) true = box27686_12_gram1098_right := by decide +kernel

private def box27686_12_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1098_left.bind (run row27686Orientation.signs 8 0x9571973132705073914375a143717031))).map Grid.toRows)
private def box27686_12_gram1099_run0 : Option (Grid 12) := box27686_12_gram1099_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1099_run0_eq : (box27686_12_gram1098_left.bind (run row27686Orientation.signs 8 0x9571973132705073914375a143717031)) = box27686_12_gram1099_run0 := by decide +kernel

private theorem box27686_12_gram1099_run : box27686_12_gram1098_left.bind (run row27686Orientation.signs 8 0x9571973132705073914375a143717031) = box27686_12_gram1099_run0 :=
  box27686_12_gram1099_run0_eq

private def box27686_12_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1099_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram1099_left : Option (Grid 12) := box27686_12_gram1099_leftRows.map Grid.ofRows
private theorem box27686_12_gram1099_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1099_run0 0 0 1 10 (148025120143701) false = box27686_12_gram1099_left := by decide +kernel

private def box27686_12_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1099_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram1099_right : Option (Grid 12) := box27686_12_gram1099_rightRows.map Grid.ofRows
private theorem box27686_12_gram1099_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1099_run0 0 0 1 10 (148025120143701) true = box27686_12_gram1099_right := by decide +kernel

private def box27686_12_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1099_left.bind (run row27686Orientation.signs 27 0x87a198408193807387a19840819384a098408493a051503184a080739143904353714031984084a743a787a380a375a1a471a371a051))).map Grid.toRows)
private def box27686_12_gram1100_run0 : Option (Grid 12) := box27686_12_gram1100_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1100_run0_eq : (box27686_12_gram1099_left.bind (run row27686Orientation.signs 27 0x87a198408193807387a19840819384a098408493a051503184a080739143904353714031984084a743a787a380a375a1a471a371a051)) = box27686_12_gram1100_run0 := by decide +kernel

private theorem box27686_12_gram1100_run : box27686_12_gram1099_left.bind (run row27686Orientation.signs 27 0x87a198408193807387a19840819384a098408493a051503184a080739143904353714031984084a743a787a380a375a1a471a371a051) = box27686_12_gram1100_run0 :=
  box27686_12_gram1100_run0_eq

private def box27686_12_gram1100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1100_run0 0 0 3 7 (80253562419742) false).map Grid.toRows)
private def box27686_12_gram1100_left : Option (Grid 12) := box27686_12_gram1100_leftRows.map Grid.ofRows
private theorem box27686_12_gram1100_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1100_run0 0 0 3 7 (80253562419742) false = box27686_12_gram1100_left := by decide +kernel

private def box27686_12_gram1100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1100_run0 0 0 3 7 (80253562419742) true).map Grid.toRows)
private def box27686_12_gram1100_right : Option (Grid 12) := box27686_12_gram1100_rightRows.map Grid.ofRows
private theorem box27686_12_gram1100_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1100_run0 0 0 3 7 (80253562419742) true = box27686_12_gram1100_right := by decide +kernel

private def box27686_12_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1100_left.bind (run row27686Orientation.signs 32 0x98b69675978387a195718621762198409740213082a721a761a58193a27382738073a65398439143904376929672635287a18741403184a092a03270a940974043a732a784938193a2735273807391436372a072a371437170313270))).map Grid.toRows)
private def box27686_12_gram1101_run0 : Option (Grid 12) := box27686_12_gram1101_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1101_run0_eq : (box27686_12_gram1100_left.bind (run row27686Orientation.signs 32 0x98b69675978387a195718621762198409740213082a721a761a58193a27382738073a65398439143904376929672635287a18741403184a092a03270a940974043a732a784938193a2735273807391436372a072a371437170313270)) = box27686_12_gram1101_run0 := by decide +kernel

private def box27686_12_gram1101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1101_run0.bind (run row27686Orientation.signs 14 0x98b69675978387a195718621762198409740213082a721a761a58193))).map Grid.toRows)
private def box27686_12_gram1101_run32 : Option (Grid 12) := box27686_12_gram1101_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1101_run32_eq : (box27686_12_gram1101_run0.bind (run row27686Orientation.signs 14 0x98b69675978387a195718621762198409740213082a721a761a58193)) = box27686_12_gram1101_run32 := by decide +kernel

private theorem box27686_12_gram1101_run : box27686_12_gram1100_left.bind (run row27686Orientation.signs 46 0x98b69675978387a195718621762198409740213082a721a761a58193a27382738073a65398439143904376929672635287a18741403184a092a03270a940974043a732a784938193a2735273807391436372a072a371437170313270) = box27686_12_gram1101_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b69675978387a195718621762198409740213082a721a761a58193a27382738073a65398439143904376929672635287a18741403184a092a03270a940974043a732a784938193a2735273807391436372a072a371437170313270 box27686_12_gram1101_run0_eq (box27686_12_gram1101_run32_eq)

def box27686_12_gram1101 : Tree 12 := .close 46 0x98b69675978387a195718621762198409740213082a721a761a58193a27382738073a65398439143904376929672635287a18741403184a092a03270a940974043a732a784938193a2735273807391436372a072a371437170313270
private theorem box27686_12_gram1101_checked : box27686_12_gram1101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1100_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1101_run (by decide +kernel)

private def box27686_12_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1100_right.bind (run row27686Orientation.signs 28 0x98b696758675857387a1957186217621213061a581938273a653765398439143635284a0327043a732a7527380736372a371537197317031))).map Grid.toRows)
private def box27686_12_gram1102_run0 : Option (Grid 12) := box27686_12_gram1102_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1102_run0_eq : (box27686_12_gram1100_right.bind (run row27686Orientation.signs 28 0x98b696758675857387a1957186217621213061a581938273a653765398439143635284a0327043a732a7527380736372a371537197317031)) = box27686_12_gram1102_run0 := by decide +kernel

private theorem box27686_12_gram1102_run : box27686_12_gram1100_right.bind (run row27686Orientation.signs 28 0x98b696758675857387a1957186217621213061a581938273a653765398439143635284a0327043a732a7527380736372a371537197317031) = box27686_12_gram1102_run0 :=
  box27686_12_gram1102_run0_eq

def box27686_12_gram1102 : Tree 12 := .close 28 0x98b696758675857387a1957186217621213061a581938273a653765398439143635284a0327043a732a7527380736372a371537197317031
private theorem box27686_12_gram1102_checked : box27686_12_gram1102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1100_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1102_run (by decide +kernel)

def box27686_12_gram1100 : Tree 12 := .split 27 0x87a198408193807387a19840819384a098408493a051503184a080739143904353714031984084a743a787a380a375a1a471a371a051 3 7 (80253562419742) box27686_12_gram1101 box27686_12_gram1102
private theorem box27686_12_gram1100_checked : box27686_12_gram1100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1099_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1100_run box27686_12_gram1100_left_eq box27686_12_gram1100_right_eq box27686_12_gram1101_checked box27686_12_gram1102_checked

private def box27686_12_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1099_right.bind (run row27686Orientation.signs 32 0x819798b69176617587a397539143a3729671867187617621a32197402130321086b943a721a7957661a5967587a3a27370a2a372a671a05150317621984097402130321061a52174a2739543914354715371427142314031a621213084a743a742a732a721a761a5a675a273807387a175a1a471a371))).map Grid.toRows)
private def box27686_12_gram1103_run0 : Option (Grid 12) := box27686_12_gram1103_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1103_run0_eq : (box27686_12_gram1099_right.bind (run row27686Orientation.signs 32 0x819798b69176617587a397539143a3729671867187617621a32197402130321086b943a721a7957661a5967587a3a27370a2a372a671a05150317621984097402130321061a52174a2739543914354715371427142314031a621213084a743a742a732a721a761a5a675a273807387a175a1a471a371)) = box27686_12_gram1103_run0 := by decide +kernel

private def box27686_12_gram1103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1103_run0.bind (run row27686Orientation.signs 27 0x819798b69176617587a397539143a3729671867187617621a32197402130321086b943a721a7957661a5967587a3a27370a2a372a671))).map Grid.toRows)
private def box27686_12_gram1103_run32 : Option (Grid 12) := box27686_12_gram1103_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1103_run32_eq : (box27686_12_gram1103_run0.bind (run row27686Orientation.signs 27 0x819798b69176617587a397539143a3729671867187617621a32197402130321086b943a721a7957661a5967587a3a27370a2a372a671)) = box27686_12_gram1103_run32 := by decide +kernel

private theorem box27686_12_gram1103_run : box27686_12_gram1099_right.bind (run row27686Orientation.signs 59 0x819798b69176617587a397539143a3729671867187617621a32197402130321086b943a721a7957661a5967587a3a27370a2a372a671a05150317621984097402130321061a52174a2739543914354715371427142314031a621213084a743a742a732a721a761a5a675a273807387a175a1a471a371) = box27686_12_gram1103_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x819798b69176617587a397539143a3729671867187617621a32197402130321086b943a721a7957661a5967587a3a27370a2a372a671a05150317621984097402130321061a52174a2739543914354715371427142314031a621213084a743a742a732a721a761a5a675a273807387a175a1a471a371 box27686_12_gram1103_run0_eq (box27686_12_gram1103_run32_eq)

def box27686_12_gram1103 : Tree 12 := .close 59 0x819798b69176617587a397539143a3729671867187617621a32197402130321086b943a721a7957661a5967587a3a27370a2a372a671a05150317621984097402130321061a52174a2739543914354715371427142314031a621213084a743a742a732a721a761a5a675a273807387a175a1a471a371
private theorem box27686_12_gram1103_checked : box27686_12_gram1103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1099_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1103_run (by decide +kernel)

def box27686_12_gram1099 : Tree 12 := .split 8 0x9571973132705073914375a143717031 1 10 (148025120143701) box27686_12_gram1100 box27686_12_gram1103
private theorem box27686_12_gram1099_checked : box27686_12_gram1099.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1098_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1099_run box27686_12_gram1099_left_eq box27686_12_gram1099_right_eq box27686_12_gram1100_checked box27686_12_gram1103_checked

private def box27686_12_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1098_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967163718621762198a02130321021a7617582a3a27382738073a37276212130321021a761a587a3a27376a2a3726372a62132a0a9402130321021a7a273a372a051503132a097402130a273537197314031327082a732a7a07350739143a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_12_gram1104_run0 : Option (Grid 12) := box27686_12_gram1104_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1104_run0_eq : (box27686_12_gram1098_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967163718621762198a02130321021a7617582a3a27382738073a37276212130321021a761a587a3a27376a2a3726372a62132a0a9402130321021a7a273a372a051503132a097402130a273537197314031327082a732a7a07350739143a07287a175a1a471a37143717031)) = box27686_12_gram1104_run0 := by decide +kernel

private def box27686_12_gram1104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1104_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6967163718621762198a02130321021a7617582a3a27382738073a37276212130321021a761a587a3a27376a2))).map Grid.toRows)
private def box27686_12_gram1104_run32 : Option (Grid 12) := box27686_12_gram1104_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1104_run32_eq : (box27686_12_gram1104_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6967163718621762198a02130321021a7617582a3a27382738073a37276212130321021a761a587a3a27376a2)) = box27686_12_gram1104_run32 := by decide +kernel

private theorem box27686_12_gram1104_run : box27686_12_gram1098_right.bind (run row27686Orientation.signs 58 0x63b996b8b39898b6967163718621762198a02130321021a7617582a3a27382738073a37276212130321021a761a587a3a27376a2a3726372a62132a0a9402130321021a7a273a372a051503132a097402130a273537197314031327082a732a7a07350739143a07287a175a1a471a37143717031) = box27686_12_gram1104_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x63b996b8b39898b6967163718621762198a02130321021a7617582a3a27382738073a37276212130321021a761a587a3a27376a2a3726372a62132a0a9402130321021a7a273a372a051503132a097402130a273537197314031327082a732a7a07350739143a07287a175a1a471a37143717031 box27686_12_gram1104_run0_eq (box27686_12_gram1104_run32_eq)

def box27686_12_gram1104 : Tree 12 := .close 58 0x63b996b8b39898b6967163718621762198a02130321021a7617582a3a27382738073a37276212130321021a761a587a3a27376a2a3726372a62132a0a9402130321021a7a273a372a051503132a097402130a273537197314031327082a732a7a07350739143a07287a175a1a471a37143717031
private theorem box27686_12_gram1104_checked : box27686_12_gram1104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1098_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1104_run (by decide +kernel)

def box27686_12_gram1098 : Tree 12 := .split 3 0x923043a7a371 1 7 (-54962565919903) box27686_12_gram1099 box27686_12_gram1104
private theorem box27686_12_gram1098_checked : box27686_12_gram1098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1090_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1098_run box27686_12_gram1098_left_eq box27686_12_gram1098_right_eq box27686_12_gram1099_checked box27686_12_gram1104_checked

def box27686_12_gram1090 : Tree 12 := .split 2 0x61a5a471 3 7 (74256626509560) box27686_12_gram1091 box27686_12_gram1098
theorem box27686_12_gram1090_checked : box27686_12_gram1090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1072_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1090_run box27686_12_gram1090_left_eq box27686_12_gram1090_right_eq box27686_12_gram1091_checked box27686_12_gram1098_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
