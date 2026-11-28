module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1108_right.bind (run row27686Orientation.signs 2 0x61a5a471))).map Grid.toRows)
private def box27686_13_gram1130_run0 : Option (Grid 12) := box27686_13_gram1130_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1130_run0_eq : (box27686_13_gram1108_right.bind (run row27686Orientation.signs 2 0x61a5a471)) = box27686_13_gram1130_run0 := by decide +kernel

private theorem box27686_13_gram1130_run : box27686_13_gram1108_right.bind (run row27686Orientation.signs 2 0x61a5a471) = box27686_13_gram1130_run0 :=
  box27686_13_gram1130_run0_eq

private def box27686_13_gram1130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1130_run0 0 0 3 7 (74595369451563) false).map Grid.toRows)
private def box27686_13_gram1130_left : Option (Grid 12) := box27686_13_gram1130_leftRows.map Grid.ofRows
private theorem box27686_13_gram1130_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1130_run0 0 0 3 7 (74595369451563) false = box27686_13_gram1130_left := by decide +kernel

private def box27686_13_gram1130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1130_run0 0 0 3 7 (74595369451563) true).map Grid.toRows)
private def box27686_13_gram1130_right : Option (Grid 12) := box27686_13_gram1130_rightRows.map Grid.ofRows
private theorem box27686_13_gram1130_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1130_run0 0 0 3 7 (74595369451563) true = box27686_13_gram1130_right := by decide +kernel

private def box27686_13_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1130_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_13_gram1131_run0 : Option (Grid 12) := box27686_13_gram1131_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1131_run0_eq : (box27686_13_gram1130_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_13_gram1131_run0 := by decide +kernel

private theorem box27686_13_gram1131_run : box27686_13_gram1130_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_13_gram1131_run0 :=
  box27686_13_gram1131_run0_eq

private def box27686_13_gram1131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1131_run0 0 0 1 7 (-55436766490184) false).map Grid.toRows)
private def box27686_13_gram1131_left : Option (Grid 12) := box27686_13_gram1131_leftRows.map Grid.ofRows
private theorem box27686_13_gram1131_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1131_run0 0 0 1 7 (-55436766490184) false = box27686_13_gram1131_left := by decide +kernel

private def box27686_13_gram1131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1131_run0 0 0 1 7 (-55436766490184) true).map Grid.toRows)
private def box27686_13_gram1131_right : Option (Grid 12) := box27686_13_gram1131_rightRows.map Grid.ofRows
private theorem box27686_13_gram1131_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1131_run0 0 0 1 7 (-55436766490184) true = box27686_13_gram1131_right := by decide +kernel

private def box27686_13_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1131_left.bind (run row27686Orientation.signs 14 0x637276a297415031a2739143537132705073a07275a1a37143717031))).map Grid.toRows)
private def box27686_13_gram1132_run0 : Option (Grid 12) := box27686_13_gram1132_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1132_run0_eq : (box27686_13_gram1131_left.bind (run row27686Orientation.signs 14 0x637276a297415031a2739143537132705073a07275a1a37143717031)) = box27686_13_gram1132_run0 := by decide +kernel

private theorem box27686_13_gram1132_run : box27686_13_gram1131_left.bind (run row27686Orientation.signs 14 0x637276a297415031a2739143537132705073a07275a1a37143717031) = box27686_13_gram1132_run0 :=
  box27686_13_gram1132_run0_eq

private def box27686_13_gram1132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1132_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram1132_left : Option (Grid 12) := box27686_13_gram1132_leftRows.map Grid.ofRows
private theorem box27686_13_gram1132_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1132_run0 0 0 1 10 (148321177565173) false = box27686_13_gram1132_left := by decide +kernel

private def box27686_13_gram1132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1132_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram1132_right : Option (Grid 12) := box27686_13_gram1132_rightRows.map Grid.ofRows
private theorem box27686_13_gram1132_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1132_run0 0 0 1 10 (148321177565173) true = box27686_13_gram1132_right := by decide +kernel

private def box27686_13_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1132_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b96175819396717621984061a58471a62184a061a5819387a1a62121a0984061a584938193a65376536352a0519741503184a098409740827352738073914390435371403184a743a787a3a27387a175a1a471a371a051))).map Grid.toRows)
private def box27686_13_gram1133_run0 : Option (Grid 12) := box27686_13_gram1133_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1133_run0_eq : (box27686_13_gram1132_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b96175819396717621984061a58471a62184a061a5819387a1a62121a0984061a584938193a65376536352a0519741503184a098409740827352738073914390435371403184a743a787a3a27387a175a1a471a371a051)) = box27686_13_gram1133_run0 := by decide +kernel

private def box27686_13_gram1133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1133_run0.bind (run row27686Orientation.signs 17 0x96b898b696718621762186b96175819396717621984061a58471a62184a061a58193))).map Grid.toRows)
private def box27686_13_gram1133_run32 : Option (Grid 12) := box27686_13_gram1133_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1133_run32_eq : (box27686_13_gram1133_run0.bind (run row27686Orientation.signs 17 0x96b898b696718621762186b96175819396717621984061a58471a62184a061a58193)) = box27686_13_gram1133_run32 := by decide +kernel

private theorem box27686_13_gram1133_run : box27686_13_gram1132_left.bind (run row27686Orientation.signs 49 0x96b898b696718621762186b96175819396717621984061a58471a62184a061a5819387a1a62121a0984061a584938193a65376536352a0519741503184a098409740827352738073914390435371403184a743a787a3a27387a175a1a471a371a051) = box27686_13_gram1133_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x96b898b696718621762186b96175819396717621984061a58471a62184a061a5819387a1a62121a0984061a584938193a65376536352a0519741503184a098409740827352738073914390435371403184a743a787a3a27387a175a1a471a371a051 box27686_13_gram1133_run0_eq (box27686_13_gram1133_run32_eq)

def box27686_13_gram1133 : Tree 12 := .close 49 0x96b898b696718621762186b96175819396717621984061a58471a62184a061a5819387a1a62121a0984061a584938193a65376536352a0519741503184a098409740827352738073914390435371403184a743a787a3a27387a175a1a471a371a051
private theorem box27686_13_gram1133_checked : box27686_13_gram1133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1132_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1133_run (by decide +kernel)

private def box27686_13_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1132_right.bind (run row27686Orientation.signs 32 0x9761763176219740213063b996b8b39832a798b661a590a3a382a67196718261862186b998b661a5a67196718261a6518621762198409740914086b921a761a590a38273217370a282a19671a621762132a0a9409840974061a590a380a3a273a0515031a62132a0a94021a761a5a27321738073a653914363525371403132a084a743a732a7a67587a3a273527387a175a1a471a371a051))).map Grid.toRows)
private def box27686_13_gram1134_run0 : Option (Grid 12) := box27686_13_gram1134_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1134_run0_eq : (box27686_13_gram1132_right.bind (run row27686Orientation.signs 32 0x9761763176219740213063b996b8b39832a798b661a590a3a382a67196718261862186b998b661a5a67196718261a6518621762198409740914086b921a761a590a38273217370a282a19671a621762132a0a9409840974061a590a380a3a273a0515031a62132a0a94021a761a5a27321738073a653914363525371403132a084a743a732a7a67587a3a273527387a175a1a471a371a051)) = box27686_13_gram1134_run0 := by decide +kernel

private def box27686_13_gram1134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1134_run0.bind (run row27686Orientation.signs 32 0x9761763176219740213063b996b8b39832a798b661a590a3a382a67196718261862186b998b661a5a67196718261a6518621762198409740914086b921a761a590a38273217370a282a19671a621762132a0a94098409740))).map Grid.toRows)
private def box27686_13_gram1134_run32 : Option (Grid 12) := box27686_13_gram1134_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1134_run32_eq : (box27686_13_gram1134_run0.bind (run row27686Orientation.signs 32 0x9761763176219740213063b996b8b39832a798b661a590a3a382a67196718261862186b998b661a5a67196718261a6518621762198409740914086b921a761a590a38273217370a282a19671a621762132a0a94098409740)) = box27686_13_gram1134_run32 := by decide +kernel

private def box27686_13_gram1134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1134_run32.bind (run row27686Orientation.signs 12 0x9761763176219740213063b996b8b39832a798b661a590a3))).map Grid.toRows)
private def box27686_13_gram1134_run64 : Option (Grid 12) := box27686_13_gram1134_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1134_run64_eq : (box27686_13_gram1134_run32.bind (run row27686Orientation.signs 12 0x9761763176219740213063b996b8b39832a798b661a590a3)) = box27686_13_gram1134_run64 := by decide +kernel

private theorem box27686_13_gram1134_run : box27686_13_gram1132_right.bind (run row27686Orientation.signs 76 0x9761763176219740213063b996b8b39832a798b661a590a3a382a67196718261862186b998b661a5a67196718261a6518621762198409740914086b921a761a590a38273217370a282a19671a621762132a0a9409840974061a590a380a3a273a0515031a62132a0a94021a761a5a27321738073a653914363525371403132a084a743a732a7a67587a3a273527387a175a1a471a371a051) = box27686_13_gram1134_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x9761763176219740213063b996b8b39832a798b661a590a3a382a67196718261862186b998b661a5a67196718261a6518621762198409740914086b921a761a590a38273217370a282a19671a621762132a0a9409840974061a590a380a3a273a0515031a62132a0a94021a761a5a27321738073a653914363525371403132a084a743a732a7a67587a3a273527387a175a1a471a371a051 box27686_13_gram1134_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x9761763176219740213063b996b8b39832a798b661a590a3a382a67196718261862186b998b661a5a67196718261a6518621762198409740914086b921a761a590a38273217370a282a19671a621762132a0a94098409740 box27686_13_gram1134_run32_eq (box27686_13_gram1134_run64_eq))

def box27686_13_gram1134 : Tree 12 := .close 76 0x9761763176219740213063b996b8b39832a798b661a590a3a382a67196718261862186b998b661a5a67196718261a6518621762198409740914086b921a761a590a38273217370a282a19671a621762132a0a9409840974061a590a380a3a273a0515031a62132a0a94021a761a5a27321738073a653914363525371403132a084a743a732a7a67587a3a273527387a175a1a471a371a051
private theorem box27686_13_gram1134_checked : box27686_13_gram1134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1132_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1134_run (by decide +kernel)

def box27686_13_gram1132 : Tree 12 := .split 14 0x637276a297415031a2739143537132705073a07275a1a37143717031 1 10 (148321177565173) box27686_13_gram1133 box27686_13_gram1134
private theorem box27686_13_gram1132_checked : box27686_13_gram1132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1131_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1132_run box27686_13_gram1132_left_eq box27686_13_gram1132_right_eq box27686_13_gram1133_checked box27686_13_gram1134_checked

private def box27686_13_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1131_right.bind (run row27686Orientation.signs 32 0x617587a3a2732173a073762161a5a62121a761a5a6537653a372635232a0a940a2735273217363727051503132a0a273a073507353719731403132709143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_13_gram1135_run0 : Option (Grid 12) := box27686_13_gram1135_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1135_run0_eq : (box27686_13_gram1131_right.bind (run row27686Orientation.signs 32 0x617587a3a2732173a073762161a5a62121a761a5a6537653a372635232a0a940a2735273217363727051503132a0a273a073507353719731403132709143a07275a1a471a37143717031)) = box27686_13_gram1135_run0 := by decide +kernel

private def box27686_13_gram1135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1135_run0.bind (run row27686Orientation.signs 5 0x617587a3a2732173a073))).map Grid.toRows)
private def box27686_13_gram1135_run32 : Option (Grid 12) := box27686_13_gram1135_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1135_run32_eq : (box27686_13_gram1135_run0.bind (run row27686Orientation.signs 5 0x617587a3a2732173a073)) = box27686_13_gram1135_run32 := by decide +kernel

private theorem box27686_13_gram1135_run : box27686_13_gram1131_right.bind (run row27686Orientation.signs 37 0x617587a3a2732173a073762161a5a62121a761a5a6537653a372635232a0a940a2735273217363727051503132a0a273a073507353719731403132709143a07275a1a471a37143717031) = box27686_13_gram1135_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x617587a3a2732173a073762161a5a62121a761a5a6537653a372635232a0a940a2735273217363727051503132a0a273a073507353719731403132709143a07275a1a471a37143717031 box27686_13_gram1135_run0_eq (box27686_13_gram1135_run32_eq)

private def box27686_13_gram1135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1135_run32 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram1135_left : Option (Grid 12) := box27686_13_gram1135_leftRows.map Grid.ofRows
private theorem box27686_13_gram1135_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1135_run32 0 0 1 10 (148321177565173) false = box27686_13_gram1135_left := by decide +kernel

private def box27686_13_gram1135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1135_run32 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram1135_right : Option (Grid 12) := box27686_13_gram1135_rightRows.map Grid.ofRows
private theorem box27686_13_gram1135_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1135_run32 0 0 1 10 (148321177565173) true = box27686_13_gram1135_right := by decide +kernel

private def box27686_13_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1135_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371974197318621762198a086b998b661a58273217380739143a6719671867182618621762132a0a940984084a743a721a7617587a380a3a27382732173a073807387a175a1a471a371762132a0))).map Grid.toRows)
private def box27686_13_gram1136_run0 : Option (Grid 12) := box27686_13_gram1136_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1136_run0_eq : (box27686_13_gram1135_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371974197318621762198a086b998b661a58273217380739143a6719671867182618621762132a0a940984084a743a721a7617587a380a3a27382732173a073807387a175a1a471a371762132a0)) = box27686_13_gram1136_run0 := by decide +kernel

private def box27686_13_gram1136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1136_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696716371974197318621762198a086b9))).map Grid.toRows)
private def box27686_13_gram1136_run32 : Option (Grid 12) := box27686_13_gram1136_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1136_run32_eq : (box27686_13_gram1136_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696716371974197318621762198a086b9)) = box27686_13_gram1136_run32 := by decide +kernel

private theorem box27686_13_gram1136_run : box27686_13_gram1135_left.bind (run row27686Orientation.signs 44 0x63b996b8b39898b696716371974197318621762198a086b998b661a58273217380739143a6719671867182618621762132a0a940984084a743a721a7617587a380a3a27382732173a073807387a175a1a471a371762132a0) = box27686_13_gram1136_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b696716371974197318621762198a086b998b661a58273217380739143a6719671867182618621762132a0a940984084a743a721a7617587a380a3a27382732173a073807387a175a1a471a371762132a0 box27686_13_gram1136_run0_eq (box27686_13_gram1136_run32_eq)

def box27686_13_gram1136 : Tree 12 := .close 44 0x63b996b8b39898b696716371974197318621762198a086b998b661a58273217380739143a6719671867182618621762132a0a940984084a743a721a7617587a380a3a27382732173a073807387a175a1a471a371762132a0
private theorem box27686_13_gram1136_checked : box27686_13_gram1136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1135_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1136_run (by decide +kernel)

private def box27686_13_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1135_right.bind (run row27686Orientation.signs 32 0x87328271826182a02130321086b932a781a721a798b661a5867587a38573a273a372a67196718671857153717621a32132a09840974091402130321084a732a721a7617587a390a3a2732173a0738073a37287a175a180a1a471a371762132a0))).map Grid.toRows)
private def box27686_13_gram1137_run0 : Option (Grid 12) := box27686_13_gram1137_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1137_run0_eq : (box27686_13_gram1135_right.bind (run row27686Orientation.signs 32 0x87328271826182a02130321086b932a781a721a798b661a5867587a38573a273a372a67196718671857153717621a32132a09840974091402130321084a732a721a7617587a390a3a2732173a0738073a37287a175a180a1a471a371762132a0)) = box27686_13_gram1137_run0 := by decide +kernel

private def box27686_13_gram1137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1137_run0.bind (run row27686Orientation.signs 16 0x87328271826182a02130321086b932a781a721a798b661a5867587a38573a273))).map Grid.toRows)
private def box27686_13_gram1137_run32 : Option (Grid 12) := box27686_13_gram1137_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1137_run32_eq : (box27686_13_gram1137_run0.bind (run row27686Orientation.signs 16 0x87328271826182a02130321086b932a781a721a798b661a5867587a38573a273)) = box27686_13_gram1137_run32 := by decide +kernel

private theorem box27686_13_gram1137_run : box27686_13_gram1135_right.bind (run row27686Orientation.signs 48 0x87328271826182a02130321086b932a781a721a798b661a5867587a38573a273a372a67196718671857153717621a32132a09840974091402130321084a732a721a7617587a390a3a2732173a0738073a37287a175a180a1a471a371762132a0) = box27686_13_gram1137_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x87328271826182a02130321086b932a781a721a798b661a5867587a38573a273a372a67196718671857153717621a32132a09840974091402130321084a732a721a7617587a390a3a2732173a0738073a37287a175a180a1a471a371762132a0 box27686_13_gram1137_run0_eq (box27686_13_gram1137_run32_eq)

def box27686_13_gram1137 : Tree 12 := .close 48 0x87328271826182a02130321086b932a781a721a798b661a5867587a38573a273a372a67196718671857153717621a32132a09840974091402130321084a732a721a7617587a390a3a2732173a0738073a37287a175a180a1a471a371762132a0
private theorem box27686_13_gram1137_checked : box27686_13_gram1137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1135_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1137_run (by decide +kernel)

def box27686_13_gram1135 : Tree 12 := .split 37 0x617587a3a2732173a073762161a5a62121a761a5a6537653a372635232a0a940a2735273217363727051503132a0a273a073507353719731403132709143a07275a1a471a37143717031 1 10 (148321177565173) box27686_13_gram1136 box27686_13_gram1137
private theorem box27686_13_gram1135_checked : box27686_13_gram1135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1131_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1135_run box27686_13_gram1135_left_eq box27686_13_gram1135_right_eq box27686_13_gram1136_checked box27686_13_gram1137_checked

def box27686_13_gram1131 : Tree 12 := .split 2 0x43a7a371 1 7 (-55436766490184) box27686_13_gram1132 box27686_13_gram1135
private theorem box27686_13_gram1131_checked : box27686_13_gram1131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1130_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1131_run box27686_13_gram1131_left_eq box27686_13_gram1131_right_eq box27686_13_gram1132_checked box27686_13_gram1135_checked

private def box27686_13_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1130_right.bind (run row27686Orientation.signs 5 0x3270923043a7a3717031))).map Grid.toRows)
private def box27686_13_gram1138_run0 : Option (Grid 12) := box27686_13_gram1138_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1138_run0_eq : (box27686_13_gram1130_right.bind (run row27686Orientation.signs 5 0x3270923043a7a3717031)) = box27686_13_gram1138_run0 := by decide +kernel

private theorem box27686_13_gram1138_run : box27686_13_gram1130_right.bind (run row27686Orientation.signs 5 0x3270923043a7a3717031) = box27686_13_gram1138_run0 :=
  box27686_13_gram1138_run0_eq

private def box27686_13_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1138_run0 0 0 1 7 (-55436766490184) false).map Grid.toRows)
private def box27686_13_gram1138_left : Option (Grid 12) := box27686_13_gram1138_leftRows.map Grid.ofRows
private theorem box27686_13_gram1138_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1138_run0 0 0 1 7 (-55436766490184) false = box27686_13_gram1138_left := by decide +kernel

private def box27686_13_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1138_run0 0 0 1 7 (-55436766490184) true).map Grid.toRows)
private def box27686_13_gram1138_right : Option (Grid 12) := box27686_13_gram1138_rightRows.map Grid.ofRows
private theorem box27686_13_gram1138_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1138_run0 0 0 1 7 (-55436766490184) true = box27686_13_gram1138_right := by decide +kernel

private def box27686_13_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1138_left.bind (run row27686Orientation.signs 12 0x637295719731327032a75073914375a1a371637143717031))).map Grid.toRows)
private def box27686_13_gram1139_run0 : Option (Grid 12) := box27686_13_gram1139_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1139_run0_eq : (box27686_13_gram1138_left.bind (run row27686Orientation.signs 12 0x637295719731327032a75073914375a1a371637143717031)) = box27686_13_gram1139_run0 := by decide +kernel

private theorem box27686_13_gram1139_run : box27686_13_gram1138_left.bind (run row27686Orientation.signs 12 0x637295719731327032a75073914375a1a371637143717031) = box27686_13_gram1139_run0 :=
  box27686_13_gram1139_run0_eq

private def box27686_13_gram1139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1139_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram1139_left : Option (Grid 12) := box27686_13_gram1139_leftRows.map Grid.ofRows
private theorem box27686_13_gram1139_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1139_run0 0 0 1 10 (148321177565173) false = box27686_13_gram1139_left := by decide +kernel

private def box27686_13_gram1139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1139_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram1139_right : Option (Grid 12) := box27686_13_gram1139_rightRows.map Grid.ofRows
private theorem box27686_13_gram1139_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1139_run0 0 0 1 10 (148321177565173) true = box27686_13_gram1139_right := by decide +kernel

private def box27686_13_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1139_left.bind (run row27686Orientation.signs 17 0x84a08493a0515031807353714031984084a743a7a67587a380a375a1a471a371a051))).map Grid.toRows)
private def box27686_13_gram1140_run0 : Option (Grid 12) := box27686_13_gram1140_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1140_run0_eq : (box27686_13_gram1139_left.bind (run row27686Orientation.signs 17 0x84a08493a0515031807353714031984084a743a7a67587a380a375a1a471a371a051)) = box27686_13_gram1140_run0 := by decide +kernel

private theorem box27686_13_gram1140_run : box27686_13_gram1139_left.bind (run row27686Orientation.signs 17 0x84a08493a0515031807353714031984084a743a7a67587a380a375a1a471a371a051) = box27686_13_gram1140_run0 :=
  box27686_13_gram1140_run0_eq

private def box27686_13_gram1140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1140_run0 0 0 3 7 (80585304225903) false).map Grid.toRows)
private def box27686_13_gram1140_left : Option (Grid 12) := box27686_13_gram1140_leftRows.map Grid.ofRows
private theorem box27686_13_gram1140_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1140_run0 0 0 3 7 (80585304225903) false = box27686_13_gram1140_left := by decide +kernel

private def box27686_13_gram1140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1140_run0 0 0 3 7 (80585304225903) true).map Grid.toRows)
private def box27686_13_gram1140_right : Option (Grid 12) := box27686_13_gram1140_rightRows.map Grid.ofRows
private theorem box27686_13_gram1140_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1140_run0 0 0 3 7 (80585304225903) true = box27686_13_gram1140_right := by decide +kernel

private def box27686_13_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1140_left.bind (run row27686Orientation.signs 32 0x98b696759783984387a184a19571862176219740213086b982a721a761a596a38193a2738273a65398439143904376929672635284718741403184a092a03270a940974043a732a787a380a384938193a273527391439043a072a37153714371703132709840))).map Grid.toRows)
private def box27686_13_gram1141_run0 : Option (Grid 12) := box27686_13_gram1141_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1141_run0_eq : (box27686_13_gram1140_left.bind (run row27686Orientation.signs 32 0x98b696759783984387a184a19571862176219740213086b982a721a761a596a38193a2738273a65398439143904376929672635284718741403184a092a03270a940974043a732a787a380a384938193a273527391439043a072a37153714371703132709840)) = box27686_13_gram1141_run0 := by decide +kernel

private def box27686_13_gram1141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1141_run0.bind (run row27686Orientation.signs 19 0x98b696759783984387a184a19571862176219740213086b982a721a761a596a38193a2738273))).map Grid.toRows)
private def box27686_13_gram1141_run32 : Option (Grid 12) := box27686_13_gram1141_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1141_run32_eq : (box27686_13_gram1141_run0.bind (run row27686Orientation.signs 19 0x98b696759783984387a184a19571862176219740213086b982a721a761a596a38193a2738273)) = box27686_13_gram1141_run32 := by decide +kernel

private theorem box27686_13_gram1141_run : box27686_13_gram1140_left.bind (run row27686Orientation.signs 51 0x98b696759783984387a184a19571862176219740213086b982a721a761a596a38193a2738273a65398439143904376929672635284718741403184a092a03270a940974043a732a787a380a384938193a273527391439043a072a37153714371703132709840) = box27686_13_gram1141_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b696759783984387a184a19571862176219740213086b982a721a761a596a38193a2738273a65398439143904376929672635284718741403184a092a03270a940974043a732a787a380a384938193a273527391439043a072a37153714371703132709840 box27686_13_gram1141_run0_eq (box27686_13_gram1141_run32_eq)

def box27686_13_gram1141 : Tree 12 := .close 51 0x98b696759783984387a184a19571862176219740213086b982a721a761a596a38193a2738273a65398439143904376929672635284718741403184a092a03270a940974043a732a787a380a384938193a273527391439043a072a37153714371703132709840
private theorem box27686_13_gram1141_checked : box27686_13_gram1141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1140_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1141_run (by decide +kernel)

private def box27686_13_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1140_right.bind (run row27686Orientation.signs 32 0x98b69675867597838573984387a184a1957187418621762184a09740213021a761a584938193a27382738073a653765398439143904363528571847143a732a787a35273a3715371703132709840))).map Grid.toRows)
private def box27686_13_gram1142_run0 : Option (Grid 12) := box27686_13_gram1142_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1142_run0_eq : (box27686_13_gram1140_right.bind (run row27686Orientation.signs 32 0x98b69675867597838573984387a184a1957187418621762184a09740213021a761a584938193a27382738073a653765398439143904363528571847143a732a787a35273a3715371703132709840)) = box27686_13_gram1142_run0 := by decide +kernel

private def box27686_13_gram1142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1142_run0.bind (run row27686Orientation.signs 7 0x98b69675867597838573984387a1))).map Grid.toRows)
private def box27686_13_gram1142_run32 : Option (Grid 12) := box27686_13_gram1142_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1142_run32_eq : (box27686_13_gram1142_run0.bind (run row27686Orientation.signs 7 0x98b69675867597838573984387a1)) = box27686_13_gram1142_run32 := by decide +kernel

private theorem box27686_13_gram1142_run : box27686_13_gram1140_right.bind (run row27686Orientation.signs 39 0x98b69675867597838573984387a184a1957187418621762184a09740213021a761a584938193a27382738073a653765398439143904363528571847143a732a787a35273a3715371703132709840) = box27686_13_gram1142_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b69675867597838573984387a184a1957187418621762184a09740213021a761a584938193a27382738073a653765398439143904363528571847143a732a787a35273a3715371703132709840 box27686_13_gram1142_run0_eq (box27686_13_gram1142_run32_eq)

def box27686_13_gram1142 : Tree 12 := .close 39 0x98b69675867597838573984387a184a1957187418621762184a09740213021a761a584938193a27382738073a653765398439143904363528571847143a732a787a35273a3715371703132709840
private theorem box27686_13_gram1142_checked : box27686_13_gram1142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1140_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1142_run (by decide +kernel)

def box27686_13_gram1140 : Tree 12 := .split 17 0x84a08493a0515031807353714031984084a743a7a67587a380a375a1a471a371a051 3 7 (80585304225903) box27686_13_gram1141 box27686_13_gram1142
private theorem box27686_13_gram1140_checked : box27686_13_gram1140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1139_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1140_run box27686_13_gram1140_left_eq box27686_13_gram1140_right_eq box27686_13_gram1141_checked box27686_13_gram1142_checked

private def box27686_13_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1139_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984097402130321086b984a721a761a5967587a3a2738273807370a2a37282a1a671a05150317621984097402130321061a52174a2738073954354715371427142314031a621213084a742a732a721a761a5a675a27387a175a1a471a371))).map Grid.toRows)
private def box27686_13_gram1143_run0 : Option (Grid 12) := box27686_13_gram1143_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1143_run0_eq : (box27686_13_gram1139_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984097402130321086b984a721a761a5967587a3a2738273807370a2a37282a1a671a05150317621984097402130321061a52174a2738073954354715371427142314031a621213084a742a732a721a761a5a675a27387a175a1a471a371)) = box27686_13_gram1143_run0 := by decide +kernel

private def box27686_13_gram1143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1143_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b66375967186217621984097402130321086b984a721a761a5967587a3a2738273807370a2a372))).map Grid.toRows)
private def box27686_13_gram1143_run32 : Option (Grid 12) := box27686_13_gram1143_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1143_run32_eq : (box27686_13_gram1143_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b66375967186217621984097402130321086b984a721a761a5967587a3a2738273807370a2a372)) = box27686_13_gram1143_run32 := by decide +kernel

private theorem box27686_13_gram1143_run : box27686_13_gram1139_right.bind (run row27686Orientation.signs 55 0x63b996b8b39898b66375967186217621984097402130321086b984a721a761a5967587a3a2738273807370a2a37282a1a671a05150317621984097402130321061a52174a2738073954354715371427142314031a621213084a742a732a721a761a5a675a27387a175a1a471a371) = box27686_13_gram1143_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63b996b8b39898b66375967186217621984097402130321086b984a721a761a5967587a3a2738273807370a2a37282a1a671a05150317621984097402130321061a52174a2738073954354715371427142314031a621213084a742a732a721a761a5a675a27387a175a1a471a371 box27686_13_gram1143_run0_eq (box27686_13_gram1143_run32_eq)

def box27686_13_gram1143 : Tree 12 := .close 55 0x63b996b8b39898b66375967186217621984097402130321086b984a721a761a5967587a3a2738273807370a2a37282a1a671a05150317621984097402130321061a52174a2738073954354715371427142314031a621213084a742a732a721a761a5a675a27387a175a1a471a371
private theorem box27686_13_gram1143_checked : box27686_13_gram1143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1139_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1143_run (by decide +kernel)

def box27686_13_gram1139 : Tree 12 := .split 12 0x637295719731327032a75073914375a1a371637143717031 1 10 (148321177565173) box27686_13_gram1140 box27686_13_gram1143
private theorem box27686_13_gram1139_checked : box27686_13_gram1139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1138_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1139_run box27686_13_gram1139_left_eq box27686_13_gram1139_right_eq box27686_13_gram1140_checked box27686_13_gram1143_checked

private def box27686_13_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1138_right.bind (run row27686Orientation.signs 32 0x8576867587a385a375a38573a382a3728732826176212130321086b996b821a798b6617582a3a2738273a37296718671762198a02130321021a761a587a3a2738073a372a62132a02130321021a761a587a3a273a372a62132a0a940213021a7a273a372a051503132a09740a273a073a372537197314031327032a7a27350739143a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_13_gram1144_run0 : Option (Grid 12) := box27686_13_gram1144_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1144_run0_eq : (box27686_13_gram1138_right.bind (run row27686Orientation.signs 32 0x8576867587a385a375a38573a382a3728732826176212130321086b996b821a798b6617582a3a2738273a37296718671762198a02130321021a761a587a3a2738073a372a62132a02130321021a761a587a3a273a372a62132a0a940213021a7a273a372a051503132a09740a273a073a372537197314031327032a7a27350739143a07287a175a1a471a37143717031)) = box27686_13_gram1144_run0 := by decide +kernel

private def box27686_13_gram1144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1144_run0.bind (run row27686Orientation.signs 32 0x8576867587a385a375a38573a382a3728732826176212130321086b996b821a798b6617582a3a2738273a37296718671762198a02130321021a761a587a3a2738073a372a62132a02130321021a761a5))).map Grid.toRows)
private def box27686_13_gram1144_run32 : Option (Grid 12) := box27686_13_gram1144_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1144_run32_eq : (box27686_13_gram1144_run0.bind (run row27686Orientation.signs 32 0x8576867587a385a375a38573a382a3728732826176212130321086b996b821a798b6617582a3a2738273a37296718671762198a02130321021a761a587a3a2738073a372a62132a02130321021a761a5)) = box27686_13_gram1144_run32 := by decide +kernel

private def box27686_13_gram1144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1144_run32.bind (run row27686Orientation.signs 8 0x8576867587a385a375a38573a382a372))).map Grid.toRows)
private def box27686_13_gram1144_run64 : Option (Grid 12) := box27686_13_gram1144_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1144_run64_eq : (box27686_13_gram1144_run32.bind (run row27686Orientation.signs 8 0x8576867587a385a375a38573a382a372)) = box27686_13_gram1144_run64 := by decide +kernel

private theorem box27686_13_gram1144_run : box27686_13_gram1138_right.bind (run row27686Orientation.signs 72 0x8576867587a385a375a38573a382a3728732826176212130321086b996b821a798b6617582a3a2738273a37296718671762198a02130321021a761a587a3a2738073a372a62132a02130321021a761a587a3a273a372a62132a0a940213021a7a273a372a051503132a09740a273a073a372537197314031327032a7a27350739143a07287a175a1a471a37143717031) = box27686_13_gram1144_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x8576867587a385a375a38573a382a3728732826176212130321086b996b821a798b6617582a3a2738273a37296718671762198a02130321021a761a587a3a2738073a372a62132a02130321021a761a587a3a273a372a62132a0a940213021a7a273a372a051503132a09740a273a073a372537197314031327032a7a27350739143a07287a175a1a471a37143717031 box27686_13_gram1144_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x8576867587a385a375a38573a382a3728732826176212130321086b996b821a798b6617582a3a2738273a37296718671762198a02130321021a761a587a3a2738073a372a62132a02130321021a761a5 box27686_13_gram1144_run32_eq (box27686_13_gram1144_run64_eq))

def box27686_13_gram1144 : Tree 12 := .close 72 0x8576867587a385a375a38573a382a3728732826176212130321086b996b821a798b6617582a3a2738273a37296718671762198a02130321021a761a587a3a2738073a372a62132a02130321021a761a587a3a273a372a62132a0a940213021a7a273a372a051503132a09740a273a073a372537197314031327032a7a27350739143a07287a175a1a471a37143717031
private theorem box27686_13_gram1144_checked : box27686_13_gram1144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1138_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1144_run (by decide +kernel)

def box27686_13_gram1138 : Tree 12 := .split 5 0x3270923043a7a3717031 1 7 (-55436766490184) box27686_13_gram1139 box27686_13_gram1144
private theorem box27686_13_gram1138_checked : box27686_13_gram1138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1130_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1138_run box27686_13_gram1138_left_eq box27686_13_gram1138_right_eq box27686_13_gram1139_checked box27686_13_gram1144_checked

def box27686_13_gram1130 : Tree 12 := .split 2 0x61a5a471 3 7 (74595369451563) box27686_13_gram1131 box27686_13_gram1138
theorem box27686_13_gram1130_checked : box27686_13_gram1130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1108_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1130_run box27686_13_gram1130_left_eq box27686_13_gram1130_right_eq box27686_13_gram1131_checked box27686_13_gram1138_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
