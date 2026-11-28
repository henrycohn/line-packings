module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1225_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_23_gram1241_run0 : Option (Grid 12) := box27686_23_gram1241_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1241_run0_eq : (box27686_23_gram1225_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_23_gram1241_run0 := by decide +kernel

private theorem box27686_23_gram1241_run : box27686_23_gram1225_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_23_gram1241_run0 :=
  box27686_23_gram1241_run0_eq

private def box27686_23_gram1241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1241_run0 0 0 1 7 (-37428029159915) false).map Grid.toRows)
private def box27686_23_gram1241_left : Option (Grid 12) := box27686_23_gram1241_leftRows.map Grid.ofRows
private theorem box27686_23_gram1241_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1241_run0 0 0 1 7 (-37428029159915) false = box27686_23_gram1241_left := by decide +kernel

private def box27686_23_gram1241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1241_run0 0 0 1 7 (-37428029159915) true).map Grid.toRows)
private def box27686_23_gram1241_right : Option (Grid 12) := box27686_23_gram1241_rightRows.map Grid.ofRows
private theorem box27686_23_gram1241_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1241_run0 0 0 1 7 (-37428029159915) true = box27686_23_gram1241_right := by decide +kernel

private def box27686_23_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1241_left.bind (run row27686Orientation.signs 8 0x4031327084a743a787a1a47143717031))).map Grid.toRows)
private def box27686_23_gram1242_run0 : Option (Grid 12) := box27686_23_gram1242_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1242_run0_eq : (box27686_23_gram1241_left.bind (run row27686Orientation.signs 8 0x4031327084a743a787a1a47143717031)) = box27686_23_gram1242_run0 := by decide +kernel

private theorem box27686_23_gram1242_run : box27686_23_gram1241_left.bind (run row27686Orientation.signs 8 0x4031327084a743a787a1a47143717031) = box27686_23_gram1242_run0 :=
  box27686_23_gram1242_run0_eq

private def box27686_23_gram1242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1242_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram1242_left : Option (Grid 12) := box27686_23_gram1242_leftRows.map Grid.ofRows
private theorem box27686_23_gram1242_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1242_run0 0 0 1 10 (105745263104631) false = box27686_23_gram1242_left := by decide +kernel

private def box27686_23_gram1242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1242_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram1242_right : Option (Grid 12) := box27686_23_gram1242_rightRows.map Grid.ofRows
private theorem box27686_23_gram1242_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1242_run0 0 0 1 10 (105745263104631) true = box27686_23_gram1242_right := by decide +kernel

private def box27686_23_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1242_left.bind (run row27686Orientation.signs 13 0x76536372534198405471537184a0a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_23_gram1243_run0 : Option (Grid 12) := box27686_23_gram1243_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1243_run0_eq : (box27686_23_gram1242_left.bind (run row27686Orientation.signs 13 0x76536372534198405471537184a0a073807387a175a1a471a371)) = box27686_23_gram1243_run0 := by decide +kernel

private theorem box27686_23_gram1243_run : box27686_23_gram1242_left.bind (run row27686Orientation.signs 13 0x76536372534198405471537184a0a073807387a175a1a471a371) = box27686_23_gram1243_run0 :=
  box27686_23_gram1243_run0_eq

private def box27686_23_gram1243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1243_run0 0 0 3 7 (83941262431810) false).map Grid.toRows)
private def box27686_23_gram1243_left : Option (Grid 12) := box27686_23_gram1243_leftRows.map Grid.ofRows
private theorem box27686_23_gram1243_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1243_run0 0 0 3 7 (83941262431810) false = box27686_23_gram1243_left := by decide +kernel

private def box27686_23_gram1243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1243_run0 0 0 3 7 (83941262431810) true).map Grid.toRows)
private def box27686_23_gram1243_right : Option (Grid 12) := box27686_23_gram1243_rightRows.map Grid.ofRows
private theorem box27686_23_gram1243_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1243_run0 0 0 3 7 (83941262431810) true = box27686_23_gram1243_right := by decide +kernel

private def box27686_23_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1243_left.bind (run row27686Orientation.signs 32 0x409898b69675975396718671957184719541762196b8617591749783807387a186217621984061a581939173a65376536352847191749783827352732173807387a184a1403132708493819391436372a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1244_run0 : Option (Grid 12) := box27686_23_gram1244_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1244_run0_eq : (box27686_23_gram1243_left.bind (run row27686Orientation.signs 32 0x409898b69675975396718671957184719541762196b8617591749783807387a186217621984061a581939173a65376536352847191749783827352732173807387a184a1403132708493819391436372a3715371437170313270)) = box27686_23_gram1244_run0 := by decide +kernel

private def box27686_23_gram1244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1244_run0.bind (run row27686Orientation.signs 13 0x409898b69675975396718671957184719541762196b861759174))).map Grid.toRows)
private def box27686_23_gram1244_run32 : Option (Grid 12) := box27686_23_gram1244_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1244_run32_eq : (box27686_23_gram1244_run0.bind (run row27686Orientation.signs 13 0x409898b69675975396718671957184719541762196b861759174)) = box27686_23_gram1244_run32 := by decide +kernel

private theorem box27686_23_gram1244_run : box27686_23_gram1243_left.bind (run row27686Orientation.signs 45 0x409898b69675975396718671957184719541762196b8617591749783807387a186217621984061a581939173a65376536352847191749783827352732173807387a184a1403132708493819391436372a3715371437170313270) = box27686_23_gram1244_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x409898b69675975396718671957184719541762196b8617591749783807387a186217621984061a581939173a65376536352847191749783827352732173807387a184a1403132708493819391436372a3715371437170313270 box27686_23_gram1244_run0_eq (box27686_23_gram1244_run32_eq)

def box27686_23_gram1244 : Tree 12 := .close 45 0x409898b69675975396718671957184719541762196b8617591749783807387a186217621984061a581939173a65376536352847191749783827352732173807387a184a1403132708493819391436372a3715371437170313270
private theorem box27686_23_gram1244_checked : box27686_23_gram1244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1243_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1244_run (by decide +kernel)

private def box27686_23_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1243_right.bind (run row27686Orientation.signs 32 0x827387a181939174978387a1819361a591749783a6537653635287a181936372917497837653637287a184a0819352732173807376539143637240313270a07376536372a371537143717031))).map Grid.toRows)
private def box27686_23_gram1245_run0 : Option (Grid 12) := box27686_23_gram1245_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1245_run0_eq : (box27686_23_gram1243_right.bind (run row27686Orientation.signs 32 0x827387a181939174978387a1819361a591749783a6537653635287a181936372917497837653637287a184a0819352732173807376539143637240313270a07376536372a371537143717031)) = box27686_23_gram1245_run0 := by decide +kernel

private def box27686_23_gram1245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1245_run0.bind (run row27686Orientation.signs 6 0x827387a181939174978387a1))).map Grid.toRows)
private def box27686_23_gram1245_run32 : Option (Grid 12) := box27686_23_gram1245_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1245_run32_eq : (box27686_23_gram1245_run0.bind (run row27686Orientation.signs 6 0x827387a181939174978387a1)) = box27686_23_gram1245_run32 := by decide +kernel

private theorem box27686_23_gram1245_run : box27686_23_gram1243_right.bind (run row27686Orientation.signs 38 0x827387a181939174978387a1819361a591749783a6537653635287a181936372917497837653637287a184a0819352732173807376539143637240313270a07376536372a371537143717031) = box27686_23_gram1245_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x827387a181939174978387a1819361a591749783a6537653635287a181936372917497837653637287a184a0819352732173807376539143637240313270a07376536372a371537143717031 box27686_23_gram1245_run0_eq (box27686_23_gram1245_run32_eq)

private def box27686_23_gram1245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1245_run32 0 0 1 7 (-43121131988642) false).map Grid.toRows)
private def box27686_23_gram1245_left : Option (Grid 12) := box27686_23_gram1245_leftRows.map Grid.ofRows
private theorem box27686_23_gram1245_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1245_run32 0 0 1 7 (-43121131988642) false = box27686_23_gram1245_left := by decide +kernel

private def box27686_23_gram1245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1245_run32 0 0 1 7 (-43121131988642) true).map Grid.toRows)
private def box27686_23_gram1245_right : Option (Grid 12) := box27686_23_gram1245_rightRows.map Grid.ofRows
private theorem box27686_23_gram1245_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1245_run32 0 0 1 7 (-43121131988642) true = box27686_23_gram1245_right := by decide +kernel

private def box27686_23_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1245_left.bind (run row27686Orientation.signs 31 0x98b69675867597838573984387a19671954197318731762184a096b861a581932173a0738073a6539843914375a1a47184715471a3715371437170318621))).map Grid.toRows)
private def box27686_23_gram1246_run0 : Option (Grid 12) := box27686_23_gram1246_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1246_run0_eq : (box27686_23_gram1245_left.bind (run row27686Orientation.signs 31 0x98b69675867597838573984387a19671954197318731762184a096b861a581932173a0738073a6539843914375a1a47184715471a3715371437170318621)) = box27686_23_gram1246_run0 := by decide +kernel

private theorem box27686_23_gram1246_run : box27686_23_gram1245_left.bind (run row27686Orientation.signs 31 0x98b69675867597838573984387a19671954197318731762184a096b861a581932173a0738073a6539843914375a1a47184715471a3715371437170318621) = box27686_23_gram1246_run0 :=
  box27686_23_gram1246_run0_eq

def box27686_23_gram1246 : Tree 12 := .close 31 0x98b69675867597838573984387a19671954197318731762184a096b861a581932173a0738073a6539843914375a1a47184715471a3715371437170318621
private theorem box27686_23_gram1246_checked : box27686_23_gram1246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1245_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1246_run (by decide +kernel)

private def box27686_23_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1245_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675978385739843635287a196718571537195419731762184a021a0327096b861a58193a27352732173a0738073a65398439143a072635287a175a1a47184715471a3715371437170318621))).map Grid.toRows)
private def box27686_23_gram1247_run0 : Option (Grid 12) := box27686_23_gram1247_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1247_run0_eq : (box27686_23_gram1245_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675978385739843635287a196718571537195419731762184a021a0327096b861a58193a27352732173a0738073a65398439143a072635287a175a1a47184715471a3715371437170318621)) = box27686_23_gram1247_run0 := by decide +kernel

private def box27686_23_gram1247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1247_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b696758675978385739843635287a1))).map Grid.toRows)
private def box27686_23_gram1247_run32 : Option (Grid 12) := box27686_23_gram1247_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1247_run32_eq : (box27686_23_gram1247_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b696758675978385739843635287a1)) = box27686_23_gram1247_run32 := by decide +kernel

private theorem box27686_23_gram1247_run : box27686_23_gram1245_right.bind (run row27686Orientation.signs 43 0x63b996b8b39898b696758675978385739843635287a196718571537195419731762184a021a0327096b861a58193a27352732173a0738073a65398439143a072635287a175a1a47184715471a3715371437170318621) = box27686_23_gram1247_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b696758675978385739843635287a196718571537195419731762184a021a0327096b861a58193a27352732173a0738073a65398439143a072635287a175a1a47184715471a3715371437170318621 box27686_23_gram1247_run0_eq (box27686_23_gram1247_run32_eq)

def box27686_23_gram1247 : Tree 12 := .close 43 0x63b996b8b39898b696758675978385739843635287a196718571537195419731762184a021a0327096b861a58193a27352732173a0738073a65398439143a072635287a175a1a47184715471a3715371437170318621
private theorem box27686_23_gram1247_checked : box27686_23_gram1247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1245_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1247_run (by decide +kernel)

def box27686_23_gram1245 : Tree 12 := .split 38 0x827387a181939174978387a1819361a591749783a6537653635287a181936372917497837653637287a184a0819352732173807376539143637240313270a07376536372a371537143717031 1 7 (-43121131988642) box27686_23_gram1246 box27686_23_gram1247
private theorem box27686_23_gram1245_checked : box27686_23_gram1245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1243_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1245_run box27686_23_gram1245_left_eq box27686_23_gram1245_right_eq box27686_23_gram1246_checked box27686_23_gram1247_checked

def box27686_23_gram1243 : Tree 12 := .split 13 0x76536372534198405471537184a0a073807387a175a1a471a371 3 7 (83941262431810) box27686_23_gram1244 box27686_23_gram1245
private theorem box27686_23_gram1243_checked : box27686_23_gram1243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1242_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1243_run box27686_23_gram1243_left_eq box27686_23_gram1243_right_eq box27686_23_gram1244_checked box27686_23_gram1245_checked

private def box27686_23_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1242_right.bind (run row27686Orientation.signs 10 0x5471403184a043a7a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_23_gram1248_run0 : Option (Grid 12) := box27686_23_gram1248_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1248_run0_eq : (box27686_23_gram1242_right.bind (run row27686Orientation.signs 10 0x5471403184a043a7a073807387a175a1a471a371)) = box27686_23_gram1248_run0 := by decide +kernel

private theorem box27686_23_gram1248_run : box27686_23_gram1242_right.bind (run row27686Orientation.signs 10 0x5471403184a043a7a073807387a175a1a471a371) = box27686_23_gram1248_run0 :=
  box27686_23_gram1248_run0_eq

private def box27686_23_gram1248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1248_run0 0 0 3 7 (83941262431810) false).map Grid.toRows)
private def box27686_23_gram1248_left : Option (Grid 12) := box27686_23_gram1248_leftRows.map Grid.ofRows
private theorem box27686_23_gram1248_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1248_run0 0 0 3 7 (83941262431810) false = box27686_23_gram1248_left := by decide +kernel

private def box27686_23_gram1248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1248_run0 0 0 3 7 (83941262431810) true).map Grid.toRows)
private def box27686_23_gram1248_right : Option (Grid 12) := box27686_23_gram1248_rightRows.map Grid.ofRows
private theorem box27686_23_gram1248_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1248_run0 0 0 3 7 (83941262431810) true = box27686_23_gram1248_right := by decide +kernel

private def box27686_23_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1248_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718671762196b8617586217621984061a5a62184a061a59783827380739753a6537653635287a1954184938193a273527321739143637240313270984043a787a3a073807376536372a072a371537143717031))).map Grid.toRows)
private def box27686_23_gram1249_run0 : Option (Grid 12) := box27686_23_gram1249_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1249_run0_eq : (box27686_23_gram1248_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718671762196b8617586217621984061a5a62184a061a59783827380739753a6537653635287a1954184938193a273527321739143637240313270984043a787a3a073807376536372a072a371537143717031)) = box27686_23_gram1249_run0 := by decide +kernel

private def box27686_23_gram1249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1249_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b6637596718671762196b8617586217621984061a5a621))).map Grid.toRows)
private def box27686_23_gram1249_run32 : Option (Grid 12) := box27686_23_gram1249_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1249_run32_eq : (box27686_23_gram1249_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b6637596718671762196b8617586217621984061a5a621)) = box27686_23_gram1249_run32 := by decide +kernel

private theorem box27686_23_gram1249_run : box27686_23_gram1248_left.bind (run row27686Orientation.signs 47 0x63b996b8b39898b6637596718671762196b8617586217621984061a5a62184a061a59783827380739753a6537653635287a1954184938193a273527321739143637240313270984043a787a3a073807376536372a072a371537143717031) = box27686_23_gram1249_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63b996b8b39898b6637596718671762196b8617586217621984061a5a62184a061a59783827380739753a6537653635287a1954184938193a273527321739143637240313270984043a787a3a073807376536372a072a371537143717031 box27686_23_gram1249_run0_eq (box27686_23_gram1249_run32_eq)

def box27686_23_gram1249 : Tree 12 := .close 47 0x63b996b8b39898b6637596718671762196b8617586217621984061a5a62184a061a59783827380739753a6537653635287a1954184938193a273527321739143637240313270984043a787a3a073807376536372a072a371537143717031
private theorem box27686_23_gram1249_checked : box27686_23_gram1249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1248_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1249_run (by decide +kernel)

private def box27686_23_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1248_right.bind (run row27686Orientation.signs 18 0x6372765363727653984084935273807340313270984043a787a36372a371537143717031))).map Grid.toRows)
private def box27686_23_gram1250_run0 : Option (Grid 12) := box27686_23_gram1250_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1250_run0_eq : (box27686_23_gram1248_right.bind (run row27686Orientation.signs 18 0x6372765363727653984084935273807340313270984043a787a36372a371537143717031)) = box27686_23_gram1250_run0 := by decide +kernel

private theorem box27686_23_gram1250_run : box27686_23_gram1248_right.bind (run row27686Orientation.signs 18 0x6372765363727653984084935273807340313270984043a787a36372a371537143717031) = box27686_23_gram1250_run0 :=
  box27686_23_gram1250_run0_eq

private def box27686_23_gram1250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1250_run0 0 0 1 7 (-43121131988642) false).map Grid.toRows)
private def box27686_23_gram1250_left : Option (Grid 12) := box27686_23_gram1250_leftRows.map Grid.ofRows
private theorem box27686_23_gram1250_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1250_run0 0 0 1 7 (-43121131988642) false = box27686_23_gram1250_left := by decide +kernel

private def box27686_23_gram1250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1250_run0 0 0 1 7 (-43121131988642) true).map Grid.toRows)
private def box27686_23_gram1250_right : Option (Grid 12) := box27686_23_gram1250_rightRows.map Grid.ofRows
private theorem box27686_23_gram1250_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1250_run0 0 0 1 7 (-43121131988642) true = box27686_23_gram1250_right := by decide +kernel

private def box27686_23_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1250_left.bind (run row27686Orientation.signs 32 0x409898b6967586759783857380739843904387a1867195718571954197314031762184a021a061a587a38193a2732173a0738073a65376539143a072635275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_23_gram1251_run0 : Option (Grid 12) := box27686_23_gram1251_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1251_run0_eq : (box27686_23_gram1250_left.bind (run row27686Orientation.signs 32 0x409898b6967586759783857380739843904387a1867195718571954197314031762184a021a061a587a38193a2732173a0738073a65376539143a072635275a1a4715471a371537143717031)) = box27686_23_gram1251_run0 := by decide +kernel

private def box27686_23_gram1251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1251_run0.bind (run row27686Orientation.signs 6 0x409898b69675867597838573))).map Grid.toRows)
private def box27686_23_gram1251_run32 : Option (Grid 12) := box27686_23_gram1251_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1251_run32_eq : (box27686_23_gram1251_run0.bind (run row27686Orientation.signs 6 0x409898b69675867597838573)) = box27686_23_gram1251_run32 := by decide +kernel

private theorem box27686_23_gram1251_run : box27686_23_gram1250_left.bind (run row27686Orientation.signs 38 0x409898b6967586759783857380739843904387a1867195718571954197314031762184a021a061a587a38193a2732173a0738073a65376539143a072635275a1a4715471a371537143717031) = box27686_23_gram1251_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x409898b6967586759783857380739843904387a1867195718571954197314031762184a021a061a587a38193a2732173a0738073a65376539143a072635275a1a4715471a371537143717031 box27686_23_gram1251_run0_eq (box27686_23_gram1251_run32_eq)

def box27686_23_gram1251 : Tree 12 := .close 38 0x409898b6967586759783857380739843904387a1867195718571954197314031762184a021a061a587a38193a2732173a0738073a65376539143a072635275a1a4715471a371537143717031
private theorem box27686_23_gram1251_checked : box27686_23_gram1251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1250_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1251_run (by decide +kernel)

private def box27686_23_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1250_right.bind (run row27686Orientation.signs 31 0x98b6967586719541762196b886a561a598a3978385732173a6539843635284a03270a94087a35273a07391439043a07275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_23_gram1252_run0 : Option (Grid 12) := box27686_23_gram1252_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1252_run0_eq : (box27686_23_gram1250_right.bind (run row27686Orientation.signs 31 0x98b6967586719541762196b886a561a598a3978385732173a6539843635284a03270a94087a35273a07391439043a07275a1a4715471a371537143717031)) = box27686_23_gram1252_run0 := by decide +kernel

private theorem box27686_23_gram1252_run : box27686_23_gram1250_right.bind (run row27686Orientation.signs 31 0x98b6967586719541762196b886a561a598a3978385732173a6539843635284a03270a94087a35273a07391439043a07275a1a4715471a371537143717031) = box27686_23_gram1252_run0 :=
  box27686_23_gram1252_run0_eq

def box27686_23_gram1252 : Tree 12 := .close 31 0x98b6967586719541762196b886a561a598a3978385732173a6539843635284a03270a94087a35273a07391439043a07275a1a4715471a371537143717031
private theorem box27686_23_gram1252_checked : box27686_23_gram1252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1250_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1252_run (by decide +kernel)

def box27686_23_gram1250 : Tree 12 := .split 18 0x6372765363727653984084935273807340313270984043a787a36372a371537143717031 1 7 (-43121131988642) box27686_23_gram1251 box27686_23_gram1252
private theorem box27686_23_gram1250_checked : box27686_23_gram1250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1248_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1250_run box27686_23_gram1250_left_eq box27686_23_gram1250_right_eq box27686_23_gram1251_checked box27686_23_gram1252_checked

def box27686_23_gram1248 : Tree 12 := .split 10 0x5471403184a043a7a073807387a175a1a471a371 3 7 (83941262431810) box27686_23_gram1249 box27686_23_gram1250
private theorem box27686_23_gram1248_checked : box27686_23_gram1248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1242_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1248_run box27686_23_gram1248_left_eq box27686_23_gram1248_right_eq box27686_23_gram1249_checked box27686_23_gram1250_checked

def box27686_23_gram1242 : Tree 12 := .split 8 0x4031327084a743a787a1a47143717031 1 10 (105745263104631) box27686_23_gram1243 box27686_23_gram1248
private theorem box27686_23_gram1242_checked : box27686_23_gram1242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1241_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1242_run box27686_23_gram1242_left_eq box27686_23_gram1242_right_eq box27686_23_gram1243_checked box27686_23_gram1248_checked

private def box27686_23_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1241_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_23_gram1253_run0 : Option (Grid 12) := box27686_23_gram1253_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1253_run0_eq : (box27686_23_gram1241_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_23_gram1253_run0 := by decide +kernel

private theorem box27686_23_gram1253_run : box27686_23_gram1241_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_23_gram1253_run0 :=
  box27686_23_gram1253_run0_eq

private def box27686_23_gram1253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1253_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram1253_left : Option (Grid 12) := box27686_23_gram1253_leftRows.map Grid.ofRows
private theorem box27686_23_gram1253_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1253_run0 0 0 1 10 (105745263104631) false = box27686_23_gram1253_left := by decide +kernel

private def box27686_23_gram1253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1253_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram1253_right : Option (Grid 12) := box27686_23_gram1253_rightRows.map Grid.ofRows
private theorem box27686_23_gram1253_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1253_run0 0 0 1 10 (105745263104631) true = box27686_23_gram1253_right := by decide +kernel

private def box27686_23_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1253_left.bind (run row27686Orientation.signs 6 0x8173547187a175a154a1a471))).map Grid.toRows)
private def box27686_23_gram1254_run0 : Option (Grid 12) := box27686_23_gram1254_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1254_run0_eq : (box27686_23_gram1253_left.bind (run row27686Orientation.signs 6 0x8173547187a175a154a1a471)) = box27686_23_gram1254_run0 := by decide +kernel

private theorem box27686_23_gram1254_run : box27686_23_gram1253_left.bind (run row27686Orientation.signs 6 0x8173547187a175a154a1a471) = box27686_23_gram1254_run0 :=
  box27686_23_gram1254_run0_eq

private def box27686_23_gram1254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1254_run0 0 0 3 7 (83941262431810) false).map Grid.toRows)
private def box27686_23_gram1254_left : Option (Grid 12) := box27686_23_gram1254_leftRows.map Grid.ofRows
private theorem box27686_23_gram1254_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1254_run0 0 0 3 7 (83941262431810) false = box27686_23_gram1254_left := by decide +kernel

private def box27686_23_gram1254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1254_run0 0 0 3 7 (83941262431810) true).map Grid.toRows)
private def box27686_23_gram1254_right : Option (Grid 12) := box27686_23_gram1254_rightRows.map Grid.ofRows
private theorem box27686_23_gram1254_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1254_run0 0 0 3 7 (83941262431810) true = box27686_23_gram1254_right := by decide +kernel

private def box27686_23_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1254_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621983086b996b898b66175807396718671762196b86175978387a1867176219830617581738073975387a19541762161a581732173a65376539143635287a13270632043a752738173607287a1a371537170313270))).map Grid.toRows)
private def box27686_23_gram1255_run0 : Option (Grid 12) := box27686_23_gram1255_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1255_run0_eq : (box27686_23_gram1254_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621983086b996b898b66175807396718671762196b86175978387a1867176219830617581738073975387a19541762161a581732173a65376539143635287a13270632043a752738173607287a1a371537170313270)) = box27686_23_gram1255_run0 := by decide +kernel

private def box27686_23_gram1255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1255_run0.bind (run row27686Orientation.signs 16 0x86b996b898b6967186717621983086b996b898b66175807396718671762196b8))).map Grid.toRows)
private def box27686_23_gram1255_run32 : Option (Grid 12) := box27686_23_gram1255_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1255_run32_eq : (box27686_23_gram1255_run0.bind (run row27686Orientation.signs 16 0x86b996b898b6967186717621983086b996b898b66175807396718671762196b8)) = box27686_23_gram1255_run32 := by decide +kernel

private theorem box27686_23_gram1255_run : box27686_23_gram1254_left.bind (run row27686Orientation.signs 48 0x86b996b898b6967186717621983086b996b898b66175807396718671762196b86175978387a1867176219830617581738073975387a19541762161a581732173a65376539143635287a13270632043a752738173607287a1a371537170313270) = box27686_23_gram1255_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x86b996b898b6967186717621983086b996b898b66175807396718671762196b86175978387a1867176219830617581738073975387a19541762161a581732173a65376539143635287a13270632043a752738173607287a1a371537170313270 box27686_23_gram1255_run0_eq (box27686_23_gram1255_run32_eq)

def box27686_23_gram1255 : Tree 12 := .close 48 0x86b996b898b6967186717621983086b996b898b66175807396718671762196b86175978387a1867176219830617581738073975387a19541762161a581732173a65376539143635287a13270632043a752738173607287a1a371537170313270
private theorem box27686_23_gram1255_checked : box27686_23_gram1255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1254_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1255_run (by decide +kernel)

private def box27686_23_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1254_right.bind (run row27686Orientation.signs 32 0x60828072607270627681608186718261762186b996b898b6617587a1967186717621984096b86175978382738173807387a1867176219840617581738073975387a19541762184a08490983061a5817321738073a65376539143635287a1405150313270632043a752738173a0735073a072607287a1a371537170313270))).map Grid.toRows)
private def box27686_23_gram1256_run0 : Option (Grid 12) := box27686_23_gram1256_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1256_run0_eq : (box27686_23_gram1254_right.bind (run row27686Orientation.signs 32 0x60828072607270627681608186718261762186b996b898b6617587a1967186717621984096b86175978382738173807387a1867176219840617581738073975387a19541762184a08490983061a5817321738073a65376539143635287a1405150313270632043a752738173a0735073a072607287a1a371537170313270)) = box27686_23_gram1256_run0 := by decide +kernel

private def box27686_23_gram1256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1256_run0.bind (run row27686Orientation.signs 31 0x60828072607270627681608186718261762186b996b898b6617587a1967186717621984096b86175978382738173807387a1867176219840617581738073))).map Grid.toRows)
private def box27686_23_gram1256_run32 : Option (Grid 12) := box27686_23_gram1256_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1256_run32_eq : (box27686_23_gram1256_run0.bind (run row27686Orientation.signs 31 0x60828072607270627681608186718261762186b996b898b6617587a1967186717621984096b86175978382738173807387a1867176219840617581738073)) = box27686_23_gram1256_run32 := by decide +kernel

private theorem box27686_23_gram1256_run : box27686_23_gram1254_right.bind (run row27686Orientation.signs 63 0x60828072607270627681608186718261762186b996b898b6617587a1967186717621984096b86175978382738173807387a1867176219840617581738073975387a19541762184a08490983061a5817321738073a65376539143635287a1405150313270632043a752738173a0735073a072607287a1a371537170313270) = box27686_23_gram1256_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x60828072607270627681608186718261762186b996b898b6617587a1967186717621984096b86175978382738173807387a1867176219840617581738073975387a19541762184a08490983061a5817321738073a65376539143635287a1405150313270632043a752738173a0735073a072607287a1a371537170313270 box27686_23_gram1256_run0_eq (box27686_23_gram1256_run32_eq)

def box27686_23_gram1256 : Tree 12 := .close 63 0x60828072607270627681608186718261762186b996b898b6617587a1967186717621984096b86175978382738173807387a1867176219840617581738073975387a19541762184a08490983061a5817321738073a65376539143635287a1405150313270632043a752738173a0735073a072607287a1a371537170313270
private theorem box27686_23_gram1256_checked : box27686_23_gram1256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1254_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1256_run (by decide +kernel)

def box27686_23_gram1254 : Tree 12 := .split 6 0x8173547187a175a154a1a471 3 7 (83941262431810) box27686_23_gram1255 box27686_23_gram1256
private theorem box27686_23_gram1254_checked : box27686_23_gram1254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1253_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1254_run box27686_23_gram1254_left_eq box27686_23_gram1254_right_eq box27686_23_gram1255_checked box27686_23_gram1256_checked

private def box27686_23_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1253_right.bind (run row27686Orientation.signs 6 0x547187a375a154a1a471a371))).map Grid.toRows)
private def box27686_23_gram1257_run0 : Option (Grid 12) := box27686_23_gram1257_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1257_run0_eq : (box27686_23_gram1253_right.bind (run row27686Orientation.signs 6 0x547187a375a154a1a471a371)) = box27686_23_gram1257_run0 := by decide +kernel

private theorem box27686_23_gram1257_run : box27686_23_gram1253_right.bind (run row27686Orientation.signs 6 0x547187a375a154a1a471a371) = box27686_23_gram1257_run0 :=
  box27686_23_gram1257_run0_eq

private def box27686_23_gram1257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1257_run0 0 0 3 7 (83941262431810) false).map Grid.toRows)
private def box27686_23_gram1257_left : Option (Grid 12) := box27686_23_gram1257_leftRows.map Grid.ofRows
private theorem box27686_23_gram1257_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1257_run0 0 0 3 7 (83941262431810) false = box27686_23_gram1257_left := by decide +kernel

private def box27686_23_gram1257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1257_run0 0 0 3 7 (83941262431810) true).map Grid.toRows)
private def box27686_23_gram1257_right : Option (Grid 12) := box27686_23_gram1257_rightRows.map Grid.ofRows
private theorem box27686_23_gram1257_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1257_run0 0 0 3 7 (83941262431810) true = box27686_23_gram1257_right := by decide +kernel

private def box27686_23_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1257_left.bind (run row27686Orientation.signs 32 0x826186b996b898b66175967186717621984096b86175978382738173807387a184a1867176219840617581738073975387a184a19541762184a061a5817321738073a65376539143635287a18471405150313270632043a787a352738173a0735073a072607287a1a371537170313270))).map Grid.toRows)
private def box27686_23_gram1258_run0 : Option (Grid 12) := box27686_23_gram1258_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1258_run0_eq : (box27686_23_gram1257_left.bind (run row27686Orientation.signs 32 0x826186b996b898b66175967186717621984096b86175978382738173807387a184a1867176219840617581738073975387a184a19541762184a061a5817321738073a65376539143635287a18471405150313270632043a787a352738173a0735073a072607287a1a371537170313270)) = box27686_23_gram1258_run0 := by decide +kernel

private def box27686_23_gram1258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1258_run0.bind (run row27686Orientation.signs 24 0x826186b996b898b66175967186717621984096b86175978382738173807387a184a18671762198406175817380739753))).map Grid.toRows)
private def box27686_23_gram1258_run32 : Option (Grid 12) := box27686_23_gram1258_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1258_run32_eq : (box27686_23_gram1258_run0.bind (run row27686Orientation.signs 24 0x826186b996b898b66175967186717621984096b86175978382738173807387a184a18671762198406175817380739753)) = box27686_23_gram1258_run32 := by decide +kernel

private theorem box27686_23_gram1258_run : box27686_23_gram1257_left.bind (run row27686Orientation.signs 56 0x826186b996b898b66175967186717621984096b86175978382738173807387a184a1867176219840617581738073975387a184a19541762184a061a5817321738073a65376539143635287a18471405150313270632043a787a352738173a0735073a072607287a1a371537170313270) = box27686_23_gram1258_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x826186b996b898b66175967186717621984096b86175978382738173807387a184a1867176219840617581738073975387a184a19541762184a061a5817321738073a65376539143635287a18471405150313270632043a787a352738173a0735073a072607287a1a371537170313270 box27686_23_gram1258_run0_eq (box27686_23_gram1258_run32_eq)

def box27686_23_gram1258 : Tree 12 := .close 56 0x826186b996b898b66175967186717621984096b86175978382738173807387a184a1867176219840617581738073975387a184a19541762184a061a5817321738073a65376539143635287a18471405150313270632043a787a352738173a0735073a072607287a1a371537170313270
private theorem box27686_23_gram1258_checked : box27686_23_gram1258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1257_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1258_run (by decide +kernel)

private def box27686_23_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1257_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175967186717621984096b86175817387a18671762184a09840617581738073975387a19541762184a0974061a52173a65376539143635240313270632084a743a787a35273a0738073a0726072a371537170313270))).map Grid.toRows)
private def box27686_23_gram1259_run0 : Option (Grid 12) := box27686_23_gram1259_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1259_run0_eq : (box27686_23_gram1257_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175967186717621984096b86175817387a18671762184a09840617581738073975387a19541762184a0974061a52173a65376539143635240313270632084a743a787a35273a0738073a0726072a371537170313270)) = box27686_23_gram1259_run0 := by decide +kernel

private def box27686_23_gram1259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1259_run0.bind (run row27686Orientation.signs 17 0x70627681608186b996b898b66175967186717621984096b86175817387a186717621))).map Grid.toRows)
private def box27686_23_gram1259_run32 : Option (Grid 12) := box27686_23_gram1259_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1259_run32_eq : (box27686_23_gram1259_run0.bind (run row27686Orientation.signs 17 0x70627681608186b996b898b66175967186717621984096b86175817387a186717621)) = box27686_23_gram1259_run32 := by decide +kernel

private theorem box27686_23_gram1259_run : box27686_23_gram1257_right.bind (run row27686Orientation.signs 49 0x70627681608186b996b898b66175967186717621984096b86175817387a18671762184a09840617581738073975387a19541762184a0974061a52173a65376539143635240313270632084a743a787a35273a0738073a0726072a371537170313270) = box27686_23_gram1259_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x70627681608186b996b898b66175967186717621984096b86175817387a18671762184a09840617581738073975387a19541762184a0974061a52173a65376539143635240313270632084a743a787a35273a0738073a0726072a371537170313270 box27686_23_gram1259_run0_eq (box27686_23_gram1259_run32_eq)

def box27686_23_gram1259 : Tree 12 := .close 49 0x70627681608186b996b898b66175967186717621984096b86175817387a18671762184a09840617581738073975387a19541762184a0974061a52173a65376539143635240313270632084a743a787a35273a0738073a0726072a371537170313270
private theorem box27686_23_gram1259_checked : box27686_23_gram1259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1257_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1259_run (by decide +kernel)

def box27686_23_gram1257 : Tree 12 := .split 6 0x547187a375a154a1a471a371 3 7 (83941262431810) box27686_23_gram1258 box27686_23_gram1259
private theorem box27686_23_gram1257_checked : box27686_23_gram1257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1253_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1257_run box27686_23_gram1257_left_eq box27686_23_gram1257_right_eq box27686_23_gram1258_checked box27686_23_gram1259_checked

def box27686_23_gram1253 : Tree 12 := .split 1 0x7031 1 10 (105745263104631) box27686_23_gram1254 box27686_23_gram1257
private theorem box27686_23_gram1253_checked : box27686_23_gram1253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1241_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1253_run box27686_23_gram1253_left_eq box27686_23_gram1253_right_eq box27686_23_gram1254_checked box27686_23_gram1257_checked

def box27686_23_gram1241 : Tree 12 := .split 2 0x87a3a371 1 7 (-37428029159915) box27686_23_gram1242 box27686_23_gram1253
theorem box27686_23_gram1241_checked : box27686_23_gram1241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1225_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1241_run box27686_23_gram1241_left_eq box27686_23_gram1241_right_eq box27686_23_gram1242_checked box27686_23_gram1253_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
