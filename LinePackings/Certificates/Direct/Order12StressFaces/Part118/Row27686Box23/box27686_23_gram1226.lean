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
private theorem box27686_23_gram1226_run : box27686_23_gram1225_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1225_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1225_left

private def box27686_23_gram1226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1225_left 0 0 1 7 (-37428029159915) false).map Grid.toRows)
private def box27686_23_gram1226_left : Option (Grid 12) := box27686_23_gram1226_leftRows.map Grid.ofRows
private theorem box27686_23_gram1226_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1225_left 0 0 1 7 (-37428029159915) false = box27686_23_gram1226_left := by decide +kernel

private def box27686_23_gram1226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1225_left 0 0 1 7 (-37428029159915) true).map Grid.toRows)
private def box27686_23_gram1226_right : Option (Grid 12) := box27686_23_gram1226_rightRows.map Grid.ofRows
private theorem box27686_23_gram1226_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1225_left 0 0 1 7 (-37428029159915) true = box27686_23_gram1226_right := by decide +kernel

private def box27686_23_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1226_left.bind (run row27686Orientation.signs 10 0x9143637243714031327043a7a072a471a3717031))).map Grid.toRows)
private def box27686_23_gram1227_run0 : Option (Grid 12) := box27686_23_gram1227_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1227_run0_eq : (box27686_23_gram1226_left.bind (run row27686Orientation.signs 10 0x9143637243714031327043a7a072a471a3717031)) = box27686_23_gram1227_run0 := by decide +kernel

private theorem box27686_23_gram1227_run : box27686_23_gram1226_left.bind (run row27686Orientation.signs 10 0x9143637243714031327043a7a072a471a3717031) = box27686_23_gram1227_run0 :=
  box27686_23_gram1227_run0_eq

private def box27686_23_gram1227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1227_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram1227_left : Option (Grid 12) := box27686_23_gram1227_leftRows.map Grid.ofRows
private theorem box27686_23_gram1227_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1227_run0 0 0 1 10 (105745263104631) false = box27686_23_gram1227_left := by decide +kernel

private def box27686_23_gram1227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1227_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram1227_right : Option (Grid 12) := box27686_23_gram1227_rightRows.map Grid.ofRows
private theorem box27686_23_gram1227_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1227_run0 0 0 1 10 (105745263104631) true = box27686_23_gram1227_right := by decide +kernel

private def box27686_23_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1227_left.bind (run row27686Orientation.signs 18 0x87a18193984084a153418173637287a1547184a084a78173a0738073765387a175a1a471))).map Grid.toRows)
private def box27686_23_gram1228_run0 : Option (Grid 12) := box27686_23_gram1228_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1228_run0_eq : (box27686_23_gram1227_left.bind (run row27686Orientation.signs 18 0x87a18193984084a153418173637287a1547184a084a78173a0738073765387a175a1a471)) = box27686_23_gram1228_run0 := by decide +kernel

private theorem box27686_23_gram1228_run : box27686_23_gram1227_left.bind (run row27686Orientation.signs 18 0x87a18193984084a153418173637287a1547184a084a78173a0738073765387a175a1a471) = box27686_23_gram1228_run0 :=
  box27686_23_gram1228_run0_eq

private def box27686_23_gram1228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1228_run0 0 0 3 7 (72105086089915) false).map Grid.toRows)
private def box27686_23_gram1228_left : Option (Grid 12) := box27686_23_gram1228_leftRows.map Grid.ofRows
private theorem box27686_23_gram1228_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1228_run0 0 0 3 7 (72105086089915) false = box27686_23_gram1228_left := by decide +kernel

private def box27686_23_gram1228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1228_run0 0 0 3 7 (72105086089915) true).map Grid.toRows)
private def box27686_23_gram1228_right : Option (Grid 12) := box27686_23_gram1228_rightRows.map Grid.ofRows
private theorem box27686_23_gram1228_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1228_run0 0 0 3 7 (72105086089915) true = box27686_23_gram1228_right := by decide +kernel

private def box27686_23_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1228_left.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b86175819382739173807387a19671973186217621984061a5917497838273817321738073a6537653635287a18471403132708493527381739143a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1229_run0 : Option (Grid 12) := box27686_23_gram1229_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1229_run0_eq : (box27686_23_gram1228_left.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b86175819382739173807387a19671973186217621984061a5917497838273817321738073a6537653635287a18471403132708493527381739143a3715371437170313270)) = box27686_23_gram1229_run0 := by decide +kernel

private def box27686_23_gram1229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1229_run0.bind (run row27686Orientation.signs 12 0x6082807260727681608186718261762186b996b861758193))).map Grid.toRows)
private def box27686_23_gram1229_run32 : Option (Grid 12) := box27686_23_gram1229_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1229_run32_eq : (box27686_23_gram1229_run0.bind (run row27686Orientation.signs 12 0x6082807260727681608186718261762186b996b861758193)) = box27686_23_gram1229_run32 := by decide +kernel

private theorem box27686_23_gram1229_run : box27686_23_gram1228_left.bind (run row27686Orientation.signs 44 0x6082807260727681608186718261762186b996b86175819382739173807387a19671973186217621984061a5917497838273817321738073a6537653635287a18471403132708493527381739143a3715371437170313270) = box27686_23_gram1229_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x6082807260727681608186718261762186b996b86175819382739173807387a19671973186217621984061a5917497838273817321738073a6537653635287a18471403132708493527381739143a3715371437170313270 box27686_23_gram1229_run0_eq (box27686_23_gram1229_run32_eq)

def box27686_23_gram1229 : Tree 12 := .close 44 0x6082807260727681608186718261762186b996b86175819382739173807387a19671973186217621984061a5917497838273817321738073a6537653635287a18471403132708493527381739143a3715371437170313270
private theorem box27686_23_gram1229_checked : box27686_23_gram1229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1228_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1229_run (by decide +kernel)

private def box27686_23_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1228_right.bind (run row27686Orientation.signs 32 0x98b6967186717621984096b8617581938471973186217621984061a591749783827321738073a6537653635287a184715341403132708493819352739143a371537143717031))).map Grid.toRows)
private def box27686_23_gram1230_run0 : Option (Grid 12) := box27686_23_gram1230_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1230_run0_eq : (box27686_23_gram1228_right.bind (run row27686Orientation.signs 32 0x98b6967186717621984096b8617581938471973186217621984061a591749783827321738073a6537653635287a184715341403132708493819352739143a371537143717031)) = box27686_23_gram1230_run0 := by decide +kernel

private def box27686_23_gram1230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1230_run0.bind (run row27686Orientation.signs 3 0x98b696718671))).map Grid.toRows)
private def box27686_23_gram1230_run32 : Option (Grid 12) := box27686_23_gram1230_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1230_run32_eq : (box27686_23_gram1230_run0.bind (run row27686Orientation.signs 3 0x98b696718671)) = box27686_23_gram1230_run32 := by decide +kernel

private theorem box27686_23_gram1230_run : box27686_23_gram1228_right.bind (run row27686Orientation.signs 35 0x98b6967186717621984096b8617581938471973186217621984061a591749783827321738073a6537653635287a184715341403132708493819352739143a371537143717031) = box27686_23_gram1230_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x98b6967186717621984096b8617581938471973186217621984061a591749783827321738073a6537653635287a184715341403132708493819352739143a371537143717031 box27686_23_gram1230_run0_eq (box27686_23_gram1230_run32_eq)

def box27686_23_gram1230 : Tree 12 := .close 35 0x98b6967186717621984096b8617581938471973186217621984061a591749783827321738073a6537653635287a184715341403132708493819352739143a371537143717031
private theorem box27686_23_gram1230_checked : box27686_23_gram1230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1228_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1230_run (by decide +kernel)

def box27686_23_gram1228 : Tree 12 := .split 18 0x87a18193984084a153418173637287a1547184a084a78173a0738073765387a175a1a471 3 7 (72105086089915) box27686_23_gram1229 box27686_23_gram1230
private theorem box27686_23_gram1228_checked : box27686_23_gram1228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1227_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1228_run box27686_23_gram1228_left_eq box27686_23_gram1228_right_eq box27686_23_gram1229_checked box27686_23_gram1230_checked

private def box27686_23_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1227_right.bind (run row27686Orientation.signs 32 0x84a1819384a09840807387a184a08193807387a19840819384a09840807387a181939840849384a098408073914363725471403184a743a787a3a073765387a175a1a471a371))).map Grid.toRows)
private def box27686_23_gram1231_run0 : Option (Grid 12) := box27686_23_gram1231_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1231_run0_eq : (box27686_23_gram1227_right.bind (run row27686Orientation.signs 32 0x84a1819384a09840807387a184a08193807387a19840819384a09840807387a181939840849384a098408073914363725471403184a743a787a3a073765387a175a1a471a371)) = box27686_23_gram1231_run0 := by decide +kernel

private def box27686_23_gram1231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1231_run0.bind (run row27686Orientation.signs 3 0x84a1819384a0))).map Grid.toRows)
private def box27686_23_gram1231_run32 : Option (Grid 12) := box27686_23_gram1231_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1231_run32_eq : (box27686_23_gram1231_run0.bind (run row27686Orientation.signs 3 0x84a1819384a0)) = box27686_23_gram1231_run32 := by decide +kernel

private theorem box27686_23_gram1231_run : box27686_23_gram1227_right.bind (run row27686Orientation.signs 35 0x84a1819384a09840807387a184a08193807387a19840819384a09840807387a181939840849384a098408073914363725471403184a743a787a3a073765387a175a1a471a371) = box27686_23_gram1231_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x84a1819384a09840807387a184a08193807387a19840819384a09840807387a181939840849384a098408073914363725471403184a743a787a3a073765387a175a1a471a371 box27686_23_gram1231_run0_eq (box27686_23_gram1231_run32_eq)

private def box27686_23_gram1231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1231_run32 0 0 3 7 (72105086089915) false).map Grid.toRows)
private def box27686_23_gram1231_left : Option (Grid 12) := box27686_23_gram1231_leftRows.map Grid.ofRows
private theorem box27686_23_gram1231_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1231_run32 0 0 3 7 (72105086089915) false = box27686_23_gram1231_left := by decide +kernel

private def box27686_23_gram1231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1231_run32 0 0 3 7 (72105086089915) true).map Grid.toRows)
private def box27686_23_gram1231_right : Option (Grid 12) := box27686_23_gram1231_rightRows.map Grid.ofRows
private theorem box27686_23_gram1231_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1231_run32 0 0 3 7 (72105086089915) true = box27686_23_gram1231_right := by decide +kernel

private def box27686_23_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1231_left.bind (run row27686Orientation.signs 32 0x98b6967186717621984086b996b861759671847186217621984061a59783827321738073a6537653635287a184a153419731403132708493819352739143a37153714371703132709840))).map Grid.toRows)
private def box27686_23_gram1232_run0 : Option (Grid 12) := box27686_23_gram1232_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1232_run0_eq : (box27686_23_gram1231_left.bind (run row27686Orientation.signs 32 0x98b6967186717621984086b996b861759671847186217621984061a59783827321738073a6537653635287a184a153419731403132708493819352739143a37153714371703132709840)) = box27686_23_gram1232_run0 := by decide +kernel

private def box27686_23_gram1232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1232_run0.bind (run row27686Orientation.signs 5 0x98b69671867176219840))).map Grid.toRows)
private def box27686_23_gram1232_run32 : Option (Grid 12) := box27686_23_gram1232_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1232_run32_eq : (box27686_23_gram1232_run0.bind (run row27686Orientation.signs 5 0x98b69671867176219840)) = box27686_23_gram1232_run32 := by decide +kernel

private theorem box27686_23_gram1232_run : box27686_23_gram1231_left.bind (run row27686Orientation.signs 37 0x98b6967186717621984086b996b861759671847186217621984061a59783827321738073a6537653635287a184a153419731403132708493819352739143a37153714371703132709840) = box27686_23_gram1232_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b6967186717621984086b996b861759671847186217621984061a59783827321738073a6537653635287a184a153419731403132708493819352739143a37153714371703132709840 box27686_23_gram1232_run0_eq (box27686_23_gram1232_run32_eq)

def box27686_23_gram1232 : Tree 12 := .close 37 0x98b6967186717621984086b996b861759671847186217621984061a59783827321738073a6537653635287a184a153419731403132708493819352739143a37153714371703132709840
private theorem box27686_23_gram1232_checked : box27686_23_gram1232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1231_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1232_run (by decide +kernel)

private def box27686_23_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1231_right.bind (run row27686Orientation.signs 32 0x409898b69671867184717621984096b8617597838073975387a18471954186217621984061a58193827321738073a65376539143635287a184a14031327043a7819352739143a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1233_run0 : Option (Grid 12) := box27686_23_gram1233_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1233_run0_eq : (box27686_23_gram1231_right.bind (run row27686Orientation.signs 32 0x409898b69671867184717621984096b8617597838073975387a18471954186217621984061a58193827321738073a65376539143635287a184a14031327043a7819352739143a3715371437170313270)) = box27686_23_gram1233_run0 := by decide +kernel

private def box27686_23_gram1233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1233_run0.bind (run row27686Orientation.signs 8 0x409898b69671867184717621984096b8))).map Grid.toRows)
private def box27686_23_gram1233_run32 : Option (Grid 12) := box27686_23_gram1233_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1233_run32_eq : (box27686_23_gram1233_run0.bind (run row27686Orientation.signs 8 0x409898b69671867184717621984096b8)) = box27686_23_gram1233_run32 := by decide +kernel

private theorem box27686_23_gram1233_run : box27686_23_gram1231_right.bind (run row27686Orientation.signs 40 0x409898b69671867184717621984096b8617597838073975387a18471954186217621984061a58193827321738073a65376539143635287a184a14031327043a7819352739143a3715371437170313270) = box27686_23_gram1233_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x409898b69671867184717621984096b8617597838073975387a18471954186217621984061a58193827321738073a65376539143635287a184a14031327043a7819352739143a3715371437170313270 box27686_23_gram1233_run0_eq (box27686_23_gram1233_run32_eq)

def box27686_23_gram1233 : Tree 12 := .close 40 0x409898b69671867184717621984096b8617597838073975387a18471954186217621984061a58193827321738073a65376539143635287a184a14031327043a7819352739143a3715371437170313270
private theorem box27686_23_gram1233_checked : box27686_23_gram1233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1231_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1233_run (by decide +kernel)

def box27686_23_gram1231 : Tree 12 := .split 35 0x84a1819384a09840807387a184a08193807387a19840819384a09840807387a181939840849384a098408073914363725471403184a743a787a3a073765387a175a1a471a371 3 7 (72105086089915) box27686_23_gram1232 box27686_23_gram1233
private theorem box27686_23_gram1231_checked : box27686_23_gram1231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1227_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1231_run box27686_23_gram1231_left_eq box27686_23_gram1231_right_eq box27686_23_gram1232_checked box27686_23_gram1233_checked

def box27686_23_gram1227 : Tree 12 := .split 10 0x9143637243714031327043a7a072a471a3717031 1 10 (105745263104631) box27686_23_gram1228 box27686_23_gram1231
private theorem box27686_23_gram1227_checked : box27686_23_gram1227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1226_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1227_run box27686_23_gram1227_left_eq box27686_23_gram1227_right_eq box27686_23_gram1228_checked box27686_23_gram1231_checked

private def box27686_23_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1226_right.bind (run row27686Orientation.signs 5 0x21733270607243717031))).map Grid.toRows)
private def box27686_23_gram1234_run0 : Option (Grid 12) := box27686_23_gram1234_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1234_run0_eq : (box27686_23_gram1226_right.bind (run row27686Orientation.signs 5 0x21733270607243717031)) = box27686_23_gram1234_run0 := by decide +kernel

private theorem box27686_23_gram1234_run : box27686_23_gram1226_right.bind (run row27686Orientation.signs 5 0x21733270607243717031) = box27686_23_gram1234_run0 :=
  box27686_23_gram1234_run0_eq

private def box27686_23_gram1234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1234_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram1234_left : Option (Grid 12) := box27686_23_gram1234_leftRows.map Grid.ofRows
private theorem box27686_23_gram1234_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1234_run0 0 0 1 10 (105745263104631) false = box27686_23_gram1234_left := by decide +kernel

private def box27686_23_gram1234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1234_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram1234_right : Option (Grid 12) := box27686_23_gram1234_rightRows.map Grid.ofRows
private theorem box27686_23_gram1234_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1234_run0 0 0 1 10 (105745263104631) true = box27686_23_gram1234_right := by decide +kernel

private def box27686_23_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1234_left.bind (run row27686Orientation.signs 18 0x817384a787a1321052738173217387a15471537132108173217387a175a1a47163203210))).map Grid.toRows)
private def box27686_23_gram1235_run0 : Option (Grid 12) := box27686_23_gram1235_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1235_run0_eq : (box27686_23_gram1234_left.bind (run row27686Orientation.signs 18 0x817384a787a1321052738173217387a15471537132108173217387a175a1a47163203210)) = box27686_23_gram1235_run0 := by decide +kernel

private theorem box27686_23_gram1235_run : box27686_23_gram1234_left.bind (run row27686Orientation.signs 18 0x817384a787a1321052738173217387a15471537132108173217387a175a1a47163203210) = box27686_23_gram1235_run0 :=
  box27686_23_gram1235_run0_eq

private def box27686_23_gram1235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1235_run0 0 0 3 7 (72105086089915) false).map Grid.toRows)
private def box27686_23_gram1235_left : Option (Grid 12) := box27686_23_gram1235_leftRows.map Grid.ofRows
private theorem box27686_23_gram1235_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1235_run0 0 0 3 7 (72105086089915) false = box27686_23_gram1235_left := by decide +kernel

private def box27686_23_gram1235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1235_run0 0 0 3 7 (72105086089915) true).map Grid.toRows)
private def box27686_23_gram1235_right : Option (Grid 12) := box27686_23_gram1235_rightRows.map Grid.ofRows
private theorem box27686_23_gram1235_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1235_run0 0 0 3 7 (72105086089915) true = box27686_23_gram1235_right := by decide +kernel

private def box27686_23_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1235_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984096b898b661a56175978381732173807387a184a1a6819671867176219840321096b8a6856175978385738173217387a184a186717621984032106175817321738073914387a184a1403176212130321043a761a581732173a65376536352a3717031))).map Grid.toRows)
private def box27686_23_gram1236_run0 : Option (Grid 12) := box27686_23_gram1236_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1236_run0_eq : (box27686_23_gram1235_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984096b898b661a56175978381732173807387a184a1a6819671867176219840321096b8a6856175978385738173217387a184a186717621984032106175817321738073914387a184a1403176212130321043a761a581732173a65376536352a3717031)) = box27686_23_gram1236_run0 := by decide +kernel

private def box27686_23_gram1236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1236_run0.bind (run row27686Orientation.signs 24 0x86b996b898b6967186717621984096b898b661a56175978381732173807387a184a1a6819671867176219840321096b8))).map Grid.toRows)
private def box27686_23_gram1236_run32 : Option (Grid 12) := box27686_23_gram1236_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1236_run32_eq : (box27686_23_gram1236_run0.bind (run row27686Orientation.signs 24 0x86b996b898b6967186717621984096b898b661a56175978381732173807387a184a1a6819671867176219840321096b8)) = box27686_23_gram1236_run32 := by decide +kernel

private theorem box27686_23_gram1236_run : box27686_23_gram1235_left.bind (run row27686Orientation.signs 56 0x86b996b898b6967186717621984096b898b661a56175978381732173807387a184a1a6819671867176219840321096b8a6856175978385738173217387a184a186717621984032106175817321738073914387a184a1403176212130321043a761a581732173a65376536352a3717031) = box27686_23_gram1236_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x86b996b898b6967186717621984096b898b661a56175978381732173807387a184a1a6819671867176219840321096b8a6856175978385738173217387a184a186717621984032106175817321738073914387a184a1403176212130321043a761a581732173a65376536352a3717031 box27686_23_gram1236_run0_eq (box27686_23_gram1236_run32_eq)

def box27686_23_gram1236 : Tree 12 := .close 56 0x86b996b898b6967186717621984096b898b661a56175978381732173807387a184a1a6819671867176219840321096b8a6856175978385738173217387a184a186717621984032106175817321738073914387a184a1403176212130321043a761a581732173a65376536352a3717031
private theorem box27686_23_gram1236_checked : box27686_23_gram1236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1235_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1236_run (by decide +kernel)

private def box27686_23_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1235_right.bind (run row27686Orientation.signs 32 0x80646493968380736372607287a184a164a1a68176817621849086b996b863a898b664a561a56175817387a1a68196718671a6217621984096b8a685617597838573a2738173807387a184a18671762198406175817321738073914387a184a140517621327043a761a5817321735073a6537653635287a1a3717031))).map Grid.toRows)
private def box27686_23_gram1237_run0 : Option (Grid 12) := box27686_23_gram1237_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1237_run0_eq : (box27686_23_gram1235_right.bind (run row27686Orientation.signs 32 0x80646493968380736372607287a184a164a1a68176817621849086b996b863a898b664a561a56175817387a1a68196718671a6217621984096b8a685617597838573a2738173807387a184a18671762198406175817321738073914387a184a140517621327043a761a5817321735073a6537653635287a1a3717031)) = box27686_23_gram1237_run0 := by decide +kernel

private def box27686_23_gram1237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1237_run0.bind (run row27686Orientation.signs 30 0x80646493968380736372607287a184a164a1a68176817621849086b996b863a898b664a561a56175817387a1a68196718671a6217621984096b8a685))).map Grid.toRows)
private def box27686_23_gram1237_run32 : Option (Grid 12) := box27686_23_gram1237_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1237_run32_eq : (box27686_23_gram1237_run0.bind (run row27686Orientation.signs 30 0x80646493968380736372607287a184a164a1a68176817621849086b996b863a898b664a561a56175817387a1a68196718671a6217621984096b8a685)) = box27686_23_gram1237_run32 := by decide +kernel

private theorem box27686_23_gram1237_run : box27686_23_gram1235_right.bind (run row27686Orientation.signs 62 0x80646493968380736372607287a184a164a1a68176817621849086b996b863a898b664a561a56175817387a1a68196718671a6217621984096b8a685617597838573a2738173807387a184a18671762198406175817321738073914387a184a140517621327043a761a5817321735073a6537653635287a1a3717031) = box27686_23_gram1237_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x80646493968380736372607287a184a164a1a68176817621849086b996b863a898b664a561a56175817387a1a68196718671a6217621984096b8a685617597838573a2738173807387a184a18671762198406175817321738073914387a184a140517621327043a761a5817321735073a6537653635287a1a3717031 box27686_23_gram1237_run0_eq (box27686_23_gram1237_run32_eq)

def box27686_23_gram1237 : Tree 12 := .close 62 0x80646493968380736372607287a184a164a1a68176817621849086b996b863a898b664a561a56175817387a1a68196718671a6217621984096b8a685617597838573a2738173807387a184a18671762198406175817321738073914387a184a140517621327043a761a5817321735073a6537653635287a1a3717031
private theorem box27686_23_gram1237_checked : box27686_23_gram1237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1235_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1237_run (by decide +kernel)

def box27686_23_gram1235 : Tree 12 := .split 18 0x817384a787a1321052738173217387a15471537132108173217387a175a1a47163203210 3 7 (72105086089915) box27686_23_gram1236 box27686_23_gram1237
private theorem box27686_23_gram1235_checked : box27686_23_gram1235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1234_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1235_run box27686_23_gram1235_left_eq box27686_23_gram1235_right_eq box27686_23_gram1236_checked box27686_23_gram1237_checked

private def box27686_23_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1234_right.bind (run row27686Orientation.signs 29 0x817387a1817387a1817387a1817387a1817387a18173635287a13210527381732173547153716320321087a3217387a175a154a1a471a3713210))).map Grid.toRows)
private def box27686_23_gram1238_run0 : Option (Grid 12) := box27686_23_gram1238_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1238_run0_eq : (box27686_23_gram1234_right.bind (run row27686Orientation.signs 29 0x817387a1817387a1817387a1817387a1817387a18173635287a13210527381732173547153716320321087a3217387a175a154a1a471a3713210)) = box27686_23_gram1238_run0 := by decide +kernel

private theorem box27686_23_gram1238_run : box27686_23_gram1234_right.bind (run row27686Orientation.signs 29 0x817387a1817387a1817387a1817387a1817387a18173635287a13210527381732173547153716320321087a3217387a175a154a1a471a3713210) = box27686_23_gram1238_run0 :=
  box27686_23_gram1238_run0_eq

private def box27686_23_gram1238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1238_run0 0 0 3 7 (72105086089915) false).map Grid.toRows)
private def box27686_23_gram1238_left : Option (Grid 12) := box27686_23_gram1238_leftRows.map Grid.ofRows
private theorem box27686_23_gram1238_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1238_run0 0 0 3 7 (72105086089915) false = box27686_23_gram1238_left := by decide +kernel

private def box27686_23_gram1238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1238_run0 0 0 3 7 (72105086089915) true).map Grid.toRows)
private def box27686_23_gram1238_right : Option (Grid 12) := box27686_23_gram1238_rightRows.map Grid.ofRows
private theorem box27686_23_gram1238_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1238_run0 0 0 3 7 (72105086089915) true = box27686_23_gram1238_right := by decide +kernel

private def box27686_23_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1238_left.bind (run row27686Orientation.signs 32 0x409664a56072a6817681a671762186b996b898b66175217387a19671867176219840321096b861759783817321738073975387a184a1867195417621984032106175817321738073914387a184a1403176212130321084a743a761a581732173a65376536352a37153717031))).map Grid.toRows)
private def box27686_23_gram1239_run0 : Option (Grid 12) := box27686_23_gram1239_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1239_run0_eq : (box27686_23_gram1238_left.bind (run row27686Orientation.signs 32 0x409664a56072a6817681a671762186b996b898b66175217387a19671867176219840321096b861759783817321738073975387a184a1867195417621984032106175817321738073914387a184a1403176212130321084a743a761a581732173a65376536352a37153717031)) = box27686_23_gram1239_run0 := by decide +kernel

private def box27686_23_gram1239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1239_run0.bind (run row27686Orientation.signs 22 0x409664a56072a6817681a671762186b996b898b66175217387a19671867176219840321096b8617597838173))).map Grid.toRows)
private def box27686_23_gram1239_run32 : Option (Grid 12) := box27686_23_gram1239_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1239_run32_eq : (box27686_23_gram1239_run0.bind (run row27686Orientation.signs 22 0x409664a56072a6817681a671762186b996b898b66175217387a19671867176219840321096b8617597838173)) = box27686_23_gram1239_run32 := by decide +kernel

private theorem box27686_23_gram1239_run : box27686_23_gram1238_left.bind (run row27686Orientation.signs 54 0x409664a56072a6817681a671762186b996b898b66175217387a19671867176219840321096b861759783817321738073975387a184a1867195417621984032106175817321738073914387a184a1403176212130321084a743a761a581732173a65376536352a37153717031) = box27686_23_gram1239_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x409664a56072a6817681a671762186b996b898b66175217387a19671867176219840321096b861759783817321738073975387a184a1867195417621984032106175817321738073914387a184a1403176212130321084a743a761a581732173a65376536352a37153717031 box27686_23_gram1239_run0_eq (box27686_23_gram1239_run32_eq)

def box27686_23_gram1239 : Tree 12 := .close 54 0x409664a56072a6817681a671762186b996b898b66175217387a19671867176219840321096b861759783817321738073975387a184a1867195417621984032106175817321738073914387a184a1403176212130321084a743a761a581732173a65376536352a37153717031
private theorem box27686_23_gram1239_checked : box27686_23_gram1239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1238_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1239_run (by decide +kernel)

private def box27686_23_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1238_right.bind (run row27686Orientation.signs 32 0x108380728162826186b996b898b66175827387a1967186717621984096b8617597838173975387a184a186719541762198406175817321738073914387a184a140317621327084a743a761a581732173a653765387a1a37143717031))).map Grid.toRows)
private def box27686_23_gram1240_run0 : Option (Grid 12) := box27686_23_gram1240_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1240_run0_eq : (box27686_23_gram1238_right.bind (run row27686Orientation.signs 32 0x108380728162826186b996b898b66175827387a1967186717621984096b8617597838173975387a184a186719541762198406175817321738073914387a184a140317621327084a743a761a581732173a653765387a1a37143717031)) = box27686_23_gram1240_run0 := by decide +kernel

private def box27686_23_gram1240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1240_run0.bind (run row27686Orientation.signs 14 0x108380728162826186b996b898b66175827387a19671867176219840))).map Grid.toRows)
private def box27686_23_gram1240_run32 : Option (Grid 12) := box27686_23_gram1240_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1240_run32_eq : (box27686_23_gram1240_run0.bind (run row27686Orientation.signs 14 0x108380728162826186b996b898b66175827387a19671867176219840)) = box27686_23_gram1240_run32 := by decide +kernel

private theorem box27686_23_gram1240_run : box27686_23_gram1238_right.bind (run row27686Orientation.signs 46 0x108380728162826186b996b898b66175827387a1967186717621984096b8617597838173975387a184a186719541762198406175817321738073914387a184a140317621327084a743a761a581732173a653765387a1a37143717031) = box27686_23_gram1240_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x108380728162826186b996b898b66175827387a1967186717621984096b8617597838173975387a184a186719541762198406175817321738073914387a184a140317621327084a743a761a581732173a653765387a1a37143717031 box27686_23_gram1240_run0_eq (box27686_23_gram1240_run32_eq)

def box27686_23_gram1240 : Tree 12 := .close 46 0x108380728162826186b996b898b66175827387a1967186717621984096b8617597838173975387a184a186719541762198406175817321738073914387a184a140317621327084a743a761a581732173a653765387a1a37143717031
private theorem box27686_23_gram1240_checked : box27686_23_gram1240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1238_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1240_run (by decide +kernel)

def box27686_23_gram1238 : Tree 12 := .split 29 0x817387a1817387a1817387a1817387a1817387a18173635287a13210527381732173547153716320321087a3217387a175a154a1a471a3713210 3 7 (72105086089915) box27686_23_gram1239 box27686_23_gram1240
private theorem box27686_23_gram1238_checked : box27686_23_gram1238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1234_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1238_run box27686_23_gram1238_left_eq box27686_23_gram1238_right_eq box27686_23_gram1239_checked box27686_23_gram1240_checked

def box27686_23_gram1234 : Tree 12 := .split 5 0x21733270607243717031 1 10 (105745263104631) box27686_23_gram1235 box27686_23_gram1238
private theorem box27686_23_gram1234_checked : box27686_23_gram1234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1226_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1234_run box27686_23_gram1234_left_eq box27686_23_gram1234_right_eq box27686_23_gram1235_checked box27686_23_gram1238_checked

def box27686_23_gram1226 : Tree 12 := .split 0 0x0 1 7 (-37428029159915) box27686_23_gram1227 box27686_23_gram1234
theorem box27686_23_gram1226_checked : box27686_23_gram1226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1225_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1226_run box27686_23_gram1226_left_eq box27686_23_gram1226_right_eq box27686_23_gram1227_checked box27686_23_gram1234_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
