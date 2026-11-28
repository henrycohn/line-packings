module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1924_right.bind (run row27686Orientation.signs 3 0x923043a73270))).map Grid.toRows)
private def box27686_25_gram1942_run0 : Option (Grid 12) := box27686_25_gram1942_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1942_run0_eq : (box27686_25_gram1924_right.bind (run row27686Orientation.signs 3 0x923043a73270)) = box27686_25_gram1942_run0 := by decide +kernel

private theorem box27686_25_gram1942_run : box27686_25_gram1924_right.bind (run row27686Orientation.signs 3 0x923043a73270) = box27686_25_gram1942_run0 :=
  box27686_25_gram1942_run0_eq

private def box27686_25_gram1942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1942_run0 0 0 1 7 (-61157902896872) false).map Grid.toRows)
private def box27686_25_gram1942_left : Option (Grid 12) := box27686_25_gram1942_leftRows.map Grid.ofRows
private theorem box27686_25_gram1942_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1942_run0 0 0 1 7 (-61157902896872) false = box27686_25_gram1942_left := by decide +kernel

private def box27686_25_gram1942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1942_run0 0 0 1 7 (-61157902896872) true).map Grid.toRows)
private def box27686_25_gram1942_right : Option (Grid 12) := box27686_25_gram1942_rightRows.map Grid.ofRows
private theorem box27686_25_gram1942_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1942_run0 0 0 1 7 (-61157902896872) true = box27686_25_gram1942_right := by decide +kernel

private def box27686_25_gram1943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1942_left.bind (run row27686Orientation.signs 3 0x637232707031))).map Grid.toRows)
private def box27686_25_gram1943_run0 : Option (Grid 12) := box27686_25_gram1943_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1943_run0_eq : (box27686_25_gram1942_left.bind (run row27686Orientation.signs 3 0x637232707031)) = box27686_25_gram1943_run0 := by decide +kernel

private theorem box27686_25_gram1943_run : box27686_25_gram1942_left.bind (run row27686Orientation.signs 3 0x637232707031) = box27686_25_gram1943_run0 :=
  box27686_25_gram1943_run0_eq

private def box27686_25_gram1943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1943_run0 0 0 1 10 (150816105435593) false).map Grid.toRows)
private def box27686_25_gram1943_left : Option (Grid 12) := box27686_25_gram1943_leftRows.map Grid.ofRows
private theorem box27686_25_gram1943_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1943_run0 0 0 1 10 (150816105435593) false = box27686_25_gram1943_left := by decide +kernel

private def box27686_25_gram1943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1943_run0 0 0 1 10 (150816105435593) true).map Grid.toRows)
private def box27686_25_gram1943_right : Option (Grid 12) := box27686_25_gram1943_rightRows.map Grid.ofRows
private theorem box27686_25_gram1943_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1943_run0 0 0 1 10 (150816105435593) true = box27686_25_gram1943_right := by decide +kernel

private def box27686_25_gram1944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1943_left.bind (run row27686Orientation.signs 4 0x87a175a182a1a471))).map Grid.toRows)
private def box27686_25_gram1944_run0 : Option (Grid 12) := box27686_25_gram1944_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1944_run0_eq : (box27686_25_gram1943_left.bind (run row27686Orientation.signs 4 0x87a175a182a1a471)) = box27686_25_gram1944_run0 := by decide +kernel

private theorem box27686_25_gram1944_run : box27686_25_gram1943_left.bind (run row27686Orientation.signs 4 0x87a175a182a1a471) = box27686_25_gram1944_run0 :=
  box27686_25_gram1944_run0_eq

private def box27686_25_gram1944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1944_run0 0 0 3 7 (61007627871623) false).map Grid.toRows)
private def box27686_25_gram1944_left : Option (Grid 12) := box27686_25_gram1944_leftRows.map Grid.ofRows
private theorem box27686_25_gram1944_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1944_run0 0 0 3 7 (61007627871623) false = box27686_25_gram1944_left := by decide +kernel

private def box27686_25_gram1944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1944_run0 0 0 3 7 (61007627871623) true).map Grid.toRows)
private def box27686_25_gram1944_right : Option (Grid 12) := box27686_25_gram1944_rightRows.map Grid.ofRows
private theorem box27686_25_gram1944_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1944_run0 0 0 3 7 (61007627871623) true = box27686_25_gram1944_right := by decide +kernel

private def box27686_25_gram1945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1944_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873984086b996b884a798b6807387329671637182618621762186b998b661a596718261a6218621762186b961a59671a621762161a5a62161a59731a6219840974061a5a273827321738073a653765391439043635297314031327084a743a787a35273a371537170313270))).map Grid.toRows)
private def box27686_25_gram1945_run0 : Option (Grid 12) := box27686_25_gram1945_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1945_run0_eq : (box27686_25_gram1944_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873984086b996b884a798b6807387329671637182618621762186b998b661a596718261a6218621762186b961a59671a621762161a5a62161a59731a6219840974061a5a273827321738073a653765391439043635297314031327084a743a787a35273a371537170313270)) = box27686_25_gram1945_run0 := by decide +kernel

private def box27686_25_gram1945_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1945_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b69873984086b996b884a798b6807387329671637182618621762186b998b661a596718261a6218621762186b9))).map Grid.toRows)
private def box27686_25_gram1945_run32 : Option (Grid 12) := box27686_25_gram1945_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1945_run32_eq : (box27686_25_gram1945_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b69873984086b996b884a798b6807387329671637182618621762186b998b661a596718261a6218621762186b9)) = box27686_25_gram1945_run32 := by decide +kernel

private theorem box27686_25_gram1945_run : box27686_25_gram1944_left.bind (run row27686Orientation.signs 58 0x63b996b8b39898b69873984086b996b884a798b6807387329671637182618621762186b998b661a596718261a6218621762186b961a59671a621762161a5a62161a59731a6219840974061a5a273827321738073a653765391439043635297314031327084a743a787a35273a371537170313270) = box27686_25_gram1945_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x63b996b8b39898b69873984086b996b884a798b6807387329671637182618621762186b998b661a596718261a6218621762186b961a59671a621762161a5a62161a59731a6219840974061a5a273827321738073a653765391439043635297314031327084a743a787a35273a371537170313270 box27686_25_gram1945_run0_eq (box27686_25_gram1945_run32_eq)

def box27686_25_gram1945 : Tree 12 := .close 58 0x63b996b8b39898b69873984086b996b884a798b6807387329671637182618621762186b998b661a596718261a6218621762186b961a59671a621762161a5a62161a59731a6219840974061a5a273827321738073a653765391439043635297314031327084a743a787a35273a371537170313270
private theorem box27686_25_gram1945_checked : box27686_25_gram1945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1944_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1945_run (by decide +kernel)

private def box27686_25_gram1946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1944_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382807287328261862186b996b898b661a5a6218621984086b984a798b661a587a196718261a6218621762186b961a581939671a6217621984084a7617587a1762161a581939731a6219840974061a5a273827321738073a65376539143904363524031327084a743a787a35273a371537197317031))).map Grid.toRows)
private def box27686_25_gram1946_run0 : Option (Grid 12) := box27686_25_gram1946_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1946_run0_eq : (box27686_25_gram1944_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382807287328261862186b996b898b661a5a6218621984086b984a798b661a587a196718261a6218621762186b961a581939671a6217621984084a7617587a1762161a581939731a6219840974061a5a273827321738073a65376539143904363524031327084a743a787a35273a371537197317031)) = box27686_25_gram1946_run0 := by decide +kernel

private def box27686_25_gram1946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1946_run0.bind (run row27686Orientation.signs 31 0x409884a798b687a3a382807287328261862186b996b898b661a5a6218621984086b984a798b661a587a196718261a6218621762186b961a581939671a621))).map Grid.toRows)
private def box27686_25_gram1946_run32 : Option (Grid 12) := box27686_25_gram1946_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1946_run32_eq : (box27686_25_gram1946_run0.bind (run row27686Orientation.signs 31 0x409884a798b687a3a382807287328261862186b996b898b661a5a6218621984086b984a798b661a587a196718261a6218621762186b961a581939671a621)) = box27686_25_gram1946_run32 := by decide +kernel

private theorem box27686_25_gram1946_run : box27686_25_gram1944_right.bind (run row27686Orientation.signs 63 0x409884a798b687a3a382807287328261862186b996b898b661a5a6218621984086b984a798b661a587a196718261a6218621762186b961a581939671a6217621984084a7617587a1762161a581939731a6219840974061a5a273827321738073a65376539143904363524031327084a743a787a35273a371537197317031) = box27686_25_gram1946_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x409884a798b687a3a382807287328261862186b996b898b661a5a6218621984086b984a798b661a587a196718261a6218621762186b961a581939671a6217621984084a7617587a1762161a581939731a6219840974061a5a273827321738073a65376539143904363524031327084a743a787a35273a371537197317031 box27686_25_gram1946_run0_eq (box27686_25_gram1946_run32_eq)

def box27686_25_gram1946 : Tree 12 := .close 63 0x409884a798b687a3a382807287328261862186b996b898b661a5a6218621984086b984a798b661a587a196718261a6218621762186b961a581939671a6217621984084a7617587a1762161a581939731a6219840974061a5a273827321738073a65376539143904363524031327084a743a787a35273a371537197317031
private theorem box27686_25_gram1946_checked : box27686_25_gram1946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1944_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1946_run (by decide +kernel)

def box27686_25_gram1944 : Tree 12 := .split 4 0x87a175a182a1a471 3 7 (61007627871623) box27686_25_gram1945 box27686_25_gram1946
private theorem box27686_25_gram1944_checked : box27686_25_gram1944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1943_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1944_run box27686_25_gram1944_left_eq box27686_25_gram1944_right_eq box27686_25_gram1945_checked box27686_25_gram1946_checked

private def box27686_25_gram1947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1943_right.bind (run row27686Orientation.signs 4 0x507387a175a1a471))).map Grid.toRows)
private def box27686_25_gram1947_run0 : Option (Grid 12) := box27686_25_gram1947_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1947_run0_eq : (box27686_25_gram1943_right.bind (run row27686Orientation.signs 4 0x507387a175a1a471)) = box27686_25_gram1947_run0 := by decide +kernel

private theorem box27686_25_gram1947_run : box27686_25_gram1943_right.bind (run row27686Orientation.signs 4 0x507387a175a1a471) = box27686_25_gram1947_run0 :=
  box27686_25_gram1947_run0_eq

private def box27686_25_gram1947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1947_run0 0 0 3 7 (61007627871623) false).map Grid.toRows)
private def box27686_25_gram1947_left : Option (Grid 12) := box27686_25_gram1947_leftRows.map Grid.ofRows
private theorem box27686_25_gram1947_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1947_run0 0 0 3 7 (61007627871623) false = box27686_25_gram1947_left := by decide +kernel

private def box27686_25_gram1947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1947_run0 0 0 3 7 (61007627871623) true).map Grid.toRows)
private def box27686_25_gram1947_right : Option (Grid 12) := box27686_25_gram1947_rightRows.map Grid.ofRows
private theorem box27686_25_gram1947_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1947_run0 0 0 3 7 (61007627871623) true = box27686_25_gram1947_right := by decide +kernel

private def box27686_25_gram1948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1947_left.bind (run row27686Orientation.signs 32 0x409884a798b687a3987380a2a382873296718261862186b996b898b661a582739671a62186217621984086b961a58173217387a196718471a621762132a0984021a761a5a27382739731a62132a0974021a761a5a273817321738073a6539143904363528471a05150314031327084a743a787a352737653a072a3715371973170313270))).map Grid.toRows)
private def box27686_25_gram1948_run0 : Option (Grid 12) := box27686_25_gram1948_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1948_run0_eq : (box27686_25_gram1947_left.bind (run row27686Orientation.signs 32 0x409884a798b687a3987380a2a382873296718261862186b996b898b661a582739671a62186217621984086b961a58173217387a196718471a621762132a0984021a761a5a27382739731a62132a0974021a761a5a273817321738073a6539143904363528471a05150314031327084a743a787a352737653a072a3715371973170313270)) = box27686_25_gram1948_run0 := by decide +kernel

private def box27686_25_gram1948_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1948_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a3987380a2a382873296718261862186b996b898b661a582739671a62186217621984086b961a58173217387a196718471a621762132a0984021a761a5))).map Grid.toRows)
private def box27686_25_gram1948_run32 : Option (Grid 12) := box27686_25_gram1948_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1948_run32_eq : (box27686_25_gram1948_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a3987380a2a382873296718261862186b996b898b661a582739671a62186217621984086b961a58173217387a196718471a621762132a0984021a761a5)) = box27686_25_gram1948_run32 := by decide +kernel

private def box27686_25_gram1948_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1948_run32.bind (run row27686Orientation.signs 2 0x409884a7))).map Grid.toRows)
private def box27686_25_gram1948_run64 : Option (Grid 12) := box27686_25_gram1948_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1948_run64_eq : (box27686_25_gram1948_run32.bind (run row27686Orientation.signs 2 0x409884a7)) = box27686_25_gram1948_run64 := by decide +kernel

private theorem box27686_25_gram1948_run : box27686_25_gram1947_left.bind (run row27686Orientation.signs 66 0x409884a798b687a3987380a2a382873296718261862186b996b898b661a582739671a62186217621984086b961a58173217387a196718471a621762132a0984021a761a5a27382739731a62132a0974021a761a5a273817321738073a6539143904363528471a05150314031327084a743a787a352737653a072a3715371973170313270) = box27686_25_gram1948_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x409884a798b687a3987380a2a382873296718261862186b996b898b661a582739671a62186217621984086b961a58173217387a196718471a621762132a0984021a761a5a27382739731a62132a0974021a761a5a273817321738073a6539143904363528471a05150314031327084a743a787a352737653a072a3715371973170313270 box27686_25_gram1948_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x409884a798b687a3987380a2a382873296718261862186b996b898b661a582739671a62186217621984086b961a58173217387a196718471a621762132a0984021a761a5 box27686_25_gram1948_run32_eq (box27686_25_gram1948_run64_eq))

def box27686_25_gram1948 : Tree 12 := .close 66 0x409884a798b687a3987380a2a382873296718261862186b996b898b661a582739671a62186217621984086b961a58173217387a196718471a621762132a0984021a761a5a27382739731a62132a0974021a761a5a273817321738073a6539143904363528471a05150314031327084a743a787a352737653a072a3715371973170313270
private theorem box27686_25_gram1948_checked : box27686_25_gram1948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1947_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1948_run (by decide +kernel)

private def box27686_25_gram1949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1947_right.bind (run row27686Orientation.signs 32 0x8691986186b996b898b69671862186b996b898b661a581939671a62186217621984086b984a761a587a19671a62176216175819376219840974021a761a5a273827321738073a65376539143904363524031327084a743a732a787a35273a3715371973170313270))).map Grid.toRows)
private def box27686_25_gram1949_run0 : Option (Grid 12) := box27686_25_gram1949_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1949_run0_eq : (box27686_25_gram1947_right.bind (run row27686Orientation.signs 32 0x8691986186b996b898b69671862186b996b898b661a581939671a62186217621984086b984a761a587a19671a62176216175819376219840974021a761a5a273827321738073a65376539143904363524031327084a743a732a787a35273a3715371973170313270)) = box27686_25_gram1949_run0 := by decide +kernel

private def box27686_25_gram1949_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1949_run0.bind (run row27686Orientation.signs 20 0x8691986186b996b898b69671862186b996b898b661a581939671a62186217621984086b984a761a5))).map Grid.toRows)
private def box27686_25_gram1949_run32 : Option (Grid 12) := box27686_25_gram1949_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1949_run32_eq : (box27686_25_gram1949_run0.bind (run row27686Orientation.signs 20 0x8691986186b996b898b69671862186b996b898b661a581939671a62186217621984086b984a761a5)) = box27686_25_gram1949_run32 := by decide +kernel

private theorem box27686_25_gram1949_run : box27686_25_gram1947_right.bind (run row27686Orientation.signs 52 0x8691986186b996b898b69671862186b996b898b661a581939671a62186217621984086b984a761a587a19671a62176216175819376219840974021a761a5a273827321738073a65376539143904363524031327084a743a732a787a35273a3715371973170313270) = box27686_25_gram1949_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x8691986186b996b898b69671862186b996b898b661a581939671a62186217621984086b984a761a587a19671a62176216175819376219840974021a761a5a273827321738073a65376539143904363524031327084a743a732a787a35273a3715371973170313270 box27686_25_gram1949_run0_eq (box27686_25_gram1949_run32_eq)

def box27686_25_gram1949 : Tree 12 := .close 52 0x8691986186b996b898b69671862186b996b898b661a581939671a62186217621984086b984a761a587a19671a62176216175819376219840974021a761a5a273827321738073a65376539143904363524031327084a743a732a787a35273a3715371973170313270
private theorem box27686_25_gram1949_checked : box27686_25_gram1949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1947_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1949_run (by decide +kernel)

def box27686_25_gram1947 : Tree 12 := .split 4 0x507387a175a1a471 3 7 (61007627871623) box27686_25_gram1948 box27686_25_gram1949
private theorem box27686_25_gram1947_checked : box27686_25_gram1947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1943_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1947_run box27686_25_gram1947_left_eq box27686_25_gram1947_right_eq box27686_25_gram1948_checked box27686_25_gram1949_checked

def box27686_25_gram1943 : Tree 12 := .split 3 0x637232707031 1 10 (150816105435593) box27686_25_gram1944 box27686_25_gram1947
private theorem box27686_25_gram1943_checked : box27686_25_gram1943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1942_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1943_run box27686_25_gram1943_left_eq box27686_25_gram1943_right_eq box27686_25_gram1944_checked box27686_25_gram1947_checked

private def box27686_25_gram1950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1942_right.bind (run row27686Orientation.signs 6 0x637240313270a07243717031))).map Grid.toRows)
private def box27686_25_gram1950_run0 : Option (Grid 12) := box27686_25_gram1950_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1950_run0_eq : (box27686_25_gram1942_right.bind (run row27686Orientation.signs 6 0x637240313270a07243717031)) = box27686_25_gram1950_run0 := by decide +kernel

private theorem box27686_25_gram1950_run : box27686_25_gram1942_right.bind (run row27686Orientation.signs 6 0x637240313270a07243717031) = box27686_25_gram1950_run0 :=
  box27686_25_gram1950_run0_eq

private def box27686_25_gram1950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1950_run0 0 0 1 10 (150816105435593) false).map Grid.toRows)
private def box27686_25_gram1950_left : Option (Grid 12) := box27686_25_gram1950_leftRows.map Grid.ofRows
private theorem box27686_25_gram1950_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1950_run0 0 0 1 10 (150816105435593) false = box27686_25_gram1950_left := by decide +kernel

private def box27686_25_gram1950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1950_run0 0 0 1 10 (150816105435593) true).map Grid.toRows)
private def box27686_25_gram1950_right : Option (Grid 12) := box27686_25_gram1950_rightRows.map Grid.ofRows
private theorem box27686_25_gram1950_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1950_run0 0 0 1 10 (150816105435593) true = box27686_25_gram1950_right := by decide +kernel

private def box27686_25_gram1951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1950_left.bind (run row27686Orientation.signs 8 0xa653635252735073537187a175a1a471))).map Grid.toRows)
private def box27686_25_gram1951_run0 : Option (Grid 12) := box27686_25_gram1951_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1951_run0_eq : (box27686_25_gram1950_left.bind (run row27686Orientation.signs 8 0xa653635252735073537187a175a1a471)) = box27686_25_gram1951_run0 := by decide +kernel

private theorem box27686_25_gram1951_run : box27686_25_gram1950_left.bind (run row27686Orientation.signs 8 0xa653635252735073537187a175a1a471) = box27686_25_gram1951_run0 :=
  box27686_25_gram1951_run0_eq

private def box27686_25_gram1951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1951_run0 0 0 3 7 (61007627871623) false).map Grid.toRows)
private def box27686_25_gram1951_left : Option (Grid 12) := box27686_25_gram1951_leftRows.map Grid.ofRows
private theorem box27686_25_gram1951_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1951_run0 0 0 3 7 (61007627871623) false = box27686_25_gram1951_left := by decide +kernel

private def box27686_25_gram1951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1951_run0 0 0 3 7 (61007627871623) true).map Grid.toRows)
private def box27686_25_gram1951_right : Option (Grid 12) := box27686_25_gram1951_rightRows.map Grid.ofRows
private theorem box27686_25_gram1951_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1951_run0 0 0 3 7 (61007627871623) true = box27686_25_gram1951_right := by decide +kernel

private def box27686_25_gram1952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1951_left.bind (run row27686Orientation.signs 32 0x86b998b6862186b998b686b998b661a532a086b998b682a19671a6218621762192a086b998b661a5a273827321739671a6218621762132a061a5a2738273217382a1a62132a061a5a2732173a62132a061a5a62161a5a2732173973132a0a9409840a273807391439043a05170515031403184a743a787a3a072a371537143717031))).map Grid.toRows)
private def box27686_25_gram1952_run0 : Option (Grid 12) := box27686_25_gram1952_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1952_run0_eq : (box27686_25_gram1951_left.bind (run row27686Orientation.signs 32 0x86b998b6862186b998b686b998b661a532a086b998b682a19671a6218621762192a086b998b661a5a273827321739671a6218621762132a061a5a2738273217382a1a62132a061a5a2732173a62132a061a5a62161a5a2732173973132a0a9409840a273807391439043a05170515031403184a743a787a3a072a371537143717031)) = box27686_25_gram1952_run0 := by decide +kernel

private def box27686_25_gram1952_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1952_run0.bind (run row27686Orientation.signs 32 0x86b998b6862186b998b686b998b661a532a086b998b682a19671a6218621762192a086b998b661a5a273827321739671a6218621762132a061a5a2738273217382a1))).map Grid.toRows)
private def box27686_25_gram1952_run32 : Option (Grid 12) := box27686_25_gram1952_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1952_run32_eq : (box27686_25_gram1952_run0.bind (run row27686Orientation.signs 32 0x86b998b6862186b998b686b998b661a532a086b998b682a19671a6218621762192a086b998b661a5a273827321739671a6218621762132a061a5a2738273217382a1)) = box27686_25_gram1952_run32 := by decide +kernel

private def box27686_25_gram1952_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1952_run32.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_25_gram1952_run64 : Option (Grid 12) := box27686_25_gram1952_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1952_run64_eq : (box27686_25_gram1952_run32.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_25_gram1952_run64 := by decide +kernel

private theorem box27686_25_gram1952_run : box27686_25_gram1951_left.bind (run row27686Orientation.signs 65 0x86b998b6862186b998b686b998b661a532a086b998b682a19671a6218621762192a086b998b661a5a273827321739671a6218621762132a061a5a2738273217382a1a62132a061a5a2732173a62132a061a5a62161a5a2732173973132a0a9409840a273807391439043a05170515031403184a743a787a3a072a371537143717031) = box27686_25_gram1952_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x86b998b6862186b998b686b998b661a532a086b998b682a19671a6218621762192a086b998b661a5a273827321739671a6218621762132a061a5a2738273217382a1a62132a061a5a2732173a62132a061a5a62161a5a2732173973132a0a9409840a273807391439043a05170515031403184a743a787a3a072a371537143717031 box27686_25_gram1952_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x86b998b6862186b998b686b998b661a532a086b998b682a19671a6218621762192a086b998b661a5a273827321739671a6218621762132a061a5a2738273217382a1 box27686_25_gram1952_run32_eq (box27686_25_gram1952_run64_eq))

private def box27686_25_gram1952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1952_run64 0 0 1 7 (-55487416472573) false).map Grid.toRows)
private def box27686_25_gram1952_left : Option (Grid 12) := box27686_25_gram1952_leftRows.map Grid.ofRows
private theorem box27686_25_gram1952_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1952_run64 0 0 1 7 (-55487416472573) false = box27686_25_gram1952_left := by decide +kernel

private def box27686_25_gram1952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1952_run64 0 0 1 7 (-55487416472573) true).map Grid.toRows)
private def box27686_25_gram1952_right : Option (Grid 12) := box27686_25_gram1952_rightRows.map Grid.ofRows
private theorem box27686_25_gram1952_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1952_run64 0 0 1 7 (-55487416472573) true = box27686_25_gram1952_right := by decide +kernel

private def box27686_25_gram1953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1952_left.bind (run row27686Orientation.signs 32 0x61b8b19898b661a5b175b794b19481939873b5739143b792b492b162967197419731a6218621762192a042a0a940984086b984a743a742a798b6b296b79487a380a32173a073914390439671a471a371437197317031))).map Grid.toRows)
private def box27686_25_gram1953_run0 : Option (Grid 12) := box27686_25_gram1953_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1953_run0_eq : (box27686_25_gram1952_left.bind (run row27686Orientation.signs 32 0x61b8b19898b661a5b175b794b19481939873b5739143b792b492b162967197419731a6218621762192a042a0a940984086b984a743a742a798b6b296b79487a380a32173a073914390439671a471a371437197317031)) = box27686_25_gram1953_run0 := by decide +kernel

private def box27686_25_gram1953_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1953_run0.bind (run row27686Orientation.signs 11 0x61b8b19898b661a5b175b794b19481939873b5739143))).map Grid.toRows)
private def box27686_25_gram1953_run32 : Option (Grid 12) := box27686_25_gram1953_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1953_run32_eq : (box27686_25_gram1953_run0.bind (run row27686Orientation.signs 11 0x61b8b19898b661a5b175b794b19481939873b5739143)) = box27686_25_gram1953_run32 := by decide +kernel

private theorem box27686_25_gram1953_run : box27686_25_gram1952_left.bind (run row27686Orientation.signs 43 0x61b8b19898b661a5b175b794b19481939873b5739143b792b492b162967197419731a6218621762192a042a0a940984086b984a743a742a798b6b296b79487a380a32173a073914390439671a471a371437197317031) = box27686_25_gram1953_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x61b8b19898b661a5b175b794b19481939873b5739143b792b492b162967197419731a6218621762192a042a0a940984086b984a743a742a798b6b296b79487a380a32173a073914390439671a471a371437197317031 box27686_25_gram1953_run0_eq (box27686_25_gram1953_run32_eq)

def box27686_25_gram1953 : Tree 12 := .close 43 0x61b8b19898b661a5b175b794b19481939873b5739143b792b492b162967197419731a6218621762192a042a0a940984086b984a743a742a798b6b296b79487a380a32173a073914390439671a471a371437197317031
private theorem box27686_25_gram1953_checked : box27686_25_gram1953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1952_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1953_run (by decide +kernel)

private def box27686_25_gram1954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1952_right.bind (run row27686Orientation.signs 32 0x76919761763163b996b8b39898b66175967197318621762198a0a94086b998b661752173a073807391439043a07287a175a19671a471a3714371973170317621))).map Grid.toRows)
private def box27686_25_gram1954_run0 : Option (Grid 12) := box27686_25_gram1954_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1954_run0_eq : (box27686_25_gram1952_right.bind (run row27686Orientation.signs 32 0x76919761763163b996b8b39898b66175967197318621762198a0a94086b998b661752173a073807391439043a07287a175a19671a471a3714371973170317621)) = box27686_25_gram1954_run0 := by decide +kernel

private theorem box27686_25_gram1954_run : box27686_25_gram1952_right.bind (run row27686Orientation.signs 32 0x76919761763163b996b8b39898b66175967197318621762198a0a94086b998b661752173a073807391439043a07287a175a19671a471a3714371973170317621) = box27686_25_gram1954_run0 :=
  box27686_25_gram1954_run0_eq

def box27686_25_gram1954 : Tree 12 := .close 32 0x76919761763163b996b8b39898b66175967197318621762198a0a94086b998b661752173a073807391439043a07287a175a19671a471a3714371973170317621
private theorem box27686_25_gram1954_checked : box27686_25_gram1954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1952_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1954_run (by decide +kernel)

def box27686_25_gram1952 : Tree 12 := .split 65 0x86b998b6862186b998b686b998b661a532a086b998b682a19671a6218621762192a086b998b661a5a273827321739671a6218621762132a061a5a2738273217382a1a62132a061a5a2732173a62132a061a5a62161a5a2732173973132a0a9409840a273807391439043a05170515031403184a743a787a3a072a371537143717031 1 7 (-55487416472573) box27686_25_gram1953 box27686_25_gram1954
private theorem box27686_25_gram1952_checked : box27686_25_gram1952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1951_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1952_run box27686_25_gram1952_left_eq box27686_25_gram1952_right_eq box27686_25_gram1953_checked box27686_25_gram1954_checked

private def box27686_25_gram1955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1951_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a621862161a5a62161a582732173a62132a0a27361a592a032a0a9409840a273217380739143904382a1a0515031403132a084a743a787a3a2732173a073a072a37153717031))).map Grid.toRows)
private def box27686_25_gram1955_run0 : Option (Grid 12) := box27686_25_gram1955_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1955_run0_eq : (box27686_25_gram1951_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a621862161a5a62161a582732173a62132a0a27361a592a032a0a9409840a273217380739143904382a1a0515031403132a084a743a787a3a2732173a073a072a37153717031)) = box27686_25_gram1955_run0 := by decide +kernel

private def box27686_25_gram1955_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1955_run0.bind (run row27686Orientation.signs 6 0x61a5a62161a5a621862161a5))).map Grid.toRows)
private def box27686_25_gram1955_run32 : Option (Grid 12) := box27686_25_gram1955_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1955_run32_eq : (box27686_25_gram1955_run0.bind (run row27686Orientation.signs 6 0x61a5a62161a5a621862161a5)) = box27686_25_gram1955_run32 := by decide +kernel

private theorem box27686_25_gram1955_run : box27686_25_gram1951_right.bind (run row27686Orientation.signs 38 0x61a5a62161a5a621862161a5a62161a582732173a62132a0a27361a592a032a0a9409840a273217380739143904382a1a0515031403132a084a743a787a3a2732173a073a072a37153717031) = box27686_25_gram1955_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x61a5a62161a5a621862161a5a62161a582732173a62132a0a27361a592a032a0a9409840a273217380739143904382a1a0515031403132a084a743a787a3a2732173a073a072a37153717031 box27686_25_gram1955_run0_eq (box27686_25_gram1955_run32_eq)

private def box27686_25_gram1955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1955_run32 0 0 1 7 (-55487416472573) false).map Grid.toRows)
private def box27686_25_gram1955_left : Option (Grid 12) := box27686_25_gram1955_leftRows.map Grid.ofRows
private theorem box27686_25_gram1955_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1955_run32 0 0 1 7 (-55487416472573) false = box27686_25_gram1955_left := by decide +kernel

private def box27686_25_gram1955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1955_run32 0 0 1 7 (-55487416472573) true).map Grid.toRows)
private def box27686_25_gram1955_right : Option (Grid 12) := box27686_25_gram1955_rightRows.map Grid.ofRows
private theorem box27686_25_gram1955_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1955_run32 0 0 1 7 (-55487416472573) true = box27686_25_gram1955_right := by decide +kernel

private def box27686_25_gram1956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1955_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b175b794b19481939873b573b792b492b16296715371974197318621762198a092a082a042a0a94086b942a721a798b6b29661a5b79487a380a3a2732173a07391439043a07275a1a6719671a471a3714371973170317621))).map Grid.toRows)
private def box27686_25_gram1956_run0 : Option (Grid 12) := box27686_25_gram1956_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1956_run0_eq : (box27686_25_gram1955_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b175b794b19481939873b573b792b492b16296715371974197318621762198a092a082a042a0a94086b942a721a798b6b29661a5b79487a380a3a2732173a07391439043a07275a1a6719671a471a3714371973170317621)) = box27686_25_gram1956_run0 := by decide +kernel

private def box27686_25_gram1956_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1956_run0.bind (run row27686Orientation.signs 15 0x61b8b19898b6b175b794b19481939873b573b792b492b162967153719741))).map Grid.toRows)
private def box27686_25_gram1956_run32 : Option (Grid 12) := box27686_25_gram1956_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1956_run32_eq : (box27686_25_gram1956_run0.bind (run row27686Orientation.signs 15 0x61b8b19898b6b175b794b19481939873b573b792b492b162967153719741)) = box27686_25_gram1956_run32 := by decide +kernel

private theorem box27686_25_gram1956_run : box27686_25_gram1955_left.bind (run row27686Orientation.signs 47 0x61b8b19898b6b175b794b19481939873b573b792b492b16296715371974197318621762198a092a082a042a0a94086b942a721a798b6b29661a5b79487a380a3a2732173a07391439043a07275a1a6719671a471a3714371973170317621) = box27686_25_gram1956_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x61b8b19898b6b175b794b19481939873b573b792b492b16296715371974197318621762198a092a082a042a0a94086b942a721a798b6b29661a5b79487a380a3a2732173a07391439043a07275a1a6719671a471a3714371973170317621 box27686_25_gram1956_run0_eq (box27686_25_gram1956_run32_eq)

def box27686_25_gram1956 : Tree 12 := .close 47 0x61b8b19898b6b175b794b19481939873b573b792b492b16296715371974197318621762198a092a082a042a0a94086b942a721a798b6b29661a5b79487a380a3a2732173a07391439043a07275a1a6719671a471a3714371973170317621
private theorem box27686_25_gram1956_checked : box27686_25_gram1956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1955_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1956_run (by decide +kernel)

private def box27686_25_gram1957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1955_right.bind (run row27686Orientation.signs 32 0x862186b982b996b8b2a821a798b6b2968193a27382732173ba9296719731862198a092a082a032a0a94086b998b6b296617587a380a3a273a07391439043a07275a19671a471a3714371973170317621))).map Grid.toRows)
private def box27686_25_gram1957_run0 : Option (Grid 12) := box27686_25_gram1957_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1957_run0_eq : (box27686_25_gram1955_right.bind (run row27686Orientation.signs 32 0x862186b982b996b8b2a821a798b6b2968193a27382732173ba9296719731862198a092a082a032a0a94086b998b6b296617587a380a3a273a07391439043a07275a19671a471a3714371973170317621)) = box27686_25_gram1957_run0 := by decide +kernel

private def box27686_25_gram1957_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1957_run0.bind (run row27686Orientation.signs 8 0x862186b982b996b8b2a821a798b6b296))).map Grid.toRows)
private def box27686_25_gram1957_run32 : Option (Grid 12) := box27686_25_gram1957_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1957_run32_eq : (box27686_25_gram1957_run0.bind (run row27686Orientation.signs 8 0x862186b982b996b8b2a821a798b6b296)) = box27686_25_gram1957_run32 := by decide +kernel

private theorem box27686_25_gram1957_run : box27686_25_gram1955_right.bind (run row27686Orientation.signs 40 0x862186b982b996b8b2a821a798b6b2968193a27382732173ba9296719731862198a092a082a032a0a94086b998b6b296617587a380a3a273a07391439043a07275a19671a471a3714371973170317621) = box27686_25_gram1957_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x862186b982b996b8b2a821a798b6b2968193a27382732173ba9296719731862198a092a082a032a0a94086b998b6b296617587a380a3a273a07391439043a07275a19671a471a3714371973170317621 box27686_25_gram1957_run0_eq (box27686_25_gram1957_run32_eq)

def box27686_25_gram1957 : Tree 12 := .close 40 0x862186b982b996b8b2a821a798b6b2968193a27382732173ba9296719731862198a092a082a032a0a94086b998b6b296617587a380a3a273a07391439043a07275a19671a471a3714371973170317621
private theorem box27686_25_gram1957_checked : box27686_25_gram1957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1955_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1957_run (by decide +kernel)

def box27686_25_gram1955 : Tree 12 := .split 38 0x61a5a62161a5a621862161a5a62161a582732173a62132a0a27361a592a032a0a9409840a273217380739143904382a1a0515031403132a084a743a787a3a2732173a073a072a37153717031 1 7 (-55487416472573) box27686_25_gram1956 box27686_25_gram1957
private theorem box27686_25_gram1955_checked : box27686_25_gram1955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1951_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1955_run box27686_25_gram1955_left_eq box27686_25_gram1955_right_eq box27686_25_gram1956_checked box27686_25_gram1957_checked

def box27686_25_gram1951 : Tree 12 := .split 8 0xa653635252735073537187a175a1a471 3 7 (61007627871623) box27686_25_gram1952 box27686_25_gram1955
private theorem box27686_25_gram1951_checked : box27686_25_gram1951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1950_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1951_run box27686_25_gram1951_left_eq box27686_25_gram1951_right_eq box27686_25_gram1952_checked box27686_25_gram1955_checked

private def box27686_25_gram1958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1950_right.bind (run row27686Orientation.signs 32 0x32a0a94061a5a62121a76175a2732173a0515031762132a021a761a5a2732173a073a653765363525371705132a087a3a2735273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_25_gram1958_run0 : Option (Grid 12) := box27686_25_gram1958_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1958_run0_eq : (box27686_25_gram1950_right.bind (run row27686Orientation.signs 32 0x32a0a94061a5a62121a76175a2732173a0515031762132a021a761a5a2732173a073a653765363525371705132a087a3a2735273a073507387a175a1a471a371)) = box27686_25_gram1958_run0 := by decide +kernel

private theorem box27686_25_gram1958_run : box27686_25_gram1950_right.bind (run row27686Orientation.signs 32 0x32a0a94061a5a62121a76175a2732173a0515031762132a021a761a5a2732173a073a653765363525371705132a087a3a2735273a073507387a175a1a471a371) = box27686_25_gram1958_run0 :=
  box27686_25_gram1958_run0_eq

private def box27686_25_gram1958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1958_run0 0 0 3 7 (61007627871623) false).map Grid.toRows)
private def box27686_25_gram1958_left : Option (Grid 12) := box27686_25_gram1958_leftRows.map Grid.ofRows
private theorem box27686_25_gram1958_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1958_run0 0 0 3 7 (61007627871623) false = box27686_25_gram1958_left := by decide +kernel

private def box27686_25_gram1958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1958_run0 0 0 3 7 (61007627871623) true).map Grid.toRows)
private def box27686_25_gram1958_right : Option (Grid 12) := box27686_25_gram1958_rightRows.map Grid.ofRows
private theorem box27686_25_gram1958_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1958_run0 0 0 3 7 (61007627871623) true = box27686_25_gram1958_right := by decide +kernel

private def box27686_25_gram1959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1958_left.bind (run row27686Orientation.signs 32 0x76919761763163b996b8b39898b661a596719731a621862176219840914086b984a721a798b661a597a390a3a2738273817321738073914387a180a196717051973150314031a6218621762132a0a940984084a743a732a721a797a387a390a380a3a27382738173217380739143a072a371537143717031))).map Grid.toRows)
private def box27686_25_gram1959_run0 : Option (Grid 12) := box27686_25_gram1959_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1959_run0_eq : (box27686_25_gram1958_left.bind (run row27686Orientation.signs 32 0x76919761763163b996b8b39898b661a596719731a621862176219840914086b984a721a798b661a597a390a3a2738273817321738073914387a180a196717051973150314031a6218621762132a0a940984084a743a732a721a797a387a390a380a3a27382738173217380739143a072a371537143717031)) = box27686_25_gram1959_run0 := by decide +kernel

private def box27686_25_gram1959_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1959_run0.bind (run row27686Orientation.signs 28 0x76919761763163b996b8b39898b661a596719731a621862176219840914086b984a721a798b661a597a390a3a27382738173217380739143))).map Grid.toRows)
private def box27686_25_gram1959_run32 : Option (Grid 12) := box27686_25_gram1959_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1959_run32_eq : (box27686_25_gram1959_run0.bind (run row27686Orientation.signs 28 0x76919761763163b996b8b39898b661a596719731a621862176219840914086b984a721a798b661a597a390a3a27382738173217380739143)) = box27686_25_gram1959_run32 := by decide +kernel

private theorem box27686_25_gram1959_run : box27686_25_gram1958_left.bind (run row27686Orientation.signs 60 0x76919761763163b996b8b39898b661a596719731a621862176219840914086b984a721a798b661a597a390a3a2738273817321738073914387a180a196717051973150314031a6218621762132a0a940984084a743a732a721a797a387a390a380a3a27382738173217380739143a072a371537143717031) = box27686_25_gram1959_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x76919761763163b996b8b39898b661a596719731a621862176219840914086b984a721a798b661a597a390a3a2738273817321738073914387a180a196717051973150314031a6218621762132a0a940984084a743a732a721a797a387a390a380a3a27382738173217380739143a072a371537143717031 box27686_25_gram1959_run0_eq (box27686_25_gram1959_run32_eq)

def box27686_25_gram1959 : Tree 12 := .close 60 0x76919761763163b996b8b39898b661a596719731a621862176219840914086b984a721a798b661a597a390a3a2738273817321738073914387a180a196717051973150314031a6218621762132a0a940984084a743a732a721a797a387a390a380a3a27382738173217380739143a072a371537143717031
private theorem box27686_25_gram1959_checked : box27686_25_gram1959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1958_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1959_run (by decide +kernel)

private def box27686_25_gram1960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1958_right.bind (run row27686Orientation.signs 32 0x63a996b898b69671a62186217621a321632132a0a94098402130321086b984a721a798b661a587a390a3a2738273807381a270a2a3729671a051973150314031a6218621762132a0a94098409740213084a732a721a787a390a3a2738273817380739143a072a371537143717031))).map Grid.toRows)
private def box27686_25_gram1960_run0 : Option (Grid 12) := box27686_25_gram1960_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1960_run0_eq : (box27686_25_gram1958_right.bind (run row27686Orientation.signs 32 0x63a996b898b69671a62186217621a321632132a0a94098402130321086b984a721a798b661a587a390a3a2738273807381a270a2a3729671a051973150314031a6218621762132a0a94098409740213084a732a721a787a390a3a2738273817380739143a072a371537143717031)) = box27686_25_gram1960_run0 := by decide +kernel

private def box27686_25_gram1960_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1960_run0.bind (run row27686Orientation.signs 23 0x63a996b898b69671a62186217621a321632132a0a94098402130321086b984a721a798b661a587a390a3a2738273))).map Grid.toRows)
private def box27686_25_gram1960_run32 : Option (Grid 12) := box27686_25_gram1960_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1960_run32_eq : (box27686_25_gram1960_run0.bind (run row27686Orientation.signs 23 0x63a996b898b69671a62186217621a321632132a0a94098402130321086b984a721a798b661a587a390a3a2738273)) = box27686_25_gram1960_run32 := by decide +kernel

private theorem box27686_25_gram1960_run : box27686_25_gram1958_right.bind (run row27686Orientation.signs 55 0x63a996b898b69671a62186217621a321632132a0a94098402130321086b984a721a798b661a587a390a3a2738273807381a270a2a3729671a051973150314031a6218621762132a0a94098409740213084a732a721a787a390a3a2738273817380739143a072a371537143717031) = box27686_25_gram1960_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63a996b898b69671a62186217621a321632132a0a94098402130321086b984a721a798b661a587a390a3a2738273807381a270a2a3729671a051973150314031a6218621762132a0a94098409740213084a732a721a787a390a3a2738273817380739143a072a371537143717031 box27686_25_gram1960_run0_eq (box27686_25_gram1960_run32_eq)

def box27686_25_gram1960 : Tree 12 := .close 55 0x63a996b898b69671a62186217621a321632132a0a94098402130321086b984a721a798b661a587a390a3a2738273807381a270a2a3729671a051973150314031a6218621762132a0a94098409740213084a732a721a787a390a3a2738273817380739143a072a371537143717031
private theorem box27686_25_gram1960_checked : box27686_25_gram1960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1958_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1960_run (by decide +kernel)

def box27686_25_gram1958 : Tree 12 := .split 32 0x32a0a94061a5a62121a76175a2732173a0515031762132a021a761a5a2732173a073a653765363525371705132a087a3a2735273a073507387a175a1a471a371 3 7 (61007627871623) box27686_25_gram1959 box27686_25_gram1960
private theorem box27686_25_gram1958_checked : box27686_25_gram1958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1950_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1958_run box27686_25_gram1958_left_eq box27686_25_gram1958_right_eq box27686_25_gram1959_checked box27686_25_gram1960_checked

def box27686_25_gram1950 : Tree 12 := .split 6 0x637240313270a07243717031 1 10 (150816105435593) box27686_25_gram1951 box27686_25_gram1958
private theorem box27686_25_gram1950_checked : box27686_25_gram1950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1942_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1950_run box27686_25_gram1950_left_eq box27686_25_gram1950_right_eq box27686_25_gram1951_checked box27686_25_gram1958_checked

def box27686_25_gram1942 : Tree 12 := .split 3 0x923043a73270 1 7 (-61157902896872) box27686_25_gram1943 box27686_25_gram1950
theorem box27686_25_gram1942_checked : box27686_25_gram1942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1924_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1942_run box27686_25_gram1942_left_eq box27686_25_gram1942_right_eq box27686_25_gram1943_checked box27686_25_gram1950_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
