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
private def box27686_25_gram2104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2103_left.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031))).map Grid.toRows)
private def box27686_25_gram2104_run0 : Option (Grid 12) := box27686_25_gram2104_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2104_run0_eq : (box27686_25_gram2103_left.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031)) = box27686_25_gram2104_run0 := by decide +kernel

private theorem box27686_25_gram2104_run : box27686_25_gram2103_left.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031) = box27686_25_gram2104_run0 :=
  box27686_25_gram2104_run0_eq

private def box27686_25_gram2104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2104_run0 0 0 1 7 (-61157902896872) false).map Grid.toRows)
private def box27686_25_gram2104_left : Option (Grid 12) := box27686_25_gram2104_leftRows.map Grid.ofRows
private theorem box27686_25_gram2104_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2104_run0 0 0 1 7 (-61157902896872) false = box27686_25_gram2104_left := by decide +kernel

private def box27686_25_gram2104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2104_run0 0 0 1 7 (-61157902896872) true).map Grid.toRows)
private def box27686_25_gram2104_right : Option (Grid 12) := box27686_25_gram2104_rightRows.map Grid.ofRows
private theorem box27686_25_gram2104_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2104_run0 0 0 1 7 (-61157902896872) true = box27686_25_gram2104_right := by decide +kernel

private def box27686_25_gram2105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2104_left.bind (run row27686Orientation.signs 5 0x40319143437197317031))).map Grid.toRows)
private def box27686_25_gram2105_run0 : Option (Grid 12) := box27686_25_gram2105_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2105_run0_eq : (box27686_25_gram2104_left.bind (run row27686Orientation.signs 5 0x40319143437197317031)) = box27686_25_gram2105_run0 := by decide +kernel

private theorem box27686_25_gram2105_run : box27686_25_gram2104_left.bind (run row27686Orientation.signs 5 0x40319143437197317031) = box27686_25_gram2105_run0 :=
  box27686_25_gram2105_run0_eq

private def box27686_25_gram2105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2105_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram2105_left : Option (Grid 12) := box27686_25_gram2105_leftRows.map Grid.ofRows
private theorem box27686_25_gram2105_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2105_run0 0 0 1 10 (129203739988456) false = box27686_25_gram2105_left := by decide +kernel

private def box27686_25_gram2105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2105_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram2105_right : Option (Grid 12) := box27686_25_gram2105_rightRows.map Grid.ofRows
private theorem box27686_25_gram2105_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2105_run0 0 0 1 10 (129203739988456) true = box27686_25_gram2105_right := by decide +kernel

private def box27686_25_gram2106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2105_left.bind (run row27686Orientation.signs 17 0x9840847187a1819384a0984084938073984084a787a380a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_25_gram2106_run0 : Option (Grid 12) := box27686_25_gram2106_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2106_run0_eq : (box27686_25_gram2105_left.bind (run row27686Orientation.signs 17 0x9840847187a1819384a0984084938073984084a787a380a3a07387a175a1a471a371)) = box27686_25_gram2106_run0 := by decide +kernel

private theorem box27686_25_gram2106_run : box27686_25_gram2105_left.bind (run row27686Orientation.signs 17 0x9840847187a1819384a0984084938073984084a787a380a3a07387a175a1a471a371) = box27686_25_gram2106_run0 :=
  box27686_25_gram2106_run0_eq

private def box27686_25_gram2106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2106_run0 0 0 3 7 (72814261636184) false).map Grid.toRows)
private def box27686_25_gram2106_left : Option (Grid 12) := box27686_25_gram2106_leftRows.map Grid.ofRows
private theorem box27686_25_gram2106_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2106_run0 0 0 3 7 (72814261636184) false = box27686_25_gram2106_left := by decide +kernel

private def box27686_25_gram2106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2106_run0 0 0 3 7 (72814261636184) true).map Grid.toRows)
private def box27686_25_gram2106_right : Option (Grid 12) := box27686_25_gram2106_rightRows.map Grid.ofRows
private theorem box27686_25_gram2106_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2106_run0 0 0 3 7 (72814261636184) true = box27686_25_gram2106_right := by decide +kernel

private def box27686_25_gram2107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2106_left.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b56287a1b781b281b5719571874184909840b398b198b265b1848193987382739173b781b571847187419731903184909840b19891749783b183807387a184a1b781874190319840b184b7938193b183917384719031b39891749783807387a1819391738741984091749783527321738073904387a184a1874140313270849381939143537143717031))).map Grid.toRows)
private def box27686_25_gram2107_run0 : Option (Grid 12) := box27686_25_gram2107_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2107_run0_eq : (box27686_25_gram2106_left.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b56287a1b781b281b5719571874184909840b398b198b265b1848193987382739173b781b571847187419731903184909840b19891749783b183807387a184a1b781874190319840b184b7938193b183917384719031b39891749783807387a1819391738741984091749783527321738073904387a184a1874140313270849381939143537143717031)) = box27686_25_gram2107_run0 := by decide +kernel

private def box27686_25_gram2107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2107_run0.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b56287a1b781b281b5719571874184909840b398b198b265b1848193987382739173b781b571847187419731903184909840b19891749783b183807387a184a1b781874190319840b184))).map Grid.toRows)
private def box27686_25_gram2107_run32 : Option (Grid 12) := box27686_25_gram2107_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2107_run32_eq : (box27686_25_gram2107_run0.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b56287a1b781b281b5719571874184909840b398b198b265b1848193987382739173b781b571847187419731903184909840b19891749783b183807387a184a1b781874190319840b184)) = box27686_25_gram2107_run32 := by decide +kernel

private def box27686_25_gram2107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2107_run32.bind (run row27686Orientation.signs 9 0x97b5b7959783b753b56287a1b781b281b571))).map Grid.toRows)
private def box27686_25_gram2107_run64 : Option (Grid 12) := box27686_25_gram2107_run64Rows.map Grid.ofRows
private theorem box27686_25_gram2107_run64_eq : (box27686_25_gram2107_run32.bind (run row27686Orientation.signs 9 0x97b5b7959783b753b56287a1b781b281b571)) = box27686_25_gram2107_run64 := by decide +kernel

private theorem box27686_25_gram2107_run : box27686_25_gram2106_left.bind (run row27686Orientation.signs 73 0x97b5b7959783b753b56287a1b781b281b5719571874184909840b398b198b265b1848193987382739173b781b571847187419731903184909840b19891749783b183807387a184a1b781874190319840b184b7938193b183917384719031b39891749783807387a1819391738741984091749783527321738073904387a184a1874140313270849381939143537143717031) = box27686_25_gram2107_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x97b5b7959783b753b56287a1b781b281b5719571874184909840b398b198b265b1848193987382739173b781b571847187419731903184909840b19891749783b183807387a184a1b781874190319840b184b7938193b183917384719031b39891749783807387a1819391738741984091749783527321738073904387a184a1874140313270849381939143537143717031 box27686_25_gram2107_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x97b5b7959783b753b56287a1b781b281b5719571874184909840b398b198b265b1848193987382739173b781b571847187419731903184909840b19891749783b183807387a184a1b781874190319840b184 box27686_25_gram2107_run32_eq (box27686_25_gram2107_run64_eq))

def box27686_25_gram2107 : Tree 12 := .close 73 0x97b5b7959783b753b56287a1b781b281b5719571874184909840b398b198b265b1848193987382739173b781b571847187419731903184909840b19891749783b183807387a184a1b781874190319840b184b7938193b183917384719031b39891749783807387a1819391738741984091749783527321738073904387a184a1874140313270849381939143537143717031
private theorem box27686_25_gram2107_checked : box27686_25_gram2107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2106_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2107_run (by decide +kernel)

private def box27686_25_gram2108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2106_right.bind (run row27686Orientation.signs 32 0x52b6b28182718731b198b59791748193978398739173b78195718741973191749783b183827387a184a181939173b398b1849174b793978387a184a187419840b39881939173847198409174978352732173807387a184a1327084938193914343717031))).map Grid.toRows)
private def box27686_25_gram2108_run0 : Option (Grid 12) := box27686_25_gram2108_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2108_run0_eq : (box27686_25_gram2106_right.bind (run row27686Orientation.signs 32 0x52b6b28182718731b198b59791748193978398739173b78195718741973191749783b183827387a184a181939173b398b1849174b793978387a184a187419840b39881939173847198409174978352732173807387a184a1327084938193914343717031)) = box27686_25_gram2108_run0 := by decide +kernel

private def box27686_25_gram2108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2108_run0.bind (run row27686Orientation.signs 18 0x52b6b28182718731b198b59791748193978398739173b78195718741973191749783b183))).map Grid.toRows)
private def box27686_25_gram2108_run32 : Option (Grid 12) := box27686_25_gram2108_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2108_run32_eq : (box27686_25_gram2108_run0.bind (run row27686Orientation.signs 18 0x52b6b28182718731b198b59791748193978398739173b78195718741973191749783b183)) = box27686_25_gram2108_run32 := by decide +kernel

private theorem box27686_25_gram2108_run : box27686_25_gram2106_right.bind (run row27686Orientation.signs 50 0x52b6b28182718731b198b59791748193978398739173b78195718741973191749783b183827387a184a181939173b398b1849174b793978387a184a187419840b39881939173847198409174978352732173807387a184a1327084938193914343717031) = box27686_25_gram2108_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x52b6b28182718731b198b59791748193978398739173b78195718741973191749783b183827387a184a181939173b398b1849174b793978387a184a187419840b39881939173847198409174978352732173807387a184a1327084938193914343717031 box27686_25_gram2108_run0_eq (box27686_25_gram2108_run32_eq)

def box27686_25_gram2108 : Tree 12 := .close 50 0x52b6b28182718731b198b59791748193978398739173b78195718741973191749783b183827387a184a181939173b398b1849174b793978387a184a187419840b39881939173847198409174978352732173807387a184a1327084938193914343717031
private theorem box27686_25_gram2108_checked : box27686_25_gram2108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2106_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2108_run (by decide +kernel)

def box27686_25_gram2106 : Tree 12 := .split 17 0x9840847187a1819384a0984084938073984084a787a380a3a07387a175a1a471a371 3 7 (72814261636184) box27686_25_gram2107 box27686_25_gram2108
private theorem box27686_25_gram2106_checked : box27686_25_gram2106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2105_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2106_run box27686_25_gram2106_left_eq box27686_25_gram2106_right_eq box27686_25_gram2107_checked box27686_25_gram2108_checked

private def box27686_25_gram2109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2105_right.bind (run row27686Orientation.signs 5 0x5073a07375a182a1a471))).map Grid.toRows)
private def box27686_25_gram2109_run0 : Option (Grid 12) := box27686_25_gram2109_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2109_run0_eq : (box27686_25_gram2105_right.bind (run row27686Orientation.signs 5 0x5073a07375a182a1a471)) = box27686_25_gram2109_run0 := by decide +kernel

private theorem box27686_25_gram2109_run : box27686_25_gram2105_right.bind (run row27686Orientation.signs 5 0x5073a07375a182a1a471) = box27686_25_gram2109_run0 :=
  box27686_25_gram2109_run0_eq

private def box27686_25_gram2109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2109_run0 0 0 3 7 (72814261636184) false).map Grid.toRows)
private def box27686_25_gram2109_left : Option (Grid 12) := box27686_25_gram2109_leftRows.map Grid.ofRows
private theorem box27686_25_gram2109_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2109_run0 0 0 3 7 (72814261636184) false = box27686_25_gram2109_left := by decide +kernel

private def box27686_25_gram2109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2109_run0 0 0 3 7 (72814261636184) true).map Grid.toRows)
private def box27686_25_gram2109_right : Option (Grid 12) := box27686_25_gram2109_rightRows.map Grid.ofRows
private theorem box27686_25_gram2109_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2109_run0 0 0 3 7 (72814261636184) true = box27686_25_gram2109_right := by decide +kernel

private def box27686_25_gram2110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2109_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b89675617597838273807387a1967186217621984061a581938273807376a287a18471a621984061a5819387a18471a621984061a5819398738073a65398436352957184719840974084938193a2735273217391439043637240313270984084a743a787a380a376536372a37153717031))).map Grid.toRows)
private def box27686_25_gram2110_run0 : Option (Grid 12) := box27686_25_gram2110_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2110_run0_eq : (box27686_25_gram2109_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b89675617597838273807387a1967186217621984061a581938273807376a287a18471a621984061a5819387a18471a621984061a5819398738073a65398436352957184719840974084938193a2735273217391439043637240313270984084a743a787a380a376536372a37153717031)) = box27686_25_gram2110_run0 := by decide +kernel

private def box27686_25_gram2110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2110_run0.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b89675617597838273807387a1967186217621984061a581938273807376a287a18471a621984061a5819387a18471a621))).map Grid.toRows)
private def box27686_25_gram2110_run32 : Option (Grid 12) := box27686_25_gram2110_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2110_run32_eq : (box27686_25_gram2110_run0.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b89675617597838273807387a1967186217621984061a581938273807376a287a18471a621984061a5819387a18471a621)) = box27686_25_gram2110_run32 := by decide +kernel

private theorem box27686_25_gram2110_run : box27686_25_gram2109_left.bind (run row27686Orientation.signs 64 0x60828072607276816081826186b996b89675617597838273807387a1967186217621984061a581938273807376a287a18471a621984061a5819387a18471a621984061a5819398738073a65398436352957184719840974084938193a2735273217391439043637240313270984084a743a787a380a376536372a37153717031) = box27686_25_gram2110_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x60828072607276816081826186b996b89675617597838273807387a1967186217621984061a581938273807376a287a18471a621984061a5819387a18471a621984061a5819398738073a65398436352957184719840974084938193a2735273217391439043637240313270984084a743a787a380a376536372a37153717031 box27686_25_gram2110_run0_eq (box27686_25_gram2110_run32_eq)

def box27686_25_gram2110 : Tree 12 := .close 64 0x60828072607276816081826186b996b89675617597838273807387a1967186217621984061a581938273807376a287a18471a621984061a5819387a18471a621984061a5819398738073a65398436352957184719840974084938193a2735273217391439043637240313270984084a743a787a380a376536372a37153717031
private theorem box27686_25_gram2110_checked : box27686_25_gram2110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2109_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2110_run (by decide +kernel)

private def box27686_25_gram2111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2109_right.bind (run row27686Orientation.signs 21 0x8471819398a0a940974021738073914390436372a05150314031327084a743a787a3a371637153717031))).map Grid.toRows)
private def box27686_25_gram2111_run0 : Option (Grid 12) := box27686_25_gram2111_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2111_run0_eq : (box27686_25_gram2109_right.bind (run row27686Orientation.signs 21 0x8471819398a0a940974021738073914390436372a05150314031327084a743a787a3a371637153717031)) = box27686_25_gram2111_run0 := by decide +kernel

private theorem box27686_25_gram2111_run : box27686_25_gram2109_right.bind (run row27686Orientation.signs 21 0x8471819398a0a940974021738073914390436372a05150314031327084a743a787a3a371637153717031) = box27686_25_gram2111_run0 :=
  box27686_25_gram2111_run0_eq

private def box27686_25_gram2111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2111_run0 0 0 1 10 (134874226412755) false).map Grid.toRows)
private def box27686_25_gram2111_left : Option (Grid 12) := box27686_25_gram2111_leftRows.map Grid.ofRows
private theorem box27686_25_gram2111_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2111_run0 0 0 1 10 (134874226412755) false = box27686_25_gram2111_left := by decide +kernel

private def box27686_25_gram2111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2111_run0 0 0 1 10 (134874226412755) true).map Grid.toRows)
private def box27686_25_gram2111_right : Option (Grid 12) := box27686_25_gram2111_rightRows.map Grid.ofRows
private theorem box27686_25_gram2111_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2111_run0 0 0 1 10 (134874226412755) true = box27686_25_gram2111_right := by decide +kernel

private def box27686_25_gram2112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2111_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a184a1957186217621984086b961a596a38493819382738073a653914376926352537192a032a0a94043a7a67592a39783a2735273984387a175a184a182a1a471a371a051))).map Grid.toRows)
private def box27686_25_gram2112_run0 : Option (Grid 12) := box27686_25_gram2112_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2112_run0_eq : (box27686_25_gram2111_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a184a1957186217621984086b961a596a38493819382738073a653914376926352537192a032a0a94043a7a67592a39783a2735273984387a175a184a182a1a471a371a051)) = box27686_25_gram2112_run0 := by decide +kernel

private def box27686_25_gram2112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2112_run0.bind (run row27686Orientation.signs 8 0x409898b696759783807387a184a19571))).map Grid.toRows)
private def box27686_25_gram2112_run32 : Option (Grid 12) := box27686_25_gram2112_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2112_run32_eq : (box27686_25_gram2112_run0.bind (run row27686Orientation.signs 8 0x409898b696759783807387a184a19571)) = box27686_25_gram2112_run32 := by decide +kernel

private theorem box27686_25_gram2112_run : box27686_25_gram2111_left.bind (run row27686Orientation.signs 40 0x409898b696759783807387a184a1957186217621984086b961a596a38493819382738073a653914376926352537192a032a0a94043a7a67592a39783a2735273984387a175a184a182a1a471a371a051) = box27686_25_gram2112_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x409898b696759783807387a184a1957186217621984086b961a596a38493819382738073a653914376926352537192a032a0a94043a7a67592a39783a2735273984387a175a184a182a1a471a371a051 box27686_25_gram2112_run0_eq (box27686_25_gram2112_run32_eq)

def box27686_25_gram2112 : Tree 12 := .close 40 0x409898b696759783807387a184a1957186217621984086b961a596a38493819382738073a653914376926352537192a032a0a94043a7a67592a39783a2735273984387a175a184a182a1a471a371a051
private theorem box27686_25_gram2112_checked : box27686_25_gram2112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2111_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2112_run (by decide +kernel)

private def box27686_25_gram2113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2111_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783984387a184a195718621762186b961a596a381938273a6537653984391436352537132a0a94043a7a675527387a175a184a182a1a471a371a051))).map Grid.toRows)
private def box27686_25_gram2113_run0 : Option (Grid 12) := box27686_25_gram2113_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2113_run0_eq : (box27686_25_gram2111_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783984387a184a195718621762186b961a596a381938273a6537653984391436352537132a0a94043a7a675527387a175a184a182a1a471a371a051)) = box27686_25_gram2113_run0 := by decide +kernel

private def box27686_25_gram2113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2113_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6))).map Grid.toRows)
private def box27686_25_gram2113_run32 : Option (Grid 12) := box27686_25_gram2113_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2113_run32_eq : (box27686_25_gram2113_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6)) = box27686_25_gram2113_run32 := by decide +kernel

private theorem box27686_25_gram2113_run : box27686_25_gram2111_right.bind (run row27686Orientation.signs 36 0x63b996b8b39898b6967563759783984387a184a195718621762186b961a596a381938273a6537653984391436352537132a0a94043a7a675527387a175a184a182a1a471a371a051) = box27686_25_gram2113_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x63b996b8b39898b6967563759783984387a184a195718621762186b961a596a381938273a6537653984391436352537132a0a94043a7a675527387a175a184a182a1a471a371a051 box27686_25_gram2113_run0_eq (box27686_25_gram2113_run32_eq)

def box27686_25_gram2113 : Tree 12 := .close 36 0x63b996b8b39898b6967563759783984387a184a195718621762186b961a596a381938273a6537653984391436352537132a0a94043a7a675527387a175a184a182a1a471a371a051
private theorem box27686_25_gram2113_checked : box27686_25_gram2113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2111_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2113_run (by decide +kernel)

def box27686_25_gram2111 : Tree 12 := .split 21 0x8471819398a0a940974021738073914390436372a05150314031327084a743a787a3a371637153717031 1 10 (134874226412755) box27686_25_gram2112 box27686_25_gram2113
private theorem box27686_25_gram2111_checked : box27686_25_gram2111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2109_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2111_run box27686_25_gram2111_left_eq box27686_25_gram2111_right_eq box27686_25_gram2112_checked box27686_25_gram2113_checked

def box27686_25_gram2109 : Tree 12 := .split 5 0x5073a07375a182a1a471 3 7 (72814261636184) box27686_25_gram2110 box27686_25_gram2111
private theorem box27686_25_gram2109_checked : box27686_25_gram2109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2105_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2109_run box27686_25_gram2109_left_eq box27686_25_gram2109_right_eq box27686_25_gram2110_checked box27686_25_gram2111_checked

def box27686_25_gram2105 : Tree 12 := .split 5 0x40319143437197317031 1 10 (129203739988456) box27686_25_gram2106 box27686_25_gram2109
private theorem box27686_25_gram2105_checked : box27686_25_gram2105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2104_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2105_run box27686_25_gram2105_left_eq box27686_25_gram2105_right_eq box27686_25_gram2106_checked box27686_25_gram2109_checked

private def box27686_25_gram2114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2104_right.bind (run row27686Orientation.signs 6 0x32705073a07275a143717031))).map Grid.toRows)
private def box27686_25_gram2114_run0 : Option (Grid 12) := box27686_25_gram2114_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2114_run0_eq : (box27686_25_gram2104_right.bind (run row27686Orientation.signs 6 0x32705073a07275a143717031)) = box27686_25_gram2114_run0 := by decide +kernel

private theorem box27686_25_gram2114_run : box27686_25_gram2104_right.bind (run row27686Orientation.signs 6 0x32705073a07275a143717031) = box27686_25_gram2114_run0 :=
  box27686_25_gram2114_run0_eq

private def box27686_25_gram2114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2114_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram2114_left : Option (Grid 12) := box27686_25_gram2114_leftRows.map Grid.ofRows
private theorem box27686_25_gram2114_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2114_run0 0 0 1 10 (129203739988456) false = box27686_25_gram2114_left := by decide +kernel

private def box27686_25_gram2114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2114_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram2114_right : Option (Grid 12) := box27686_25_gram2114_rightRows.map Grid.ofRows
private theorem box27686_25_gram2114_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2114_run0 0 0 1 10 (129203739988456) true = box27686_25_gram2114_right := by decide +kernel

private def box27686_25_gram2115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2114_left.bind (run row27686Orientation.signs 32 0x87a18193984084a0807387a181939840807387a184a0819380737653637287a19840819384a09840a0517051503184a084938073914353714031984084a743a787a380a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_25_gram2115_run0 : Option (Grid 12) := box27686_25_gram2115_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2115_run0_eq : (box27686_25_gram2114_left.bind (run row27686Orientation.signs 32 0x87a18193984084a0807387a181939840807387a184a0819380737653637287a19840819384a09840a0517051503184a084938073914353714031984084a743a787a380a3a07387a175a1a471a371)) = box27686_25_gram2115_run0 := by decide +kernel

private def box27686_25_gram2115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2115_run0.bind (run row27686Orientation.signs 7 0x87a18193984084a0807387a18193))).map Grid.toRows)
private def box27686_25_gram2115_run32 : Option (Grid 12) := box27686_25_gram2115_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2115_run32_eq : (box27686_25_gram2115_run0.bind (run row27686Orientation.signs 7 0x87a18193984084a0807387a18193)) = box27686_25_gram2115_run32 := by decide +kernel

private theorem box27686_25_gram2115_run : box27686_25_gram2114_left.bind (run row27686Orientation.signs 39 0x87a18193984084a0807387a181939840807387a184a0819380737653637287a19840819384a09840a0517051503184a084938073914353714031984084a743a787a380a3a07387a175a1a471a371) = box27686_25_gram2115_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x87a18193984084a0807387a181939840807387a184a0819380737653637287a19840819384a09840a0517051503184a084938073914353714031984084a743a787a380a3a07387a175a1a471a371 box27686_25_gram2115_run0_eq (box27686_25_gram2115_run32_eq)

private def box27686_25_gram2115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2115_run32 0 0 3 7 (72814261636184) false).map Grid.toRows)
private def box27686_25_gram2115_left : Option (Grid 12) := box27686_25_gram2115_leftRows.map Grid.ofRows
private theorem box27686_25_gram2115_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2115_run32 0 0 3 7 (72814261636184) false = box27686_25_gram2115_left := by decide +kernel

private def box27686_25_gram2115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2115_run32 0 0 3 7 (72814261636184) true).map Grid.toRows)
private def box27686_25_gram2115_right : Option (Grid 12) := box27686_25_gram2115_rightRows.map Grid.ofRows
private theorem box27686_25_gram2115_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2115_run32 0 0 3 7 (72814261636184) true = box27686_25_gram2115_right := by decide +kernel

private def box27686_25_gram2116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2115_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984096b861a58471a6218621984061a597838273807387a184719731a62161a584938193a2732173a6537653914363523270984043a787a35273904363728471a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram2116_run0 : Option (Grid 12) := box27686_25_gram2116_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2116_run0_eq : (box27686_25_gram2115_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984096b861a58471a6218621984061a597838273807387a184719731a62161a584938193a2732173a6537653914363523270984043a787a35273904363728471a3715371437170313270)) = box27686_25_gram2116_run0 := by decide +kernel

private def box27686_25_gram2116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2116_run0.bind (run row27686Orientation.signs 11 0x86b996b898b6967186217621984096b861a58471a621))).map Grid.toRows)
private def box27686_25_gram2116_run32 : Option (Grid 12) := box27686_25_gram2116_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2116_run32_eq : (box27686_25_gram2116_run0.bind (run row27686Orientation.signs 11 0x86b996b898b6967186217621984096b861a58471a621)) = box27686_25_gram2116_run32 := by decide +kernel

private theorem box27686_25_gram2116_run : box27686_25_gram2115_left.bind (run row27686Orientation.signs 43 0x86b996b898b6967186217621984096b861a58471a6218621984061a597838273807387a184719731a62161a584938193a2732173a6537653914363523270984043a787a35273904363728471a3715371437170313270) = box27686_25_gram2116_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x86b996b898b6967186217621984096b861a58471a6218621984061a597838273807387a184719731a62161a584938193a2732173a6537653914363523270984043a787a35273904363728471a3715371437170313270 box27686_25_gram2116_run0_eq (box27686_25_gram2116_run32_eq)

def box27686_25_gram2116 : Tree 12 := .close 43 0x86b996b898b6967186217621984096b861a58471a6218621984061a597838273807387a184719731a62161a584938193a2732173a6537653914363523270984043a787a35273904363728471a3715371437170313270
private theorem box27686_25_gram2116_checked : box27686_25_gram2116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2115_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2116_run (by decide +kernel)

private def box27686_25_gram2117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2115_right.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617596718621762196b861a5a621862161a5a621984061a595718471a62161a5978382738073a6537653635287a1973184938193a2735273217391439043637240313270984043a78471a37153717031))).map Grid.toRows)
private def box27686_25_gram2117_run0 : Option (Grid 12) := box27686_25_gram2117_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2117_run0_eq : (box27686_25_gram2115_right.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617596718621762196b861a5a621862161a5a621984061a595718471a62161a5978382738073a6537653635287a1973184938193a2735273217391439043637240313270984043a78471a37153717031)) = box27686_25_gram2117_run0 := by decide +kernel

private def box27686_25_gram2117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2117_run0.bind (run row27686Orientation.signs 13 0x826186b996b898b69675617596718621762196b861a5a6218621))).map Grid.toRows)
private def box27686_25_gram2117_run32 : Option (Grid 12) := box27686_25_gram2117_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2117_run32_eq : (box27686_25_gram2117_run0.bind (run row27686Orientation.signs 13 0x826186b996b898b69675617596718621762196b861a5a6218621)) = box27686_25_gram2117_run32 := by decide +kernel

private theorem box27686_25_gram2117_run : box27686_25_gram2115_right.bind (run row27686Orientation.signs 45 0x826186b996b898b69675617596718621762196b861a5a621862161a5a621984061a595718471a62161a5978382738073a6537653635287a1973184938193a2735273217391439043637240313270984043a78471a37153717031) = box27686_25_gram2117_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x826186b996b898b69675617596718621762196b861a5a621862161a5a621984061a595718471a62161a5978382738073a6537653635287a1973184938193a2735273217391439043637240313270984043a78471a37153717031 box27686_25_gram2117_run0_eq (box27686_25_gram2117_run32_eq)

def box27686_25_gram2117 : Tree 12 := .close 45 0x826186b996b898b69675617596718621762196b861a5a621862161a5a621984061a595718471a62161a5978382738073a6537653635287a1973184938193a2735273217391439043637240313270984043a78471a37153717031
private theorem box27686_25_gram2117_checked : box27686_25_gram2117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2115_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2117_run (by decide +kernel)

def box27686_25_gram2115 : Tree 12 := .split 39 0x87a18193984084a0807387a181939840807387a184a0819380737653637287a19840819384a09840a0517051503184a084938073914353714031984084a743a787a380a3a07387a175a1a471a371 3 7 (72814261636184) box27686_25_gram2116 box27686_25_gram2117
private theorem box27686_25_gram2115_checked : box27686_25_gram2115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2114_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2115_run box27686_25_gram2115_left_eq box27686_25_gram2115_right_eq box27686_25_gram2116_checked box27686_25_gram2117_checked

private def box27686_25_gram2118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2114_right.bind (run row27686Orientation.signs 6 0x76a2a27375a182a1a471a371))).map Grid.toRows)
private def box27686_25_gram2118_run0 : Option (Grid 12) := box27686_25_gram2118_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2118_run0_eq : (box27686_25_gram2114_right.bind (run row27686Orientation.signs 6 0x76a2a27375a182a1a471a371)) = box27686_25_gram2118_run0 := by decide +kernel

private theorem box27686_25_gram2118_run : box27686_25_gram2114_right.bind (run row27686Orientation.signs 6 0x76a2a27375a182a1a471a371) = box27686_25_gram2118_run0 :=
  box27686_25_gram2118_run0_eq

private def box27686_25_gram2118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2118_run0 0 0 3 7 (72814261636184) false).map Grid.toRows)
private def box27686_25_gram2118_left : Option (Grid 12) := box27686_25_gram2118_leftRows.map Grid.ofRows
private theorem box27686_25_gram2118_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2118_run0 0 0 3 7 (72814261636184) false = box27686_25_gram2118_left := by decide +kernel

private def box27686_25_gram2118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2118_run0 0 0 3 7 (72814261636184) true).map Grid.toRows)
private def box27686_25_gram2118_right : Option (Grid 12) := box27686_25_gram2118_rightRows.map Grid.ofRows
private theorem box27686_25_gram2118_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2118_run0 0 0 3 7 (72814261636184) true = box27686_25_gram2118_right := by decide +kernel

private def box27686_25_gram2119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2118_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b9617596718471762184a061a58493819376a29731a62198a0a94061a5a273827321738073a653914390436352a05150314031327043a787a352736372a072a371537143717031))).map Grid.toRows)
private def box27686_25_gram2119_run0 : Option (Grid 12) := box27686_25_gram2119_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2119_run0_eq : (box27686_25_gram2118_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b9617596718471762184a061a58493819376a29731a62198a0a94061a5a273827321738073a653914390436352a05150314031327043a787a352736372a072a371537143717031)) = box27686_25_gram2119_run0 := by decide +kernel

private def box27686_25_gram2119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2119_run0.bind (run row27686Orientation.signs 11 0x86b996b898b6967186217621984086b9617596718471))).map Grid.toRows)
private def box27686_25_gram2119_run32 : Option (Grid 12) := box27686_25_gram2119_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2119_run32_eq : (box27686_25_gram2119_run0.bind (run row27686Orientation.signs 11 0x86b996b898b6967186217621984086b9617596718471)) = box27686_25_gram2119_run32 := by decide +kernel

private theorem box27686_25_gram2119_run : box27686_25_gram2118_left.bind (run row27686Orientation.signs 43 0x86b996b898b6967186217621984086b9617596718471762184a061a58493819376a29731a62198a0a94061a5a273827321738073a653914390436352a05150314031327043a787a352736372a072a371537143717031) = box27686_25_gram2119_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x86b996b898b6967186217621984086b9617596718471762184a061a58493819376a29731a62198a0a94061a5a273827321738073a653914390436352a05150314031327043a787a352736372a072a371537143717031 box27686_25_gram2119_run0_eq (box27686_25_gram2119_run32_eq)

def box27686_25_gram2119 : Tree 12 := .close 43 0x86b996b898b6967186217621984086b9617596718471762184a061a58493819376a29731a62198a0a94061a5a273827321738073a653914390436352a05150314031327043a787a352736372a072a371537143717031
private theorem box27686_25_gram2119_checked : box27686_25_gram2119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2118_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2119_run (by decide +kernel)

private def box27686_25_gram2120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2118_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b996756175967184717621984061a584938193765395719731a62198a084a0a94061a58493a273827321738073a653914390436352a05150314031327043a787a352736372a072a37153717031))).map Grid.toRows)
private def box27686_25_gram2120_run0 : Option (Grid 12) := box27686_25_gram2120_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2120_run0_eq : (box27686_25_gram2118_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b996756175967184717621984061a584938193765395719731a62198a084a0a94061a58493a273827321738073a653914390436352a05150314031327043a787a352736372a072a37153717031)) = box27686_25_gram2120_run0 := by decide +kernel

private def box27686_25_gram2120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2120_run0.bind (run row27686Orientation.signs 14 0x86b996b898b6967186217621984086b9967561759671847176219840))).map Grid.toRows)
private def box27686_25_gram2120_run32 : Option (Grid 12) := box27686_25_gram2120_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2120_run32_eq : (box27686_25_gram2120_run0.bind (run row27686Orientation.signs 14 0x86b996b898b6967186217621984086b9967561759671847176219840)) = box27686_25_gram2120_run32 := by decide +kernel

private theorem box27686_25_gram2120_run : box27686_25_gram2118_right.bind (run row27686Orientation.signs 46 0x86b996b898b6967186217621984086b996756175967184717621984061a584938193765395719731a62198a084a0a94061a58493a273827321738073a653914390436352a05150314031327043a787a352736372a072a37153717031) = box27686_25_gram2120_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x86b996b898b6967186217621984086b996756175967184717621984061a584938193765395719731a62198a084a0a94061a58493a273827321738073a653914390436352a05150314031327043a787a352736372a072a37153717031 box27686_25_gram2120_run0_eq (box27686_25_gram2120_run32_eq)

def box27686_25_gram2120 : Tree 12 := .close 46 0x86b996b898b6967186217621984086b996756175967184717621984061a584938193765395719731a62198a084a0a94061a58493a273827321738073a653914390436352a05150314031327043a787a352736372a072a37153717031
private theorem box27686_25_gram2120_checked : box27686_25_gram2120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2118_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2120_run (by decide +kernel)

def box27686_25_gram2118 : Tree 12 := .split 6 0x76a2a27375a182a1a471a371 3 7 (72814261636184) box27686_25_gram2119 box27686_25_gram2120
private theorem box27686_25_gram2118_checked : box27686_25_gram2118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2114_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2118_run box27686_25_gram2118_left_eq box27686_25_gram2118_right_eq box27686_25_gram2119_checked box27686_25_gram2120_checked

def box27686_25_gram2114 : Tree 12 := .split 6 0x32705073a07275a143717031 1 10 (129203739988456) box27686_25_gram2115 box27686_25_gram2118
private theorem box27686_25_gram2114_checked : box27686_25_gram2114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2104_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2114_run box27686_25_gram2114_left_eq box27686_25_gram2114_right_eq box27686_25_gram2115_checked box27686_25_gram2118_checked

def box27686_25_gram2104 : Tree 12 := .split 5 0x9230327043a7a3717031 1 7 (-61157902896872) box27686_25_gram2105 box27686_25_gram2114
theorem box27686_25_gram2104_checked : box27686_25_gram2104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2103_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2104_run box27686_25_gram2104_left_eq box27686_25_gram2104_right_eq box27686_25_gram2105_checked box27686_25_gram2114_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
