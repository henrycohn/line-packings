module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram2506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2484_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_27_gram2506_run0 : Option (Grid 12) := box27686_27_gram2506_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2506_run0_eq : (box27686_27_gram2484_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_27_gram2506_run0 := by decide +kernel

private theorem box27686_27_gram2506_run : box27686_27_gram2484_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_27_gram2506_run0 :=
  box27686_27_gram2506_run0_eq

private def box27686_27_gram2506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2506_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram2506_left : Option (Grid 12) := box27686_27_gram2506_leftRows.map Grid.ofRows
private theorem box27686_27_gram2506_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2506_run0 0 0 1 10 (129890654105473) false = box27686_27_gram2506_left := by decide +kernel

private def box27686_27_gram2506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2506_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram2506_right : Option (Grid 12) := box27686_27_gram2506_rightRows.map Grid.ofRows
private theorem box27686_27_gram2506_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2506_run0 0 0 1 10 (129890654105473) true = box27686_27_gram2506_right := by decide +kernel

private def box27686_27_gram2507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2506_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_27_gram2507_run0 : Option (Grid 12) := box27686_27_gram2507_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2507_run0_eq : (box27686_27_gram2506_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_27_gram2507_run0 := by decide +kernel

private theorem box27686_27_gram2507_run : box27686_27_gram2506_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_27_gram2507_run0 :=
  box27686_27_gram2507_run0_eq

private def box27686_27_gram2507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2507_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram2507_left : Option (Grid 12) := box27686_27_gram2507_leftRows.map Grid.ofRows
private theorem box27686_27_gram2507_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2507_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram2507_left := by decide +kernel

private def box27686_27_gram2507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2507_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram2507_right : Option (Grid 12) := box27686_27_gram2507_rightRows.map Grid.ofRows
private theorem box27686_27_gram2507_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2507_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram2507_right := by decide +kernel

private def box27686_27_gram2508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2507_left.bind (run row27686Orientation.signs 11 0x765363725371327043a7504375a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram2508_run0 : Option (Grid 12) := box27686_27_gram2508_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2508_run0_eq : (box27686_27_gram2507_left.bind (run row27686Orientation.signs 11 0x765363725371327043a7504375a1a471a37143717031)) = box27686_27_gram2508_run0 := by decide +kernel

private theorem box27686_27_gram2508_run : box27686_27_gram2507_left.bind (run row27686Orientation.signs 11 0x765363725371327043a7504375a1a471a37143717031) = box27686_27_gram2508_run0 :=
  box27686_27_gram2508_run0_eq

private def box27686_27_gram2508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2508_run0 0 0 3 7 (85303353836932) false).map Grid.toRows)
private def box27686_27_gram2508_left : Option (Grid 12) := box27686_27_gram2508_leftRows.map Grid.ofRows
private theorem box27686_27_gram2508_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2508_run0 0 0 3 7 (85303353836932) false = box27686_27_gram2508_left := by decide +kernel

private def box27686_27_gram2508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2508_run0 0 0 3 7 (85303353836932) true).map Grid.toRows)
private def box27686_27_gram2508_right : Option (Grid 12) := box27686_27_gram2508_rightRows.map Grid.ofRows
private theorem box27686_27_gram2508_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2508_run0 0 0 3 7 (85303353836932) true = box27686_27_gram2508_right := by decide +kernel

private def box27686_27_gram2509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2508_left.bind (run row27686Orientation.signs 17 0x635284a08493527381732173807363724031327087a3a073a072a371537143717031))).map Grid.toRows)
private def box27686_27_gram2509_run0 : Option (Grid 12) := box27686_27_gram2509_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2509_run0_eq : (box27686_27_gram2508_left.bind (run row27686Orientation.signs 17 0x635284a08493527381732173807363724031327087a3a073a072a371537143717031)) = box27686_27_gram2509_run0 := by decide +kernel

private theorem box27686_27_gram2509_run : box27686_27_gram2508_left.bind (run row27686Orientation.signs 17 0x635284a08493527381732173807363724031327087a3a073a072a371537143717031) = box27686_27_gram2509_run0 :=
  box27686_27_gram2509_run0_eq

private def box27686_27_gram2509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2509_run0 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2509_left : Option (Grid 12) := box27686_27_gram2509_leftRows.map Grid.ofRows
private theorem box27686_27_gram2509_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2509_run0 0 0 1 10 (124242844696180) false = box27686_27_gram2509_left := by decide +kernel

private def box27686_27_gram2509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2509_run0 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2509_right : Option (Grid 12) := box27686_27_gram2509_rightRows.map Grid.ofRows
private theorem box27686_27_gram2509_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2509_run0 0 0 1 10 (124242844696180) true = box27686_27_gram2509_right := by decide +kernel

private def box27686_27_gram2510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2509_left.bind (run row27686Orientation.signs 32 0x96b898b698a3967186717621a940984086b996b896756175975396719571a0519541973150318621762184a0984061a58493819382738073a6537653914363525371403184a0984043a787a35273a073807387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_27_gram2510_run0 : Option (Grid 12) := box27686_27_gram2510_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2510_run0_eq : (box27686_27_gram2509_left.bind (run row27686Orientation.signs 32 0x96b898b698a3967186717621a940984086b996b896756175975396719571a0519541973150318621762184a0984061a58493819382738073a6537653914363525371403184a0984043a787a35273a073807387a175a154a182a1a471a371)) = box27686_27_gram2510_run0 := by decide +kernel

private def box27686_27_gram2510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2510_run0.bind (run row27686Orientation.signs 15 0x96b898b698a3967186717621a940984086b996b896756175975396719571))).map Grid.toRows)
private def box27686_27_gram2510_run32 : Option (Grid 12) := box27686_27_gram2510_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2510_run32_eq : (box27686_27_gram2510_run0.bind (run row27686Orientation.signs 15 0x96b898b698a3967186717621a940984086b996b896756175975396719571)) = box27686_27_gram2510_run32 := by decide +kernel

private theorem box27686_27_gram2510_run : box27686_27_gram2509_left.bind (run row27686Orientation.signs 47 0x96b898b698a3967186717621a940984086b996b896756175975396719571a0519541973150318621762184a0984061a58493819382738073a6537653914363525371403184a0984043a787a35273a073807387a175a154a182a1a471a371) = box27686_27_gram2510_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x96b898b698a3967186717621a940984086b996b896756175975396719571a0519541973150318621762184a0984061a58493819382738073a6537653914363525371403184a0984043a787a35273a073807387a175a154a182a1a471a371 box27686_27_gram2510_run0_eq (box27686_27_gram2510_run32_eq)

def box27686_27_gram2510 : Tree 12 := .close 47 0x96b898b698a3967186717621a940984086b996b896756175975396719571a0519541973150318621762184a0984061a58493819382738073a6537653914363525371403184a0984043a787a35273a073807387a175a154a182a1a471a371
private theorem box27686_27_gram2510_checked : box27686_27_gram2510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2509_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2510_run (by decide +kernel)

private def box27686_27_gram2511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2509_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762121a0984086b996b821a796756175a273827397539571a0519541973150318621762184a032a0984021a761a58193a2738273217380737653914353714031a62184a032a0984043a782a732a721a761a587a3a273a073a65387a175a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram2511_run0 : Option (Grid 12) := box27686_27_gram2511_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2511_run0_eq : (box27686_27_gram2509_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762121a0984086b996b821a796756175a273827397539571a0519541973150318621762184a032a0984021a761a58193a2738273217380737653914353714031a62184a032a0984043a782a732a721a761a587a3a273a073a65387a175a154a1a471a371)) = box27686_27_gram2511_run0 := by decide +kernel

private def box27686_27_gram2511_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2511_run0.bind (run row27686Orientation.signs 25 0x63b996b8b39898b6637596718621762121a0984086b996b821a796756175a273827397539571a05195419731503186217621))).map Grid.toRows)
private def box27686_27_gram2511_run32 : Option (Grid 12) := box27686_27_gram2511_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2511_run32_eq : (box27686_27_gram2511_run0.bind (run row27686Orientation.signs 25 0x63b996b8b39898b6637596718621762121a0984086b996b821a796756175a273827397539571a05195419731503186217621)) = box27686_27_gram2511_run32 := by decide +kernel

private theorem box27686_27_gram2511_run : box27686_27_gram2509_right.bind (run row27686Orientation.signs 57 0x63b996b8b39898b6637596718621762121a0984086b996b821a796756175a273827397539571a0519541973150318621762184a032a0984021a761a58193a2738273217380737653914353714031a62184a032a0984043a782a732a721a761a587a3a273a073a65387a175a154a1a471a371) = box27686_27_gram2511_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x63b996b8b39898b6637596718621762121a0984086b996b821a796756175a273827397539571a0519541973150318621762184a032a0984021a761a58193a2738273217380737653914353714031a62184a032a0984043a782a732a721a761a587a3a273a073a65387a175a154a1a471a371 box27686_27_gram2511_run0_eq (box27686_27_gram2511_run32_eq)

def box27686_27_gram2511 : Tree 12 := .close 57 0x63b996b8b39898b6637596718621762121a0984086b996b821a796756175a273827397539571a0519541973150318621762184a032a0984021a761a58193a2738273217380737653914353714031a62184a032a0984043a782a732a721a761a587a3a273a073a65387a175a154a1a471a371
private theorem box27686_27_gram2511_checked : box27686_27_gram2511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2509_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2511_run (by decide +kernel)

def box27686_27_gram2509 : Tree 12 := .split 17 0x635284a08493527381732173807363724031327087a3a073a072a371537143717031 1 10 (124242844696180) box27686_27_gram2510 box27686_27_gram2511
private theorem box27686_27_gram2509_checked : box27686_27_gram2509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2508_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2509_run box27686_27_gram2509_left_eq box27686_27_gram2509_right_eq box27686_27_gram2510_checked box27686_27_gram2511_checked

private def box27686_27_gram2512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2508_right.bind (run row27686Orientation.signs 22 0x84a063526372527321738073765363724031327043a732a787a38493a07376536372a072a371537143717031))).map Grid.toRows)
private def box27686_27_gram2512_run0 : Option (Grid 12) := box27686_27_gram2512_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2512_run0_eq : (box27686_27_gram2508_right.bind (run row27686Orientation.signs 22 0x84a063526372527321738073765363724031327043a732a787a38493a07376536372a072a371537143717031)) = box27686_27_gram2512_run0 := by decide +kernel

private theorem box27686_27_gram2512_run : box27686_27_gram2508_right.bind (run row27686Orientation.signs 22 0x84a063526372527321738073765363724031327043a732a787a38493a07376536372a072a371537143717031) = box27686_27_gram2512_run0 :=
  box27686_27_gram2512_run0_eq

private def box27686_27_gram2512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2512_run0 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2512_left : Option (Grid 12) := box27686_27_gram2512_leftRows.map Grid.ofRows
private theorem box27686_27_gram2512_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2512_run0 0 0 1 10 (124242844696180) false = box27686_27_gram2512_left := by decide +kernel

private def box27686_27_gram2512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2512_run0 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2512_right : Option (Grid 12) := box27686_27_gram2512_rightRows.map Grid.ofRows
private theorem box27686_27_gram2512_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2512_run0 0 0 1 10 (124242844696180) true = box27686_27_gram2512_right := by decide +kernel

private def box27686_27_gram2513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2512_left.bind (run row27686Orientation.signs 32 0x96b898b696758671762121a086b996b89675617598a3a27397539571a0519541503186217621984061a58193978382738073a653765391436352537184a0a940984043a787a3527375a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram2513_run0 : Option (Grid 12) := box27686_27_gram2513_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2513_run0_eq : (box27686_27_gram2512_left.bind (run row27686Orientation.signs 32 0x96b898b696758671762121a086b996b89675617598a3a27397539571a0519541503186217621984061a58193978382738073a653765391436352537184a0a940984043a787a3527375a154a1a471a371)) = box27686_27_gram2513_run0 := by decide +kernel

private def box27686_27_gram2513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2513_run0.bind (run row27686Orientation.signs 8 0x96b898b696758671762121a086b996b8))).map Grid.toRows)
private def box27686_27_gram2513_run32 : Option (Grid 12) := box27686_27_gram2513_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2513_run32_eq : (box27686_27_gram2513_run0.bind (run row27686Orientation.signs 8 0x96b898b696758671762121a086b996b8)) = box27686_27_gram2513_run32 := by decide +kernel

private theorem box27686_27_gram2513_run : box27686_27_gram2512_left.bind (run row27686Orientation.signs 40 0x96b898b696758671762121a086b996b89675617598a3a27397539571a0519541503186217621984061a58193978382738073a653765391436352537184a0a940984043a787a3527375a154a1a471a371) = box27686_27_gram2513_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x96b898b696758671762121a086b996b89675617598a3a27397539571a0519541503186217621984061a58193978382738073a653765391436352537184a0a940984043a787a3527375a154a1a471a371 box27686_27_gram2513_run0_eq (box27686_27_gram2513_run32_eq)

def box27686_27_gram2513 : Tree 12 := .close 40 0x96b898b696758671762121a086b996b89675617598a3a27397539571a0519541503186217621984061a58193978382738073a653765391436352537184a0a940984043a787a3527375a154a1a471a371
private theorem box27686_27_gram2513_checked : box27686_27_gram2513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2512_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2513_run (by decide +kernel)

private def box27686_27_gram2514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2512_right.bind (run row27686Orientation.signs 32 0x409898b696718671762184a0213086b996b89675617597539571a051954150318621762132a09840974021a761a5a27382738173807397539143537195414031a62184a0213043a782a732a721a761a587a3a273a073a65387a175a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram2514_run0 : Option (Grid 12) := box27686_27_gram2514_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2514_run0_eq : (box27686_27_gram2512_right.bind (run row27686Orientation.signs 32 0x409898b696718671762184a0213086b996b89675617597539571a051954150318621762132a09840974021a761a5a27382738173807397539143537195414031a62184a0213043a782a732a721a761a587a3a273a073a65387a175a154a1a471a371)) = box27686_27_gram2514_run0 := by decide +kernel

private def box27686_27_gram2514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2514_run0.bind (run row27686Orientation.signs 17 0x409898b696718671762184a0213086b996b89675617597539571a051954150318621))).map Grid.toRows)
private def box27686_27_gram2514_run32 : Option (Grid 12) := box27686_27_gram2514_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2514_run32_eq : (box27686_27_gram2514_run0.bind (run row27686Orientation.signs 17 0x409898b696718671762184a0213086b996b89675617597539571a051954150318621)) = box27686_27_gram2514_run32 := by decide +kernel

private theorem box27686_27_gram2514_run : box27686_27_gram2512_right.bind (run row27686Orientation.signs 49 0x409898b696718671762184a0213086b996b89675617597539571a051954150318621762132a09840974021a761a5a27382738173807397539143537195414031a62184a0213043a782a732a721a761a587a3a273a073a65387a175a154a1a471a371) = box27686_27_gram2514_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x409898b696718671762184a0213086b996b89675617597539571a051954150318621762132a09840974021a761a5a27382738173807397539143537195414031a62184a0213043a782a732a721a761a587a3a273a073a65387a175a154a1a471a371 box27686_27_gram2514_run0_eq (box27686_27_gram2514_run32_eq)

def box27686_27_gram2514 : Tree 12 := .close 49 0x409898b696718671762184a0213086b996b89675617597539571a051954150318621762132a09840974021a761a5a27382738173807397539143537195414031a62184a0213043a782a732a721a761a587a3a273a073a65387a175a154a1a471a371
private theorem box27686_27_gram2514_checked : box27686_27_gram2514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2512_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2514_run (by decide +kernel)

def box27686_27_gram2512 : Tree 12 := .split 22 0x84a063526372527321738073765363724031327043a732a787a38493a07376536372a072a371537143717031 1 10 (124242844696180) box27686_27_gram2513 box27686_27_gram2514
private theorem box27686_27_gram2512_checked : box27686_27_gram2512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2508_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2512_run box27686_27_gram2512_left_eq box27686_27_gram2512_right_eq box27686_27_gram2513_checked box27686_27_gram2514_checked

def box27686_27_gram2508 : Tree 12 := .split 11 0x765363725371327043a7504375a1a471a37143717031 3 7 (85303353836932) box27686_27_gram2509 box27686_27_gram2512
private theorem box27686_27_gram2508_checked : box27686_27_gram2508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2507_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2508_run box27686_27_gram2508_left_eq box27686_27_gram2508_right_eq box27686_27_gram2509_checked box27686_27_gram2512_checked

private def box27686_27_gram2515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2507_right.bind (run row27686Orientation.signs 6 0x327075a1a471547143717031))).map Grid.toRows)
private def box27686_27_gram2515_run0 : Option (Grid 12) := box27686_27_gram2515_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2515_run0_eq : (box27686_27_gram2507_right.bind (run row27686Orientation.signs 6 0x327075a1a471547143717031)) = box27686_27_gram2515_run0 := by decide +kernel

private theorem box27686_27_gram2515_run : box27686_27_gram2507_right.bind (run row27686Orientation.signs 6 0x327075a1a471547143717031) = box27686_27_gram2515_run0 :=
  box27686_27_gram2515_run0_eq

private def box27686_27_gram2515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2515_run0 0 0 3 7 (85303353836932) false).map Grid.toRows)
private def box27686_27_gram2515_left : Option (Grid 12) := box27686_27_gram2515_leftRows.map Grid.ofRows
private theorem box27686_27_gram2515_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2515_run0 0 0 3 7 (85303353836932) false = box27686_27_gram2515_left := by decide +kernel

private def box27686_27_gram2515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2515_run0 0 0 3 7 (85303353836932) true).map Grid.toRows)
private def box27686_27_gram2515_right : Option (Grid 12) := box27686_27_gram2515_rightRows.map Grid.ofRows
private theorem box27686_27_gram2515_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2515_run0 0 0 3 7 (85303353836932) true = box27686_27_gram2515_right := by decide +kernel

private def box27686_27_gram2516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2515_left.bind (run row27686Orientation.signs 32 0x2186617575a382a3a2738173a38287327632826186b963b996b8b39898b6967586b996b898b69576967586716371762196b821a798b696756175a2738671762198a032a096b86175a273827381732173807387a18671762132a021a76175a27381732173975387a19541762198a032a0a940974021a761a5a273817321738073a65376539143635287a1403132a0632043a732a787a3a2735273a073a0726072a37153717031))).map Grid.toRows)
private def box27686_27_gram2516_run0 : Option (Grid 12) := box27686_27_gram2516_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2516_run0_eq : (box27686_27_gram2515_left.bind (run row27686Orientation.signs 32 0x2186617575a382a3a2738173a38287327632826186b963b996b8b39898b6967586b996b898b69576967586716371762196b821a798b696756175a2738671762198a032a096b86175a273827381732173807387a18671762132a021a76175a27381732173975387a19541762198a032a0a940974021a761a5a273817321738073a65376539143635287a1403132a0632043a732a787a3a2735273a073a0726072a37153717031)) = box27686_27_gram2516_run0 := by decide +kernel

private def box27686_27_gram2516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2516_run0.bind (run row27686Orientation.signs 32 0x2186617575a382a3a2738173a38287327632826186b963b996b8b39898b6967586b996b898b69576967586716371762196b821a798b696756175a2738671762198a032a096b86175a273827381732173807387a18671762132a021a76175a273817321739753))).map Grid.toRows)
private def box27686_27_gram2516_run32 : Option (Grid 12) := box27686_27_gram2516_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2516_run32_eq : (box27686_27_gram2516_run0.bind (run row27686Orientation.signs 32 0x2186617575a382a3a2738173a38287327632826186b963b996b8b39898b6967586b996b898b69576967586716371762196b821a798b696756175a2738671762198a032a096b86175a273827381732173807387a18671762132a021a76175a273817321739753)) = box27686_27_gram2516_run32 := by decide +kernel

private def box27686_27_gram2516_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2516_run32.bind (run row27686Orientation.signs 19 0x2186617575a382a3a2738173a38287327632826186b963b996b8b39898b6967586b996b898b6))).map Grid.toRows)
private def box27686_27_gram2516_run64 : Option (Grid 12) := box27686_27_gram2516_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2516_run64_eq : (box27686_27_gram2516_run32.bind (run row27686Orientation.signs 19 0x2186617575a382a3a2738173a38287327632826186b963b996b8b39898b6967586b996b898b6)) = box27686_27_gram2516_run64 := by decide +kernel

private theorem box27686_27_gram2516_run : box27686_27_gram2515_left.bind (run row27686Orientation.signs 83 0x2186617575a382a3a2738173a38287327632826186b963b996b8b39898b6967586b996b898b69576967586716371762196b821a798b696756175a2738671762198a032a096b86175a273827381732173807387a18671762132a021a76175a27381732173975387a19541762198a032a0a940974021a761a5a273817321738073a65376539143635287a1403132a0632043a732a787a3a2735273a073a0726072a37153717031) = box27686_27_gram2516_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x2186617575a382a3a2738173a38287327632826186b963b996b8b39898b6967586b996b898b69576967586716371762196b821a798b696756175a2738671762198a032a096b86175a273827381732173807387a18671762132a021a76175a27381732173975387a19541762198a032a0a940974021a761a5a273817321738073a65376539143635287a1403132a0632043a732a787a3a2735273a073a0726072a37153717031 box27686_27_gram2516_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x2186617575a382a3a2738173a38287327632826186b963b996b8b39898b6967586b996b898b69576967586716371762196b821a798b696756175a2738671762198a032a096b86175a273827381732173807387a18671762132a021a76175a273817321739753 box27686_27_gram2516_run32_eq (box27686_27_gram2516_run64_eq))

def box27686_27_gram2516 : Tree 12 := .close 83 0x2186617575a382a3a2738173a38287327632826186b963b996b8b39898b6967586b996b898b69576967586716371762196b821a798b696756175a2738671762198a032a096b86175a273827381732173807387a18671762132a021a76175a27381732173975387a19541762198a032a0a940974021a761a5a273817321738073a65376539143635287a1403132a0632043a732a787a3a2735273a073a0726072a37153717031
private theorem box27686_27_gram2516_checked : box27686_27_gram2516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2515_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2516_run (by decide +kernel)

private def box27686_27_gram2517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2515_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69675617582738671762198a032a0a9409740213021a76175a27381738073975387a140519541762132a0213021a761a5a273a65376539143635250a1503132a0632043a732a787a3a2735273a0735073a0726072a371537143717031))).map Grid.toRows)
private def box27686_27_gram2517_run0 : Option (Grid 12) := box27686_27_gram2517_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2517_run0_eq : (box27686_27_gram2515_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69675617582738671762198a032a0a9409740213021a76175a27381738073975387a140519541762132a0213021a761a5a273a65376539143635250a1503132a0632043a732a787a3a2735273a0735073a0726072a371537143717031)) = box27686_27_gram2517_run0 := by decide +kernel

private def box27686_27_gram2517_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2517_run0.bind (run row27686Orientation.signs 20 0x81628132826186b996b898b69675617582738671762198a032a0a9409740213021a76175a2738173))).map Grid.toRows)
private def box27686_27_gram2517_run32 : Option (Grid 12) := box27686_27_gram2517_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2517_run32_eq : (box27686_27_gram2517_run0.bind (run row27686Orientation.signs 20 0x81628132826186b996b898b69675617582738671762198a032a0a9409740213021a76175a2738173)) = box27686_27_gram2517_run32 := by decide +kernel

private theorem box27686_27_gram2517_run : box27686_27_gram2515_right.bind (run row27686Orientation.signs 52 0x81628132826186b996b898b69675617582738671762198a032a0a9409740213021a76175a27381738073975387a140519541762132a0213021a761a5a273a65376539143635250a1503132a0632043a732a787a3a2735273a0735073a0726072a371537143717031) = box27686_27_gram2517_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x81628132826186b996b898b69675617582738671762198a032a0a9409740213021a76175a27381738073975387a140519541762132a0213021a761a5a273a65376539143635250a1503132a0632043a732a787a3a2735273a0735073a0726072a371537143717031 box27686_27_gram2517_run0_eq (box27686_27_gram2517_run32_eq)

def box27686_27_gram2517 : Tree 12 := .close 52 0x81628132826186b996b898b69675617582738671762198a032a0a9409740213021a76175a27381738073975387a140519541762132a0213021a761a5a273a65376539143635250a1503132a0632043a732a787a3a2735273a0735073a0726072a371537143717031
private theorem box27686_27_gram2517_checked : box27686_27_gram2517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2515_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2517_run (by decide +kernel)

def box27686_27_gram2515 : Tree 12 := .split 6 0x327075a1a471547143717031 3 7 (85303353836932) box27686_27_gram2516 box27686_27_gram2517
private theorem box27686_27_gram2515_checked : box27686_27_gram2515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2507_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2515_run box27686_27_gram2515_left_eq box27686_27_gram2515_right_eq box27686_27_gram2516_checked box27686_27_gram2517_checked

def box27686_27_gram2507 : Tree 12 := .split 1 0x54a1 1 7 (-39416545444152) box27686_27_gram2508 box27686_27_gram2515
private theorem box27686_27_gram2507_checked : box27686_27_gram2507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2506_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2507_run box27686_27_gram2507_left_eq box27686_27_gram2507_right_eq box27686_27_gram2508_checked box27686_27_gram2515_checked

private def box27686_27_gram2518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2506_right.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_27_gram2518_run0 : Option (Grid 12) := box27686_27_gram2518_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2518_run0_eq : (box27686_27_gram2506_right.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_27_gram2518_run0 := by decide +kernel

private theorem box27686_27_gram2518_run : box27686_27_gram2506_right.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_27_gram2518_run0 :=
  box27686_27_gram2518_run0_eq

private def box27686_27_gram2518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2518_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram2518_left : Option (Grid 12) := box27686_27_gram2518_leftRows.map Grid.ofRows
private theorem box27686_27_gram2518_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2518_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram2518_left := by decide +kernel

private def box27686_27_gram2518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2518_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram2518_right : Option (Grid 12) := box27686_27_gram2518_rightRows.map Grid.ofRows
private theorem box27686_27_gram2518_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2518_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram2518_right := by decide +kernel

private def box27686_27_gram2519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2518_left.bind (run row27686Orientation.signs 10 0x705150315471537132a7507375a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram2519_run0 : Option (Grid 12) := box27686_27_gram2519_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2519_run0_eq : (box27686_27_gram2518_left.bind (run row27686Orientation.signs 10 0x705150315471537132a7507375a1a471a3717031)) = box27686_27_gram2519_run0 := by decide +kernel

private theorem box27686_27_gram2519_run : box27686_27_gram2518_left.bind (run row27686Orientation.signs 10 0x705150315471537132a7507375a1a471a3717031) = box27686_27_gram2519_run0 :=
  box27686_27_gram2519_run0_eq

private def box27686_27_gram2519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2519_run0 0 0 3 7 (85303353836932) false).map Grid.toRows)
private def box27686_27_gram2519_left : Option (Grid 12) := box27686_27_gram2519_leftRows.map Grid.ofRows
private theorem box27686_27_gram2519_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2519_run0 0 0 3 7 (85303353836932) false = box27686_27_gram2519_left := by decide +kernel

private def box27686_27_gram2519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2519_run0 0 0 3 7 (85303353836932) true).map Grid.toRows)
private def box27686_27_gram2519_right : Option (Grid 12) := box27686_27_gram2519_rightRows.map Grid.ofRows
private theorem box27686_27_gram2519_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2519_run0 0 0 3 7 (85303353836932) true = box27686_27_gram2519_right := by decide +kernel

private def box27686_27_gram2520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2519_left.bind (run row27686Orientation.signs 32 0x8261213086b996b821a798b661a582a38193a273a372a67196718621762198a032a0213086b996b821a798b6617582a3a27381738073a37287a196718621762198a032a02130617587a382a3a273827381738073a37287a182a1762132a0a9409740213021a761a5a2739753a65376536352a05195415031403132a032a787a3a2735273a07391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2520_run0 : Option (Grid 12) := box27686_27_gram2520_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2520_run0_eq : (box27686_27_gram2519_left.bind (run row27686Orientation.signs 32 0x8261213086b996b821a798b661a582a38193a273a372a67196718621762198a032a0213086b996b821a798b6617582a3a27381738073a37287a196718621762198a032a02130617587a382a3a273827381738073a37287a182a1762132a0a9409740213021a761a5a2739753a65376536352a05195415031403132a032a787a3a2735273a07391436372a072a3715371437170313270)) = box27686_27_gram2520_run0 := by decide +kernel

private def box27686_27_gram2520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2520_run0.bind (run row27686Orientation.signs 32 0x8261213086b996b821a798b661a582a38193a273a372a67196718621762198a032a0213086b996b821a798b6617582a3a27381738073a37287a196718621762198a032a02130617587a382a3a273827381738073a372))).map Grid.toRows)
private def box27686_27_gram2520_run32 : Option (Grid 12) := box27686_27_gram2520_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2520_run32_eq : (box27686_27_gram2520_run0.bind (run row27686Orientation.signs 32 0x8261213086b996b821a798b661a582a38193a273a372a67196718621762198a032a0213086b996b821a798b6617582a3a27381738073a37287a196718621762198a032a02130617587a382a3a273827381738073a372)) = box27686_27_gram2520_run32 := by decide +kernel

private def box27686_27_gram2520_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2520_run32.bind (run row27686Orientation.signs 11 0x8261213086b996b821a798b661a582a38193a273a372))).map Grid.toRows)
private def box27686_27_gram2520_run64 : Option (Grid 12) := box27686_27_gram2520_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2520_run64_eq : (box27686_27_gram2520_run32.bind (run row27686Orientation.signs 11 0x8261213086b996b821a798b661a582a38193a273a372)) = box27686_27_gram2520_run64 := by decide +kernel

private theorem box27686_27_gram2520_run : box27686_27_gram2519_left.bind (run row27686Orientation.signs 75 0x8261213086b996b821a798b661a582a38193a273a372a67196718621762198a032a0213086b996b821a798b6617582a3a27381738073a37287a196718621762198a032a02130617587a382a3a273827381738073a37287a182a1762132a0a9409740213021a761a5a2739753a65376536352a05195415031403132a032a787a3a2735273a07391436372a072a3715371437170313270) = box27686_27_gram2520_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x8261213086b996b821a798b661a582a38193a273a372a67196718621762198a032a0213086b996b821a798b6617582a3a27381738073a37287a196718621762198a032a02130617587a382a3a273827381738073a37287a182a1762132a0a9409740213021a761a5a2739753a65376536352a05195415031403132a032a787a3a2735273a07391436372a072a3715371437170313270 box27686_27_gram2520_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x8261213086b996b821a798b661a582a38193a273a372a67196718621762198a032a0213086b996b821a798b6617582a3a27381738073a37287a196718621762198a032a02130617587a382a3a273827381738073a372 box27686_27_gram2520_run32_eq (box27686_27_gram2520_run64_eq))

def box27686_27_gram2520 : Tree 12 := .close 75 0x8261213086b996b821a798b661a582a38193a273a372a67196718621762198a032a0213086b996b821a798b6617582a3a27381738073a37287a196718621762198a032a02130617587a382a3a273827381738073a37287a182a1762132a0a9409740213021a761a5a2739753a65376536352a05195415031403132a032a787a3a2735273a07391436372a072a3715371437170313270
private theorem box27686_27_gram2520_checked : box27686_27_gram2520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2519_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2520_run (by decide +kernel)

private def box27686_27_gram2521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2519_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6617582a3a3729671862176212130321021a7617582a3a2738273a372762198a032a0a9409740213021a761a5a27380739753a653765363529541403132a032a787a3a2735273a07391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2521_run0 : Option (Grid 12) := box27686_27_gram2521_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2521_run0_eq : (box27686_27_gram2519_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6617582a3a3729671862176212130321021a7617582a3a2738273a372762198a032a0a9409740213021a761a5a27380739753a653765363529541403132a032a787a3a2735273a07391436372a072a3715371437170313270)) = box27686_27_gram2521_run0 := by decide +kernel

private def box27686_27_gram2521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2521_run0.bind (run row27686Orientation.signs 18 0x81628132826186b996b898b6617582a3a3729671862176212130321021a7617582a3a273))).map Grid.toRows)
private def box27686_27_gram2521_run32 : Option (Grid 12) := box27686_27_gram2521_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2521_run32_eq : (box27686_27_gram2521_run0.bind (run row27686Orientation.signs 18 0x81628132826186b996b898b6617582a3a3729671862176212130321021a7617582a3a273)) = box27686_27_gram2521_run32 := by decide +kernel

private theorem box27686_27_gram2521_run : box27686_27_gram2519_right.bind (run row27686Orientation.signs 50 0x81628132826186b996b898b6617582a3a3729671862176212130321021a7617582a3a2738273a372762198a032a0a9409740213021a761a5a27380739753a653765363529541403132a032a787a3a2735273a07391436372a072a3715371437170313270) = box27686_27_gram2521_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x81628132826186b996b898b6617582a3a3729671862176212130321021a7617582a3a2738273a372762198a032a0a9409740213021a761a5a27380739753a653765363529541403132a032a787a3a2735273a07391436372a072a3715371437170313270 box27686_27_gram2521_run0_eq (box27686_27_gram2521_run32_eq)

def box27686_27_gram2521 : Tree 12 := .close 50 0x81628132826186b996b898b6617582a3a3729671862176212130321021a7617582a3a2738273a372762198a032a0a9409740213021a761a5a27380739753a653765363529541403132a032a787a3a2735273a07391436372a072a3715371437170313270
private theorem box27686_27_gram2521_checked : box27686_27_gram2521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2519_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2521_run (by decide +kernel)

def box27686_27_gram2519 : Tree 12 := .split 10 0x705150315471537132a7507375a1a471a3717031 3 7 (85303353836932) box27686_27_gram2520 box27686_27_gram2521
private theorem box27686_27_gram2519_checked : box27686_27_gram2519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2518_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2519_run box27686_27_gram2519_left_eq box27686_27_gram2519_right_eq box27686_27_gram2520_checked box27686_27_gram2521_checked

private def box27686_27_gram2522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2518_right.bind (run row27686Orientation.signs 27 0x321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a27332a02130321032a721a7a2732173a073a072a3717031))).map Grid.toRows)
private def box27686_27_gram2522_run0 : Option (Grid 12) := box27686_27_gram2522_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2522_run0_eq : (box27686_27_gram2518_right.bind (run row27686Orientation.signs 27 0x321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a27332a02130321032a721a7a2732173a073a072a3717031)) = box27686_27_gram2522_run0 := by decide +kernel

private theorem box27686_27_gram2522_run : box27686_27_gram2518_right.bind (run row27686Orientation.signs 27 0x321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a27332a02130321032a721a7a2732173a073a072a3717031) = box27686_27_gram2522_run0 :=
  box27686_27_gram2522_run0_eq

def box27686_27_gram2522 : Tree 12 := .close 27 0x321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a27332a02130321032a721a7a2732173a073a072a3717031
private theorem box27686_27_gram2522_checked : box27686_27_gram2522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2518_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2522_run (by decide +kernel)

def box27686_27_gram2518 : Tree 12 := .split 3 0x43a7a471a371 1 7 (-39416545444152) box27686_27_gram2519 box27686_27_gram2522
private theorem box27686_27_gram2518_checked : box27686_27_gram2518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2506_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2518_run box27686_27_gram2518_left_eq box27686_27_gram2518_right_eq box27686_27_gram2519_checked box27686_27_gram2522_checked

def box27686_27_gram2506 : Tree 12 := .split 2 0x32707031 1 10 (129890654105473) box27686_27_gram2507 box27686_27_gram2518
theorem box27686_27_gram2506_checked : box27686_27_gram2506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2484_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2506_run box27686_27_gram2506_left_eq box27686_27_gram2506_right_eq box27686_27_gram2507_checked box27686_27_gram2518_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
