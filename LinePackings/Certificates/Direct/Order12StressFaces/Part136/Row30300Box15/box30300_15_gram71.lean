module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.Bounds

/-! # Gram checks for row 30300 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram57_right.bind (run row30300Orientation.signs 3 0x2194a6548154))).map Grid.toRows)
private def box30300_15_gram71_run0 : Option (Grid 12) := box30300_15_gram71_run0Rows.map Grid.ofRows
private theorem box30300_15_gram71_run0_eq : (box30300_15_gram57_right.bind (run row30300Orientation.signs 3 0x2194a6548154)) = box30300_15_gram71_run0 := by decide +kernel

private theorem box30300_15_gram71_run : box30300_15_gram57_right.bind (run row30300Orientation.signs 3 0x2194a6548154) = box30300_15_gram71_run0 :=
  box30300_15_gram71_run0_eq

private def box30300_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram71_run0 0 0 5 6 (97497333125897) false).map Grid.toRows)
private def box30300_15_gram71_left : Option (Grid 12) := box30300_15_gram71_leftRows.map Grid.ofRows
private theorem box30300_15_gram71_left_eq : splitChild? row30300Orientation.signs box30300_15_gram71_run0 0 0 5 6 (97497333125897) false = box30300_15_gram71_left := by decide +kernel

private def box30300_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram71_run0 0 0 5 6 (97497333125897) true).map Grid.toRows)
private def box30300_15_gram71_right : Option (Grid 12) := box30300_15_gram71_rightRows.map Grid.ofRows
private theorem box30300_15_gram71_right_eq : splitChild? row30300Orientation.signs box30300_15_gram71_run0 0 0 5 6 (97497333125897) true = box30300_15_gram71_right := by decide +kernel

private def box30300_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram71_left.bind (run row30300Orientation.signs 3 0x93b898649654))).map Grid.toRows)
private def box30300_15_gram72_run0 : Option (Grid 12) := box30300_15_gram72_run0Rows.map Grid.ofRows
private theorem box30300_15_gram72_run0_eq : (box30300_15_gram71_left.bind (run row30300Orientation.signs 3 0x93b898649654)) = box30300_15_gram72_run0 := by decide +kernel

private theorem box30300_15_gram72_run : box30300_15_gram71_left.bind (run row30300Orientation.signs 3 0x93b898649654) = box30300_15_gram72_run0 :=
  box30300_15_gram72_run0_eq

private def box30300_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram72_run0 0 0 4 5 (86475744964556) false).map Grid.toRows)
private def box30300_15_gram72_left : Option (Grid 12) := box30300_15_gram72_leftRows.map Grid.ofRows
private theorem box30300_15_gram72_left_eq : splitChild? row30300Orientation.signs box30300_15_gram72_run0 0 0 4 5 (86475744964556) false = box30300_15_gram72_left := by decide +kernel

private def box30300_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram72_run0 0 0 4 5 (86475744964556) true).map Grid.toRows)
private def box30300_15_gram72_right : Option (Grid 12) := box30300_15_gram72_rightRows.map Grid.ofRows
private theorem box30300_15_gram72_right_eq : splitChild? row30300Orientation.signs box30300_15_gram72_run0 0 0 4 5 (86475744964556) true = box30300_15_gram72_right := by decide +kernel

private def box30300_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram72_left.bind (run row30300Orientation.signs 26 0x63a8a3653165536263a8a3655362321063a8a365316553623210316553623210316553a8a961a3613120a68521658564a1546154))).map Grid.toRows)
private def box30300_15_gram73_run0 : Option (Grid 12) := box30300_15_gram73_run0Rows.map Grid.ofRows
private theorem box30300_15_gram73_run0_eq : (box30300_15_gram72_left.bind (run row30300Orientation.signs 26 0x63a8a3653165536263a8a3655362321063a8a365316553623210316553623210316553a8a961a3613120a68521658564a1546154)) = box30300_15_gram73_run0 := by decide +kernel

private theorem box30300_15_gram73_run : box30300_15_gram72_left.bind (run row30300Orientation.signs 26 0x63a8a3653165536263a8a3655362321063a8a365316553623210316553623210316553a8a961a3613120a68521658564a1546154) = box30300_15_gram73_run0 :=
  box30300_15_gram73_run0_eq

private def box30300_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram73_run0 0 0 5 6 (92667264470733) false).map Grid.toRows)
private def box30300_15_gram73_left : Option (Grid 12) := box30300_15_gram73_leftRows.map Grid.ofRows
private theorem box30300_15_gram73_left_eq : splitChild? row30300Orientation.signs box30300_15_gram73_run0 0 0 5 6 (92667264470733) false = box30300_15_gram73_left := by decide +kernel

private def box30300_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram73_run0 0 0 5 6 (92667264470733) true).map Grid.toRows)
private def box30300_15_gram73_right : Option (Grid 12) := box30300_15_gram73_rightRows.map Grid.ofRows
private theorem box30300_15_gram73_right_eq : splitChild? row30300Orientation.signs box30300_15_gram73_run0 0 0 5 6 (92667264470733) true = box30300_15_gram73_right := by decide +kernel

private def box30300_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram73_left.bind (run row30300Orientation.signs 14 0x856353626352321063a853a8a685a365316521658564615453623210))).map Grid.toRows)
private def box30300_15_gram74_run0 : Option (Grid 12) := box30300_15_gram74_run0Rows.map Grid.ofRows
private theorem box30300_15_gram74_run0_eq : (box30300_15_gram73_left.bind (run row30300Orientation.signs 14 0x856353626352321063a853a8a685a365316521658564615453623210)) = box30300_15_gram74_run0 := by decide +kernel

private theorem box30300_15_gram74_run : box30300_15_gram73_left.bind (run row30300Orientation.signs 14 0x856353626352321063a853a8a685a365316521658564615453623210) = box30300_15_gram74_run0 :=
  box30300_15_gram74_run0_eq

def box30300_15_gram74 : Tree 12 := .close 14 0x856353626352321063a853a8a685a365316521658564615453623210
private theorem box30300_15_gram74_checked : box30300_15_gram74.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram73_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram74_run (by decide +kernel)

private def box30300_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram73_right.bind (run row30300Orientation.signs 32 0x93b7b3a7b396938697a5a9859385638575a474a3856393824382536263524352ba61321074b963a853a8b196a486a195a985a685b465a36582654265b1653165216598648564a654965461545362))).map Grid.toRows)
private def box30300_15_gram75_run0 : Option (Grid 12) := box30300_15_gram75_run0Rows.map Grid.ofRows
private theorem box30300_15_gram75_run0_eq : (box30300_15_gram73_right.bind (run row30300Orientation.signs 32 0x93b7b3a7b396938697a5a9859385638575a474a3856393824382536263524352ba61321074b963a853a8b196a486a195a985a685b465a36582654265b1653165216598648564a654965461545362)) = box30300_15_gram75_run0 := by decide +kernel

private def box30300_15_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram75_run0.bind (run row30300Orientation.signs 7 0x93b7b3a7b396938697a5a9859385))).map Grid.toRows)
private def box30300_15_gram75_run32 : Option (Grid 12) := box30300_15_gram75_run32Rows.map Grid.ofRows
private theorem box30300_15_gram75_run32_eq : (box30300_15_gram75_run0.bind (run row30300Orientation.signs 7 0x93b7b3a7b396938697a5a9859385)) = box30300_15_gram75_run32 := by decide +kernel

private theorem box30300_15_gram75_run : box30300_15_gram73_right.bind (run row30300Orientation.signs 39 0x93b7b3a7b396938697a5a9859385638575a474a3856393824382536263524352ba61321074b963a853a8b196a486a195a985a685b465a36582654265b1653165216598648564a654965461545362) = box30300_15_gram75_run32 :=
  run_from_eq row30300Orientation.signs 32 7 0x93b7b3a7b396938697a5a9859385638575a474a3856393824382536263524352ba61321074b963a853a8b196a486a195a985a685b465a36582654265b1653165216598648564a654965461545362 box30300_15_gram75_run0_eq (box30300_15_gram75_run32_eq)

def box30300_15_gram75 : Tree 12 := .close 39 0x93b7b3a7b396938697a5a9859385638575a474a3856393824382536263524352ba61321074b963a853a8b196a486a195a985a685b465a36582654265b1653165216598648564a654965461545362
private theorem box30300_15_gram75_checked : box30300_15_gram75.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram73_right = true :=
  Tree.checkToFrom_close_eq box30300_15_gram75_run (by decide +kernel)

def box30300_15_gram73 : Tree 12 := .split 26 0x63a8a3653165536263a8a3655362321063a8a365316553623210316553623210316553a8a961a3613120a68521658564a1546154 5 6 (92667264470733) box30300_15_gram74 box30300_15_gram75
private theorem box30300_15_gram73_checked : box30300_15_gram73.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram72_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram73_run box30300_15_gram73_left_eq box30300_15_gram73_right_eq box30300_15_gram74_checked box30300_15_gram75_checked

private def box30300_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram72_right.bind (run row30300Orientation.signs 20 0x53a8539874a5a954a2549254a36193613120a986b286a68574658265426521658564a65491546154))).map Grid.toRows)
private def box30300_15_gram76_run0 : Option (Grid 12) := box30300_15_gram76_run0Rows.map Grid.ofRows
private theorem box30300_15_gram76_run0_eq : (box30300_15_gram72_right.bind (run row30300Orientation.signs 20 0x53a8539874a5a954a2549254a36193613120a986b286a68574658265426521658564a65491546154)) = box30300_15_gram76_run0 := by decide +kernel

private theorem box30300_15_gram76_run : box30300_15_gram72_right.bind (run row30300Orientation.signs 20 0x53a8539874a5a954a2549254a36193613120a986b286a68574658265426521658564a65491546154) = box30300_15_gram76_run0 :=
  box30300_15_gram76_run0_eq

private def box30300_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram76_run0 0 0 5 6 (92667264470733) false).map Grid.toRows)
private def box30300_15_gram76_left : Option (Grid 12) := box30300_15_gram76_leftRows.map Grid.ofRows
private theorem box30300_15_gram76_left_eq : splitChild? row30300Orientation.signs box30300_15_gram76_run0 0 0 5 6 (92667264470733) false = box30300_15_gram76_left := by decide +kernel

private def box30300_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram76_run0 0 0 5 6 (92667264470733) true).map Grid.toRows)
private def box30300_15_gram76_right : Option (Grid 12) := box30300_15_gram76_rightRows.map Grid.ofRows
private theorem box30300_15_gram76_right_eq : splitChild? row30300Orientation.signs box30300_15_gram76_run0 0 0 5 6 (92667264470733) true = box30300_15_gram76_right := by decide +kernel

private def box30300_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram76_left.bind (run row30300Orientation.signs 32 0x93b7b3a79386b3856385a3659382536263529732ba613210639893b7b3a7a195b385316572a4a954938253829732ba61a36193613120321053a8b598b196a486a195a985a6859385a36582653165216572a498648564965461545361))).map Grid.toRows)
private def box30300_15_gram77_run0 : Option (Grid 12) := box30300_15_gram77_run0Rows.map Grid.ofRows
private theorem box30300_15_gram77_run0_eq : (box30300_15_gram76_left.bind (run row30300Orientation.signs 32 0x93b7b3a79386b3856385a3659382536263529732ba613210639893b7b3a7a195b385316572a4a954938253829732ba61a36193613120321053a8b598b196a486a195a985a6859385a36582653165216572a498648564965461545361)) = box30300_15_gram77_run0 := by decide +kernel

private def box30300_15_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram77_run0.bind (run row30300Orientation.signs 14 0x93b7b3a79386b3856385a3659382536263529732ba613210639893b7))).map Grid.toRows)
private def box30300_15_gram77_run32 : Option (Grid 12) := box30300_15_gram77_run32Rows.map Grid.ofRows
private theorem box30300_15_gram77_run32_eq : (box30300_15_gram77_run0.bind (run row30300Orientation.signs 14 0x93b7b3a79386b3856385a3659382536263529732ba613210639893b7)) = box30300_15_gram77_run32 := by decide +kernel

private theorem box30300_15_gram77_run : box30300_15_gram76_left.bind (run row30300Orientation.signs 46 0x93b7b3a79386b3856385a3659382536263529732ba613210639893b7b3a7a195b385316572a4a954938253829732ba61a36193613120321053a8b598b196a486a195a985a6859385a36582653165216572a498648564965461545361) = box30300_15_gram77_run32 :=
  run_from_eq row30300Orientation.signs 32 14 0x93b7b3a79386b3856385a3659382536263529732ba613210639893b7b3a7a195b385316572a4a954938253829732ba61a36193613120321053a8b598b196a486a195a985a6859385a36582653165216572a498648564965461545361 box30300_15_gram77_run0_eq (box30300_15_gram77_run32_eq)

def box30300_15_gram77 : Tree 12 := .close 46 0x93b7b3a79386b3856385a3659382536263529732ba613210639893b7b3a7a195b385316572a4a954938253829732ba61a36193613120321053a8b598b196a486a195a985a6859385a36582653165216572a498648564965461545361
private theorem box30300_15_gram77_checked : box30300_15_gram77.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram76_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram77_run (by decide +kernel)

private def box30300_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram76_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a36553629732ba61321063a893b7b385b365a365316572a49254815493825362973293613120321063a853a8b59872b6b896b296b1968196a486a68593857465a365826542653165216575a472a498648564a654965461545361))).map Grid.toRows)
private def box30300_15_gram78_run0 : Option (Grid 12) := box30300_15_gram78_run0Rows.map Grid.ofRows
private theorem box30300_15_gram78_run0_eq : (box30300_15_gram76_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a36553629732ba61321063a893b7b385b365a365316572a49254815493825362973293613120321063a853a8b59872b6b896b296b1968196a486a68593857465a365826542653165216575a472a498648564a654965461545361)) = box30300_15_gram78_run0 := by decide +kernel

private def box30300_15_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram78_run0.bind (run row30300Orientation.signs 19 0x32103298319893b7b3a7b385a36553629732ba61321063a893b7b385b365a365316572a49254))).map Grid.toRows)
private def box30300_15_gram78_run32 : Option (Grid 12) := box30300_15_gram78_run32Rows.map Grid.ofRows
private theorem box30300_15_gram78_run32_eq : (box30300_15_gram78_run0.bind (run row30300Orientation.signs 19 0x32103298319893b7b3a7b385a36553629732ba61321063a893b7b385b365a365316572a49254)) = box30300_15_gram78_run32 := by decide +kernel

private theorem box30300_15_gram78_run : box30300_15_gram76_right.bind (run row30300Orientation.signs 51 0x32103298319893b7b3a7b385a36553629732ba61321063a893b7b385b365a365316572a49254815493825362973293613120321063a853a8b59872b6b896b296b1968196a486a68593857465a365826542653165216575a472a498648564a654965461545361) = box30300_15_gram78_run32 :=
  run_from_eq row30300Orientation.signs 32 19 0x32103298319893b7b3a7b385a36553629732ba61321063a893b7b385b365a365316572a49254815493825362973293613120321063a853a8b59872b6b896b296b1968196a486a68593857465a365826542653165216575a472a498648564a654965461545361 box30300_15_gram78_run0_eq (box30300_15_gram78_run32_eq)

def box30300_15_gram78 : Tree 12 := .close 51 0x32103298319893b7b3a7b385a36553629732ba61321063a893b7b385b365a365316572a49254815493825362973293613120321063a853a8b59872b6b896b296b1968196a486a68593857465a365826542653165216575a472a498648564a654965461545361
private theorem box30300_15_gram78_checked : box30300_15_gram78.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box30300_15_gram78_run (by decide +kernel)

def box30300_15_gram76 : Tree 12 := .split 20 0x53a8539874a5a954a2549254a36193613120a986b286a68574658265426521658564a65491546154 5 6 (92667264470733) box30300_15_gram77 box30300_15_gram78
private theorem box30300_15_gram76_checked : box30300_15_gram76.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram72_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram76_run box30300_15_gram76_left_eq box30300_15_gram76_right_eq box30300_15_gram77_checked box30300_15_gram78_checked

def box30300_15_gram72 : Tree 12 := .split 3 0x93b898649654 4 5 (86475744964556) box30300_15_gram73 box30300_15_gram76
private theorem box30300_15_gram72_checked : box30300_15_gram72.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram71_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram72_run box30300_15_gram72_left_eq box30300_15_gram72_right_eq box30300_15_gram73_checked box30300_15_gram76_checked

private def box30300_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram71_right.bind (run row30300Orientation.signs 6 0x61848196b465b165a6549654))).map Grid.toRows)
private def box30300_15_gram79_run0 : Option (Grid 12) := box30300_15_gram79_run0Rows.map Grid.ofRows
private theorem box30300_15_gram79_run0_eq : (box30300_15_gram71_right.bind (run row30300Orientation.signs 6 0x61848196b465b165a6549654)) = box30300_15_gram79_run0 := by decide +kernel

private theorem box30300_15_gram79_run : box30300_15_gram71_right.bind (run row30300Orientation.signs 6 0x61848196b465b165a6549654) = box30300_15_gram79_run0 :=
  box30300_15_gram79_run0_eq

private def box30300_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram79_run0 0 0 4 5 (86475744964556) false).map Grid.toRows)
private def box30300_15_gram79_left : Option (Grid 12) := box30300_15_gram79_leftRows.map Grid.ofRows
private theorem box30300_15_gram79_left_eq : splitChild? row30300Orientation.signs box30300_15_gram79_run0 0 0 4 5 (86475744964556) false = box30300_15_gram79_left := by decide +kernel

private def box30300_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram79_run0 0 0 4 5 (86475744964556) true).map Grid.toRows)
private def box30300_15_gram79_right : Option (Grid 12) := box30300_15_gram79_rightRows.map Grid.ofRows
private theorem box30300_15_gram79_right_eq : splitChild? row30300Orientation.signs box30300_15_gram79_run0 0 0 4 5 (86475744964556) true = box30300_15_gram79_right := by decide +kernel

private def box30300_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram79_left.bind (run row30300Orientation.signs 21 0x74a57465a36175baa6b1ba619361a195a954a2545021312093b8a9862165b594b1949864965491546154))).map Grid.toRows)
private def box30300_15_gram80_run0 : Option (Grid 12) := box30300_15_gram80_run0Rows.map Grid.ofRows
private theorem box30300_15_gram80_run0_eq : (box30300_15_gram79_left.bind (run row30300Orientation.signs 21 0x74a57465a36175baa6b1ba619361a195a954a2545021312093b8a9862165b594b1949864965491546154)) = box30300_15_gram80_run0 := by decide +kernel

private theorem box30300_15_gram80_run : box30300_15_gram79_left.bind (run row30300Orientation.signs 21 0x74a57465a36175baa6b1ba619361a195a954a2545021312093b8a9862165b594b1949864965491546154) = box30300_15_gram80_run0 :=
  box30300_15_gram80_run0_eq

private def box30300_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram80_run0 0 0 5 6 (102327401781061) false).map Grid.toRows)
private def box30300_15_gram80_left : Option (Grid 12) := box30300_15_gram80_leftRows.map Grid.ofRows
private theorem box30300_15_gram80_left_eq : splitChild? row30300Orientation.signs box30300_15_gram80_run0 0 0 5 6 (102327401781061) false = box30300_15_gram80_left := by decide +kernel

private def box30300_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram80_run0 0 0 5 6 (102327401781061) true).map Grid.toRows)
private def box30300_15_gram80_right : Option (Grid 12) := box30300_15_gram80_rightRows.map Grid.ofRows
private theorem box30300_15_gram80_right_eq : splitChild? row30300Orientation.signs box30300_15_gram80_run0 0 0 5 6 (102327401781061) true = box30300_15_gram80_right := by decide +kernel

private def box30300_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram80_left.bind (run row30300Orientation.signs 32 0x3210329893b7b3a7a3953195b385ba73a9735362a3429732b36193613120321063a8329893b7b3a7b385a3654365316572a4438253629732ba6193613160321074b963a853a832a897b5a19593857465a365a265316575a472a4a9549254605253615021312053a8b598539831a6b896a685a4858265426521659864856496546154))).map Grid.toRows)
private def box30300_15_gram81_run0 : Option (Grid 12) := box30300_15_gram81_run0Rows.map Grid.ofRows
private theorem box30300_15_gram81_run0_eq : (box30300_15_gram80_left.bind (run row30300Orientation.signs 32 0x3210329893b7b3a7a3953195b385ba73a9735362a3429732b36193613120321063a8329893b7b3a7b385a3654365316572a4438253629732ba6193613160321074b963a853a832a897b5a19593857465a365a265316575a472a4a9549254605253615021312053a8b598539831a6b896a685a4858265426521659864856496546154)) = box30300_15_gram81_run0 := by decide +kernel

private def box30300_15_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram81_run0.bind (run row30300Orientation.signs 32 0x3210329893b7b3a7a3953195b385ba73a9735362a3429732b36193613120321063a8329893b7b3a7b385a3654365316572a4438253629732ba6193613160321074b9))).map Grid.toRows)
private def box30300_15_gram81_run32 : Option (Grid 12) := box30300_15_gram81_run32Rows.map Grid.ofRows
private theorem box30300_15_gram81_run32_eq : (box30300_15_gram81_run0.bind (run row30300Orientation.signs 32 0x3210329893b7b3a7a3953195b385ba73a9735362a3429732b36193613120321063a8329893b7b3a7b385a3654365316572a4438253629732ba6193613160321074b9)) = box30300_15_gram81_run32 := by decide +kernel

private def box30300_15_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram81_run32.bind (run row30300Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30300_15_gram81_run64 : Option (Grid 12) := box30300_15_gram81_run64Rows.map Grid.ofRows
private theorem box30300_15_gram81_run64_eq : (box30300_15_gram81_run32.bind (run row30300Orientation.signs 1 0x3210)) = box30300_15_gram81_run64 := by decide +kernel

private theorem box30300_15_gram81_run : box30300_15_gram80_left.bind (run row30300Orientation.signs 65 0x3210329893b7b3a7a3953195b385ba73a9735362a3429732b36193613120321063a8329893b7b3a7b385a3654365316572a4438253629732ba6193613160321074b963a853a832a897b5a19593857465a365a265316575a472a4a9549254605253615021312053a8b598539831a6b896a685a4858265426521659864856496546154) = box30300_15_gram81_run64 :=
  run_from_eq row30300Orientation.signs 32 33 0x3210329893b7b3a7a3953195b385ba73a9735362a3429732b36193613120321063a8329893b7b3a7b385a3654365316572a4438253629732ba6193613160321074b963a853a832a897b5a19593857465a365a265316575a472a4a9549254605253615021312053a8b598539831a6b896a685a4858265426521659864856496546154 box30300_15_gram81_run0_eq (run_from_eq row30300Orientation.signs 32 1 0x3210329893b7b3a7a3953195b385ba73a9735362a3429732b36193613120321063a8329893b7b3a7b385a3654365316572a4438253629732ba6193613160321074b9 box30300_15_gram81_run32_eq (box30300_15_gram81_run64_eq))

def box30300_15_gram81 : Tree 12 := .close 65 0x3210329893b7b3a7a3953195b385ba73a9735362a3429732b36193613120321063a8329893b7b3a7b385a3654365316572a4438253629732ba6193613160321074b963a853a832a897b5a19593857465a365a265316575a472a4a9549254605253615021312053a8b598539831a6b896a685a4858265426521659864856496546154
private theorem box30300_15_gram81_checked : box30300_15_gram81.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram80_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram81_run (by decide +kernel)

private def box30300_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram80_right.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a7b385a3659763536276a193617120312032106398329893b7b3a731967096b385a3659763536276a13290712093b77096b385973276a193615361905131607120321063a893b77096b385b365a365316572a46052973276a1ba6193615361506131607120321074b963a853a872a893b772b6b296709697b5b3857465b365a365316575a4b59492548154605276a15361506190515021316075ba87b963a853a8b5985398b286a37697b5a685b865b465746582654265216575a498648564a6549654615460525061))).map Grid.toRows)
private def box30300_15_gram82_run0 : Option (Grid 12) := box30300_15_gram82_run0Rows.map Grid.ofRows
private theorem box30300_15_gram82_run0_eq : (box30300_15_gram80_right.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a7b385a3659763536276a193617120312032106398329893b7b3a731967096b385a3659763536276a13290712093b77096b385973276a193615361905131607120321063a893b77096b385b365a365316572a46052973276a1ba6193615361506131607120321074b963a853a872a893b772b6b296709697b5b3857465b365a365316575a4b59492548154605276a15361506190515021316075ba87b963a853a8b5985398b286a37697b5a685b865b465746582654265216575a498648564a6549654615460525061)) = box30300_15_gram82_run0 := by decide +kernel

private def box30300_15_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram82_run0.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a7b385a3659763536276a193617120312032106398329893b7b3a731967096b385a3659763536276a13290712093b77096b385973276a193615361905131607120321063a893b77096b385b365a365316572a46052973276a1ba6193615361506131607120321074b963a853a872a893b772b6b296709697b5b3857465b365a365316575a4b5949254))).map Grid.toRows)
private def box30300_15_gram82_run32 : Option (Grid 12) := box30300_15_gram82_run32Rows.map Grid.ofRows
private theorem box30300_15_gram82_run32_eq : (box30300_15_gram82_run0.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a7b385a3659763536276a193617120312032106398329893b7b3a731967096b385a3659763536276a13290712093b77096b385973276a193615361905131607120321063a893b77096b385b365a365316572a46052973276a1ba6193615361506131607120321074b963a853a872a893b772b6b296709697b5b3857465b365a365316575a4b5949254)) = box30300_15_gram82_run32 := by decide +kernel

private def box30300_15_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram82_run32.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a7b385a3659763536276a193617120312032106398329893b7b3a731967096b385a3659763536276a13290712093b77096b385973276a193615361905131607120321063a893b77096))).map Grid.toRows)
private def box30300_15_gram82_run64 : Option (Grid 12) := box30300_15_gram82_run64Rows.map Grid.ofRows
private theorem box30300_15_gram82_run64_eq : (box30300_15_gram82_run32.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a7b385a3659763536276a193617120312032106398329893b7b3a731967096b385a3659763536276a13290712093b77096b385973276a193615361905131607120321063a893b77096)) = box30300_15_gram82_run64 := by decide +kernel

private def box30300_15_gram82_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram82_run64.bind (run row30300Orientation.signs 12 0x93212130312032103298319893b7b3a7b385a36597635362))).map Grid.toRows)
private def box30300_15_gram82_run96 : Option (Grid 12) := box30300_15_gram82_run96Rows.map Grid.ofRows
private theorem box30300_15_gram82_run96_eq : (box30300_15_gram82_run64.bind (run row30300Orientation.signs 12 0x93212130312032103298319893b7b3a7b385a36597635362)) = box30300_15_gram82_run96 := by decide +kernel

private theorem box30300_15_gram82_run : box30300_15_gram80_right.bind (run row30300Orientation.signs 108 0x93212130312032103298319893b7b3a7b385a3659763536276a193617120312032106398329893b7b3a731967096b385a3659763536276a13290712093b77096b385973276a193615361905131607120321063a893b77096b385b365a365316572a46052973276a1ba6193615361506131607120321074b963a853a872a893b772b6b296709697b5b3857465b365a365316575a4b59492548154605276a15361506190515021316075ba87b963a853a8b5985398b286a37697b5a685b865b465746582654265216575a498648564a6549654615460525061) = box30300_15_gram82_run96 :=
  run_from_eq row30300Orientation.signs 32 76 0x93212130312032103298319893b7b3a7b385a3659763536276a193617120312032106398329893b7b3a731967096b385a3659763536276a13290712093b77096b385973276a193615361905131607120321063a893b77096b385b365a365316572a46052973276a1ba6193615361506131607120321074b963a853a872a893b772b6b296709697b5b3857465b365a365316575a4b59492548154605276a15361506190515021316075ba87b963a853a8b5985398b286a37697b5a685b865b465746582654265216575a498648564a6549654615460525061 box30300_15_gram82_run0_eq (run_from_eq row30300Orientation.signs 32 44 0x93212130312032103298319893b7b3a7b385a3659763536276a193617120312032106398329893b7b3a731967096b385a3659763536276a13290712093b77096b385973276a193615361905131607120321063a893b77096b385b365a365316572a46052973276a1ba6193615361506131607120321074b963a853a872a893b772b6b296709697b5b3857465b365a365316575a4b5949254 box30300_15_gram82_run32_eq (run_from_eq row30300Orientation.signs 32 12 0x93212130312032103298319893b7b3a7b385a3659763536276a193617120312032106398329893b7b3a731967096b385a3659763536276a13290712093b77096b385973276a193615361905131607120321063a893b77096 box30300_15_gram82_run64_eq (box30300_15_gram82_run96_eq)))

def box30300_15_gram82 : Tree 12 := .close 108 0x93212130312032103298319893b7b3a7b385a3659763536276a193617120312032106398329893b7b3a731967096b385a3659763536276a13290712093b77096b385973276a193615361905131607120321063a893b77096b385b365a365316572a46052973276a1ba6193615361506131607120321074b963a853a872a893b772b6b296709697b5b3857465b365a365316575a4b59492548154605276a15361506190515021316075ba87b963a853a8b5985398b286a37697b5a685b865b465746582654265216575a498648564a6549654615460525061
private theorem box30300_15_gram82_checked : box30300_15_gram82.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram80_right = true :=
  Tree.checkToFrom_close_eq box30300_15_gram82_run (by decide +kernel)

def box30300_15_gram80 : Tree 12 := .split 21 0x74a57465a36175baa6b1ba619361a195a954a2545021312093b8a9862165b594b1949864965491546154 5 6 (102327401781061) box30300_15_gram81 box30300_15_gram82
private theorem box30300_15_gram80_checked : box30300_15_gram80.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram79_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram80_run box30300_15_gram80_left_eq box30300_15_gram80_right_eq box30300_15_gram81_checked box30300_15_gram82_checked

private def box30300_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram79_right.bind (run row30300Orientation.signs 32 0xa195746575a4a954a6b1712075ba96b893b863a872a8a9b57465216575a4b594b1946184b86481547063a6b8b286a376ba65b865b46574658265b5648564a654a254a1549154))).map Grid.toRows)
private def box30300_15_gram83_run0 : Option (Grid 12) := box30300_15_gram83_run0Rows.map Grid.ofRows
private theorem box30300_15_gram83_run0_eq : (box30300_15_gram79_right.bind (run row30300Orientation.signs 32 0xa195746575a4a954a6b1712075ba96b893b863a872a8a9b57465216575a4b594b1946184b86481547063a6b8b286a376ba65b865b46574658265b5648564a654a254a1549154)) = box30300_15_gram83_run0 := by decide +kernel

private def box30300_15_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram83_run0.bind (run row30300Orientation.signs 3 0xa195746575a4))).map Grid.toRows)
private def box30300_15_gram83_run32 : Option (Grid 12) := box30300_15_gram83_run32Rows.map Grid.ofRows
private theorem box30300_15_gram83_run32_eq : (box30300_15_gram83_run0.bind (run row30300Orientation.signs 3 0xa195746575a4)) = box30300_15_gram83_run32 := by decide +kernel

private theorem box30300_15_gram83_run : box30300_15_gram79_right.bind (run row30300Orientation.signs 35 0xa195746575a4a954a6b1712075ba96b893b863a872a8a9b57465216575a4b594b1946184b86481547063a6b8b286a376ba65b865b46574658265b5648564a654a254a1549154) = box30300_15_gram83_run32 :=
  run_from_eq row30300Orientation.signs 32 3 0xa195746575a4a954a6b1712075ba96b893b863a872a8a9b57465216575a4b594b1946184b86481547063a6b8b286a376ba65b865b46574658265b5648564a654a254a1549154 box30300_15_gram83_run0_eq (box30300_15_gram83_run32_eq)

private def box30300_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram83_run32 0 0 5 6 (102327401781061) false).map Grid.toRows)
private def box30300_15_gram83_left : Option (Grid 12) := box30300_15_gram83_leftRows.map Grid.ofRows
private theorem box30300_15_gram83_left_eq : splitChild? row30300Orientation.signs box30300_15_gram83_run32 0 0 5 6 (102327401781061) false = box30300_15_gram83_left := by decide +kernel

private def box30300_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram83_run32 0 0 5 6 (102327401781061) true).map Grid.toRows)
private def box30300_15_gram83_right : Option (Grid 12) := box30300_15_gram83_rightRows.map Grid.ofRows
private theorem box30300_15_gram83_right_eq : splitChild? row30300Orientation.signs box30300_15_gram83_run32 0 0 5 6 (102327401781061) true = box30300_15_gram83_right := by decide +kernel

private def box30300_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram83_left.bind (run row30300Orientation.signs 32 0x92312130312032103298319893b7b376b38597639382536276b13290716071307120539893b77096b376b38570835362973276a1936132903160712087b963a893b77096b376b38572a48092973276a1a36193615361905131607120321074b963a893b7709697b5b385b365a365316575a472a4605276a1506190515360712075ba74b963a853a8539872b6b296709697b5746575a49254815460525042a6b176a1ba61a36193619051405150213120746582654265216575a49864856496546154))).map Grid.toRows)
private def box30300_15_gram84_run0 : Option (Grid 12) := box30300_15_gram84_run0Rows.map Grid.ofRows
private theorem box30300_15_gram84_run0_eq : (box30300_15_gram83_left.bind (run row30300Orientation.signs 32 0x92312130312032103298319893b7b376b38597639382536276b13290716071307120539893b77096b376b38570835362973276a1936132903160712087b963a893b77096b376b38572a48092973276a1a36193615361905131607120321074b963a893b7709697b5b385b365a365316575a472a4605276a1506190515360712075ba74b963a853a8539872b6b296709697b5746575a49254815460525042a6b176a1ba61a36193619051405150213120746582654265216575a49864856496546154)) = box30300_15_gram84_run0 := by decide +kernel

private def box30300_15_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram84_run0.bind (run row30300Orientation.signs 32 0x92312130312032103298319893b7b376b38597639382536276b13290716071307120539893b77096b376b38570835362973276a1936132903160712087b963a893b77096b376b38572a48092973276a1a36193615361905131607120321074b963a893b7709697b5b385b365a365316575a472a4605276a1506190515360712075ba))).map Grid.toRows)
private def box30300_15_gram84_run32 : Option (Grid 12) := box30300_15_gram84_run32Rows.map Grid.ofRows
private theorem box30300_15_gram84_run32_eq : (box30300_15_gram84_run0.bind (run row30300Orientation.signs 32 0x92312130312032103298319893b7b376b38597639382536276b13290716071307120539893b77096b376b38570835362973276a1936132903160712087b963a893b77096b376b38572a48092973276a1a36193615361905131607120321074b963a893b7709697b5b385b365a365316575a472a4605276a1506190515360712075ba)) = box30300_15_gram84_run32 := by decide +kernel

private def box30300_15_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram84_run32.bind (run row30300Orientation.signs 32 0x92312130312032103298319893b7b376b38597639382536276b13290716071307120539893b77096b376b38570835362973276a1936132903160712087b963a893b7))).map Grid.toRows)
private def box30300_15_gram84_run64 : Option (Grid 12) := box30300_15_gram84_run64Rows.map Grid.ofRows
private theorem box30300_15_gram84_run64_eq : (box30300_15_gram84_run32.bind (run row30300Orientation.signs 32 0x92312130312032103298319893b7b376b38597639382536276b13290716071307120539893b77096b376b38570835362973276a1936132903160712087b963a893b7)) = box30300_15_gram84_run64 := by decide +kernel

private def box30300_15_gram84_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram84_run64.bind (run row30300Orientation.signs 1 0x9231))).map Grid.toRows)
private def box30300_15_gram84_run96 : Option (Grid 12) := box30300_15_gram84_run96Rows.map Grid.ofRows
private theorem box30300_15_gram84_run96_eq : (box30300_15_gram84_run64.bind (run row30300Orientation.signs 1 0x9231)) = box30300_15_gram84_run96 := by decide +kernel

private theorem box30300_15_gram84_run : box30300_15_gram83_left.bind (run row30300Orientation.signs 97 0x92312130312032103298319893b7b376b38597639382536276b13290716071307120539893b77096b376b38570835362973276a1936132903160712087b963a893b77096b376b38572a48092973276a1a36193615361905131607120321074b963a893b7709697b5b385b365a365316575a472a4605276a1506190515360712075ba74b963a853a8539872b6b296709697b5746575a49254815460525042a6b176a1ba61a36193619051405150213120746582654265216575a49864856496546154) = box30300_15_gram84_run96 :=
  run_from_eq row30300Orientation.signs 32 65 0x92312130312032103298319893b7b376b38597639382536276b13290716071307120539893b77096b376b38570835362973276a1936132903160712087b963a893b77096b376b38572a48092973276a1a36193615361905131607120321074b963a893b7709697b5b385b365a365316575a472a4605276a1506190515360712075ba74b963a853a8539872b6b296709697b5746575a49254815460525042a6b176a1ba61a36193619051405150213120746582654265216575a49864856496546154 box30300_15_gram84_run0_eq (run_from_eq row30300Orientation.signs 32 33 0x92312130312032103298319893b7b376b38597639382536276b13290716071307120539893b77096b376b38570835362973276a1936132903160712087b963a893b77096b376b38572a48092973276a1a36193615361905131607120321074b963a893b7709697b5b385b365a365316575a472a4605276a1506190515360712075ba box30300_15_gram84_run32_eq (run_from_eq row30300Orientation.signs 32 1 0x92312130312032103298319893b7b376b38597639382536276b13290716071307120539893b77096b376b38570835362973276a1936132903160712087b963a893b7 box30300_15_gram84_run64_eq (box30300_15_gram84_run96_eq)))

def box30300_15_gram84 : Tree 12 := .close 97 0x92312130312032103298319893b7b376b38597639382536276b13290716071307120539893b77096b376b38570835362973276a1936132903160712087b963a893b77096b376b38572a48092973276a1a36193615361905131607120321074b963a893b7709697b5b385b365a365316575a472a4605276a1506190515360712075ba74b963a853a8539872b6b296709697b5746575a49254815460525042a6b176a1ba61a36193619051405150213120746582654265216575a49864856496546154
private theorem box30300_15_gram84_checked : box30300_15_gram84.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram83_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram84_run (by decide +kernel)

private def box30300_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram83_right.bind (run row30300Orientation.signs 32 0x3210329893b731b77196b376b38597637163536276b171603160321063a85398319893b771967096b3767195b385925470836052a6b176a193615361506190513160712075ba87b963a8539842b68096709697b5b2658265716575a4b594b19481546052a6b176a19361506190515021312075ba53a885b6a376ba65b4657465b165216575a49864b5648564a65496546154))).map Grid.toRows)
private def box30300_15_gram85_run0 : Option (Grid 12) := box30300_15_gram85_run0Rows.map Grid.ofRows
private theorem box30300_15_gram85_run0_eq : (box30300_15_gram83_right.bind (run row30300Orientation.signs 32 0x3210329893b731b77196b376b38597637163536276b171603160321063a85398319893b771967096b3767195b385925470836052a6b176a193615361506190513160712075ba87b963a8539842b68096709697b5b2658265716575a4b594b19481546052a6b176a19361506190515021312075ba53a885b6a376ba65b4657465b165216575a49864b5648564a65496546154)) = box30300_15_gram85_run0 := by decide +kernel

private def box30300_15_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram85_run0.bind (run row30300Orientation.signs 32 0x3210329893b731b77196b376b38597637163536276b171603160321063a85398319893b771967096b3767195b385925470836052a6b176a193615361506190513160712075ba87b963a8539842b680967096))).map Grid.toRows)
private def box30300_15_gram85_run32 : Option (Grid 12) := box30300_15_gram85_run32Rows.map Grid.ofRows
private theorem box30300_15_gram85_run32_eq : (box30300_15_gram85_run0.bind (run row30300Orientation.signs 32 0x3210329893b731b77196b376b38597637163536276b171603160321063a85398319893b771967096b3767195b385925470836052a6b176a193615361506190513160712075ba87b963a8539842b680967096)) = box30300_15_gram85_run32 := by decide +kernel

private def box30300_15_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram85_run32.bind (run row30300Orientation.signs 9 0x3210329893b731b77196b376b38597637163))).map Grid.toRows)
private def box30300_15_gram85_run64 : Option (Grid 12) := box30300_15_gram85_run64Rows.map Grid.ofRows
private theorem box30300_15_gram85_run64_eq : (box30300_15_gram85_run32.bind (run row30300Orientation.signs 9 0x3210329893b731b77196b376b38597637163)) = box30300_15_gram85_run64 := by decide +kernel

private theorem box30300_15_gram85_run : box30300_15_gram83_right.bind (run row30300Orientation.signs 73 0x3210329893b731b77196b376b38597637163536276b171603160321063a85398319893b771967096b3767195b385925470836052a6b176a193615361506190513160712075ba87b963a8539842b68096709697b5b2658265716575a4b594b19481546052a6b176a19361506190515021312075ba53a885b6a376ba65b4657465b165216575a49864b5648564a65496546154) = box30300_15_gram85_run64 :=
  run_from_eq row30300Orientation.signs 32 41 0x3210329893b731b77196b376b38597637163536276b171603160321063a85398319893b771967096b3767195b385925470836052a6b176a193615361506190513160712075ba87b963a8539842b68096709697b5b2658265716575a4b594b19481546052a6b176a19361506190515021312075ba53a885b6a376ba65b4657465b165216575a49864b5648564a65496546154 box30300_15_gram85_run0_eq (run_from_eq row30300Orientation.signs 32 9 0x3210329893b731b77196b376b38597637163536276b171603160321063a85398319893b771967096b3767195b385925470836052a6b176a193615361506190513160712075ba87b963a8539842b680967096 box30300_15_gram85_run32_eq (box30300_15_gram85_run64_eq))

def box30300_15_gram85 : Tree 12 := .close 73 0x3210329893b731b77196b376b38597637163536276b171603160321063a85398319893b771967096b3767195b385925470836052a6b176a193615361506190513160712075ba87b963a8539842b68096709697b5b2658265716575a4b594b19481546052a6b176a19361506190515021312075ba53a885b6a376ba65b4657465b165216575a49864b5648564a65496546154
private theorem box30300_15_gram85_checked : box30300_15_gram85.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram83_right = true :=
  Tree.checkToFrom_close_eq box30300_15_gram85_run (by decide +kernel)

def box30300_15_gram83 : Tree 12 := .split 35 0xa195746575a4a954a6b1712075ba96b893b863a872a8a9b57465216575a4b594b1946184b86481547063a6b8b286a376ba65b865b46574658265b5648564a654a254a1549154 5 6 (102327401781061) box30300_15_gram84 box30300_15_gram85
private theorem box30300_15_gram83_checked : box30300_15_gram83.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram79_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram83_run box30300_15_gram83_left_eq box30300_15_gram83_right_eq box30300_15_gram84_checked box30300_15_gram85_checked

def box30300_15_gram79 : Tree 12 := .split 6 0x61848196b465b165a6549654 4 5 (86475744964556) box30300_15_gram80 box30300_15_gram83
private theorem box30300_15_gram79_checked : box30300_15_gram79.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram71_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram79_run box30300_15_gram79_left_eq box30300_15_gram79_right_eq box30300_15_gram80_checked box30300_15_gram83_checked

def box30300_15_gram71 : Tree 12 := .split 3 0x2194a6548154 5 6 (97497333125897) box30300_15_gram72 box30300_15_gram79
theorem box30300_15_gram71_checked : box30300_15_gram71.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram57_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram71_run box30300_15_gram71_left_eq box30300_15_gram71_right_eq box30300_15_gram72_checked box30300_15_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
