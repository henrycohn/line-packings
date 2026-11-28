module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box11.Bounds

/-! # Gram checks for row 11439 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_11_gram30_run : box11439_11_gram4_right.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram4_right :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram4_right

private def box11439_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram4_right 0 0 3 5 (-70761308236843) false).map Grid.toRows)
private def box11439_11_gram30_left : Option (Grid 12) := box11439_11_gram30_leftRows.map Grid.ofRows
private theorem box11439_11_gram30_left_eq : splitChild? row11439Orientation.signs box11439_11_gram4_right 0 0 3 5 (-70761308236843) false = box11439_11_gram30_left := by decide +kernel

private def box11439_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram4_right 0 0 3 5 (-70761308236843) true).map Grid.toRows)
private def box11439_11_gram30_right : Option (Grid 12) := box11439_11_gram30_rightRows.map Grid.ofRows
private theorem box11439_11_gram30_right_eq : splitChild? row11439Orientation.signs box11439_11_gram4_right 0 0 3 5 (-70761308236843) true = box11439_11_gram30_right := by decide +kernel

private def box11439_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram30_left.bind (run row11439Orientation.signs 7 0x213032707083875385a3a7534253))).map Grid.toRows)
private def box11439_11_gram31_run0 : Option (Grid 12) := box11439_11_gram31_run0Rows.map Grid.ofRows
private theorem box11439_11_gram31_run0_eq : (box11439_11_gram30_left.bind (run row11439Orientation.signs 7 0x213032707083875385a3a7534253)) = box11439_11_gram31_run0 := by decide +kernel

private theorem box11439_11_gram31_run : box11439_11_gram30_left.bind (run row11439Orientation.signs 7 0x213032707083875385a3a7534253) = box11439_11_gram31_run0 :=
  box11439_11_gram31_run0_eq

private def box11439_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram31_run0 0 0 0 5 (69560036748830) false).map Grid.toRows)
private def box11439_11_gram31_left : Option (Grid 12) := box11439_11_gram31_leftRows.map Grid.ofRows
private theorem box11439_11_gram31_left_eq : splitChild? row11439Orientation.signs box11439_11_gram31_run0 0 0 0 5 (69560036748830) false = box11439_11_gram31_left := by decide +kernel

private def box11439_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram31_run0 0 0 0 5 (69560036748830) true).map Grid.toRows)
private def box11439_11_gram31_right : Option (Grid 12) := box11439_11_gram31_rightRows.map Grid.ofRows
private theorem box11439_11_gram31_right_eq : splitChild? row11439Orientation.signs box11439_11_gram31_run0 0 0 0 5 (69560036748830) true = box11439_11_gram31_right := by decide +kernel

private def box11439_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram31_left.bind (run row11439Orientation.signs 32 0xa751a72121305120321071a821a587a381a351a2a1528732713272a1a271a7518231a721713021305120321072a521a570a551a2a1527032a751a251a031a72121305120321072a521a58273a1527132a751a251a72121305120321072a521a5a152a751a251a72121305120321021a5a073a152a271213051203210a152a27121303210a1838150213051203210213032102150))).map Grid.toRows)
private def box11439_11_gram32_run0 : Option (Grid 12) := box11439_11_gram32_run0Rows.map Grid.ofRows
private theorem box11439_11_gram32_run0_eq : (box11439_11_gram31_left.bind (run row11439Orientation.signs 32 0xa751a72121305120321071a821a587a381a351a2a1528732713272a1a271a7518231a721713021305120321072a521a570a551a2a1527032a751a251a031a72121305120321072a521a58273a1527132a751a251a72121305120321072a521a5a152a751a251a72121305120321021a5a073a152a271213051203210a152a27121303210a1838150213051203210213032102150)) = box11439_11_gram32_run0 := by decide +kernel

private def box11439_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram32_run0.bind (run row11439Orientation.signs 32 0xa751a72121305120321071a821a587a381a351a2a1528732713272a1a271a7518231a721713021305120321072a521a570a551a2a1527032a751a251a031a72121305120321072a521a58273a1527132a751a251))).map Grid.toRows)
private def box11439_11_gram32_run32 : Option (Grid 12) := box11439_11_gram32_run32Rows.map Grid.ofRows
private theorem box11439_11_gram32_run32_eq : (box11439_11_gram32_run0.bind (run row11439Orientation.signs 32 0xa751a72121305120321071a821a587a381a351a2a1528732713272a1a271a7518231a721713021305120321072a521a570a551a2a1527032a751a251a031a72121305120321072a521a58273a1527132a751a251)) = box11439_11_gram32_run32 := by decide +kernel

private def box11439_11_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram32_run32.bind (run row11439Orientation.signs 10 0xa751a72121305120321071a821a587a381a351a2))).map Grid.toRows)
private def box11439_11_gram32_run64 : Option (Grid 12) := box11439_11_gram32_run64Rows.map Grid.ofRows
private theorem box11439_11_gram32_run64_eq : (box11439_11_gram32_run32.bind (run row11439Orientation.signs 10 0xa751a72121305120321071a821a587a381a351a2)) = box11439_11_gram32_run64 := by decide +kernel

private theorem box11439_11_gram32_run : box11439_11_gram31_left.bind (run row11439Orientation.signs 74 0xa751a72121305120321071a821a587a381a351a2a1528732713272a1a271a7518231a721713021305120321072a521a570a551a2a1527032a751a251a031a72121305120321072a521a58273a1527132a751a251a72121305120321072a521a5a152a751a251a72121305120321021a5a073a152a271213051203210a152a27121303210a1838150213051203210213032102150) = box11439_11_gram32_run64 :=
  run_from_eq row11439Orientation.signs 32 42 0xa751a72121305120321071a821a587a381a351a2a1528732713272a1a271a7518231a721713021305120321072a521a570a551a2a1527032a751a251a031a72121305120321072a521a58273a1527132a751a251a72121305120321072a521a5a152a751a251a72121305120321021a5a073a152a271213051203210a152a27121303210a1838150213051203210213032102150 box11439_11_gram32_run0_eq (run_from_eq row11439Orientation.signs 32 10 0xa751a72121305120321071a821a587a381a351a2a1528732713272a1a271a7518231a721713021305120321072a521a570a551a2a1527032a751a251a031a72121305120321072a521a58273a1527132a751a251 box11439_11_gram32_run32_eq (box11439_11_gram32_run64_eq))

def box11439_11_gram32 : Tree 12 := .close 74 0xa751a72121305120321071a821a587a381a351a2a1528732713272a1a271a7518231a721713021305120321072a521a570a551a2a1527032a751a251a031a72121305120321072a521a58273a1527132a751a251a72121305120321072a521a5a152a751a251a72121305120321021a5a073a152a271213051203210a152a27121303210a1838150213051203210213032102150
private theorem box11439_11_gram32_checked : box11439_11_gram32.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram32_run (by decide +kernel)

private def box11439_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram31_right.bind (run row11439Orientation.signs 2 0x70535130))).map Grid.toRows)
private def box11439_11_gram33_run0 : Option (Grid 12) := box11439_11_gram33_run0Rows.map Grid.ofRows
private theorem box11439_11_gram33_run0_eq : (box11439_11_gram31_right.bind (run row11439Orientation.signs 2 0x70535130)) = box11439_11_gram33_run0 := by decide +kernel

private theorem box11439_11_gram33_run : box11439_11_gram31_right.bind (run row11439Orientation.signs 2 0x70535130) = box11439_11_gram33_run0 :=
  box11439_11_gram33_run0_eq

private def box11439_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram33_run0 0 0 3 10 (-139699185165479) false).map Grid.toRows)
private def box11439_11_gram33_left : Option (Grid 12) := box11439_11_gram33_leftRows.map Grid.ofRows
private theorem box11439_11_gram33_left_eq : splitChild? row11439Orientation.signs box11439_11_gram33_run0 0 0 3 10 (-139699185165479) false = box11439_11_gram33_left := by decide +kernel

private def box11439_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram33_run0 0 0 3 10 (-139699185165479) true).map Grid.toRows)
private def box11439_11_gram33_right : Option (Grid 12) := box11439_11_gram33_rightRows.map Grid.ofRows
private theorem box11439_11_gram33_right_eq : splitChild? row11439Orientation.signs box11439_11_gram33_run0 0 0 3 10 (-139699185165479) true = box11439_11_gram33_right := by decide +kernel

private def box11439_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram33_left.bind (run row11439Orientation.signs 6 0xa052a271a183815085a3a753))).map Grid.toRows)
private def box11439_11_gram34_run0 : Option (Grid 12) := box11439_11_gram34_run0Rows.map Grid.ofRows
private theorem box11439_11_gram34_run0_eq : (box11439_11_gram33_left.bind (run row11439Orientation.signs 6 0xa052a271a183815085a3a753)) = box11439_11_gram34_run0 := by decide +kernel

private theorem box11439_11_gram34_run : box11439_11_gram33_left.bind (run row11439Orientation.signs 6 0xa052a271a183815085a3a753) = box11439_11_gram34_run0 :=
  box11439_11_gram34_run0_eq

private def box11439_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram34_run0 0 0 3 5 (-93393977152715) false).map Grid.toRows)
private def box11439_11_gram34_left : Option (Grid 12) := box11439_11_gram34_leftRows.map Grid.ofRows
private theorem box11439_11_gram34_left_eq : splitChild? row11439Orientation.signs box11439_11_gram34_run0 0 0 3 5 (-93393977152715) false = box11439_11_gram34_left := by decide +kernel

private def box11439_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram34_run0 0 0 3 5 (-93393977152715) true).map Grid.toRows)
private def box11439_11_gram34_right : Option (Grid 12) := box11439_11_gram34_rightRows.map Grid.ofRows
private theorem box11439_11_gram34_right_eq : splitChild? row11439Orientation.signs box11439_11_gram34_run0 0 0 3 5 (-93393977152715) true = box11439_11_gram34_right := by decide +kernel

private def box11439_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram34_left.bind (run row11439Orientation.signs 9 0x80a5a08585a3a0835083a073a75380538530))).map Grid.toRows)
private def box11439_11_gram35_run0 : Option (Grid 12) := box11439_11_gram35_run0Rows.map Grid.ofRows
private theorem box11439_11_gram35_run0_eq : (box11439_11_gram34_left.bind (run row11439Orientation.signs 9 0x80a5a08585a3a0835083a073a75380538530)) = box11439_11_gram35_run0 := by decide +kernel

private theorem box11439_11_gram35_run : box11439_11_gram34_left.bind (run row11439Orientation.signs 9 0x80a5a08585a3a0835083a073a75380538530) = box11439_11_gram35_run0 :=
  box11439_11_gram35_run0_eq

def box11439_11_gram35 : Tree 12 := .close 9 0x80a5a08585a3a0835083a073a75380538530
private theorem box11439_11_gram35_checked : box11439_11_gram35.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram35_run (by decide +kernel)

private def box11439_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram34_right.bind (run row11439Orientation.signs 17 0x40a1215072a5a1835183a073a052a2718130a1838053815085a351837083a7538753))).map Grid.toRows)
private def box11439_11_gram36_run0 : Option (Grid 12) := box11439_11_gram36_run0Rows.map Grid.ofRows
private theorem box11439_11_gram36_run0_eq : (box11439_11_gram34_right.bind (run row11439Orientation.signs 17 0x40a1215072a5a1835183a073a052a2718130a1838053815085a351837083a7538753)) = box11439_11_gram36_run0 := by decide +kernel

private theorem box11439_11_gram36_run : box11439_11_gram34_right.bind (run row11439Orientation.signs 17 0x40a1215072a5a1835183a073a052a2718130a1838053815085a351837083a7538753) = box11439_11_gram36_run0 :=
  box11439_11_gram36_run0_eq

private def box11439_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram36_run0 0 0 0 5 (91592069920696) false).map Grid.toRows)
private def box11439_11_gram36_left : Option (Grid 12) := box11439_11_gram36_leftRows.map Grid.ofRows
private theorem box11439_11_gram36_left_eq : splitChild? row11439Orientation.signs box11439_11_gram36_run0 0 0 0 5 (91592069920696) false = box11439_11_gram36_left := by decide +kernel

private def box11439_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram36_run0 0 0 0 5 (91592069920696) true).map Grid.toRows)
private def box11439_11_gram36_right : Option (Grid 12) := box11439_11_gram36_rightRows.map Grid.ofRows
private theorem box11439_11_gram36_right_eq : splitChild? row11439Orientation.signs box11439_11_gram36_run0 0 0 0 5 (91592069920696) true = box11439_11_gram36_right := by decide +kernel

private def box11439_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram36_left.bind (run row11439Orientation.signs 32 0x52a1a24151a0213051203210a475a043a152743242a140a1a27143214250a1502150713021305120a710321072a5a4757083875374537432703240a1a7214321402185a051a0a15021303210a053a052a2714250a1502150513021303210))).map Grid.toRows)
private def box11439_11_gram37_run0 : Option (Grid 12) := box11439_11_gram37_run0Rows.map Grid.ofRows
private theorem box11439_11_gram37_run0_eq : (box11439_11_gram36_left.bind (run row11439Orientation.signs 32 0x52a1a24151a0213051203210a475a043a152743242a140a1a27143214250a1502150713021305120a710321072a5a4757083875374537432703240a1a7214321402185a051a0a15021303210a053a052a2714250a1502150513021303210)) = box11439_11_gram37_run0 := by decide +kernel

private def box11439_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram37_run0.bind (run row11439Orientation.signs 15 0x52a1a24151a0213051203210a475a043a152743242a140a1a27143214250))).map Grid.toRows)
private def box11439_11_gram37_run32 : Option (Grid 12) := box11439_11_gram37_run32Rows.map Grid.ofRows
private theorem box11439_11_gram37_run32_eq : (box11439_11_gram37_run0.bind (run row11439Orientation.signs 15 0x52a1a24151a0213051203210a475a043a152743242a140a1a27143214250)) = box11439_11_gram37_run32 := by decide +kernel

private theorem box11439_11_gram37_run : box11439_11_gram36_left.bind (run row11439Orientation.signs 47 0x52a1a24151a0213051203210a475a043a152743242a140a1a27143214250a1502150713021305120a710321072a5a4757083875374537432703240a1a7214321402185a051a0a15021303210a053a052a2714250a1502150513021303210) = box11439_11_gram37_run32 :=
  run_from_eq row11439Orientation.signs 32 15 0x52a1a24151a0213051203210a475a043a152743242a140a1a27143214250a1502150713021305120a710321072a5a4757083875374537432703240a1a7214321402185a051a0a15021303210a053a052a2714250a1502150513021303210 box11439_11_gram37_run0_eq (box11439_11_gram37_run32_eq)

def box11439_11_gram37 : Tree 12 := .close 47 0x52a1a24151a0213051203210a475a043a152743242a140a1a27143214250a1502150713021305120a710321072a5a4757083875374537432703240a1a7214321402185a051a0a15021303210a053a052a2714250a1502150513021303210
private theorem box11439_11_gram37_checked : box11439_11_gram37.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram37_run (by decide +kernel)

private def box11439_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram36_right.bind (run row11439Orientation.signs 5 0xa085a0838053a0528530))).map Grid.toRows)
private def box11439_11_gram38_run0 : Option (Grid 12) := box11439_11_gram38_run0Rows.map Grid.ofRows
private theorem box11439_11_gram38_run0_eq : (box11439_11_gram36_right.bind (run row11439Orientation.signs 5 0xa085a0838053a0528530)) = box11439_11_gram38_run0 := by decide +kernel

private theorem box11439_11_gram38_run : box11439_11_gram36_right.bind (run row11439Orientation.signs 5 0xa085a0838053a0528530) = box11439_11_gram38_run0 :=
  box11439_11_gram38_run0_eq

def box11439_11_gram38 : Tree 12 := .close 5 0xa085a0838053a0528530
private theorem box11439_11_gram38_checked : box11439_11_gram38.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram38_run (by decide +kernel)

def box11439_11_gram36 : Tree 12 := .split 17 0x40a1215072a5a1835183a073a052a2718130a1838053815085a351837083a7538753 0 5 (91592069920696) box11439_11_gram37 box11439_11_gram38
private theorem box11439_11_gram36_checked : box11439_11_gram36.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram36_run box11439_11_gram36_left_eq box11439_11_gram36_right_eq box11439_11_gram37_checked box11439_11_gram38_checked

def box11439_11_gram34 : Tree 12 := .split 6 0xa052a271a183815085a3a753 3 5 (-93393977152715) box11439_11_gram35 box11439_11_gram36
private theorem box11439_11_gram34_checked : box11439_11_gram34.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram34_run box11439_11_gram34_left_eq box11439_11_gram34_right_eq box11439_11_gram35_checked box11439_11_gram36_checked

private def box11439_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram33_right.bind (run row11439Orientation.signs 8 0x21303270a1837083815087a385a3a753))).map Grid.toRows)
private def box11439_11_gram39_run0 : Option (Grid 12) := box11439_11_gram39_run0Rows.map Grid.ofRows
private theorem box11439_11_gram39_run0_eq : (box11439_11_gram33_right.bind (run row11439Orientation.signs 8 0x21303270a1837083815087a385a3a753)) = box11439_11_gram39_run0 := by decide +kernel

private theorem box11439_11_gram39_run : box11439_11_gram33_right.bind (run row11439Orientation.signs 8 0x21303270a1837083815087a385a3a753) = box11439_11_gram39_run0 :=
  box11439_11_gram39_run0_eq

private def box11439_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram39_run0 0 0 3 5 (-93393977152715) false).map Grid.toRows)
private def box11439_11_gram39_left : Option (Grid 12) := box11439_11_gram39_leftRows.map Grid.ofRows
private theorem box11439_11_gram39_left_eq : splitChild? row11439Orientation.signs box11439_11_gram39_run0 0 0 3 5 (-93393977152715) false = box11439_11_gram39_left := by decide +kernel

private def box11439_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram39_run0 0 0 3 5 (-93393977152715) true).map Grid.toRows)
private def box11439_11_gram39_right : Option (Grid 12) := box11439_11_gram39_rightRows.map Grid.ofRows
private theorem box11439_11_gram39_right_eq : splitChild? row11439Orientation.signs box11439_11_gram39_run0 0 0 3 5 (-93393977152715) true = box11439_11_gram39_right := by decide +kernel

private def box11439_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram39_left.bind (run row11439Orientation.signs 23 0x72a1a271a150713051302130321021a7a08585a3a1835183a08370835083a0738073a75387537053815085305130))).map Grid.toRows)
private def box11439_11_gram40_run0 : Option (Grid 12) := box11439_11_gram40_run0Rows.map Grid.ofRows
private theorem box11439_11_gram40_run0_eq : (box11439_11_gram39_left.bind (run row11439Orientation.signs 23 0x72a1a271a150713051302130321021a7a08585a3a1835183a08370835083a0738073a75387537053815085305130)) = box11439_11_gram40_run0 := by decide +kernel

private theorem box11439_11_gram40_run : box11439_11_gram39_left.bind (run row11439Orientation.signs 23 0x72a1a271a150713051302130321021a7a08585a3a1835183a08370835083a0738073a75387537053815085305130) = box11439_11_gram40_run0 :=
  box11439_11_gram40_run0_eq

def box11439_11_gram40 : Tree 12 := .close 23 0x72a1a271a150713051302130321021a7a08585a3a1835183a08370835083a0738073a75387537053815085305130
private theorem box11439_11_gram40_checked : box11439_11_gram40.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram40_run (by decide +kernel)

private def box11439_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram39_right.bind (run row11439Orientation.signs 25 0x312021a732a5a172a1525132a271327021507230213032a570a5a18351837083a0738753a052a2713270815085a3a7537053))).map Grid.toRows)
private def box11439_11_gram41_run0 : Option (Grid 12) := box11439_11_gram41_run0Rows.map Grid.ofRows
private theorem box11439_11_gram41_run0_eq : (box11439_11_gram39_right.bind (run row11439Orientation.signs 25 0x312021a732a5a172a1525132a271327021507230213032a570a5a18351837083a0738753a052a2713270815085a3a7537053)) = box11439_11_gram41_run0 := by decide +kernel

private theorem box11439_11_gram41_run : box11439_11_gram39_right.bind (run row11439Orientation.signs 25 0x312021a732a5a172a1525132a271327021507230213032a570a5a18351837083a0738753a052a2713270815085a3a7537053) = box11439_11_gram41_run0 :=
  box11439_11_gram41_run0_eq

def box11439_11_gram41 : Tree 12 := .close 25 0x312021a732a5a172a1525132a271327021507230213032a570a5a18351837083a0738753a052a2713270815085a3a7537053
private theorem box11439_11_gram41_checked : box11439_11_gram41.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram41_run (by decide +kernel)

def box11439_11_gram39 : Tree 12 := .split 8 0x21303270a1837083815087a385a3a753 3 5 (-93393977152715) box11439_11_gram40 box11439_11_gram41
private theorem box11439_11_gram39_checked : box11439_11_gram39.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram39_run box11439_11_gram39_left_eq box11439_11_gram39_right_eq box11439_11_gram40_checked box11439_11_gram41_checked

def box11439_11_gram33 : Tree 12 := .split 2 0x70535130 3 10 (-139699185165479) box11439_11_gram34 box11439_11_gram39
private theorem box11439_11_gram33_checked : box11439_11_gram33.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram33_run box11439_11_gram33_left_eq box11439_11_gram33_right_eq box11439_11_gram34_checked box11439_11_gram39_checked

def box11439_11_gram31 : Tree 12 := .split 7 0x213032707083875385a3a7534253 0 5 (69560036748830) box11439_11_gram32 box11439_11_gram33
private theorem box11439_11_gram31_checked : box11439_11_gram31.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram31_run box11439_11_gram31_left_eq box11439_11_gram31_right_eq box11439_11_gram32_checked box11439_11_gram33_checked

private theorem box11439_11_gram42_run : box11439_11_gram30_right.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram30_right :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram30_right

private def box11439_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram30_right 0 0 0 5 (69560036748830) false).map Grid.toRows)
private def box11439_11_gram42_left : Option (Grid 12) := box11439_11_gram42_leftRows.map Grid.ofRows
private theorem box11439_11_gram42_left_eq : splitChild? row11439Orientation.signs box11439_11_gram30_right 0 0 0 5 (69560036748830) false = box11439_11_gram42_left := by decide +kernel

private def box11439_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram30_right 0 0 0 5 (69560036748830) true).map Grid.toRows)
private def box11439_11_gram42_right : Option (Grid 12) := box11439_11_gram42_rightRows.map Grid.ofRows
private theorem box11439_11_gram42_right_eq : splitChild? row11439Orientation.signs box11439_11_gram30_right 0 0 0 5 (69560036748830) true = box11439_11_gram42_right := by decide +kernel

private def box11439_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram42_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_11_gram43_run0 : Option (Grid 12) := box11439_11_gram43_run0Rows.map Grid.ofRows
private theorem box11439_11_gram43_run0_eq : (box11439_11_gram42_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_11_gram43_run0 := by decide +kernel

private theorem box11439_11_gram43_run : box11439_11_gram42_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_11_gram43_run0 :=
  box11439_11_gram43_run0_eq

def box11439_11_gram43 : Tree 12 := .close 3 0x312021505130
private theorem box11439_11_gram43_checked : box11439_11_gram43.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram43_run (by decide +kernel)

private theorem box11439_11_gram44_run : box11439_11_gram42_right.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram42_right :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram42_right

private def box11439_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram42_right 0 0 3 10 (-139699185165479) false).map Grid.toRows)
private def box11439_11_gram44_left : Option (Grid 12) := box11439_11_gram44_leftRows.map Grid.ofRows
private theorem box11439_11_gram44_left_eq : splitChild? row11439Orientation.signs box11439_11_gram42_right 0 0 3 10 (-139699185165479) false = box11439_11_gram44_left := by decide +kernel

private def box11439_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram42_right 0 0 3 10 (-139699185165479) true).map Grid.toRows)
private def box11439_11_gram44_right : Option (Grid 12) := box11439_11_gram44_rightRows.map Grid.ofRows
private theorem box11439_11_gram44_right_eq : splitChild? row11439Orientation.signs box11439_11_gram42_right 0 0 3 10 (-139699185165479) true = box11439_11_gram44_right := by decide +kernel

private def box11439_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram44_left.bind (run row11439Orientation.signs 2 0x708387a3))).map Grid.toRows)
private def box11439_11_gram45_run0 : Option (Grid 12) := box11439_11_gram45_run0Rows.map Grid.ofRows
private theorem box11439_11_gram45_run0_eq : (box11439_11_gram44_left.bind (run row11439Orientation.signs 2 0x708387a3)) = box11439_11_gram45_run0 := by decide +kernel

private theorem box11439_11_gram45_run : box11439_11_gram44_left.bind (run row11439Orientation.signs 2 0x708387a3) = box11439_11_gram45_run0 :=
  box11439_11_gram45_run0_eq

private def box11439_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram45_run0 0 0 3 5 (-48128639320971) false).map Grid.toRows)
private def box11439_11_gram45_left : Option (Grid 12) := box11439_11_gram45_leftRows.map Grid.ofRows
private theorem box11439_11_gram45_left_eq : splitChild? row11439Orientation.signs box11439_11_gram45_run0 0 0 3 5 (-48128639320971) false = box11439_11_gram45_left := by decide +kernel

private def box11439_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram45_run0 0 0 3 5 (-48128639320971) true).map Grid.toRows)
private def box11439_11_gram45_right : Option (Grid 12) := box11439_11_gram45_rightRows.map Grid.ofRows
private theorem box11439_11_gram45_right_eq : splitChild? row11439Orientation.signs box11439_11_gram45_run0 0 0 3 5 (-48128639320971) true = box11439_11_gram45_right := by decide +kernel

private def box11439_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram45_left.bind (run row11439Orientation.signs 32 0x63a56452653240a1213042103210a1522130321063a55183a2538172213065a23210a183a2538172a0522150213032105183a253817240a1215021303210a1835183817221508230213032105183817221508230213032105183a0738170215021305183708380738753a05232708170a27676a582a585a3a753875342537053))).map Grid.toRows)
private def box11439_11_gram46_run0 : Option (Grid 12) := box11439_11_gram46_run0Rows.map Grid.ofRows
private theorem box11439_11_gram46_run0_eq : (box11439_11_gram45_left.bind (run row11439Orientation.signs 32 0x63a56452653240a1213042103210a1522130321063a55183a2538172213065a23210a183a2538172a0522150213032105183a253817240a1215021303210a1835183817221508230213032105183817221508230213032105183a0738170215021305183708380738753a05232708170a27676a582a585a3a753875342537053)) = box11439_11_gram46_run0 := by decide +kernel

private def box11439_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram46_run0.bind (run row11439Orientation.signs 32 0x63a56452653240a1213042103210a1522130321063a55183a2538172213065a23210a183a2538172a0522150213032105183a253817240a1215021303210a183))).map Grid.toRows)
private def box11439_11_gram46_run32 : Option (Grid 12) := box11439_11_gram46_run32Rows.map Grid.ofRows
private theorem box11439_11_gram46_run32_eq : (box11439_11_gram46_run0.bind (run row11439Orientation.signs 32 0x63a56452653240a1213042103210a1522130321063a55183a2538172213065a23210a183a2538172a0522150213032105183a253817240a1215021303210a183)) = box11439_11_gram46_run32 := by decide +kernel

private theorem box11439_11_gram46_run : box11439_11_gram45_left.bind (run row11439Orientation.signs 64 0x63a56452653240a1213042103210a1522130321063a55183a2538172213065a23210a183a2538172a0522150213032105183a253817240a1215021303210a1835183817221508230213032105183817221508230213032105183a0738170215021305183708380738753a05232708170a27676a582a585a3a753875342537053) = box11439_11_gram46_run32 :=
  run_from_eq row11439Orientation.signs 32 32 0x63a56452653240a1213042103210a1522130321063a55183a2538172213065a23210a183a2538172a0522150213032105183a253817240a1215021303210a1835183817221508230213032105183817221508230213032105183a0738170215021305183708380738753a05232708170a27676a582a585a3a753875342537053 box11439_11_gram46_run0_eq (box11439_11_gram46_run32_eq)

private def box11439_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram46_run32 0 0 0 5 (91592069920696) false).map Grid.toRows)
private def box11439_11_gram46_left : Option (Grid 12) := box11439_11_gram46_leftRows.map Grid.ofRows
private theorem box11439_11_gram46_left_eq : splitChild? row11439Orientation.signs box11439_11_gram46_run32 0 0 0 5 (91592069920696) false = box11439_11_gram46_left := by decide +kernel

private def box11439_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram46_run32 0 0 0 5 (91592069920696) true).map Grid.toRows)
private def box11439_11_gram46_right : Option (Grid 12) := box11439_11_gram46_rightRows.map Grid.ofRows
private theorem box11439_11_gram46_right_eq : splitChild? row11439Orientation.signs box11439_11_gram46_run32 0 0 0 5 (91592069920696) true = box11439_11_gram46_right := by decide +kernel

private def box11439_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram46_left.bind (run row11439Orientation.signs 16 0x52a1a251a1502150213051203210518385a0213053203210a053a05221505130))).map Grid.toRows)
private def box11439_11_gram47_run0 : Option (Grid 12) := box11439_11_gram47_run0Rows.map Grid.ofRows
private theorem box11439_11_gram47_run0_eq : (box11439_11_gram46_left.bind (run row11439Orientation.signs 16 0x52a1a251a1502150213051203210518385a0213053203210a053a05221505130)) = box11439_11_gram47_run0 := by decide +kernel

private theorem box11439_11_gram47_run : box11439_11_gram46_left.bind (run row11439Orientation.signs 16 0x52a1a251a1502150213051203210518385a0213053203210a053a05221505130) = box11439_11_gram47_run0 :=
  box11439_11_gram47_run0_eq

def box11439_11_gram47 : Tree 12 := .close 16 0x52a1a251a1502150213051203210518385a0213053203210a053a05221505130
private theorem box11439_11_gram47_checked : box11439_11_gram47.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram47_run (by decide +kernel)

private def box11439_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram46_right.bind (run row11439Orientation.signs 32 0x1082813232818231802121808250813021308520321082a62183805286a082502130321082a6605286a065a02130321060a8865380536052653285a065a021502130321063a860a863a48653805365326432603285a051a042502130321063a4a05380534053a043a0526432432142503250215021303210))).map Grid.toRows)
private def box11439_11_gram48_run0 : Option (Grid 12) := box11439_11_gram48_run0Rows.map Grid.ofRows
private theorem box11439_11_gram48_run0_eq : (box11439_11_gram46_right.bind (run row11439Orientation.signs 32 0x1082813232818231802121808250813021308520321082a62183805286a082502130321082a6605286a065a02130321060a8865380536052653285a065a021502130321063a860a863a48653805365326432603285a051a042502130321063a4a05380534053a043a0526432432142503250215021303210)) = box11439_11_gram48_run0 := by decide +kernel

private def box11439_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram48_run0.bind (run row11439Orientation.signs 28 0x1082813232818231802121808250813021308520321082a62183805286a082502130321082a6605286a065a02130321060a8865380536052))).map Grid.toRows)
private def box11439_11_gram48_run32 : Option (Grid 12) := box11439_11_gram48_run32Rows.map Grid.ofRows
private theorem box11439_11_gram48_run32_eq : (box11439_11_gram48_run0.bind (run row11439Orientation.signs 28 0x1082813232818231802121808250813021308520321082a62183805286a082502130321082a6605286a065a02130321060a8865380536052)) = box11439_11_gram48_run32 := by decide +kernel

private theorem box11439_11_gram48_run : box11439_11_gram46_right.bind (run row11439Orientation.signs 60 0x1082813232818231802121808250813021308520321082a62183805286a082502130321082a6605286a065a02130321060a8865380536052653285a065a021502130321063a860a863a48653805365326432603285a051a042502130321063a4a05380534053a043a0526432432142503250215021303210) = box11439_11_gram48_run32 :=
  run_from_eq row11439Orientation.signs 32 28 0x1082813232818231802121808250813021308520321082a62183805286a082502130321082a6605286a065a02130321060a8865380536052653285a065a021502130321063a860a863a48653805365326432603285a051a042502130321063a4a05380534053a043a0526432432142503250215021303210 box11439_11_gram48_run0_eq (box11439_11_gram48_run32_eq)

def box11439_11_gram48 : Tree 12 := .close 60 0x1082813232818231802121808250813021308520321082a62183805286a082502130321082a6605286a065a02130321060a8865380536052653285a065a021502130321063a860a863a48653805365326432603285a051a042502130321063a4a05380534053a043a0526432432142503250215021303210
private theorem box11439_11_gram48_checked : box11439_11_gram48.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram48_run (by decide +kernel)

def box11439_11_gram46 : Tree 12 := .split 64 0x63a56452653240a1213042103210a1522130321063a55183a2538172213065a23210a183a2538172a0522150213032105183a253817240a1215021303210a1835183817221508230213032105183817221508230213032105183a0738170215021305183708380738753a05232708170a27676a582a585a3a753875342537053 0 5 (91592069920696) box11439_11_gram47 box11439_11_gram48
private theorem box11439_11_gram46_checked : box11439_11_gram46.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram46_run box11439_11_gram46_left_eq box11439_11_gram46_right_eq box11439_11_gram47_checked box11439_11_gram48_checked

private def box11439_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram45_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_11_gram49_run0 : Option (Grid 12) := box11439_11_gram49_run0Rows.map Grid.ofRows
private theorem box11439_11_gram49_run0_eq : (box11439_11_gram45_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_11_gram49_run0 := by decide +kernel

private theorem box11439_11_gram49_run : box11439_11_gram45_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_11_gram49_run0 :=
  box11439_11_gram49_run0_eq

def box11439_11_gram49 : Tree 12 := .close 2 0xa076a753
private theorem box11439_11_gram49_checked : box11439_11_gram49.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram49_run (by decide +kernel)

def box11439_11_gram45 : Tree 12 := .split 2 0x708387a3 3 5 (-48128639320971) box11439_11_gram46 box11439_11_gram49
private theorem box11439_11_gram45_checked : box11439_11_gram45.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram45_run box11439_11_gram45_left_eq box11439_11_gram45_right_eq box11439_11_gram46_checked box11439_11_gram49_checked

private theorem box11439_11_gram50_run : box11439_11_gram44_right.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram44_right :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram44_right

private def box11439_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram44_right 0 0 3 5 (-48128639320971) false).map Grid.toRows)
private def box11439_11_gram50_left : Option (Grid 12) := box11439_11_gram50_leftRows.map Grid.ofRows
private theorem box11439_11_gram50_left_eq : splitChild? row11439Orientation.signs box11439_11_gram44_right 0 0 3 5 (-48128639320971) false = box11439_11_gram50_left := by decide +kernel

private def box11439_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram44_right 0 0 3 5 (-48128639320971) true).map Grid.toRows)
private def box11439_11_gram50_right : Option (Grid 12) := box11439_11_gram50_rightRows.map Grid.ofRows
private theorem box11439_11_gram50_right_eq : splitChild? row11439Orientation.signs box11439_11_gram44_right 0 0 3 5 (-48128639320971) true = box11439_11_gram50_right := by decide +kernel

private def box11439_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram50_left.bind (run row11439Orientation.signs 32 0xa04140212150a1302130321032a55183a073a25342538172a052a2712130321032a5a2712150a1835183817282302130321021505183817282302130321021502130a2765183327081707083875376a582a585a3a7537053))).map Grid.toRows)
private def box11439_11_gram51_run0 : Option (Grid 12) := box11439_11_gram51_run0Rows.map Grid.ofRows
private theorem box11439_11_gram51_run0_eq : (box11439_11_gram50_left.bind (run row11439Orientation.signs 32 0xa04140212150a1302130321032a55183a073a25342538172a052a2712130321032a5a2712150a1835183817282302130321021505183817282302130321021502130a2765183327081707083875376a582a585a3a7537053)) = box11439_11_gram51_run0 := by decide +kernel

private def box11439_11_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram51_run0.bind (run row11439Orientation.signs 12 0xa04140212150a1302130321032a55183a073a25342538172))).map Grid.toRows)
private def box11439_11_gram51_run32 : Option (Grid 12) := box11439_11_gram51_run32Rows.map Grid.ofRows
private theorem box11439_11_gram51_run32_eq : (box11439_11_gram51_run0.bind (run row11439Orientation.signs 12 0xa04140212150a1302130321032a55183a073a25342538172)) = box11439_11_gram51_run32 := by decide +kernel

private theorem box11439_11_gram51_run : box11439_11_gram50_left.bind (run row11439Orientation.signs 44 0xa04140212150a1302130321032a55183a073a25342538172a052a2712130321032a5a2712150a1835183817282302130321021505183817282302130321021502130a2765183327081707083875376a582a585a3a7537053) = box11439_11_gram51_run32 :=
  run_from_eq row11439Orientation.signs 32 12 0xa04140212150a1302130321032a55183a073a25342538172a052a2712130321032a5a2712150a1835183817282302130321021505183817282302130321021502130a2765183327081707083875376a582a585a3a7537053 box11439_11_gram51_run0_eq (box11439_11_gram51_run32_eq)

def box11439_11_gram51 : Tree 12 := .close 44 0xa04140212150a1302130321032a55183a073a25342538172a052a2712130321032a5a2712150a1835183817282302130321021505183817282302130321021502130a2765183327081707083875376a582a585a3a7537053
private theorem box11439_11_gram51_checked : box11439_11_gram51.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram50_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram51_run (by decide +kernel)

private def box11439_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram50_right.bind (run row11439Orientation.signs 6 0x312032a5a276a75321505130))).map Grid.toRows)
private def box11439_11_gram52_run0 : Option (Grid 12) := box11439_11_gram52_run0Rows.map Grid.ofRows
private theorem box11439_11_gram52_run0_eq : (box11439_11_gram50_right.bind (run row11439Orientation.signs 6 0x312032a5a276a75321505130)) = box11439_11_gram52_run0 := by decide +kernel

private theorem box11439_11_gram52_run : box11439_11_gram50_right.bind (run row11439Orientation.signs 6 0x312032a5a276a75321505130) = box11439_11_gram52_run0 :=
  box11439_11_gram52_run0_eq

def box11439_11_gram52 : Tree 12 := .close 6 0x312032a5a276a75321505130
private theorem box11439_11_gram52_checked : box11439_11_gram52.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram52_run (by decide +kernel)

def box11439_11_gram50 : Tree 12 := .split 0 0x0 3 5 (-48128639320971) box11439_11_gram51 box11439_11_gram52
private theorem box11439_11_gram50_checked : box11439_11_gram50.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram50_run box11439_11_gram50_left_eq box11439_11_gram50_right_eq box11439_11_gram51_checked box11439_11_gram52_checked

def box11439_11_gram44 : Tree 12 := .split 0 0x0 3 10 (-139699185165479) box11439_11_gram45 box11439_11_gram50
private theorem box11439_11_gram44_checked : box11439_11_gram44.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram44_run box11439_11_gram44_left_eq box11439_11_gram44_right_eq box11439_11_gram45_checked box11439_11_gram50_checked

def box11439_11_gram42 : Tree 12 := .split 0 0x0 0 5 (69560036748830) box11439_11_gram43 box11439_11_gram44
private theorem box11439_11_gram42_checked : box11439_11_gram42.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram42_run box11439_11_gram42_left_eq box11439_11_gram42_right_eq box11439_11_gram43_checked box11439_11_gram44_checked

def box11439_11_gram30 : Tree 12 := .split 0 0x0 3 5 (-70761308236843) box11439_11_gram31 box11439_11_gram42
theorem box11439_11_gram30_checked : box11439_11_gram30.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram30_run box11439_11_gram30_left_eq box11439_11_gram30_right_eq box11439_11_gram31_checked box11439_11_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
