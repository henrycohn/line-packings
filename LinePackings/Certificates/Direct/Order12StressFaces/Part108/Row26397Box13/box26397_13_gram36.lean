module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box13.Bounds

/-! # Gram checks for row 26397 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26397_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram26_right.bind (run row26397Orientation.signs 2 0x92747042))).map Grid.toRows)
private def box26397_13_gram36_run0 : Option (Grid 12) := box26397_13_gram36_run0Rows.map Grid.ofRows
private theorem box26397_13_gram36_run0_eq : (box26397_13_gram26_right.bind (run row26397Orientation.signs 2 0x92747042)) = box26397_13_gram36_run0 := by decide +kernel

private theorem box26397_13_gram36_run : box26397_13_gram26_right.bind (run row26397Orientation.signs 2 0x92747042) = box26397_13_gram36_run0 :=
  box26397_13_gram36_run0_eq

private def box26397_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram36_run0 0 0 2 4 (-121468412159136) false).map Grid.toRows)
private def box26397_13_gram36_left : Option (Grid 12) := box26397_13_gram36_leftRows.map Grid.ofRows
private theorem box26397_13_gram36_left_eq : splitChild? row26397Orientation.signs box26397_13_gram36_run0 0 0 2 4 (-121468412159136) false = box26397_13_gram36_left := by decide +kernel

private def box26397_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram36_run0 0 0 2 4 (-121468412159136) true).map Grid.toRows)
private def box26397_13_gram36_right : Option (Grid 12) := box26397_13_gram36_rightRows.map Grid.ofRows
private theorem box26397_13_gram36_right_eq : splitChild? row26397Orientation.signs box26397_13_gram36_run0 0 0 2 4 (-121468412159136) true = box26397_13_gram36_right := by decide +kernel

private def box26397_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram36_left.bind (run row26397Orientation.signs 21 0xb964b476b471b1657194a4329140a293913290416340a297639496749274764290426042913232402140))).map Grid.toRows)
private def box26397_13_gram37_run0 : Option (Grid 12) := box26397_13_gram37_run0Rows.map Grid.ofRows
private theorem box26397_13_gram37_run0_eq : (box26397_13_gram36_left.bind (run row26397Orientation.signs 21 0xb964b476b471b1657194a4329140a293913290416340a297639496749274764290426042913232402140)) = box26397_13_gram37_run0 := by decide +kernel

private theorem box26397_13_gram37_run : box26397_13_gram36_left.bind (run row26397Orientation.signs 21 0xb964b476b471b1657194a4329140a293913290416340a297639496749274764290426042913232402140) = box26397_13_gram37_run0 :=
  box26397_13_gram37_run0_eq

private def box26397_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram37_run0 0 0 4 7 (-84331571393968) false).map Grid.toRows)
private def box26397_13_gram37_left : Option (Grid 12) := box26397_13_gram37_leftRows.map Grid.ofRows
private theorem box26397_13_gram37_left_eq : splitChild? row26397Orientation.signs box26397_13_gram37_run0 0 0 4 7 (-84331571393968) false = box26397_13_gram37_left := by decide +kernel

private def box26397_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram37_run0 0 0 4 7 (-84331571393968) true).map Grid.toRows)
private def box26397_13_gram37_right : Option (Grid 12) := box26397_13_gram37_rightRows.map Grid.ofRows
private theorem box26397_13_gram37_right_eq : splitChild? row26397Orientation.signs box26397_13_gram37_run0 0 0 4 7 (-84331571393968) true = box26397_13_gram37_right := by decide +kernel

private def box26397_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram37_left.bind (run row26397Orientation.signs 32 0x604161b7b1a5a132a2b1b261ba97a297a1b5b1a5a132a761a261a6b8ba97a1b5a7848671a4b8b9a8ba97b176617471329841b9a898b7b974987491747364a693a293ba73b3427132634084b7a697b387b476639471946094a7849674b274927473647642))).map Grid.toRows)
private def box26397_13_gram38_run0 : Option (Grid 12) := box26397_13_gram38_run0Rows.map Grid.ofRows
private theorem box26397_13_gram38_run0_eq : (box26397_13_gram37_left.bind (run row26397Orientation.signs 32 0x604161b7b1a5a132a2b1b261ba97a297a1b5b1a5a132a761a261a6b8ba97a1b5a7848671a4b8b9a8ba97b176617471329841b9a898b7b974987491747364a693a293ba73b3427132634084b7a697b387b476639471946094a7849674b274927473647642)) = box26397_13_gram38_run0 := by decide +kernel

private def box26397_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram38_run0.bind (run row26397Orientation.signs 18 0x604161b7b1a5a132a2b1b261ba97a297a1b5b1a5a132a761a261a6b8ba97a1b5a7848671))).map Grid.toRows)
private def box26397_13_gram38_run32 : Option (Grid 12) := box26397_13_gram38_run32Rows.map Grid.ofRows
private theorem box26397_13_gram38_run32_eq : (box26397_13_gram38_run0.bind (run row26397Orientation.signs 18 0x604161b7b1a5a132a2b1b261ba97a297a1b5b1a5a132a761a261a6b8ba97a1b5a7848671)) = box26397_13_gram38_run32 := by decide +kernel

private theorem box26397_13_gram38_run : box26397_13_gram37_left.bind (run row26397Orientation.signs 50 0x604161b7b1a5a132a2b1b261ba97a297a1b5b1a5a132a761a261a6b8ba97a1b5a7848671a4b8b9a8ba97b176617471329841b9a898b7b974987491747364a693a293ba73b3427132634084b7a697b387b476639471946094a7849674b274927473647642) = box26397_13_gram38_run32 :=
  run_from_eq row26397Orientation.signs 32 18 0x604161b7b1a5a132a2b1b261ba97a297a1b5b1a5a132a761a261a6b8ba97a1b5a7848671a4b8b9a8ba97b176617471329841b9a898b7b974987491747364a693a293ba73b3427132634084b7a697b387b476639471946094a7849674b274927473647642 box26397_13_gram38_run0_eq (box26397_13_gram38_run32_eq)

def box26397_13_gram38 : Tree 12 := .close 50 0x604161b7b1a5a132a2b1b261ba97a297a1b5b1a5a132a761a261a6b8ba97a1b5a7848671a4b8b9a8ba97b176617471329841b9a898b7b974987491747364a693a293ba73b3427132634084b7a697b387b476639471946094a7849674b274927473647642
private theorem box26397_13_gram38_checked : box26397_13_gram38.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram38_run (by decide +kernel)

private def box26397_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram37_right.bind (run row26397Orientation.signs 26 0xba97a132b9a8a297ba74a793b0437132a49098b7b974b0747364a293a04298419140b387b4766394967492749074736476427042))).map Grid.toRows)
private def box26397_13_gram39_run0 : Option (Grid 12) := box26397_13_gram39_run0Rows.map Grid.ofRows
private theorem box26397_13_gram39_run0_eq : (box26397_13_gram37_right.bind (run row26397Orientation.signs 26 0xba97a132b9a8a297ba74a793b0437132a49098b7b974b0747364a293a04298419140b387b4766394967492749074736476427042)) = box26397_13_gram39_run0 := by decide +kernel

private theorem box26397_13_gram39_run : box26397_13_gram37_right.bind (run row26397Orientation.signs 26 0xba97a132b9a8a297ba74a793b0437132a49098b7b974b0747364a293a04298419140b387b4766394967492749074736476427042) = box26397_13_gram39_run0 :=
  box26397_13_gram39_run0_eq

private def box26397_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram39_run0 0 0 2 4 (-129403203004964) false).map Grid.toRows)
private def box26397_13_gram39_left : Option (Grid 12) := box26397_13_gram39_leftRows.map Grid.ofRows
private theorem box26397_13_gram39_left_eq : splitChild? row26397Orientation.signs box26397_13_gram39_run0 0 0 2 4 (-129403203004964) false = box26397_13_gram39_left := by decide +kernel

private def box26397_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram39_run0 0 0 2 4 (-129403203004964) true).map Grid.toRows)
private def box26397_13_gram39_right : Option (Grid 12) := box26397_13_gram39_rightRows.map Grid.ofRows
private theorem box26397_13_gram39_right_eq : splitChild? row26397Orientation.signs box26397_13_gram39_run0 0 0 2 4 (-129403203004964) true = box26397_13_gram39_right := by decide +kernel

private def box26397_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram39_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_13_gram40_run0 : Option (Grid 12) := box26397_13_gram40_run0Rows.map Grid.ofRows
private theorem box26397_13_gram40_run0_eq : (box26397_13_gram39_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_13_gram40_run0 := by decide +kernel

private theorem box26397_13_gram40_run : box26397_13_gram39_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_13_gram40_run0 :=
  box26397_13_gram40_run0_eq

def box26397_13_gram40 : Tree 12 := .close 1 0x4120
private theorem box26397_13_gram40_checked : box26397_13_gram40.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram40_run (by decide +kernel)

private def box26397_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram39_right.bind (run row26397Orientation.signs 32 0xa231a297a1b5ba93a2b1a761b261b951b341a321b3409140a297b176b076a6b5a1b5b1a570b4b9746174a7b3ba936593b3429042a132713265b1b951b041a297b387b476b176b1a59674b27492746174736476426042))).map Grid.toRows)
private def box26397_13_gram41_run0 : Option (Grid 12) := box26397_13_gram41_run0Rows.map Grid.ofRows
private theorem box26397_13_gram41_run0_eq : (box26397_13_gram39_right.bind (run row26397Orientation.signs 32 0xa231a297a1b5ba93a2b1a761b261b951b341a321b3409140a297b176b076a6b5a1b5b1a570b4b9746174a7b3ba936593b3429042a132713265b1b951b041a297b387b476b176b1a59674b27492746174736476426042)) = box26397_13_gram41_run0 := by decide +kernel

private def box26397_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram41_run0.bind (run row26397Orientation.signs 11 0xa231a297a1b5ba93a2b1a761b261b951b341a321b340))).map Grid.toRows)
private def box26397_13_gram41_run32 : Option (Grid 12) := box26397_13_gram41_run32Rows.map Grid.ofRows
private theorem box26397_13_gram41_run32_eq : (box26397_13_gram41_run0.bind (run row26397Orientation.signs 11 0xa231a297a1b5ba93a2b1a761b261b951b341a321b340)) = box26397_13_gram41_run32 := by decide +kernel

private theorem box26397_13_gram41_run : box26397_13_gram39_right.bind (run row26397Orientation.signs 43 0xa231a297a1b5ba93a2b1a761b261b951b341a321b3409140a297b176b076a6b5a1b5b1a570b4b9746174a7b3ba936593b3429042a132713265b1b951b041a297b387b476b176b1a59674b27492746174736476426042) = box26397_13_gram41_run32 :=
  run_from_eq row26397Orientation.signs 32 11 0xa231a297a1b5ba93a2b1a761b261b951b341a321b3409140a297b176b076a6b5a1b5b1a570b4b9746174a7b3ba936593b3429042a132713265b1b951b041a297b387b476b176b1a59674b27492746174736476426042 box26397_13_gram41_run0_eq (box26397_13_gram41_run32_eq)

def box26397_13_gram41 : Tree 12 := .close 43 0xa231a297a1b5ba93a2b1a761b261b951b341a321b3409140a297b176b076a6b5a1b5b1a570b4b9746174a7b3ba936593b3429042a132713265b1b951b041a297b387b476b176b1a59674b27492746174736476426042
private theorem box26397_13_gram41_checked : box26397_13_gram41.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram41_run (by decide +kernel)

def box26397_13_gram39 : Tree 12 := .split 26 0xba97a132b9a8a297ba74a793b0437132a49098b7b974b0747364a293a04298419140b387b4766394967492749074736476427042 2 4 (-129403203004964) box26397_13_gram40 box26397_13_gram41
private theorem box26397_13_gram39_checked : box26397_13_gram39.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram39_run box26397_13_gram39_left_eq box26397_13_gram39_right_eq box26397_13_gram40_checked box26397_13_gram41_checked

def box26397_13_gram37 : Tree 12 := .split 21 0xb964b476b471b1657194a4329140a293913290416340a297639496749274764290426042913232402140 4 7 (-84331571393968) box26397_13_gram38 box26397_13_gram39
private theorem box26397_13_gram37_checked : box26397_13_gram37.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram37_run box26397_13_gram37_left_eq box26397_13_gram37_right_eq box26397_13_gram38_checked box26397_13_gram39_checked

private def box26397_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram36_right.bind (run row26397Orientation.signs 2 0x91329274))).map Grid.toRows)
private def box26397_13_gram42_run0 : Option (Grid 12) := box26397_13_gram42_run0Rows.map Grid.ofRows
private theorem box26397_13_gram42_run0_eq : (box26397_13_gram36_right.bind (run row26397Orientation.signs 2 0x91329274)) = box26397_13_gram42_run0 := by decide +kernel

private theorem box26397_13_gram42_run : box26397_13_gram36_right.bind (run row26397Orientation.signs 2 0x91329274) = box26397_13_gram42_run0 :=
  box26397_13_gram42_run0_eq

private def box26397_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram42_run0 0 0 4 7 (-84331571393968) false).map Grid.toRows)
private def box26397_13_gram42_left : Option (Grid 12) := box26397_13_gram42_leftRows.map Grid.ofRows
private theorem box26397_13_gram42_left_eq : splitChild? row26397Orientation.signs box26397_13_gram42_run0 0 0 4 7 (-84331571393968) false = box26397_13_gram42_left := by decide +kernel

private def box26397_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram42_run0 0 0 4 7 (-84331571393968) true).map Grid.toRows)
private def box26397_13_gram42_right : Option (Grid 12) := box26397_13_gram42_rightRows.map Grid.ofRows
private theorem box26397_13_gram42_right_eq : splitChild? row26397Orientation.signs box26397_13_gram42_run0 0 0 4 7 (-84331571393968) true = box26397_13_gram42_right := by decide +kernel

private def box26397_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram42_left.bind (run row26397Orientation.signs 14 0xb964b476709490429132b471a297b1657194a7849674927471647642))).map Grid.toRows)
private def box26397_13_gram43_run0 : Option (Grid 12) := box26397_13_gram43_run0Rows.map Grid.ofRows
private theorem box26397_13_gram43_run0_eq : (box26397_13_gram42_left.bind (run row26397Orientation.signs 14 0xb964b476709490429132b471a297b1657194a7849674927471647642)) = box26397_13_gram43_run0 := by decide +kernel

private theorem box26397_13_gram43_run : box26397_13_gram42_left.bind (run row26397Orientation.signs 14 0xb964b476709490429132b471a297b1657194a7849674927471647642) = box26397_13_gram43_run0 :=
  box26397_13_gram43_run0_eq

private def box26397_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram43_run0 0 0 2 4 (-113533621313308) false).map Grid.toRows)
private def box26397_13_gram43_left : Option (Grid 12) := box26397_13_gram43_leftRows.map Grid.ofRows
private theorem box26397_13_gram43_left_eq : splitChild? row26397Orientation.signs box26397_13_gram43_run0 0 0 2 4 (-113533621313308) false = box26397_13_gram43_left := by decide +kernel

private def box26397_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram43_run0 0 0 2 4 (-113533621313308) true).map Grid.toRows)
private def box26397_13_gram43_right : Option (Grid 12) := box26397_13_gram43_rightRows.map Grid.ofRows
private theorem box26397_13_gram43_right_eq : splitChild? row26397Orientation.signs box26397_13_gram43_run0 0 0 2 4 (-113533621313308) true = box26397_13_gram43_right := by decide +kernel

private def box26397_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram43_left.bind (run row26397Orientation.signs 32 0xa2b1ba61b261ba51a697a297b176a1b5b1a5a132a761a261a6906140a6b8ba97b176a1b5a7b4a794a294b174326460428671a4906340714061407130ba97a784a0436072a0427042a4b8b9a898b7ba97b9a57094ba74b9747364a29390429841a4909140321084b7b47663942194b27492747642a0429042a432913232402140))).map Grid.toRows)
private def box26397_13_gram44_run0 : Option (Grid 12) := box26397_13_gram44_run0Rows.map Grid.ofRows
private theorem box26397_13_gram44_run0_eq : (box26397_13_gram43_left.bind (run row26397Orientation.signs 32 0xa2b1ba61b261ba51a697a297b176a1b5b1a5a132a761a261a6906140a6b8ba97b176a1b5a7b4a794a294b174326460428671a4906340714061407130ba97a784a0436072a0427042a4b8b9a898b7ba97b9a57094ba74b9747364a29390429841a4909140321084b7b47663942194b27492747642a0429042a432913232402140)) = box26397_13_gram44_run0 := by decide +kernel

private def box26397_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram44_run0.bind (run row26397Orientation.signs 32 0xa2b1ba61b261ba51a697a297b176a1b5b1a5a132a761a261a6906140a6b8ba97b176a1b5a7b4a794a294b174326460428671a4906340714061407130ba97a784))).map Grid.toRows)
private def box26397_13_gram44_run32 : Option (Grid 12) := box26397_13_gram44_run32Rows.map Grid.ofRows
private theorem box26397_13_gram44_run32_eq : (box26397_13_gram44_run0.bind (run row26397Orientation.signs 32 0xa2b1ba61b261ba51a697a297b176a1b5b1a5a132a761a261a6906140a6b8ba97b176a1b5a7b4a794a294b174326460428671a4906340714061407130ba97a784)) = box26397_13_gram44_run32 := by decide +kernel

private theorem box26397_13_gram44_run : box26397_13_gram43_left.bind (run row26397Orientation.signs 64 0xa2b1ba61b261ba51a697a297b176a1b5b1a5a132a761a261a6906140a6b8ba97b176a1b5a7b4a794a294b174326460428671a4906340714061407130ba97a784a0436072a0427042a4b8b9a898b7ba97b9a57094ba74b9747364a29390429841a4909140321084b7b47663942194b27492747642a0429042a432913232402140) = box26397_13_gram44_run32 :=
  run_from_eq row26397Orientation.signs 32 32 0xa2b1ba61b261ba51a697a297b176a1b5b1a5a132a761a261a6906140a6b8ba97b176a1b5a7b4a794a294b174326460428671a4906340714061407130ba97a784a0436072a0427042a4b8b9a898b7ba97b9a57094ba74b9747364a29390429841a4909140321084b7b47663942194b27492747642a0429042a432913232402140 box26397_13_gram44_run0_eq (box26397_13_gram44_run32_eq)

def box26397_13_gram44 : Tree 12 := .close 64 0xa2b1ba61b261ba51a697a297b176a1b5b1a5a132a761a261a6906140a6b8ba97b176a1b5a7b4a794a294b174326460428671a4906340714061407130ba97a784a0436072a0427042a4b8b9a898b7ba97b9a57094ba74b9747364a29390429841a4909140321084b7b47663942194b27492747642a0429042a432913232402140
private theorem box26397_13_gram44_checked : box26397_13_gram44.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram44_run (by decide +kernel)

private def box26397_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram43_right.bind (run row26397Orientation.signs 32 0xa1b5a194ba93b960a4b8b9a8ba97b387b176b9a5b084ba738043b34293427342604298329532843284718271324091407140614071203210b976b476b276b07621949674b27492749074607276427042))).map Grid.toRows)
private def box26397_13_gram45_run0 : Option (Grid 12) := box26397_13_gram45_run0Rows.map Grid.ofRows
private theorem box26397_13_gram45_run0_eq : (box26397_13_gram43_right.bind (run row26397Orientation.signs 32 0xa1b5a194ba93b960a4b8b9a8ba97b387b176b9a5b084ba738043b34293427342604298329532843284718271324091407140614071203210b976b476b276b07621949674b27492749074607276427042)) = box26397_13_gram45_run0 := by decide +kernel

private def box26397_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram45_run0.bind (run row26397Orientation.signs 8 0xa1b5a194ba93b960a4b8b9a8ba97b387))).map Grid.toRows)
private def box26397_13_gram45_run32 : Option (Grid 12) := box26397_13_gram45_run32Rows.map Grid.ofRows
private theorem box26397_13_gram45_run32_eq : (box26397_13_gram45_run0.bind (run row26397Orientation.signs 8 0xa1b5a194ba93b960a4b8b9a8ba97b387)) = box26397_13_gram45_run32 := by decide +kernel

private theorem box26397_13_gram45_run : box26397_13_gram43_right.bind (run row26397Orientation.signs 40 0xa1b5a194ba93b960a4b8b9a8ba97b387b176b9a5b084ba738043b34293427342604298329532843284718271324091407140614071203210b976b476b276b07621949674b27492749074607276427042) = box26397_13_gram45_run32 :=
  run_from_eq row26397Orientation.signs 32 8 0xa1b5a194ba93b960a4b8b9a8ba97b387b176b9a5b084ba738043b34293427342604298329532843284718271324091407140614071203210b976b476b276b07621949674b27492749074607276427042 box26397_13_gram45_run0_eq (box26397_13_gram45_run32_eq)

def box26397_13_gram45 : Tree 12 := .close 40 0xa1b5a194ba93b960a4b8b9a8ba97b387b176b9a5b084ba738043b34293427342604298329532843284718271324091407140614071203210b976b476b276b07621949674b27492749074607276427042
private theorem box26397_13_gram45_checked : box26397_13_gram45.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram45_run (by decide +kernel)

def box26397_13_gram43 : Tree 12 := .split 14 0xb964b476709490429132b471a297b1657194a7849674927471647642 2 4 (-113533621313308) box26397_13_gram44 box26397_13_gram45
private theorem box26397_13_gram43_checked : box26397_13_gram43.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram43_run box26397_13_gram43_left_eq box26397_13_gram43_right_eq box26397_13_gram44_checked box26397_13_gram45_checked

private def box26397_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram42_right.bind (run row26397Orientation.signs 16 0x70949072b942b47670949072b962b471b276b165639471949674927471647642))).map Grid.toRows)
private def box26397_13_gram46_run0 : Option (Grid 12) := box26397_13_gram46_run0Rows.map Grid.ofRows
private theorem box26397_13_gram46_run0_eq : (box26397_13_gram42_right.bind (run row26397Orientation.signs 16 0x70949072b942b47670949072b962b471b276b165639471949674927471647642)) = box26397_13_gram46_run0 := by decide +kernel

private theorem box26397_13_gram46_run : box26397_13_gram42_right.bind (run row26397Orientation.signs 16 0x70949072b942b47670949072b962b471b276b165639471949674927471647642) = box26397_13_gram46_run0 :=
  box26397_13_gram46_run0_eq

private def box26397_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram46_run0 0 0 2 4 (-113533621313308) false).map Grid.toRows)
private def box26397_13_gram46_left : Option (Grid 12) := box26397_13_gram46_leftRows.map Grid.ofRows
private theorem box26397_13_gram46_left_eq : splitChild? row26397Orientation.signs box26397_13_gram46_run0 0 0 2 4 (-113533621313308) false = box26397_13_gram46_left := by decide +kernel

private def box26397_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram46_run0 0 0 2 4 (-113533621313308) true).map Grid.toRows)
private def box26397_13_gram46_right : Option (Grid 12) := box26397_13_gram46_rightRows.map Grid.ofRows
private theorem box26397_13_gram46_right_eq : splitChild? row26397Orientation.signs box26397_13_gram46_run0 0 0 2 4 (-113533621313308) true = box26397_13_gram46_right := by decide +kernel

private def box26397_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram46_left.bind (run row26397Orientation.signs 24 0xa1b5b9a8ba97b9a8a793ba73b34298b7b387b9749874b274736490429041634084b7b476639496747642913232402140))).map Grid.toRows)
private def box26397_13_gram47_run0 : Option (Grid 12) := box26397_13_gram47_run0Rows.map Grid.ofRows
private theorem box26397_13_gram47_run0_eq : (box26397_13_gram46_left.bind (run row26397Orientation.signs 24 0xa1b5b9a8ba97b9a8a793ba73b34298b7b387b9749874b274736490429041634084b7b476639496747642913232402140)) = box26397_13_gram47_run0 := by decide +kernel

private theorem box26397_13_gram47_run : box26397_13_gram46_left.bind (run row26397Orientation.signs 24 0xa1b5b9a8ba97b9a8a793ba73b34298b7b387b9749874b274736490429041634084b7b476639496747642913232402140) = box26397_13_gram47_run0 :=
  box26397_13_gram47_run0_eq

private def box26397_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram47_run0 0 0 4 7 (-78666643464804) false).map Grid.toRows)
private def box26397_13_gram47_left : Option (Grid 12) := box26397_13_gram47_leftRows.map Grid.ofRows
private theorem box26397_13_gram47_left_eq : splitChild? row26397Orientation.signs box26397_13_gram47_run0 0 0 4 7 (-78666643464804) false = box26397_13_gram47_left := by decide +kernel

private def box26397_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram47_run0 0 0 4 7 (-78666643464804) true).map Grid.toRows)
private def box26397_13_gram47_right : Option (Grid 12) := box26397_13_gram47_rightRows.map Grid.ofRows
private theorem box26397_13_gram47_right_eq : splitChild? row26397Orientation.signs box26397_13_gram47_run0 0 0 4 7 (-78666643464804) true = box26397_13_gram47_right := by decide +kernel

private def box26397_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram47_left.bind (run row26397Orientation.signs 31 0xb096b0946042b951b0419140b176b1a5a1946174ba93b0436092b342904271329140a4b8b9a898b784b7b476b2762194b974987496749274907473647642))).map Grid.toRows)
private def box26397_13_gram48_run0 : Option (Grid 12) := box26397_13_gram48_run0Rows.map Grid.ofRows
private theorem box26397_13_gram48_run0_eq : (box26397_13_gram47_left.bind (run row26397Orientation.signs 31 0xb096b0946042b951b0419140b176b1a5a1946174ba93b0436092b342904271329140a4b8b9a898b784b7b476b2762194b974987496749274907473647642)) = box26397_13_gram48_run0 := by decide +kernel

private theorem box26397_13_gram48_run : box26397_13_gram47_left.bind (run row26397Orientation.signs 31 0xb096b0946042b951b0419140b176b1a5a1946174ba93b0436092b342904271329140a4b8b9a898b784b7b476b2762194b974987496749274907473647642) = box26397_13_gram48_run0 :=
  box26397_13_gram48_run0_eq

def box26397_13_gram48 : Tree 12 := .close 31 0xb096b0946042b951b0419140b176b1a5a1946174ba93b0436092b342904271329140a4b8b9a898b784b7b476b2762194b974987496749274907473647642
private theorem box26397_13_gram48_checked : box26397_13_gram48.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram48_run (by decide +kernel)

private def box26397_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram47_right.bind (run row26397Orientation.signs 32 0x90b550b195a1b951b051b041b940b14050b9a1b5b1a5b041b9a898b7ba97b176a1b5b1a5a1947194b97498746174b074a793b04371329140a4b8b9a898b784b7ba97b476b9749874907473647642))).map Grid.toRows)
private def box26397_13_gram49_run0 : Option (Grid 12) := box26397_13_gram49_run0Rows.map Grid.ofRows
private theorem box26397_13_gram49_run0_eq : (box26397_13_gram47_right.bind (run row26397Orientation.signs 32 0x90b550b195a1b951b051b041b940b14050b9a1b5b1a5b041b9a898b7ba97b176a1b5b1a5a1947194b97498746174b074a793b04371329140a4b8b9a898b784b7ba97b476b9749874907473647642)) = box26397_13_gram49_run0 := by decide +kernel

private def box26397_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram49_run0.bind (run row26397Orientation.signs 7 0x90b550b195a1b951b051b041b940))).map Grid.toRows)
private def box26397_13_gram49_run32 : Option (Grid 12) := box26397_13_gram49_run32Rows.map Grid.ofRows
private theorem box26397_13_gram49_run32_eq : (box26397_13_gram49_run0.bind (run row26397Orientation.signs 7 0x90b550b195a1b951b051b041b940)) = box26397_13_gram49_run32 := by decide +kernel

private theorem box26397_13_gram49_run : box26397_13_gram47_right.bind (run row26397Orientation.signs 39 0x90b550b195a1b951b051b041b940b14050b9a1b5b1a5b041b9a898b7ba97b176a1b5b1a5a1947194b97498746174b074a793b04371329140a4b8b9a898b784b7ba97b476b9749874907473647642) = box26397_13_gram49_run32 :=
  run_from_eq row26397Orientation.signs 32 7 0x90b550b195a1b951b051b041b940b14050b9a1b5b1a5b041b9a898b7ba97b176a1b5b1a5a1947194b97498746174b074a793b04371329140a4b8b9a898b784b7ba97b476b9749874907473647642 box26397_13_gram49_run0_eq (box26397_13_gram49_run32_eq)

def box26397_13_gram49 : Tree 12 := .close 39 0x90b550b195a1b951b051b041b940b14050b9a1b5b1a5b041b9a898b7ba97b176a1b5b1a5a1947194b97498746174b074a793b04371329140a4b8b9a898b784b7ba97b476b9749874907473647642
private theorem box26397_13_gram49_checked : box26397_13_gram49.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram49_run (by decide +kernel)

def box26397_13_gram47 : Tree 12 := .split 24 0xa1b5b9a8ba97b9a8a793ba73b34298b7b387b9749874b274736490429041634084b7b476639496747642913232402140 4 7 (-78666643464804) box26397_13_gram48 box26397_13_gram49
private theorem box26397_13_gram47_checked : box26397_13_gram47.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram47_run box26397_13_gram47_left_eq box26397_13_gram47_right_eq box26397_13_gram48_checked box26397_13_gram49_checked

private def box26397_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram46_right.bind (run row26397Orientation.signs 32 0xb951b960b176b1a5b08495a3ba93ba63804393428432a13284718271b951b9609640b3406340324091407140614021403210a6b8b387b176b076b16521946174b074736495a3a6936593a293ba73b342904270426042867193406340914071407130a697a297b4767094609496746574b274927490747364709276429042))).map Grid.toRows)
private def box26397_13_gram50_run0 : Option (Grid 12) := box26397_13_gram50_run0Rows.map Grid.ofRows
private theorem box26397_13_gram50_run0_eq : (box26397_13_gram46_right.bind (run row26397Orientation.signs 32 0xb951b960b176b1a5b08495a3ba93ba63804393428432a13284718271b951b9609640b3406340324091407140614021403210a6b8b387b176b076b16521946174b074736495a3a6936593a293ba73b342904270426042867193406340914071407130a697a297b4767094609496746574b274927490747364709276429042)) = box26397_13_gram50_run0 := by decide +kernel

private def box26397_13_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram50_run0.bind (run row26397Orientation.signs 31 0xb951b960b176b1a5b08495a3ba93ba63804393428432a13284718271b951b9609640b3406340324091407140614021403210a6b8b387b176b076b1652194))).map Grid.toRows)
private def box26397_13_gram50_run32 : Option (Grid 12) := box26397_13_gram50_run32Rows.map Grid.ofRows
private theorem box26397_13_gram50_run32_eq : (box26397_13_gram50_run0.bind (run row26397Orientation.signs 31 0xb951b960b176b1a5b08495a3ba93ba63804393428432a13284718271b951b9609640b3406340324091407140614021403210a6b8b387b176b076b1652194)) = box26397_13_gram50_run32 := by decide +kernel

private theorem box26397_13_gram50_run : box26397_13_gram46_right.bind (run row26397Orientation.signs 63 0xb951b960b176b1a5b08495a3ba93ba63804393428432a13284718271b951b9609640b3406340324091407140614021403210a6b8b387b176b076b16521946174b074736495a3a6936593a293ba73b342904270426042867193406340914071407130a697a297b4767094609496746574b274927490747364709276429042) = box26397_13_gram50_run32 :=
  run_from_eq row26397Orientation.signs 32 31 0xb951b960b176b1a5b08495a3ba93ba63804393428432a13284718271b951b9609640b3406340324091407140614021403210a6b8b387b176b076b16521946174b074736495a3a6936593a293ba73b342904270426042867193406340914071407130a697a297b4767094609496746574b274927490747364709276429042 box26397_13_gram50_run0_eq (box26397_13_gram50_run32_eq)

def box26397_13_gram50 : Tree 12 := .close 63 0xb951b960b176b1a5b08495a3ba93ba63804393428432a13284718271b951b9609640b3406340324091407140614021403210a6b8b387b176b076b16521946174b074736495a3a6936593a293ba73b342904270426042867193406340914071407130a697a297b4767094609496746574b274927490747364709276429042
private theorem box26397_13_gram50_checked : box26397_13_gram50.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram50_run (by decide +kernel)

def box26397_13_gram46 : Tree 12 := .split 16 0x70949072b942b47670949072b962b471b276b165639471949674927471647642 2 4 (-113533621313308) box26397_13_gram47 box26397_13_gram50
private theorem box26397_13_gram46_checked : box26397_13_gram46.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram46_run box26397_13_gram46_left_eq box26397_13_gram46_right_eq box26397_13_gram47_checked box26397_13_gram50_checked

def box26397_13_gram42 : Tree 12 := .split 2 0x91329274 4 7 (-84331571393968) box26397_13_gram43 box26397_13_gram46
private theorem box26397_13_gram42_checked : box26397_13_gram42.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram42_run box26397_13_gram42_left_eq box26397_13_gram42_right_eq box26397_13_gram43_checked box26397_13_gram46_checked

def box26397_13_gram36 : Tree 12 := .split 2 0x92747042 2 4 (-121468412159136) box26397_13_gram37 box26397_13_gram42
theorem box26397_13_gram36_checked : box26397_13_gram36.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram36_run box26397_13_gram36_left_eq box26397_13_gram36_right_eq box26397_13_gram37_checked box26397_13_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
