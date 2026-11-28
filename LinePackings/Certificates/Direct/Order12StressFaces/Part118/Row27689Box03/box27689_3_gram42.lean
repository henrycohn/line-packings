module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box03.Bounds

/-! # Gram checks for row 27689 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram4_right.bind (run row27689Orientation.signs 1 0xb397))).map Grid.toRows)
private def box27689_3_gram42_run0 : Option (Grid 12) := box27689_3_gram42_run0Rows.map Grid.ofRows
private theorem box27689_3_gram42_run0_eq : (box27689_3_gram4_right.bind (run row27689Orientation.signs 1 0xb397)) = box27689_3_gram42_run0 := by decide +kernel

private theorem box27689_3_gram42_run : box27689_3_gram4_right.bind (run row27689Orientation.signs 1 0xb397) = box27689_3_gram42_run0 :=
  box27689_3_gram42_run0_eq

private def box27689_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram42_run0 0 0 1 7 (-63937605559043) false).map Grid.toRows)
private def box27689_3_gram42_left : Option (Grid 12) := box27689_3_gram42_leftRows.map Grid.ofRows
private theorem box27689_3_gram42_left_eq : splitChild? row27689Orientation.signs box27689_3_gram42_run0 0 0 1 7 (-63937605559043) false = box27689_3_gram42_left := by decide +kernel

private def box27689_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram42_run0 0 0 1 7 (-63937605559043) true).map Grid.toRows)
private def box27689_3_gram42_right : Option (Grid 12) := box27689_3_gram42_rightRows.map Grid.ofRows
private theorem box27689_3_gram42_right_eq : splitChild? row27689Orientation.signs box27689_3_gram42_run0 0 0 1 7 (-63937605559043) true = box27689_3_gram42_right := by decide +kernel

private def box27689_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram42_left.bind (run row27689Orientation.signs 11 0x75a375837321321075a885a7213075a885a732717531))).map Grid.toRows)
private def box27689_3_gram43_run0 : Option (Grid 12) := box27689_3_gram43_run0Rows.map Grid.ofRows
private theorem box27689_3_gram43_run0_eq : (box27689_3_gram42_left.bind (run row27689Orientation.signs 11 0x75a375837321321075a885a7213075a885a732717531)) = box27689_3_gram43_run0 := by decide +kernel

private theorem box27689_3_gram43_run : box27689_3_gram42_left.bind (run row27689Orientation.signs 11 0x75a375837321321075a885a7213075a885a732717531) = box27689_3_gram43_run0 :=
  box27689_3_gram43_run0_eq

def box27689_3_gram43 : Tree 12 := .close 11 0x75a375837321321075a885a7213075a885a732717531
private theorem box27689_3_gram43_checked : box27689_3_gram43.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram42_left = true :=
  Tree.checkToFrom_close_eq box27689_3_gram43_run (by decide +kernel)

private theorem box27689_3_gram44_run : box27689_3_gram42_right.bind (run row27689Orientation.signs 0 0x0) = box27689_3_gram42_right :=
  run_from_zero row27689Orientation.signs 0 box27689_3_gram42_right

private def box27689_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram42_right 0 0 3 7 (159321850168625) false).map Grid.toRows)
private def box27689_3_gram44_left : Option (Grid 12) := box27689_3_gram44_leftRows.map Grid.ofRows
private theorem box27689_3_gram44_left_eq : splitChild? row27689Orientation.signs box27689_3_gram42_right 0 0 3 7 (159321850168625) false = box27689_3_gram44_left := by decide +kernel

private def box27689_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram42_right 0 0 3 7 (159321850168625) true).map Grid.toRows)
private def box27689_3_gram44_right : Option (Grid 12) := box27689_3_gram44_rightRows.map Grid.ofRows
private theorem box27689_3_gram44_right_eq : splitChild? row27689Orientation.signs box27689_3_gram42_right 0 0 3 7 (159321850168625) true = box27689_3_gram44_right := by decide +kernel

private def box27689_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram44_left.bind (run row27689Orientation.signs 3 0xa38782738073))).map Grid.toRows)
private def box27689_3_gram45_run0 : Option (Grid 12) := box27689_3_gram45_run0Rows.map Grid.ofRows
private theorem box27689_3_gram45_run0_eq : (box27689_3_gram44_left.bind (run row27689Orientation.signs 3 0xa38782738073)) = box27689_3_gram45_run0 := by decide +kernel

private theorem box27689_3_gram45_run : box27689_3_gram44_left.bind (run row27689Orientation.signs 3 0xa38782738073) = box27689_3_gram45_run0 :=
  box27689_3_gram45_run0_eq

private def box27689_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram45_run0 0 0 1 7 (-40382935357843) false).map Grid.toRows)
private def box27689_3_gram45_left : Option (Grid 12) := box27689_3_gram45_leftRows.map Grid.ofRows
private theorem box27689_3_gram45_left_eq : splitChild? row27689Orientation.signs box27689_3_gram45_run0 0 0 1 7 (-40382935357843) false = box27689_3_gram45_left := by decide +kernel

private def box27689_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram45_run0 0 0 1 7 (-40382935357843) true).map Grid.toRows)
private def box27689_3_gram45_right : Option (Grid 12) := box27689_3_gram45_rightRows.map Grid.ofRows
private theorem box27689_3_gram45_right_eq : splitChild? row27689Orientation.signs box27689_3_gram45_run0 0 0 1 7 (-40382935357843) true = box27689_3_gram45_right := by decide +kernel

private def box27689_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram45_left.bind (run row27689Orientation.signs 11 0x53a7a387538773857583857385a775a375a1a1877531))).map Grid.toRows)
private def box27689_3_gram46_run0 : Option (Grid 12) := box27689_3_gram46_run0Rows.map Grid.ofRows
private theorem box27689_3_gram46_run0_eq : (box27689_3_gram45_left.bind (run row27689Orientation.signs 11 0x53a7a387538773857583857385a775a375a1a1877531)) = box27689_3_gram46_run0 := by decide +kernel

private theorem box27689_3_gram46_run : box27689_3_gram45_left.bind (run row27689Orientation.signs 11 0x53a7a387538773857583857385a775a375a1a1877531) = box27689_3_gram46_run0 :=
  box27689_3_gram46_run0_eq

def box27689_3_gram46 : Tree 12 := .close 11 0x53a7a387538773857583857385a775a375a1a1877531
private theorem box27689_3_gram46_checked : box27689_3_gram46.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram45_left = true :=
  Tree.checkToFrom_close_eq box27689_3_gram46_run (by decide +kernel)

private def box27689_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram45_right.bind (run row27689Orientation.signs 32 0xa58785b675b6b59696b59675b593b78186717621b32175b996b795b7b597b576b276b1766175762161757621617561527621218052b69571b27182712180b597b197975380a295a352a332a0a940a04376b2b571a471b2718271a05150314031218085a7a17575a39143804350438271435195415341218054a354a1a4718271218061a5a17575a182712180a1878174b1939143804354714371))).map Grid.toRows)
private def box27689_3_gram47_run0 : Option (Grid 12) := box27689_3_gram47_run0Rows.map Grid.ofRows
private theorem box27689_3_gram47_run0_eq : (box27689_3_gram45_right.bind (run row27689Orientation.signs 32 0xa58785b675b6b59696b59675b593b78186717621b32175b996b795b7b597b576b276b1766175762161757621617561527621218052b69571b27182712180b597b197975380a295a352a332a0a940a04376b2b571a471b2718271a05150314031218085a7a17575a39143804350438271435195415341218054a354a1a4718271218061a5a17575a182712180a1878174b1939143804354714371)) = box27689_3_gram47_run0 := by decide +kernel

private def box27689_3_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram47_run0.bind (run row27689Orientation.signs 32 0xa58785b675b6b59696b59675b593b78186717621b32175b996b795b7b597b576b276b1766175762161757621617561527621218052b69571b27182712180b597b197975380a295a352a332a0a940a04376b2b571a471b2718271))).map Grid.toRows)
private def box27689_3_gram47_run32 : Option (Grid 12) := box27689_3_gram47_run32Rows.map Grid.ofRows
private theorem box27689_3_gram47_run32_eq : (box27689_3_gram47_run0.bind (run row27689Orientation.signs 32 0xa58785b675b6b59696b59675b593b78186717621b32175b996b795b7b597b576b276b1766175762161757621617561527621218052b69571b27182712180b597b197975380a295a352a332a0a940a04376b2b571a471b2718271)) = box27689_3_gram47_run32 := by decide +kernel

private def box27689_3_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram47_run32.bind (run row27689Orientation.signs 13 0xa58785b675b6b59696b59675b593b78186717621b32175b996b7))).map Grid.toRows)
private def box27689_3_gram47_run64 : Option (Grid 12) := box27689_3_gram47_run64Rows.map Grid.ofRows
private theorem box27689_3_gram47_run64_eq : (box27689_3_gram47_run32.bind (run row27689Orientation.signs 13 0xa58785b675b6b59696b59675b593b78186717621b32175b996b7)) = box27689_3_gram47_run64 := by decide +kernel

private theorem box27689_3_gram47_run : box27689_3_gram45_right.bind (run row27689Orientation.signs 77 0xa58785b675b6b59696b59675b593b78186717621b32175b996b795b7b597b576b276b1766175762161757621617561527621218052b69571b27182712180b597b197975380a295a352a332a0a940a04376b2b571a471b2718271a05150314031218085a7a17575a39143804350438271435195415341218054a354a1a4718271218061a5a17575a182712180a1878174b1939143804354714371) = box27689_3_gram47_run64 :=
  run_from_eq row27689Orientation.signs 32 45 0xa58785b675b6b59696b59675b593b78186717621b32175b996b795b7b597b576b276b1766175762161757621617561527621218052b69571b27182712180b597b197975380a295a352a332a0a940a04376b2b571a471b2718271a05150314031218085a7a17575a39143804350438271435195415341218054a354a1a4718271218061a5a17575a182712180a1878174b1939143804354714371 box27689_3_gram47_run0_eq (run_from_eq row27689Orientation.signs 32 13 0xa58785b675b6b59696b59675b593b78186717621b32175b996b795b7b597b576b276b1766175762161757621617561527621218052b69571b27182712180b597b197975380a295a352a332a0a940a04376b2b571a471b2718271 box27689_3_gram47_run32_eq (box27689_3_gram47_run64_eq))

def box27689_3_gram47 : Tree 12 := .close 77 0xa58785b675b6b59696b59675b593b78186717621b32175b996b795b7b597b576b276b1766175762161757621617561527621218052b69571b27182712180b597b197975380a295a352a332a0a940a04376b2b571a471b2718271a05150314031218085a7a17575a39143804350438271435195415341218054a354a1a4718271218061a5a17575a182712180a1878174b1939143804354714371
private theorem box27689_3_gram47_checked : box27689_3_gram47.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram45_right = true :=
  Tree.checkToFrom_close_eq box27689_3_gram47_run (by decide +kernel)

def box27689_3_gram45 : Tree 12 := .split 3 0xa38782738073 1 7 (-40382935357843) box27689_3_gram46 box27689_3_gram47
private theorem box27689_3_gram45_checked : box27689_3_gram45.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram44_left = true :=
  Tree.checkToFrom_split_eq box27689_3_gram45_run box27689_3_gram45_left_eq box27689_3_gram45_right_eq box27689_3_gram46_checked box27689_3_gram47_checked

private def box27689_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_gram44_right.bind (run row27689Orientation.signs 2 0x30747093))).map Grid.toRows)
private def box27689_3_gram48_run0 : Option (Grid 12) := box27689_3_gram48_run0Rows.map Grid.ofRows
private theorem box27689_3_gram48_run0_eq : (box27689_3_gram44_right.bind (run row27689Orientation.signs 2 0x30747093)) = box27689_3_gram48_run0 := by decide +kernel

private theorem box27689_3_gram48_run : box27689_3_gram44_right.bind (run row27689Orientation.signs 2 0x30747093) = box27689_3_gram48_run0 :=
  box27689_3_gram48_run0_eq

def box27689_3_gram48 : Tree 12 := .close 2 0x30747093
private theorem box27689_3_gram48_checked : box27689_3_gram48.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram44_right = true :=
  Tree.checkToFrom_close_eq box27689_3_gram48_run (by decide +kernel)

def box27689_3_gram44 : Tree 12 := .split 0 0x0 3 7 (159321850168625) box27689_3_gram45 box27689_3_gram48
private theorem box27689_3_gram44_checked : box27689_3_gram44.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram42_right = true :=
  Tree.checkToFrom_split_eq box27689_3_gram44_run box27689_3_gram44_left_eq box27689_3_gram44_right_eq box27689_3_gram45_checked box27689_3_gram48_checked

def box27689_3_gram42 : Tree 12 := .split 1 0xb397 1 7 (-63937605559043) box27689_3_gram43 box27689_3_gram44
theorem box27689_3_gram42_checked : box27689_3_gram42.checkToFrom row27689Orientation.signs (fun _ => false) box27689_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27689_3_gram42_run box27689_3_gram42_left_eq box27689_3_gram42_right_eq box27689_3_gram43_checked box27689_3_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
