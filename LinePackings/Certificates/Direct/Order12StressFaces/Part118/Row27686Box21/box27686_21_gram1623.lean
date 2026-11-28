module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1581_right.bind (run row27686Orientation.signs 10 0xa273213032102130321021303210213032717531))).map Grid.toRows)
private def box27686_21_gram1623_run0 : Option (Grid 12) := box27686_21_gram1623_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1623_run0_eq : (box27686_21_gram1581_right.bind (run row27686Orientation.signs 10 0xa273213032102130321021303210213032717531)) = box27686_21_gram1623_run0 := by decide +kernel

private theorem box27686_21_gram1623_run : box27686_21_gram1581_right.bind (run row27686Orientation.signs 10 0xa273213032102130321021303210213032717531) = box27686_21_gram1623_run0 :=
  box27686_21_gram1623_run0_eq

private def box27686_21_gram1623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1623_run0 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram1623_left : Option (Grid 12) := box27686_21_gram1623_leftRows.map Grid.ofRows
private theorem box27686_21_gram1623_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1623_run0 0 0 1 7 (-93538505663266) false = box27686_21_gram1623_left := by decide +kernel

private def box27686_21_gram1623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1623_run0 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram1623_right : Option (Grid 12) := box27686_21_gram1623_rightRows.map Grid.ofRows
private theorem box27686_21_gram1623_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1623_run0 0 0 1 7 (-93538505663266) true = box27686_21_gram1623_right := by decide +kernel

private def box27686_21_gram1624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1623_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_21_gram1624_run0 : Option (Grid 12) := box27686_21_gram1624_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1624_run0_eq : (box27686_21_gram1623_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_21_gram1624_run0 := by decide +kernel

private theorem box27686_21_gram1624_run : box27686_21_gram1623_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_21_gram1624_run0 :=
  box27686_21_gram1624_run0_eq

def box27686_21_gram1624 : Tree 12 := .close 2 0xa7517531
private theorem box27686_21_gram1624_checked : box27686_21_gram1624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1623_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1624_run (by decide +kernel)

private def box27686_21_gram1625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1623_right.bind (run row27686Orientation.signs 1 0x9731))).map Grid.toRows)
private def box27686_21_gram1625_run0 : Option (Grid 12) := box27686_21_gram1625_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1625_run0_eq : (box27686_21_gram1623_right.bind (run row27686Orientation.signs 1 0x9731)) = box27686_21_gram1625_run0 := by decide +kernel

private theorem box27686_21_gram1625_run : box27686_21_gram1623_right.bind (run row27686Orientation.signs 1 0x9731) = box27686_21_gram1625_run0 :=
  box27686_21_gram1625_run0_eq

private def box27686_21_gram1625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1625_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
private def box27686_21_gram1625_left : Option (Grid 12) := box27686_21_gram1625_leftRows.map Grid.ofRows
private theorem box27686_21_gram1625_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1625_run0 0 0 1 10 (139263774643868) false = box27686_21_gram1625_left := by decide +kernel

private def box27686_21_gram1625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1625_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
private def box27686_21_gram1625_right : Option (Grid 12) := box27686_21_gram1625_rightRows.map Grid.ofRows
private theorem box27686_21_gram1625_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1625_run0 0 0 1 10 (139263774643868) true = box27686_21_gram1625_right := by decide +kernel

private def box27686_21_gram1626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1625_left.bind (run row27686Orientation.signs 7 0xa05150735371705184a775a1a471))).map Grid.toRows)
private def box27686_21_gram1626_run0 : Option (Grid 12) := box27686_21_gram1626_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1626_run0_eq : (box27686_21_gram1625_left.bind (run row27686Orientation.signs 7 0xa05150735371705184a775a1a471)) = box27686_21_gram1626_run0 := by decide +kernel

private theorem box27686_21_gram1626_run : box27686_21_gram1625_left.bind (run row27686Orientation.signs 7 0xa05150735371705184a775a1a471) = box27686_21_gram1626_run0 :=
  box27686_21_gram1626_run0_eq

private def box27686_21_gram1626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1626_run0 0 0 3 7 (101062625376039) false).map Grid.toRows)
private def box27686_21_gram1626_left : Option (Grid 12) := box27686_21_gram1626_leftRows.map Grid.ofRows
private theorem box27686_21_gram1626_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1626_run0 0 0 3 7 (101062625376039) false = box27686_21_gram1626_left := by decide +kernel

private def box27686_21_gram1626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1626_run0 0 0 3 7 (101062625376039) true).map Grid.toRows)
private def box27686_21_gram1626_right : Option (Grid 12) := box27686_21_gram1626_rightRows.map Grid.ofRows
private theorem box27686_21_gram1626_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1626_run0 0 0 3 7 (101062625376039) true = box27686_21_gram1626_right := by decide +kernel

private def box27686_21_gram1627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1626_left.bind (run row27686Orientation.signs 14 0x807387a0807387a0807387a0807387a0807387a0a0738073a3717031))).map Grid.toRows)
private def box27686_21_gram1627_run0 : Option (Grid 12) := box27686_21_gram1627_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1627_run0_eq : (box27686_21_gram1626_left.bind (run row27686Orientation.signs 14 0x807387a0807387a0807387a0807387a0807387a0a0738073a3717031)) = box27686_21_gram1627_run0 := by decide +kernel

private theorem box27686_21_gram1627_run : box27686_21_gram1626_left.bind (run row27686Orientation.signs 14 0x807387a0807387a0807387a0807387a0807387a0a0738073a3717031) = box27686_21_gram1627_run0 :=
  box27686_21_gram1627_run0_eq

private def box27686_21_gram1627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1627_run0 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram1627_left : Option (Grid 12) := box27686_21_gram1627_leftRows.map Grid.ofRows
private theorem box27686_21_gram1627_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1627_run0 0 0 1 7 (-82107188418115) false = box27686_21_gram1627_left := by decide +kernel

private def box27686_21_gram1627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1627_run0 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram1627_right : Option (Grid 12) := box27686_21_gram1627_rightRows.map Grid.ofRows
private theorem box27686_21_gram1627_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1627_run0 0 0 1 7 (-82107188418115) true = box27686_21_gram1627_right := by decide +kernel

private def box27686_21_gram1628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1627_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_21_gram1628_run0 : Option (Grid 12) := box27686_21_gram1628_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1628_run0_eq : (box27686_21_gram1627_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_21_gram1628_run0 := by decide +kernel

private theorem box27686_21_gram1628_run : box27686_21_gram1627_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_21_gram1628_run0 :=
  box27686_21_gram1628_run0_eq

def box27686_21_gram1628 : Tree 12 := .close 2 0xa7517531
private theorem box27686_21_gram1628_checked : box27686_21_gram1628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1627_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1628_run (by decide +kernel)

private def box27686_21_gram1629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1627_right.bind (run row27686Orientation.signs 32 0x98b69675978395718621762187a082a0984097409540213096b86175819382738073914343518741503140318621762187a084a082a032709840213061a584938193807376539143635275a19571a47154715371a2714351a05170514031a62187a084a032709840974021306320a1755273a07380739143615275a1a4715471a2714351a0517051602187a084a03270a375a17552738073615275a15471537152717051403187a0a175807375a1a3714371703187a0))).map Grid.toRows)
private def box27686_21_gram1629_run0 : Option (Grid 12) := box27686_21_gram1629_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1629_run0_eq : (box27686_21_gram1627_right.bind (run row27686Orientation.signs 32 0x98b69675978395718621762187a082a0984097409540213096b86175819382738073914343518741503140318621762187a084a082a032709840213061a584938193807376539143635275a19571a47154715371a2714351a05170514031a62187a084a032709840974021306320a1755273a07380739143615275a1a4715471a2714351a0517051602187a084a03270a375a17552738073615275a15471537152717051403187a0a175807375a1a3714371703187a0)) = box27686_21_gram1629_run0 := by decide +kernel

private def box27686_21_gram1629_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1629_run0.bind (run row27686Orientation.signs 32 0x98b69675978395718621762187a082a0984097409540213096b86175819382738073914343518741503140318621762187a084a082a032709840213061a584938193807376539143635275a19571a47154715371a2714351a05170514031a62187a084a032709840974021306320a1755273a0738073))).map Grid.toRows)
private def box27686_21_gram1629_run32 : Option (Grid 12) := box27686_21_gram1629_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1629_run32_eq : (box27686_21_gram1629_run0.bind (run row27686Orientation.signs 32 0x98b69675978395718621762187a082a0984097409540213096b86175819382738073914343518741503140318621762187a084a082a032709840213061a584938193807376539143635275a19571a47154715371a2714351a05170514031a62187a084a032709840974021306320a1755273a0738073)) = box27686_21_gram1629_run32 := by decide +kernel

private def box27686_21_gram1629_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1629_run32.bind (run row27686Orientation.signs 27 0x98b69675978395718621762187a082a0984097409540213096b86175819382738073914343518741503140318621762187a084a082a0))).map Grid.toRows)
private def box27686_21_gram1629_run64 : Option (Grid 12) := box27686_21_gram1629_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1629_run64_eq : (box27686_21_gram1629_run32.bind (run row27686Orientation.signs 27 0x98b69675978395718621762187a082a0984097409540213096b86175819382738073914343518741503140318621762187a084a082a0)) = box27686_21_gram1629_run64 := by decide +kernel

private theorem box27686_21_gram1629_run : box27686_21_gram1627_right.bind (run row27686Orientation.signs 91 0x98b69675978395718621762187a082a0984097409540213096b86175819382738073914343518741503140318621762187a084a082a032709840213061a584938193807376539143635275a19571a47154715371a2714351a05170514031a62187a084a032709840974021306320a1755273a07380739143615275a1a4715471a2714351a0517051602187a084a03270a375a17552738073615275a15471537152717051403187a0a175807375a1a3714371703187a0) = box27686_21_gram1629_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0x98b69675978395718621762187a082a0984097409540213096b86175819382738073914343518741503140318621762187a084a082a032709840213061a584938193807376539143635275a19571a47154715371a2714351a05170514031a62187a084a032709840974021306320a1755273a07380739143615275a1a4715471a2714351a0517051602187a084a03270a375a17552738073615275a15471537152717051403187a0a175807375a1a3714371703187a0 box27686_21_gram1629_run0_eq (run_from_eq row27686Orientation.signs 32 27 0x98b69675978395718621762187a082a0984097409540213096b86175819382738073914343518741503140318621762187a084a082a032709840213061a584938193807376539143635275a19571a47154715371a2714351a05170514031a62187a084a032709840974021306320a1755273a0738073 box27686_21_gram1629_run32_eq (box27686_21_gram1629_run64_eq))

def box27686_21_gram1629 : Tree 12 := .close 91 0x98b69675978395718621762187a082a0984097409540213096b86175819382738073914343518741503140318621762187a084a082a032709840213061a584938193807376539143635275a19571a47154715371a2714351a05170514031a62187a084a032709840974021306320a1755273a07380739143615275a1a4715471a2714351a0517051602187a084a03270a375a17552738073615275a15471537152717051403187a0a175807375a1a3714371703187a0
private theorem box27686_21_gram1629_checked : box27686_21_gram1629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1627_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1629_run (by decide +kernel)

def box27686_21_gram1627 : Tree 12 := .split 14 0x807387a0807387a0807387a0807387a0807387a0a0738073a3717031 1 7 (-82107188418115) box27686_21_gram1628 box27686_21_gram1629
private theorem box27686_21_gram1627_checked : box27686_21_gram1627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1626_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1627_run box27686_21_gram1627_left_eq box27686_21_gram1627_right_eq box27686_21_gram1628_checked box27686_21_gram1629_checked

private def box27686_21_gram1630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1626_right.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_21_gram1630_run0 : Option (Grid 12) := box27686_21_gram1630_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1630_run0_eq : (box27686_21_gram1626_right.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_21_gram1630_run0 := by decide +kernel

private theorem box27686_21_gram1630_run : box27686_21_gram1626_right.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_21_gram1630_run0 :=
  box27686_21_gram1630_run0_eq

def box27686_21_gram1630 : Tree 12 := .close 2 0x71a57531
private theorem box27686_21_gram1630_checked : box27686_21_gram1630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1626_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1630_run (by decide +kernel)

def box27686_21_gram1626 : Tree 12 := .split 7 0xa05150735371705184a775a1a471 3 7 (101062625376039) box27686_21_gram1627 box27686_21_gram1630
private theorem box27686_21_gram1626_checked : box27686_21_gram1626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1625_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1626_run box27686_21_gram1626_left_eq box27686_21_gram1626_right_eq box27686_21_gram1627_checked box27686_21_gram1630_checked

private def box27686_21_gram1631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1625_right.bind (run row27686Orientation.signs 1 0x71a5))).map Grid.toRows)
private def box27686_21_gram1631_run0 : Option (Grid 12) := box27686_21_gram1631_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1631_run0_eq : (box27686_21_gram1625_right.bind (run row27686Orientation.signs 1 0x71a5)) = box27686_21_gram1631_run0 := by decide +kernel

private theorem box27686_21_gram1631_run : box27686_21_gram1625_right.bind (run row27686Orientation.signs 1 0x71a5) = box27686_21_gram1631_run0 :=
  box27686_21_gram1631_run0_eq

def box27686_21_gram1631 : Tree 12 := .close 1 0x71a5
private theorem box27686_21_gram1631_checked : box27686_21_gram1631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1625_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1631_run (by decide +kernel)

def box27686_21_gram1625 : Tree 12 := .split 1 0x9731 1 10 (139263774643868) box27686_21_gram1626 box27686_21_gram1631
private theorem box27686_21_gram1625_checked : box27686_21_gram1625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1623_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1625_run box27686_21_gram1625_left_eq box27686_21_gram1625_right_eq box27686_21_gram1626_checked box27686_21_gram1631_checked

def box27686_21_gram1623 : Tree 12 := .split 10 0xa273213032102130321021303210213032717531 1 7 (-93538505663266) box27686_21_gram1624 box27686_21_gram1625
theorem box27686_21_gram1623_checked : box27686_21_gram1623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1581_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1623_run box27686_21_gram1623_left_eq box27686_21_gram1623_right_eq box27686_21_gram1624_checked box27686_21_gram1625_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
