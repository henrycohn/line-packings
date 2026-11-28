module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1491_right.bind (run row27686Orientation.signs 5 0xa2733210213032717531))).map Grid.toRows)
private def box27686_20_gram1533_run0 : Option (Grid 12) := box27686_20_gram1533_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1533_run0_eq : (box27686_20_gram1491_right.bind (run row27686Orientation.signs 5 0xa2733210213032717531)) = box27686_20_gram1533_run0 := by decide +kernel

private theorem box27686_20_gram1533_run : box27686_20_gram1491_right.bind (run row27686Orientation.signs 5 0xa2733210213032717531) = box27686_20_gram1533_run0 :=
  box27686_20_gram1533_run0_eq

private def box27686_20_gram1533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1533_run0 0 0 1 7 (-93128684350647) false).map Grid.toRows)
private def box27686_20_gram1533_left : Option (Grid 12) := box27686_20_gram1533_leftRows.map Grid.ofRows
private theorem box27686_20_gram1533_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1533_run0 0 0 1 7 (-93128684350647) false = box27686_20_gram1533_left := by decide +kernel

private def box27686_20_gram1533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1533_run0 0 0 1 7 (-93128684350647) true).map Grid.toRows)
private def box27686_20_gram1533_right : Option (Grid 12) := box27686_20_gram1533_rightRows.map Grid.ofRows
private theorem box27686_20_gram1533_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1533_run0 0 0 1 7 (-93128684350647) true = box27686_20_gram1533_right := by decide +kernel

private def box27686_20_gram1534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1533_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_20_gram1534_run0 : Option (Grid 12) := box27686_20_gram1534_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1534_run0_eq : (box27686_20_gram1533_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_20_gram1534_run0 := by decide +kernel

private theorem box27686_20_gram1534_run : box27686_20_gram1533_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_20_gram1534_run0 :=
  box27686_20_gram1534_run0_eq

def box27686_20_gram1534 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_20_gram1534_checked : box27686_20_gram1534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1533_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1534_run (by decide +kernel)

private def box27686_20_gram1535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1533_right.bind (run row27686Orientation.signs 1 0x9731))).map Grid.toRows)
private def box27686_20_gram1535_run0 : Option (Grid 12) := box27686_20_gram1535_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1535_run0_eq : (box27686_20_gram1533_right.bind (run row27686Orientation.signs 1 0x9731)) = box27686_20_gram1535_run0 := by decide +kernel

private theorem box27686_20_gram1535_run : box27686_20_gram1533_right.bind (run row27686Orientation.signs 1 0x9731) = box27686_20_gram1535_run0 :=
  box27686_20_gram1535_run0_eq

private def box27686_20_gram1535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1535_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
private def box27686_20_gram1535_left : Option (Grid 12) := box27686_20_gram1535_leftRows.map Grid.ofRows
private theorem box27686_20_gram1535_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1535_run0 0 0 1 10 (138943994674910) false = box27686_20_gram1535_left := by decide +kernel

private def box27686_20_gram1535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1535_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
private def box27686_20_gram1535_right : Option (Grid 12) := box27686_20_gram1535_rightRows.map Grid.ofRows
private theorem box27686_20_gram1535_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1535_run0 0 0 1 10 (138943994674910) true = box27686_20_gram1535_right := by decide +kernel

private def box27686_20_gram1536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1535_left.bind (run row27686Orientation.signs 7 0xa05150735371705184a775a1a471))).map Grid.toRows)
private def box27686_20_gram1536_run0 : Option (Grid 12) := box27686_20_gram1536_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1536_run0_eq : (box27686_20_gram1535_left.bind (run row27686Orientation.signs 7 0xa05150735371705184a775a1a471)) = box27686_20_gram1536_run0 := by decide +kernel

private theorem box27686_20_gram1536_run : box27686_20_gram1535_left.bind (run row27686Orientation.signs 7 0xa05150735371705184a775a1a471) = box27686_20_gram1536_run0 :=
  box27686_20_gram1536_run0_eq

private def box27686_20_gram1536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1536_run0 0 0 3 7 (100747079824984) false).map Grid.toRows)
private def box27686_20_gram1536_left : Option (Grid 12) := box27686_20_gram1536_leftRows.map Grid.ofRows
private theorem box27686_20_gram1536_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1536_run0 0 0 3 7 (100747079824984) false = box27686_20_gram1536_left := by decide +kernel

private def box27686_20_gram1536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1536_run0 0 0 3 7 (100747079824984) true).map Grid.toRows)
private def box27686_20_gram1536_right : Option (Grid 12) := box27686_20_gram1536_rightRows.map Grid.ofRows
private theorem box27686_20_gram1536_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1536_run0 0 0 3 7 (100747079824984) true = box27686_20_gram1536_right := by decide +kernel

private def box27686_20_gram1537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1536_left.bind (run row27686Orientation.signs 23 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a375a0738073a3717031))).map Grid.toRows)
private def box27686_20_gram1537_run0 : Option (Grid 12) := box27686_20_gram1537_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1537_run0_eq : (box27686_20_gram1536_left.bind (run row27686Orientation.signs 23 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a375a0738073a3717031)) = box27686_20_gram1537_run0 := by decide +kernel

private theorem box27686_20_gram1537_run : box27686_20_gram1536_left.bind (run row27686Orientation.signs 23 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a375a0738073a3717031) = box27686_20_gram1537_run0 :=
  box27686_20_gram1537_run0_eq

private def box27686_20_gram1537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1537_run0 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram1537_left : Option (Grid 12) := box27686_20_gram1537_leftRows.map Grid.ofRows
private theorem box27686_20_gram1537_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1537_run0 0 0 1 7 (-81674856769581) false = box27686_20_gram1537_left := by decide +kernel

private def box27686_20_gram1537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1537_run0 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram1537_right : Option (Grid 12) := box27686_20_gram1537_rightRows.map Grid.ofRows
private theorem box27686_20_gram1537_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1537_run0 0 0 1 7 (-81674856769581) true = box27686_20_gram1537_right := by decide +kernel

private def box27686_20_gram1538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1537_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_20_gram1538_run0 : Option (Grid 12) := box27686_20_gram1538_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1538_run0_eq : (box27686_20_gram1537_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_20_gram1538_run0 := by decide +kernel

private theorem box27686_20_gram1538_run : box27686_20_gram1537_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_20_gram1538_run0 :=
  box27686_20_gram1538_run0_eq

def box27686_20_gram1538 : Tree 12 := .close 2 0xa7517531
private theorem box27686_20_gram1538_checked : box27686_20_gram1538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1537_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1538_run (by decide +kernel)

private def box27686_20_gram1539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1537_right.bind (run row27686Orientation.signs 32 0x98b696758621762196b8617586217621984061a58273807376538741a62187a0974095406320807361529571a2714031602187a084a021308493819352738073914343515031327098409740547153717051403187a084a0a073807375a1a471a3714371703187a0))).map Grid.toRows)
private def box27686_20_gram1539_run0 : Option (Grid 12) := box27686_20_gram1539_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1539_run0_eq : (box27686_20_gram1537_right.bind (run row27686Orientation.signs 32 0x98b696758621762196b8617586217621984061a58273807376538741a62187a0974095406320807361529571a2714031602187a084a021308493819352738073914343515031327098409740547153717051403187a084a0a073807375a1a471a3714371703187a0)) = box27686_20_gram1539_run0 := by decide +kernel

private def box27686_20_gram1539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1539_run0.bind (run row27686Orientation.signs 20 0x98b696758621762196b8617586217621984061a58273807376538741a62187a09740954063208073))).map Grid.toRows)
private def box27686_20_gram1539_run32 : Option (Grid 12) := box27686_20_gram1539_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1539_run32_eq : (box27686_20_gram1539_run0.bind (run row27686Orientation.signs 20 0x98b696758621762196b8617586217621984061a58273807376538741a62187a09740954063208073)) = box27686_20_gram1539_run32 := by decide +kernel

private theorem box27686_20_gram1539_run : box27686_20_gram1537_right.bind (run row27686Orientation.signs 52 0x98b696758621762196b8617586217621984061a58273807376538741a62187a0974095406320807361529571a2714031602187a084a021308493819352738073914343515031327098409740547153717051403187a084a0a073807375a1a471a3714371703187a0) = box27686_20_gram1539_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x98b696758621762196b8617586217621984061a58273807376538741a62187a0974095406320807361529571a2714031602187a084a021308493819352738073914343515031327098409740547153717051403187a084a0a073807375a1a471a3714371703187a0 box27686_20_gram1539_run0_eq (box27686_20_gram1539_run32_eq)

def box27686_20_gram1539 : Tree 12 := .close 52 0x98b696758621762196b8617586217621984061a58273807376538741a62187a0974095406320807361529571a2714031602187a084a021308493819352738073914343515031327098409740547153717051403187a084a0a073807375a1a471a3714371703187a0
private theorem box27686_20_gram1539_checked : box27686_20_gram1539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1537_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1539_run (by decide +kernel)

def box27686_20_gram1537 : Tree 12 := .split 23 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a375a0738073a3717031 1 7 (-81674856769581) box27686_20_gram1538 box27686_20_gram1539
private theorem box27686_20_gram1537_checked : box27686_20_gram1537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1536_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1537_run box27686_20_gram1537_left_eq box27686_20_gram1537_right_eq box27686_20_gram1538_checked box27686_20_gram1539_checked

private def box27686_20_gram1540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1536_right.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_20_gram1540_run0 : Option (Grid 12) := box27686_20_gram1540_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1540_run0_eq : (box27686_20_gram1536_right.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_20_gram1540_run0 := by decide +kernel

private theorem box27686_20_gram1540_run : box27686_20_gram1536_right.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_20_gram1540_run0 :=
  box27686_20_gram1540_run0_eq

def box27686_20_gram1540 : Tree 12 := .close 2 0x71a57531
private theorem box27686_20_gram1540_checked : box27686_20_gram1540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1536_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1540_run (by decide +kernel)

def box27686_20_gram1536 : Tree 12 := .split 7 0xa05150735371705184a775a1a471 3 7 (100747079824984) box27686_20_gram1537 box27686_20_gram1540
private theorem box27686_20_gram1536_checked : box27686_20_gram1536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1535_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1536_run box27686_20_gram1536_left_eq box27686_20_gram1536_right_eq box27686_20_gram1537_checked box27686_20_gram1540_checked

private def box27686_20_gram1541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1535_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_20_gram1541_run0 : Option (Grid 12) := box27686_20_gram1541_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1541_run0_eq : (box27686_20_gram1535_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_20_gram1541_run0 := by decide +kernel

private theorem box27686_20_gram1541_run : box27686_20_gram1535_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_20_gram1541_run0 :=
  box27686_20_gram1541_run0_eq

def box27686_20_gram1541 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_20_gram1541_checked : box27686_20_gram1541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1535_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1541_run (by decide +kernel)

def box27686_20_gram1535 : Tree 12 := .split 1 0x9731 1 10 (138943994674910) box27686_20_gram1536 box27686_20_gram1541
private theorem box27686_20_gram1535_checked : box27686_20_gram1535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1533_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1535_run box27686_20_gram1535_left_eq box27686_20_gram1535_right_eq box27686_20_gram1536_checked box27686_20_gram1541_checked

def box27686_20_gram1533 : Tree 12 := .split 5 0xa2733210213032717531 1 7 (-93128684350647) box27686_20_gram1534 box27686_20_gram1535
theorem box27686_20_gram1533_checked : box27686_20_gram1533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1491_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1533_run box27686_20_gram1533_left_eq box27686_20_gram1533_right_eq box27686_20_gram1534_checked box27686_20_gram1535_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
