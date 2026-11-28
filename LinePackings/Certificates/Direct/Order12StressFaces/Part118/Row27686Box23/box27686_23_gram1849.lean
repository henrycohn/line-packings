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
private def box27686_23_gram1849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1811_right.bind (run row27686Orientation.signs 14 0x21303210a27321303210213032102130321021303210217332717531))).map Grid.toRows)
private def box27686_23_gram1849_run0 : Option (Grid 12) := box27686_23_gram1849_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1849_run0_eq : (box27686_23_gram1811_right.bind (run row27686Orientation.signs 14 0x21303210a27321303210213032102130321021303210217332717531)) = box27686_23_gram1849_run0 := by decide +kernel

private theorem box27686_23_gram1849_run : box27686_23_gram1811_right.bind (run row27686Orientation.signs 14 0x21303210a27321303210213032102130321021303210217332717531) = box27686_23_gram1849_run0 :=
  box27686_23_gram1849_run0_eq

private def box27686_23_gram1849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1849_run0 0 0 1 7 (-94359057447180) false).map Grid.toRows)
private def box27686_23_gram1849_left : Option (Grid 12) := box27686_23_gram1849_leftRows.map Grid.ofRows
private theorem box27686_23_gram1849_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1849_run0 0 0 1 7 (-94359057447180) false = box27686_23_gram1849_left := by decide +kernel

private def box27686_23_gram1849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1849_run0 0 0 1 7 (-94359057447180) true).map Grid.toRows)
private def box27686_23_gram1849_right : Option (Grid 12) := box27686_23_gram1849_rightRows.map Grid.ofRows
private theorem box27686_23_gram1849_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1849_run0 0 0 1 7 (-94359057447180) true = box27686_23_gram1849_right := by decide +kernel

private def box27686_23_gram1850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1849_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_23_gram1850_run0 : Option (Grid 12) := box27686_23_gram1850_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1850_run0_eq : (box27686_23_gram1849_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_23_gram1850_run0 := by decide +kernel

private theorem box27686_23_gram1850_run : box27686_23_gram1849_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_23_gram1850_run0 :=
  box27686_23_gram1850_run0_eq

def box27686_23_gram1850 : Tree 12 := .close 2 0xa7517531
private theorem box27686_23_gram1850_checked : box27686_23_gram1850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1849_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1850_run (by decide +kernel)

private def box27686_23_gram1851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1849_right.bind (run row27686Orientation.signs 10 0xa17575a1a17575a15431a175504375a154714371))).map Grid.toRows)
private def box27686_23_gram1851_run0 : Option (Grid 12) := box27686_23_gram1851_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1851_run0_eq : (box27686_23_gram1849_right.bind (run row27686Orientation.signs 10 0xa17575a1a17575a15431a175504375a154714371)) = box27686_23_gram1851_run0 := by decide +kernel

private theorem box27686_23_gram1851_run : box27686_23_gram1849_right.bind (run row27686Orientation.signs 10 0xa17575a1a17575a15431a175504375a154714371) = box27686_23_gram1851_run0 :=
  box27686_23_gram1851_run0_eq

private def box27686_23_gram1851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1851_run0 0 0 1 10 (134416658784201) false).map Grid.toRows)
private def box27686_23_gram1851_left : Option (Grid 12) := box27686_23_gram1851_leftRows.map Grid.ofRows
private theorem box27686_23_gram1851_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1851_run0 0 0 1 10 (134416658784201) false = box27686_23_gram1851_left := by decide +kernel

private def box27686_23_gram1851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1851_run0 0 0 1 10 (134416658784201) true).map Grid.toRows)
private def box27686_23_gram1851_right : Option (Grid 12) := box27686_23_gram1851_rightRows.map Grid.ofRows
private theorem box27686_23_gram1851_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1851_run0 0 0 1 10 (134416658784201) true = box27686_23_gram1851_right := by decide +kernel

private def box27686_23_gram1852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1851_left.bind (run row27686Orientation.signs 11 0x87a3a3514351a0515031a3755471537184a775a1a471))).map Grid.toRows)
private def box27686_23_gram1852_run0 : Option (Grid 12) := box27686_23_gram1852_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1852_run0_eq : (box27686_23_gram1851_left.bind (run row27686Orientation.signs 11 0x87a3a3514351a0515031a3755471537184a775a1a471)) = box27686_23_gram1852_run0 := by decide +kernel

private theorem box27686_23_gram1852_run : box27686_23_gram1851_left.bind (run row27686Orientation.signs 11 0x87a3a3514351a0515031a3755471537184a775a1a471) = box27686_23_gram1852_run0 :=
  box27686_23_gram1852_run0_eq

private def box27686_23_gram1852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1852_run0 0 0 3 7 (101695526944653) false).map Grid.toRows)
private def box27686_23_gram1852_left : Option (Grid 12) := box27686_23_gram1852_leftRows.map Grid.ofRows
private theorem box27686_23_gram1852_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1852_run0 0 0 3 7 (101695526944653) false = box27686_23_gram1852_left := by decide +kernel

private def box27686_23_gram1852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1852_run0 0 0 3 7 (101695526944653) true).map Grid.toRows)
private def box27686_23_gram1852_right : Option (Grid 12) := box27686_23_gram1852_rightRows.map Grid.ofRows
private theorem box27686_23_gram1852_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1852_run0 0 0 3 7 (101695526944653) true = box27686_23_gram1852_right := by decide +kernel

private def box27686_23_gram1853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1852_left.bind (run row27686Orientation.signs 32 0x43a7807387a0a480807387a084909840807387a084a084908073403187a0807387a09840807387a084a0807387a0807387a0807387a063208073602187a0a0738073a35187a0a375807353717031))).map Grid.toRows)
private def box27686_23_gram1853_run0 : Option (Grid 12) := box27686_23_gram1853_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1853_run0_eq : (box27686_23_gram1852_left.bind (run row27686Orientation.signs 32 0x43a7807387a0a480807387a084909840807387a084a084908073403187a0807387a09840807387a084a0807387a0807387a0807387a063208073602187a0a0738073a35187a0a375807353717031)) = box27686_23_gram1853_run0 := by decide +kernel

private def box27686_23_gram1853_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1853_run0.bind (run row27686Orientation.signs 7 0x43a7807387a0a480807387a08490))).map Grid.toRows)
private def box27686_23_gram1853_run32 : Option (Grid 12) := box27686_23_gram1853_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1853_run32_eq : (box27686_23_gram1853_run0.bind (run row27686Orientation.signs 7 0x43a7807387a0a480807387a08490)) = box27686_23_gram1853_run32 := by decide +kernel

private theorem box27686_23_gram1853_run : box27686_23_gram1852_left.bind (run row27686Orientation.signs 39 0x43a7807387a0a480807387a084909840807387a084a084908073403187a0807387a09840807387a084a0807387a0807387a0807387a063208073602187a0a0738073a35187a0a375807353717031) = box27686_23_gram1853_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x43a7807387a0a480807387a084909840807387a084a084908073403187a0807387a09840807387a084a0807387a0807387a0807387a063208073602187a0a0738073a35187a0a375807353717031 box27686_23_gram1853_run0_eq (box27686_23_gram1853_run32_eq)

private def box27686_23_gram1853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1853_run32 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram1853_left : Option (Grid 12) := box27686_23_gram1853_leftRows.map Grid.ofRows
private theorem box27686_23_gram1853_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1853_run32 0 0 1 7 (-82972851789727) false = box27686_23_gram1853_left := by decide +kernel

private def box27686_23_gram1853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1853_run32 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram1853_right : Option (Grid 12) := box27686_23_gram1853_rightRows.map Grid.ofRows
private theorem box27686_23_gram1853_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1853_run32 0 0 1 7 (-82972851789727) true = box27686_23_gram1853_right := by decide +kernel

private def box27686_23_gram1854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1853_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_23_gram1854_run0 : Option (Grid 12) := box27686_23_gram1854_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1854_run0_eq : (box27686_23_gram1853_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_23_gram1854_run0 := by decide +kernel

private theorem box27686_23_gram1854_run : box27686_23_gram1853_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_23_gram1854_run0 :=
  box27686_23_gram1854_run0_eq

def box27686_23_gram1854 : Tree 12 := .close 2 0xa7517531
private theorem box27686_23_gram1854_checked : box27686_23_gram1854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1853_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1854_run (by decide +kernel)

private def box27686_23_gram1855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1853_right.bind (run row27686Orientation.signs 32 0x86b996b896759783954375a195715471537143518621762187a082a09840974061a5a17591748493819397838273917380737653914375a15471a2714351a0517051874154314031a62187a084a084909840a1759783a0738073615275a1a4715471a3714371a27152717031403187a0))).map Grid.toRows)
private def box27686_23_gram1855_run0 : Option (Grid 12) := box27686_23_gram1855_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1855_run0_eq : (box27686_23_gram1853_right.bind (run row27686Orientation.signs 32 0x86b996b896759783954375a195715471537143518621762187a082a09840974061a5a17591748493819397838273917380737653914375a15471a2714351a0517051874154314031a62187a084a084909840a1759783a0738073615275a1a4715471a3714371a27152717031403187a0)) = box27686_23_gram1855_run0 := by decide +kernel

private def box27686_23_gram1855_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1855_run0.bind (run row27686Orientation.signs 24 0x86b996b896759783954375a195715471537143518621762187a082a09840974061a5a175917484938193978382739173))).map Grid.toRows)
private def box27686_23_gram1855_run32 : Option (Grid 12) := box27686_23_gram1855_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1855_run32_eq : (box27686_23_gram1855_run0.bind (run row27686Orientation.signs 24 0x86b996b896759783954375a195715471537143518621762187a082a09840974061a5a175917484938193978382739173)) = box27686_23_gram1855_run32 := by decide +kernel

private theorem box27686_23_gram1855_run : box27686_23_gram1853_right.bind (run row27686Orientation.signs 56 0x86b996b896759783954375a195715471537143518621762187a082a09840974061a5a17591748493819397838273917380737653914375a15471a2714351a0517051874154314031a62187a084a084909840a1759783a0738073615275a1a4715471a3714371a27152717031403187a0) = box27686_23_gram1855_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x86b996b896759783954375a195715471537143518621762187a082a09840974061a5a17591748493819397838273917380737653914375a15471a2714351a0517051874154314031a62187a084a084909840a1759783a0738073615275a1a4715471a3714371a27152717031403187a0 box27686_23_gram1855_run0_eq (box27686_23_gram1855_run32_eq)

def box27686_23_gram1855 : Tree 12 := .close 56 0x86b996b896759783954375a195715471537143518621762187a082a09840974061a5a17591748493819397838273917380737653914375a15471a2714351a0517051874154314031a62187a084a084909840a1759783a0738073615275a1a4715471a3714371a27152717031403187a0
private theorem box27686_23_gram1855_checked : box27686_23_gram1855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1853_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1855_run (by decide +kernel)

def box27686_23_gram1853 : Tree 12 := .split 39 0x43a7807387a0a480807387a084909840807387a084a084908073403187a0807387a09840807387a084a0807387a0807387a0807387a063208073602187a0a0738073a35187a0a375807353717031 1 7 (-82972851789727) box27686_23_gram1854 box27686_23_gram1855
private theorem box27686_23_gram1853_checked : box27686_23_gram1853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1852_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1853_run box27686_23_gram1853_left_eq box27686_23_gram1853_right_eq box27686_23_gram1854_checked box27686_23_gram1855_checked

private def box27686_23_gram1856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1852_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_23_gram1856_run0 : Option (Grid 12) := box27686_23_gram1856_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1856_run0_eq : (box27686_23_gram1852_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_23_gram1856_run0 := by decide +kernel

private theorem box27686_23_gram1856_run : box27686_23_gram1852_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_23_gram1856_run0 :=
  box27686_23_gram1856_run0_eq

def box27686_23_gram1856 : Tree 12 := .close 2 0xa1757531
private theorem box27686_23_gram1856_checked : box27686_23_gram1856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1852_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1856_run (by decide +kernel)

def box27686_23_gram1852 : Tree 12 := .split 11 0x87a3a3514351a0515031a3755471537184a775a1a471 3 7 (101695526944653) box27686_23_gram1853 box27686_23_gram1856
private theorem box27686_23_gram1852_checked : box27686_23_gram1852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1851_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1852_run box27686_23_gram1852_left_eq box27686_23_gram1852_right_eq box27686_23_gram1853_checked box27686_23_gram1856_checked

private def box27686_23_gram1857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1851_right.bind (run row27686Orientation.signs 7 0x41a771a5a475a17575a15471a451))).map Grid.toRows)
private def box27686_23_gram1857_run0 : Option (Grid 12) := box27686_23_gram1857_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1857_run0_eq : (box27686_23_gram1851_right.bind (run row27686Orientation.signs 7 0x41a771a5a475a17575a15471a451)) = box27686_23_gram1857_run0 := by decide +kernel

private theorem box27686_23_gram1857_run : box27686_23_gram1851_right.bind (run row27686Orientation.signs 7 0x41a771a5a475a17575a15471a451) = box27686_23_gram1857_run0 :=
  box27686_23_gram1857_run0_eq

def box27686_23_gram1857 : Tree 12 := .close 7 0x41a771a5a475a17575a15471a451
private theorem box27686_23_gram1857_checked : box27686_23_gram1857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1851_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1857_run (by decide +kernel)

def box27686_23_gram1851 : Tree 12 := .split 10 0xa17575a1a17575a15431a175504375a154714371 1 10 (134416658784201) box27686_23_gram1852 box27686_23_gram1857
private theorem box27686_23_gram1851_checked : box27686_23_gram1851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1849_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1851_run box27686_23_gram1851_left_eq box27686_23_gram1851_right_eq box27686_23_gram1852_checked box27686_23_gram1857_checked

def box27686_23_gram1849 : Tree 12 := .split 14 0x21303210a27321303210213032102130321021303210217332717531 1 7 (-94359057447180) box27686_23_gram1850 box27686_23_gram1851
theorem box27686_23_gram1849_checked : box27686_23_gram1849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1811_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1849_run box27686_23_gram1849_left_eq box27686_23_gram1849_right_eq box27686_23_gram1850_checked box27686_23_gram1851_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
