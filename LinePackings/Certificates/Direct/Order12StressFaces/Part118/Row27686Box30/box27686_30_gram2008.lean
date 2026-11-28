module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram2008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1994_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_30_gram2008_run0 : Option (Grid 12) := box27686_30_gram2008_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2008_run0_eq : (box27686_30_gram1994_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_30_gram2008_run0 := by decide +kernel

private theorem box27686_30_gram2008_run : box27686_30_gram1994_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_30_gram2008_run0 :=
  box27686_30_gram2008_run0_eq

private def box27686_30_gram2008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2008_run0 0 0 3 7 (98063949202180) false).map Grid.toRows)
private def box27686_30_gram2008_left : Option (Grid 12) := box27686_30_gram2008_leftRows.map Grid.ofRows
private theorem box27686_30_gram2008_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2008_run0 0 0 3 7 (98063949202180) false = box27686_30_gram2008_left := by decide +kernel

private def box27686_30_gram2008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2008_run0 0 0 3 7 (98063949202180) true).map Grid.toRows)
private def box27686_30_gram2008_right : Option (Grid 12) := box27686_30_gram2008_rightRows.map Grid.ofRows
private theorem box27686_30_gram2008_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2008_run0 0 0 3 7 (98063949202180) true = box27686_30_gram2008_right := by decide +kernel

private def box27686_30_gram2009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2008_left.bind (run row27686Orientation.signs 9 0x637276536372765363722173327053717031))).map Grid.toRows)
private def box27686_30_gram2009_run0 : Option (Grid 12) := box27686_30_gram2009_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2009_run0_eq : (box27686_30_gram2008_left.bind (run row27686Orientation.signs 9 0x637276536372765363722173327053717031)) = box27686_30_gram2009_run0 := by decide +kernel

private theorem box27686_30_gram2009_run : box27686_30_gram2008_left.bind (run row27686Orientation.signs 9 0x637276536372765363722173327053717031) = box27686_30_gram2009_run0 :=
  box27686_30_gram2009_run0_eq

private def box27686_30_gram2009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2009_run0 0 0 1 10 (91626854615041) false).map Grid.toRows)
private def box27686_30_gram2009_left : Option (Grid 12) := box27686_30_gram2009_leftRows.map Grid.ofRows
private theorem box27686_30_gram2009_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2009_run0 0 0 1 10 (91626854615041) false = box27686_30_gram2009_left := by decide +kernel

private def box27686_30_gram2009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2009_run0 0 0 1 10 (91626854615041) true).map Grid.toRows)
private def box27686_30_gram2009_right : Option (Grid 12) := box27686_30_gram2009_rightRows.map Grid.ofRows
private theorem box27686_30_gram2009_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2009_run0 0 0 1 10 (91626854615041) true = box27686_30_gram2009_right := by decide +kernel

private def box27686_30_gram2010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2009_left.bind (run row27686Orientation.signs 32 0x60828072607287a1768160818671826186b996b898b6617581938273967186717621983086b996b898b6617597838173807387a196718671762196b86175978381738671762198306175807387a176216175817387a1762161758173763287a1637161758173765391436352615287a1537143a75273817387a175a1a471a371))).map Grid.toRows)
private def box27686_30_gram2010_run0 : Option (Grid 12) := box27686_30_gram2010_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2010_run0_eq : (box27686_30_gram2009_left.bind (run row27686Orientation.signs 32 0x60828072607287a1768160818671826186b996b898b6617581938273967186717621983086b996b898b6617597838173807387a196718671762196b86175978381738671762198306175807387a176216175817387a1762161758173763287a1637161758173765391436352615287a1537143a75273817387a175a1a471a371)) = box27686_30_gram2010_run0 := by decide +kernel

private def box27686_30_gram2010_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2010_run0.bind (run row27686Orientation.signs 32 0x60828072607287a1768160818671826186b996b898b6617581938273967186717621983086b996b898b6617597838173807387a196718671762196b861759783))).map Grid.toRows)
private def box27686_30_gram2010_run32 : Option (Grid 12) := box27686_30_gram2010_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2010_run32_eq : (box27686_30_gram2010_run0.bind (run row27686Orientation.signs 32 0x60828072607287a1768160818671826186b996b898b6617581938273967186717621983086b996b898b6617597838173807387a196718671762196b861759783)) = box27686_30_gram2010_run32 := by decide +kernel

private theorem box27686_30_gram2010_run : box27686_30_gram2009_left.bind (run row27686Orientation.signs 64 0x60828072607287a1768160818671826186b996b898b6617581938273967186717621983086b996b898b6617597838173807387a196718671762196b86175978381738671762198306175807387a176216175817387a1762161758173763287a1637161758173765391436352615287a1537143a75273817387a175a1a471a371) = box27686_30_gram2010_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x60828072607287a1768160818671826186b996b898b6617581938273967186717621983086b996b898b6617597838173807387a196718671762196b86175978381738671762198306175807387a176216175817387a1762161758173763287a1637161758173765391436352615287a1537143a75273817387a175a1a471a371 box27686_30_gram2010_run0_eq (box27686_30_gram2010_run32_eq)

def box27686_30_gram2010 : Tree 12 := .close 64 0x60828072607287a1768160818671826186b996b898b6617581938273967186717621983086b996b898b6617597838173807387a196718671762196b86175978381738671762198306175807387a176216175817387a1762161758173763287a1637161758173765391436352615287a1537143a75273817387a175a1a471a371
private theorem box27686_30_gram2010_checked : box27686_30_gram2010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2009_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2010_run (by decide +kernel)

private def box27686_30_gram2011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2009_right.bind (run row27686Orientation.signs 32 0x856286718261762186b996b898b66175819396718671762186b996b898b661758573817387a196718671762196b86175867176216175817387a17621617597837621983061a561758273527381738073a653765391436352537143a787a3527375a1a471a371))).map Grid.toRows)
private def box27686_30_gram2011_run0 : Option (Grid 12) := box27686_30_gram2011_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2011_run0_eq : (box27686_30_gram2009_right.bind (run row27686Orientation.signs 32 0x856286718261762186b996b898b66175819396718671762186b996b898b661758573817387a196718671762196b86175867176216175817387a17621617597837621983061a561758273527381738073a653765391436352537143a787a3527375a1a471a371)) = box27686_30_gram2011_run0 := by decide +kernel

private def box27686_30_gram2011_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2011_run0.bind (run row27686Orientation.signs 19 0x856286718261762186b996b898b66175819396718671762186b996b898b661758573817387a1))).map Grid.toRows)
private def box27686_30_gram2011_run32 : Option (Grid 12) := box27686_30_gram2011_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2011_run32_eq : (box27686_30_gram2011_run0.bind (run row27686Orientation.signs 19 0x856286718261762186b996b898b66175819396718671762186b996b898b661758573817387a1)) = box27686_30_gram2011_run32 := by decide +kernel

private theorem box27686_30_gram2011_run : box27686_30_gram2009_right.bind (run row27686Orientation.signs 51 0x856286718261762186b996b898b66175819396718671762186b996b898b661758573817387a196718671762196b86175867176216175817387a17621617597837621983061a561758273527381738073a653765391436352537143a787a3527375a1a471a371) = box27686_30_gram2011_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x856286718261762186b996b898b66175819396718671762186b996b898b661758573817387a196718671762196b86175867176216175817387a17621617597837621983061a561758273527381738073a653765391436352537143a787a3527375a1a471a371 box27686_30_gram2011_run0_eq (box27686_30_gram2011_run32_eq)

def box27686_30_gram2011 : Tree 12 := .close 51 0x856286718261762186b996b898b66175819396718671762186b996b898b661758573817387a196718671762196b86175867176216175817387a17621617597837621983061a561758273527381738073a653765391436352537143a787a3527375a1a471a371
private theorem box27686_30_gram2011_checked : box27686_30_gram2011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2009_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2011_run (by decide +kernel)

def box27686_30_gram2009 : Tree 12 := .split 9 0x637276536372765363722173327053717031 1 10 (91626854615041) box27686_30_gram2010 box27686_30_gram2011
private theorem box27686_30_gram2009_checked : box27686_30_gram2009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2008_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2009_run box27686_30_gram2009_left_eq box27686_30_gram2009_right_eq box27686_30_gram2010_checked box27686_30_gram2011_checked

private def box27686_30_gram2012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2008_right.bind (run row27686Orientation.signs 8 0x2173765363723270a273507353717031))).map Grid.toRows)
private def box27686_30_gram2012_run0 : Option (Grid 12) := box27686_30_gram2012_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2012_run0_eq : (box27686_30_gram2008_right.bind (run row27686Orientation.signs 8 0x2173765363723270a273507353717031)) = box27686_30_gram2012_run0 := by decide +kernel

private theorem box27686_30_gram2012_run : box27686_30_gram2008_right.bind (run row27686Orientation.signs 8 0x2173765363723270a273507353717031) = box27686_30_gram2012_run0 :=
  box27686_30_gram2012_run0_eq

private def box27686_30_gram2012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2012_run0 0 0 1 10 (91626854615041) false).map Grid.toRows)
private def box27686_30_gram2012_left : Option (Grid 12) := box27686_30_gram2012_leftRows.map Grid.ofRows
private theorem box27686_30_gram2012_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2012_run0 0 0 1 10 (91626854615041) false = box27686_30_gram2012_left := by decide +kernel

private def box27686_30_gram2012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2012_run0 0 0 1 10 (91626854615041) true).map Grid.toRows)
private def box27686_30_gram2012_right : Option (Grid 12) := box27686_30_gram2012_rightRows.map Grid.ofRows
private theorem box27686_30_gram2012_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2012_run0 0 0 1 10 (91626854615041) true = box27686_30_gram2012_right := by decide +kernel

private def box27686_30_gram2013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2012_left.bind (run row27686Orientation.signs 12 0x6152405150316175527376536372547153717653637275a1))).map Grid.toRows)
private def box27686_30_gram2013_run0 : Option (Grid 12) := box27686_30_gram2013_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2013_run0_eq : (box27686_30_gram2012_left.bind (run row27686Orientation.signs 12 0x6152405150316175527376536372547153717653637275a1)) = box27686_30_gram2013_run0 := by decide +kernel

private theorem box27686_30_gram2013_run : box27686_30_gram2012_left.bind (run row27686Orientation.signs 12 0x6152405150316175527376536372547153717653637275a1) = box27686_30_gram2013_run0 :=
  box27686_30_gram2013_run0_eq

private def box27686_30_gram2013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2013_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram2013_left : Option (Grid 12) := box27686_30_gram2013_leftRows.map Grid.ofRows
private theorem box27686_30_gram2013_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2013_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram2013_left := by decide +kernel

private def box27686_30_gram2013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2013_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram2013_right : Option (Grid 12) := box27686_30_gram2013_rightRows.map Grid.ofRows
private theorem box27686_30_gram2013_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2013_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram2013_right := by decide +kernel

private def box27686_30_gram2014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2013_left.bind (run row27686Orientation.signs 32 0x649096806480846086b996b89675867560848493978386738573807397536453984364715471637153714371405195415031762184a021a0983043a7617587a3a073807391436072763287a175a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_30_gram2014_run0 : Option (Grid 12) := box27686_30_gram2014_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2014_run0_eq : (box27686_30_gram2013_left.bind (run row27686Orientation.signs 32 0x649096806480846086b996b89675867560848493978386738573807397536453984364715471637153714371405195415031762184a021a0983043a7617587a3a073807391436072763287a175a1a4715471a371637153714371a2717031)) = box27686_30_gram2014_run0 := by decide +kernel

private def box27686_30_gram2014_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2014_run0.bind (run row27686Orientation.signs 15 0x649096806480846086b996b8967586756084849397838673857380739753))).map Grid.toRows)
private def box27686_30_gram2014_run32 : Option (Grid 12) := box27686_30_gram2014_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2014_run32_eq : (box27686_30_gram2014_run0.bind (run row27686Orientation.signs 15 0x649096806480846086b996b8967586756084849397838673857380739753)) = box27686_30_gram2014_run32 := by decide +kernel

private theorem box27686_30_gram2014_run : box27686_30_gram2013_left.bind (run row27686Orientation.signs 47 0x649096806480846086b996b89675867560848493978386738573807397536453984364715471637153714371405195415031762184a021a0983043a7617587a3a073807391436072763287a175a1a4715471a371637153714371a2717031) = box27686_30_gram2014_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x649096806480846086b996b89675867560848493978386738573807397536453984364715471637153714371405195415031762184a021a0983043a7617587a3a073807391436072763287a175a1a4715471a371637153714371a2717031 box27686_30_gram2014_run0_eq (box27686_30_gram2014_run32_eq)

def box27686_30_gram2014 : Tree 12 := .close 47 0x649096806480846086b996b89675867560848493978386738573807397536453984364715471637153714371405195415031762184a021a0983043a7617587a3a073807391436072763287a175a1a4715471a371637153714371a2717031
private theorem box27686_30_gram2014_checked : box27686_30_gram2014.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2013_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2014_run (by decide +kernel)

private def box27686_30_gram2015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2013_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375867195717621983096b886756175978386738573817321738073763263715371637032709830617587a380739143607287a175a1a37143717031))).map Grid.toRows)
private def box27686_30_gram2015_run0 : Option (Grid 12) := box27686_30_gram2015_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2015_run0_eq : (box27686_30_gram2013_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375867195717621983096b886756175978386738573817321738073763263715371637032709830617587a380739143607287a175a1a37143717031)) = box27686_30_gram2015_run0 := by decide +kernel

private def box27686_30_gram2015_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2015_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398))).map Grid.toRows)
private def box27686_30_gram2015_run32 : Option (Grid 12) := box27686_30_gram2015_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2015_run32_eq : (box27686_30_gram2015_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398)) = box27686_30_gram2015_run32 := by decide +kernel

private theorem box27686_30_gram2015_run : box27686_30_gram2013_right.bind (run row27686Orientation.signs 35 0x63b996b8b39898b696756375867195717621983096b886756175978386738573817321738073763263715371637032709830617587a380739143607287a175a1a37143717031) = box27686_30_gram2015_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x63b996b8b39898b696756375867195717621983096b886756175978386738573817321738073763263715371637032709830617587a380739143607287a175a1a37143717031 box27686_30_gram2015_run0_eq (box27686_30_gram2015_run32_eq)

def box27686_30_gram2015 : Tree 12 := .close 35 0x63b996b8b39898b696756375867195717621983096b886756175978386738573817321738073763263715371637032709830617587a380739143607287a175a1a37143717031
private theorem box27686_30_gram2015_checked : box27686_30_gram2015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2013_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2015_run (by decide +kernel)

def box27686_30_gram2013 : Tree 12 := .split 12 0x6152405150316175527376536372547153717653637275a1 1 7 (-35352679045231) box27686_30_gram2014 box27686_30_gram2015
private theorem box27686_30_gram2013_checked : box27686_30_gram2013.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2012_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2013_run box27686_30_gram2013_left_eq box27686_30_gram2013_right_eq box27686_30_gram2014_checked box27686_30_gram2015_checked

private def box27686_30_gram2016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2012_right.bind (run row27686Orientation.signs 11 0x765363526152637252737653637253717653637275a1))).map Grid.toRows)
private def box27686_30_gram2016_run0 : Option (Grid 12) := box27686_30_gram2016_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2016_run0_eq : (box27686_30_gram2012_right.bind (run row27686Orientation.signs 11 0x765363526152637252737653637253717653637275a1)) = box27686_30_gram2016_run0 := by decide +kernel

private theorem box27686_30_gram2016_run : box27686_30_gram2012_right.bind (run row27686Orientation.signs 11 0x765363526152637252737653637253717653637275a1) = box27686_30_gram2016_run0 :=
  box27686_30_gram2016_run0_eq

private def box27686_30_gram2016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2016_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram2016_left : Option (Grid 12) := box27686_30_gram2016_leftRows.map Grid.ofRows
private theorem box27686_30_gram2016_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2016_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram2016_left := by decide +kernel

private def box27686_30_gram2016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2016_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram2016_right : Option (Grid 12) := box27686_30_gram2016_rightRows.map Grid.ofRows
private theorem box27686_30_gram2016_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2016_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram2016_right := by decide +kernel

private def box27686_30_gram2017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2016_left.bind (run row27686Orientation.signs 31 0x86b996b898b69675867597838573975353719541762198a021a0a9406175a97487a3a07380739143a072763287a175a1a4715471a37163714371a2717031))).map Grid.toRows)
private def box27686_30_gram2017_run0 : Option (Grid 12) := box27686_30_gram2017_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2017_run0_eq : (box27686_30_gram2016_left.bind (run row27686Orientation.signs 31 0x86b996b898b69675867597838573975353719541762198a021a0a9406175a97487a3a07380739143a072763287a175a1a4715471a37163714371a2717031)) = box27686_30_gram2017_run0 := by decide +kernel

private theorem box27686_30_gram2017_run : box27686_30_gram2016_left.bind (run row27686Orientation.signs 31 0x86b996b898b69675867597838573975353719541762198a021a0a9406175a97487a3a07380739143a072763287a175a1a4715471a37163714371a2717031) = box27686_30_gram2017_run0 :=
  box27686_30_gram2017_run0_eq

def box27686_30_gram2017 : Tree 12 := .close 31 0x86b996b898b69675867597838573975353719541762198a021a0a9406175a97487a3a07380739143a072763287a175a1a4715471a37163714371a2717031
private theorem box27686_30_gram2017_checked : box27686_30_gram2017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2016_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2017_run (by decide +kernel)

private def box27686_30_gram2018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2016_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978386719541762196b886756175867385739143762121a0983061a5617587a3a0738073a6539043a072635287a175a15471a371637153714371a2717031))).map Grid.toRows)
private def box27686_30_gram2018_run0 : Option (Grid 12) := box27686_30_gram2018_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2018_run0_eq : (box27686_30_gram2016_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978386719541762196b886756175867385739143762121a0983061a5617587a3a0738073a6539043a072635287a175a15471a371637153714371a2717031)) = box27686_30_gram2018_run0 := by decide +kernel

private def box27686_30_gram2018_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2018_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69675))).map Grid.toRows)
private def box27686_30_gram2018_run32 : Option (Grid 12) := box27686_30_gram2018_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2018_run32_eq : (box27686_30_gram2018_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69675)) = box27686_30_gram2018_run32 := by decide +kernel

private theorem box27686_30_gram2018_run : box27686_30_gram2016_right.bind (run row27686Orientation.signs 37 0x63b996b8b39898b696756375978386719541762196b886756175867385739143762121a0983061a5617587a3a0738073a6539043a072635287a175a15471a371637153714371a2717031) = box27686_30_gram2018_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b696756375978386719541762196b886756175867385739143762121a0983061a5617587a3a0738073a6539043a072635287a175a15471a371637153714371a2717031 box27686_30_gram2018_run0_eq (box27686_30_gram2018_run32_eq)

def box27686_30_gram2018 : Tree 12 := .close 37 0x63b996b8b39898b696756375978386719541762196b886756175867385739143762121a0983061a5617587a3a0738073a6539043a072635287a175a15471a371637153714371a2717031
private theorem box27686_30_gram2018_checked : box27686_30_gram2018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2016_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2018_run (by decide +kernel)

def box27686_30_gram2016 : Tree 12 := .split 11 0x765363526152637252737653637253717653637275a1 1 7 (-35352679045231) box27686_30_gram2017 box27686_30_gram2018
private theorem box27686_30_gram2016_checked : box27686_30_gram2016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2012_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2016_run box27686_30_gram2016_left_eq box27686_30_gram2016_right_eq box27686_30_gram2017_checked box27686_30_gram2018_checked

def box27686_30_gram2012 : Tree 12 := .split 8 0x2173765363723270a273507353717031 1 10 (91626854615041) box27686_30_gram2013 box27686_30_gram2016
private theorem box27686_30_gram2012_checked : box27686_30_gram2012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2008_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2012_run box27686_30_gram2012_left_eq box27686_30_gram2012_right_eq box27686_30_gram2013_checked box27686_30_gram2016_checked

def box27686_30_gram2008 : Tree 12 := .split 1 0x75a1 3 7 (98063949202180) box27686_30_gram2009 box27686_30_gram2012
theorem box27686_30_gram2008_checked : box27686_30_gram2008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1994_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2008_run box27686_30_gram2008_left_eq box27686_30_gram2008_right_eq box27686_30_gram2009_checked box27686_30_gram2012_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
