module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.Bounds

/-! # Gram checks for row 27141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram33_right.bind (run row27141Orientation.signs 3 0x93a46394a964))).map Grid.toRows)
private def box27141_13_gram43_run0 : Option (Grid 12) := box27141_13_gram43_run0Rows.map Grid.ofRows
private theorem box27141_13_gram43_run0_eq : (box27141_13_gram33_right.bind (run row27141Orientation.signs 3 0x93a46394a964)) = box27141_13_gram43_run0 := by decide +kernel

private theorem box27141_13_gram43_run : box27141_13_gram33_right.bind (run row27141Orientation.signs 3 0x93a46394a964) = box27141_13_gram43_run0 :=
  box27141_13_gram43_run0_eq

private def box27141_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram43_run0 0 0 1 6 (131401637969664) false).map Grid.toRows)
private def box27141_13_gram43_left : Option (Grid 12) := box27141_13_gram43_leftRows.map Grid.ofRows
private theorem box27141_13_gram43_left_eq : splitChild? row27141Orientation.signs box27141_13_gram43_run0 0 0 1 6 (131401637969664) false = box27141_13_gram43_left := by decide +kernel

private def box27141_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram43_run0 0 0 1 6 (131401637969664) true).map Grid.toRows)
private def box27141_13_gram43_right : Option (Grid 12) := box27141_13_gram43_rightRows.map Grid.ofRows
private theorem box27141_13_gram43_right_eq : splitChild? row27141Orientation.signs box27141_13_gram43_run0 0 0 1 6 (131401637969664) true = box27141_13_gram43_right := by decide +kernel

private def box27141_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram43_left.bind (run row27141Orientation.signs 4 0x5041546152615061))).map Grid.toRows)
private def box27141_13_gram44_run0 : Option (Grid 12) := box27141_13_gram44_run0Rows.map Grid.ofRows
private theorem box27141_13_gram44_run0_eq : (box27141_13_gram43_left.bind (run row27141Orientation.signs 4 0x5041546152615061)) = box27141_13_gram44_run0 := by decide +kernel

private theorem box27141_13_gram44_run : box27141_13_gram43_left.bind (run row27141Orientation.signs 4 0x5041546152615061) = box27141_13_gram44_run0 :=
  box27141_13_gram44_run0_eq

private def box27141_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram44_run0 0 0 4 6 (-61335509622430) false).map Grid.toRows)
private def box27141_13_gram44_left : Option (Grid 12) := box27141_13_gram44_leftRows.map Grid.ofRows
private theorem box27141_13_gram44_left_eq : splitChild? row27141Orientation.signs box27141_13_gram44_run0 0 0 4 6 (-61335509622430) false = box27141_13_gram44_left := by decide +kernel

private def box27141_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram44_run0 0 0 4 6 (-61335509622430) true).map Grid.toRows)
private def box27141_13_gram44_right : Option (Grid 12) := box27141_13_gram44_rightRows.map Grid.ofRows
private theorem box27141_13_gram44_right_eq : splitChild? row27141Orientation.signs box27141_13_gram44_run0 0 0 4 6 (-61335509622430) true = box27141_13_gram44_right := by decide +kernel

private def box27141_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram44_left.bind (run row27141Orientation.signs 13 0x869421303250a364906484939043504163a46394936454616041))).map Grid.toRows)
private def box27141_13_gram45_run0 : Option (Grid 12) := box27141_13_gram45_run0Rows.map Grid.ofRows
private theorem box27141_13_gram45_run0_eq : (box27141_13_gram44_left.bind (run row27141Orientation.signs 13 0x869421303250a364906484939043504163a46394936454616041)) = box27141_13_gram45_run0 := by decide +kernel

private theorem box27141_13_gram45_run : box27141_13_gram44_left.bind (run row27141Orientation.signs 13 0x869421303250a364906484939043504163a46394936454616041) = box27141_13_gram45_run0 :=
  box27141_13_gram45_run0_eq

private def box27141_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram45_run0 0 0 1 6 (125861755979242) false).map Grid.toRows)
private def box27141_13_gram45_left : Option (Grid 12) := box27141_13_gram45_leftRows.map Grid.ofRows
private theorem box27141_13_gram45_left_eq : splitChild? row27141Orientation.signs box27141_13_gram45_run0 0 0 1 6 (125861755979242) false = box27141_13_gram45_left := by decide +kernel

private def box27141_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram45_run0 0 0 1 6 (125861755979242) true).map Grid.toRows)
private def box27141_13_gram45_right : Option (Grid 12) := box27141_13_gram45_rightRows.map Grid.ofRows
private theorem box27141_13_gram45_right_eq : splitChild? row27141Orientation.signs box27141_13_gram45_run0 0 0 1 6 (125861755979242) true = box27141_13_gram45_right := by decide +kernel

private def box27141_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram45_left.bind (run row27141Orientation.signs 32 0x21b882a7b296b165b6849264a8638463a26382634263a65386415341b490216032508640b06586948094a3649064846354635263a6538653546153615261506163416041))).map Grid.toRows)
private def box27141_13_gram46_run0 : Option (Grid 12) := box27141_13_gram46_run0Rows.map Grid.ofRows
private theorem box27141_13_gram46_run0_eq : (box27141_13_gram45_left.bind (run row27141Orientation.signs 32 0x21b882a7b296b165b6849264a8638463a26382634263a65386415341b490216032508640b06586948094a3649064846354635263a6538653546153615261506163416041)) = box27141_13_gram46_run0 := by decide +kernel

private def box27141_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram46_run0.bind (run row27141Orientation.signs 2 0x21b882a7))).map Grid.toRows)
private def box27141_13_gram46_run32 : Option (Grid 12) := box27141_13_gram46_run32Rows.map Grid.ofRows
private theorem box27141_13_gram46_run32_eq : (box27141_13_gram46_run0.bind (run row27141Orientation.signs 2 0x21b882a7)) = box27141_13_gram46_run32 := by decide +kernel

private theorem box27141_13_gram46_run : box27141_13_gram45_left.bind (run row27141Orientation.signs 34 0x21b882a7b296b165b6849264a8638463a26382634263a65386415341b490216032508640b06586948094a3649064846354635263a6538653546153615261506163416041) = box27141_13_gram46_run32 :=
  run_from_eq row27141Orientation.signs 32 2 0x21b882a7b296b165b6849264a8638463a26382634263a65386415341b490216032508640b06586948094a3649064846354635263a6538653546153615261506163416041 box27141_13_gram46_run0_eq (box27141_13_gram46_run32_eq)

def box27141_13_gram46 : Tree 12 := .close 34 0x21b882a7b296b165b6849264a8638463a26382634263a65386415341b490216032508640b06586948094a3649064846354635263a6538653546153615261506163416041
private theorem box27141_13_gram46_checked : box27141_13_gram46.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram46_run (by decide +kernel)

private def box27141_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram45_right.bind (run row27141Orientation.signs 19 0x80948463869484638694846386948463869498b1526150412160b165b6915461634160418631))).map Grid.toRows)
private def box27141_13_gram47_run0 : Option (Grid 12) := box27141_13_gram47_run0Rows.map Grid.ofRows
private theorem box27141_13_gram47_run0_eq : (box27141_13_gram45_right.bind (run row27141Orientation.signs 19 0x80948463869484638694846386948463869498b1526150412160b165b6915461634160418631)) = box27141_13_gram47_run0 := by decide +kernel

private theorem box27141_13_gram47_run : box27141_13_gram45_right.bind (run row27141Orientation.signs 19 0x80948463869484638694846386948463869498b1526150412160b165b6915461634160418631) = box27141_13_gram47_run0 :=
  box27141_13_gram47_run0_eq

private def box27141_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram47_run0 0 0 4 6 (-64700831374440) false).map Grid.toRows)
private def box27141_13_gram47_left : Option (Grid 12) := box27141_13_gram47_leftRows.map Grid.ofRows
private theorem box27141_13_gram47_left_eq : splitChild? row27141Orientation.signs box27141_13_gram47_run0 0 0 4 6 (-64700831374440) false = box27141_13_gram47_left := by decide +kernel

private def box27141_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram47_run0 0 0 4 6 (-64700831374440) true).map Grid.toRows)
private def box27141_13_gram47_right : Option (Grid 12) := box27141_13_gram47_rightRows.map Grid.ofRows
private theorem box27141_13_gram47_right_eq : splitChild? row27141Orientation.signs box27141_13_gram47_run0 0 0 4 6 (-64700831374440) true = box27141_13_gram47_right := by decide +kernel

private def box27141_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram47_left.bind (run row27141Orientation.signs 28 0x6120216552a332a0a287a86382618631603186948463a263a65398b1536163413250864063a486948094a3649164a0649064506163416041))).map Grid.toRows)
private def box27141_13_gram48_run0 : Option (Grid 12) := box27141_13_gram48_run0Rows.map Grid.ofRows
private theorem box27141_13_gram48_run0_eq : (box27141_13_gram47_left.bind (run row27141Orientation.signs 28 0x6120216552a332a0a287a86382618631603186948463a263a65398b1536163413250864063a486948094a3649164a0649064506163416041)) = box27141_13_gram48_run0 := by decide +kernel

private theorem box27141_13_gram48_run : box27141_13_gram47_left.bind (run row27141Orientation.signs 28 0x6120216552a332a0a287a86382618631603186948463a263a65398b1536163413250864063a486948094a3649164a0649064506163416041) = box27141_13_gram48_run0 :=
  box27141_13_gram48_run0_eq

def box27141_13_gram48 : Tree 12 := .close 28 0x6120216552a332a0a287a86382618631603186948463a263a65398b1536163413250864063a486948094a3649164a0649064506163416041
private theorem box27141_13_gram48_checked : box27141_13_gram48.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram48_run (by decide +kernel)

private def box27141_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram47_right.bind (run row27141Orientation.signs 29 0x32a773868694a3648463a263a653763298b1534132508640843073a6b16586948094a3649064b654846354635263a65353615061634160418640))).map Grid.toRows)
private def box27141_13_gram49_run0 : Option (Grid 12) := box27141_13_gram49_run0Rows.map Grid.ofRows
private theorem box27141_13_gram49_run0_eq : (box27141_13_gram47_right.bind (run row27141Orientation.signs 29 0x32a773868694a3648463a263a653763298b1534132508640843073a6b16586948094a3649064b654846354635263a65353615061634160418640)) = box27141_13_gram49_run0 := by decide +kernel

private theorem box27141_13_gram49_run : box27141_13_gram47_right.bind (run row27141Orientation.signs 29 0x32a773868694a3648463a263a653763298b1534132508640843073a6b16586948094a3649064b654846354635263a65353615061634160418640) = box27141_13_gram49_run0 :=
  box27141_13_gram49_run0_eq

def box27141_13_gram49 : Tree 12 := .close 29 0x32a773868694a3648463a263a653763298b1534132508640843073a6b16586948094a3649064b654846354635263a65353615061634160418640
private theorem box27141_13_gram49_checked : box27141_13_gram49.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box27141_13_gram49_run (by decide +kernel)

def box27141_13_gram47 : Tree 12 := .split 19 0x80948463869484638694846386948463869498b1526150412160b165b6915461634160418631 4 6 (-64700831374440) box27141_13_gram48 box27141_13_gram49
private theorem box27141_13_gram47_checked : box27141_13_gram47.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram45_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram47_run box27141_13_gram47_left_eq box27141_13_gram47_right_eq box27141_13_gram48_checked box27141_13_gram49_checked

def box27141_13_gram45 : Tree 12 := .split 13 0x869421303250a364906484939043504163a46394936454616041 1 6 (125861755979242) box27141_13_gram46 box27141_13_gram47
private theorem box27141_13_gram45_checked : box27141_13_gram45.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram44_left = true :=
  Tree.checkToFrom_split_eq box27141_13_gram45_run box27141_13_gram45_left_eq box27141_13_gram45_right_eq box27141_13_gram46_checked box27141_13_gram47_checked

private def box27141_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram44_right.bind (run row27141Orientation.signs 32 0xa86286328261213086b982a7a287a87686948194a86491648463a2638263a653763298b18641534132509840914086b9b165a364736490648064b65484635263a65398439043763286b15461534132508640541086946394a36493647364846352638653506163416041))).map Grid.toRows)
private def box27141_13_gram50_run0 : Option (Grid 12) := box27141_13_gram50_run0Rows.map Grid.ofRows
private theorem box27141_13_gram50_run0_eq : (box27141_13_gram44_right.bind (run row27141Orientation.signs 32 0xa86286328261213086b982a7a287a87686948194a86491648463a2638263a653763298b18641534132509840914086b9b165a364736490648064b65484635263a65398439043763286b15461534132508640541086946394a36493647364846352638653506163416041)) = box27141_13_gram50_run0 := by decide +kernel

private def box27141_13_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram50_run0.bind (run row27141Orientation.signs 21 0xa86286328261213086b982a7a287a87686948194a86491648463a2638263a653763298b1864153413250))).map Grid.toRows)
private def box27141_13_gram50_run32 : Option (Grid 12) := box27141_13_gram50_run32Rows.map Grid.ofRows
private theorem box27141_13_gram50_run32_eq : (box27141_13_gram50_run0.bind (run row27141Orientation.signs 21 0xa86286328261213086b982a7a287a87686948194a86491648463a2638263a653763298b1864153413250)) = box27141_13_gram50_run32 := by decide +kernel

private theorem box27141_13_gram50_run : box27141_13_gram44_right.bind (run row27141Orientation.signs 53 0xa86286328261213086b982a7a287a87686948194a86491648463a2638263a653763298b18641534132509840914086b9b165a364736490648064b65484635263a65398439043763286b15461534132508640541086946394a36493647364846352638653506163416041) = box27141_13_gram50_run32 :=
  run_from_eq row27141Orientation.signs 32 21 0xa86286328261213086b982a7a287a87686948194a86491648463a2638263a653763298b18641534132509840914086b9b165a364736490648064b65484635263a65398439043763286b15461534132508640541086946394a36493647364846352638653506163416041 box27141_13_gram50_run0_eq (box27141_13_gram50_run32_eq)

def box27141_13_gram50 : Tree 12 := .close 53 0xa86286328261213086b982a7a287a87686948194a86491648463a2638263a653763298b18641534132509840914086b9b165a364736490648064b65484635263a65398439043763286b15461534132508640541086946394a36493647364846352638653506163416041
private theorem box27141_13_gram50_checked : box27141_13_gram50.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box27141_13_gram50_run (by decide +kernel)

def box27141_13_gram44 : Tree 12 := .split 4 0x5041546152615061 4 6 (-61335509622430) box27141_13_gram45 box27141_13_gram50
private theorem box27141_13_gram44_checked : box27141_13_gram44.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box27141_13_gram44_run box27141_13_gram44_left_eq box27141_13_gram44_right_eq box27141_13_gram45_checked box27141_13_gram50_checked

private def box27141_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram43_right.bind (run row27141Orientation.signs 12 0x32508493904398b15261b165b0659364b691506163416041))).map Grid.toRows)
private def box27141_13_gram51_run0 : Option (Grid 12) := box27141_13_gram51_run0Rows.map Grid.ofRows
private theorem box27141_13_gram51_run0_eq : (box27141_13_gram43_right.bind (run row27141Orientation.signs 12 0x32508493904398b15261b165b0659364b691506163416041)) = box27141_13_gram51_run0 := by decide +kernel

private theorem box27141_13_gram51_run : box27141_13_gram43_right.bind (run row27141Orientation.signs 12 0x32508493904398b15261b165b0659364b691506163416041) = box27141_13_gram51_run0 :=
  box27141_13_gram51_run0_eq

private def box27141_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram51_run0 0 0 4 6 (-61335509622430) false).map Grid.toRows)
private def box27141_13_gram51_left : Option (Grid 12) := box27141_13_gram51_leftRows.map Grid.ofRows
private theorem box27141_13_gram51_left_eq : splitChild? row27141Orientation.signs box27141_13_gram51_run0 0 0 4 6 (-61335509622430) false = box27141_13_gram51_left := by decide +kernel

private def box27141_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram51_run0 0 0 4 6 (-61335509622430) true).map Grid.toRows)
private def box27141_13_gram51_right : Option (Grid 12) := box27141_13_gram51_rightRows.map Grid.ofRows
private theorem box27141_13_gram51_right_eq : splitChild? row27141Orientation.signs box27141_13_gram51_run0 0 0 4 6 (-61335509622430) true = box27141_13_gram51_right := by decide +kernel

private def box27141_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram51_left.bind (run row27141Orientation.signs 32 0x716575a375637632534132a0713070a997a8a097a28773a67386a876869498649764a86384637463a263706276329781826132a0713070a986a7a28797a674a673a671a67386869454a3a8637632862132a071a982a797a673868463a2637632862132a082a7a2877386a2637632a891826132a0984086407340a28774a6869480948463a26371637062a891826198408640869480948463864086948094a964846398b1a651a04186312160325063a470a48694a364a1649164a06490645461506163416041))).map Grid.toRows)
private def box27141_13_gram52_run0 : Option (Grid 12) := box27141_13_gram52_run0Rows.map Grid.ofRows
private theorem box27141_13_gram52_run0_eq : (box27141_13_gram51_left.bind (run row27141Orientation.signs 32 0x716575a375637632534132a0713070a997a8a097a28773a67386a876869498649764a86384637463a263706276329781826132a0713070a986a7a28797a674a673a671a67386869454a3a8637632862132a071a982a797a673868463a2637632862132a082a7a2877386a2637632a891826132a0984086407340a28774a6869480948463a26371637062a891826198408640869480948463864086948094a964846398b1a651a04186312160325063a470a48694a364a1649164a06490645461506163416041)) = box27141_13_gram52_run0 := by decide +kernel

private def box27141_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram52_run0.bind (run row27141Orientation.signs 32 0x716575a375637632534132a0713070a997a8a097a28773a67386a876869498649764a86384637463a263706276329781826132a0713070a986a7a28797a674a673a671a67386869454a3a8637632862132a071a982a797a673868463a2637632862132a082a7a2877386a2637632a891826132a0984086407340a28774a6869480948463a263))).map Grid.toRows)
private def box27141_13_gram52_run32 : Option (Grid 12) := box27141_13_gram52_run32Rows.map Grid.ofRows
private theorem box27141_13_gram52_run32_eq : (box27141_13_gram52_run0.bind (run row27141Orientation.signs 32 0x716575a375637632534132a0713070a997a8a097a28773a67386a876869498649764a86384637463a263706276329781826132a0713070a986a7a28797a674a673a671a67386869454a3a8637632862132a071a982a797a673868463a2637632862132a082a7a2877386a2637632a891826132a0984086407340a28774a6869480948463a263)) = box27141_13_gram52_run32 := by decide +kernel

private def box27141_13_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram52_run32.bind (run row27141Orientation.signs 32 0x716575a375637632534132a0713070a997a8a097a28773a67386a876869498649764a86384637463a263706276329781826132a0713070a986a7a28797a674a673a671a67386))).map Grid.toRows)
private def box27141_13_gram52_run64 : Option (Grid 12) := box27141_13_gram52_run64Rows.map Grid.ofRows
private theorem box27141_13_gram52_run64_eq : (box27141_13_gram52_run32.bind (run row27141Orientation.signs 32 0x716575a375637632534132a0713070a997a8a097a28773a67386a876869498649764a86384637463a263706276329781826132a0713070a986a7a28797a674a673a671a67386)) = box27141_13_gram52_run64 := by decide +kernel

private def box27141_13_gram52_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram52_run64.bind (run row27141Orientation.signs 3 0x716575a37563))).map Grid.toRows)
private def box27141_13_gram52_run96 : Option (Grid 12) := box27141_13_gram52_run96Rows.map Grid.ofRows
private theorem box27141_13_gram52_run96_eq : (box27141_13_gram52_run64.bind (run row27141Orientation.signs 3 0x716575a37563)) = box27141_13_gram52_run96 := by decide +kernel

private theorem box27141_13_gram52_run : box27141_13_gram51_left.bind (run row27141Orientation.signs 99 0x716575a375637632534132a0713070a997a8a097a28773a67386a876869498649764a86384637463a263706276329781826132a0713070a986a7a28797a674a673a671a67386869454a3a8637632862132a071a982a797a673868463a2637632862132a082a7a2877386a2637632a891826132a0984086407340a28774a6869480948463a26371637062a891826198408640869480948463864086948094a964846398b1a651a04186312160325063a470a48694a364a1649164a06490645461506163416041) = box27141_13_gram52_run96 :=
  run_from_eq row27141Orientation.signs 32 67 0x716575a375637632534132a0713070a997a8a097a28773a67386a876869498649764a86384637463a263706276329781826132a0713070a986a7a28797a674a673a671a67386869454a3a8637632862132a071a982a797a673868463a2637632862132a082a7a2877386a2637632a891826132a0984086407340a28774a6869480948463a26371637062a891826198408640869480948463864086948094a964846398b1a651a04186312160325063a470a48694a364a1649164a06490645461506163416041 box27141_13_gram52_run0_eq (run_from_eq row27141Orientation.signs 32 35 0x716575a375637632534132a0713070a997a8a097a28773a67386a876869498649764a86384637463a263706276329781826132a0713070a986a7a28797a674a673a671a67386869454a3a8637632862132a071a982a797a673868463a2637632862132a082a7a2877386a2637632a891826132a0984086407340a28774a6869480948463a263 box27141_13_gram52_run32_eq (run_from_eq row27141Orientation.signs 32 3 0x716575a375637632534132a0713070a997a8a097a28773a67386a876869498649764a86384637463a263706276329781826132a0713070a986a7a28797a674a673a671a67386 box27141_13_gram52_run64_eq (box27141_13_gram52_run96_eq)))

def box27141_13_gram52 : Tree 12 := .close 99 0x716575a375637632534132a0713070a997a8a097a28773a67386a876869498649764a86384637463a263706276329781826132a0713070a986a7a28797a674a673a671a67386869454a3a8637632862132a071a982a797a673868463a2637632862132a082a7a2877386a2637632a891826132a0984086407340a28774a6869480948463a26371637062a891826198408640869480948463864086948094a964846398b1a651a04186312160325063a470a48694a364a1649164a06490645461506163416041
private theorem box27141_13_gram52_checked : box27141_13_gram52.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram52_run (by decide +kernel)

private def box27141_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram51_right.bind (run row27141Orientation.signs 12 0x8694846376a298b186949764a3649164a263634186316340))).map Grid.toRows)
private def box27141_13_gram53_run0 : Option (Grid 12) := box27141_13_gram53_run0Rows.map Grid.ofRows
private theorem box27141_13_gram53_run0_eq : (box27141_13_gram51_right.bind (run row27141Orientation.signs 12 0x8694846376a298b186949764a3649164a263634186316340)) = box27141_13_gram53_run0 := by decide +kernel

private theorem box27141_13_gram53_run : box27141_13_gram51_right.bind (run row27141Orientation.signs 12 0x8694846376a298b186949764a3649164a263634186316340) = box27141_13_gram53_run0 :=
  box27141_13_gram53_run0_eq

private def box27141_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram53_run0 0 0 1 6 (136941519960086) false).map Grid.toRows)
private def box27141_13_gram53_left : Option (Grid 12) := box27141_13_gram53_leftRows.map Grid.ofRows
private theorem box27141_13_gram53_left_eq : splitChild? row27141Orientation.signs box27141_13_gram53_run0 0 0 1 6 (136941519960086) false = box27141_13_gram53_left := by decide +kernel

private def box27141_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram53_run0 0 0 1 6 (136941519960086) true).map Grid.toRows)
private def box27141_13_gram53_right : Option (Grid 12) := box27141_13_gram53_rightRows.map Grid.ofRows
private theorem box27141_13_gram53_right_eq : splitChild? row27141Orientation.signs box27141_13_gram53_run0 0 0 1 6 (136941519960086) true = box27141_13_gram53_right := by decide +kernel

private def box27141_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram53_left.bind (run row27141Orientation.signs 32 0x32a882a732a7a28782a6a3867386a286a8768694a8638463a6538632763298b18261534182a7a2877386b1658694b684a86384635463a263a6538632763298b1b48182615341b490325082a773a6b1658694b684b084a86384635463a263a653634153415041b490325086406340843054108094a3649064846386b154615261b0615061634160412160))).map Grid.toRows)
private def box27141_13_gram54_run0 : Option (Grid 12) := box27141_13_gram54_run0Rows.map Grid.ofRows
private theorem box27141_13_gram54_run0_eq : (box27141_13_gram53_left.bind (run row27141Orientation.signs 32 0x32a882a732a7a28782a6a3867386a286a8768694a8638463a6538632763298b18261534182a7a2877386b1658694b684a86384635463a263a6538632763298b1b48182615341b490325082a773a6b1658694b684b084a86384635463a263a653634153415041b490325086406340843054108094a3649064846386b154615261b0615061634160412160)) = box27141_13_gram54_run0 := by decide +kernel

private def box27141_13_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram54_run0.bind (run row27141Orientation.signs 32 0x32a882a732a7a28782a6a3867386a286a8768694a8638463a6538632763298b18261534182a7a2877386b1658694b684a86384635463a263a6538632763298b1b48182615341b4903250))).map Grid.toRows)
private def box27141_13_gram54_run32 : Option (Grid 12) := box27141_13_gram54_run32Rows.map Grid.ofRows
private theorem box27141_13_gram54_run32_eq : (box27141_13_gram54_run0.bind (run row27141Orientation.signs 32 0x32a882a732a7a28782a6a3867386a286a8768694a8638463a6538632763298b18261534182a7a2877386b1658694b684a86384635463a263a6538632763298b1b48182615341b4903250)) = box27141_13_gram54_run32 := by decide +kernel

private def box27141_13_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram54_run32.bind (run row27141Orientation.signs 5 0x32a882a732a7a28782a6))).map Grid.toRows)
private def box27141_13_gram54_run64 : Option (Grid 12) := box27141_13_gram54_run64Rows.map Grid.ofRows
private theorem box27141_13_gram54_run64_eq : (box27141_13_gram54_run32.bind (run row27141Orientation.signs 5 0x32a882a732a7a28782a6)) = box27141_13_gram54_run64 := by decide +kernel

private theorem box27141_13_gram54_run : box27141_13_gram53_left.bind (run row27141Orientation.signs 69 0x32a882a732a7a28782a6a3867386a286a8768694a8638463a6538632763298b18261534182a7a2877386b1658694b684a86384635463a263a6538632763298b1b48182615341b490325082a773a6b1658694b684b084a86384635463a263a653634153415041b490325086406340843054108094a3649064846386b154615261b0615061634160412160) = box27141_13_gram54_run64 :=
  run_from_eq row27141Orientation.signs 32 37 0x32a882a732a7a28782a6a3867386a286a8768694a8638463a6538632763298b18261534182a7a2877386b1658694b684a86384635463a263a6538632763298b1b48182615341b490325082a773a6b1658694b684b084a86384635463a263a653634153415041b490325086406340843054108094a3649064846386b154615261b0615061634160412160 box27141_13_gram54_run0_eq (run_from_eq row27141Orientation.signs 32 5 0x32a882a732a7a28782a6a3867386a286a8768694a8638463a6538632763298b18261534182a7a2877386b1658694b684a86384635463a263a6538632763298b1b48182615341b4903250 box27141_13_gram54_run32_eq (box27141_13_gram54_run64_eq))

def box27141_13_gram54 : Tree 12 := .close 69 0x32a882a732a7a28782a6a3867386a286a8768694a8638463a6538632763298b18261534182a7a2877386b1658694b684a86384635463a263a6538632763298b1b48182615341b490325082a773a6b1658694b684b084a86384635463a263a653634153415041b490325086406340843054108094a3649064846386b154615261b0615061634160412160
private theorem box27141_13_gram54_checked : box27141_13_gram54.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram54_run (by decide +kernel)

private def box27141_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram53_right.bind (run row27141Orientation.signs 32 0xa6838673a65363a276325361321063a7a3876387a28773a67386a8762165869452a3a8638463a26386727632826132a082a7a28773a673868694a863846376328261862182a7738686948463a2637632a8918261862132507340531070a982a797a68694a9648463a2637062763298b1a8918261a651a041504121603250864073406340b16570a486948094a964a364a1649164a064906484635263a65350437062b691546153615061634160418631))).map Grid.toRows)
private def box27141_13_gram55_run0 : Option (Grid 12) := box27141_13_gram55_run0Rows.map Grid.ofRows
private theorem box27141_13_gram55_run0_eq : (box27141_13_gram53_right.bind (run row27141Orientation.signs 32 0xa6838673a65363a276325361321063a7a3876387a28773a67386a8762165869452a3a8638463a26386727632826132a082a7a28773a673868694a863846376328261862182a7738686948463a2637632a8918261862132507340531070a982a797a68694a9648463a2637062763298b1a8918261a651a041504121603250864073406340b16570a486948094a964a364a1649164a064906484635263a65350437062b691546153615061634160418631)) = box27141_13_gram55_run0 := by decide +kernel

private def box27141_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram55_run0.bind (run row27141Orientation.signs 32 0xa6838673a65363a276325361321063a7a3876387a28773a67386a8762165869452a3a8638463a26386727632826132a082a7a28773a673868694a863846376328261862182a7738686948463a2637632a8918261862132507340531070a982a797a68694a9648463a2637062763298b1))).map Grid.toRows)
private def box27141_13_gram55_run32 : Option (Grid 12) := box27141_13_gram55_run32Rows.map Grid.ofRows
private theorem box27141_13_gram55_run32_eq : (box27141_13_gram55_run0.bind (run row27141Orientation.signs 32 0xa6838673a65363a276325361321063a7a3876387a28773a67386a8762165869452a3a8638463a26386727632826132a082a7a28773a673868694a863846376328261862182a7738686948463a2637632a8918261862132507340531070a982a797a68694a9648463a2637062763298b1)) = box27141_13_gram55_run32 := by decide +kernel

private def box27141_13_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram55_run32.bind (run row27141Orientation.signs 24 0xa6838673a65363a276325361321063a7a3876387a28773a67386a8762165869452a3a8638463a26386727632826132a0))).map Grid.toRows)
private def box27141_13_gram55_run64 : Option (Grid 12) := box27141_13_gram55_run64Rows.map Grid.ofRows
private theorem box27141_13_gram55_run64_eq : (box27141_13_gram55_run32.bind (run row27141Orientation.signs 24 0xa6838673a65363a276325361321063a7a3876387a28773a67386a8762165869452a3a8638463a26386727632826132a0)) = box27141_13_gram55_run64 := by decide +kernel

private theorem box27141_13_gram55_run : box27141_13_gram53_right.bind (run row27141Orientation.signs 88 0xa6838673a65363a276325361321063a7a3876387a28773a67386a8762165869452a3a8638463a26386727632826132a082a7a28773a673868694a863846376328261862182a7738686948463a2637632a8918261862132507340531070a982a797a68694a9648463a2637062763298b1a8918261a651a041504121603250864073406340b16570a486948094a964a364a1649164a064906484635263a65350437062b691546153615061634160418631) = box27141_13_gram55_run64 :=
  run_from_eq row27141Orientation.signs 32 56 0xa6838673a65363a276325361321063a7a3876387a28773a67386a8762165869452a3a8638463a26386727632826132a082a7a28773a673868694a863846376328261862182a7738686948463a2637632a8918261862132507340531070a982a797a68694a9648463a2637062763298b1a8918261a651a041504121603250864073406340b16570a486948094a964a364a1649164a064906484635263a65350437062b691546153615061634160418631 box27141_13_gram55_run0_eq (run_from_eq row27141Orientation.signs 32 24 0xa6838673a65363a276325361321063a7a3876387a28773a67386a8762165869452a3a8638463a26386727632826132a082a7a28773a673868694a863846376328261862182a7738686948463a2637632a8918261862132507340531070a982a797a68694a9648463a2637062763298b1 box27141_13_gram55_run32_eq (box27141_13_gram55_run64_eq))

def box27141_13_gram55 : Tree 12 := .close 88 0xa6838673a65363a276325361321063a7a3876387a28773a67386a8762165869452a3a8638463a26386727632826132a082a7a28773a673868694a863846376328261862182a7738686948463a2637632a8918261862132507340531070a982a797a68694a9648463a2637062763298b1a8918261a651a041504121603250864073406340b16570a486948094a964a364a1649164a064906484635263a65350437062b691546153615061634160418631
private theorem box27141_13_gram55_checked : box27141_13_gram55.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box27141_13_gram55_run (by decide +kernel)

def box27141_13_gram53 : Tree 12 := .split 12 0x8694846376a298b186949764a3649164a263634186316340 1 6 (136941519960086) box27141_13_gram54 box27141_13_gram55
private theorem box27141_13_gram53_checked : box27141_13_gram53.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram51_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram53_run box27141_13_gram53_left_eq box27141_13_gram53_right_eq box27141_13_gram54_checked box27141_13_gram55_checked

def box27141_13_gram51 : Tree 12 := .split 12 0x32508493904398b15261b165b0659364b691506163416041 4 6 (-61335509622430) box27141_13_gram52 box27141_13_gram53
private theorem box27141_13_gram51_checked : box27141_13_gram51.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram43_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram51_run box27141_13_gram51_left_eq box27141_13_gram51_right_eq box27141_13_gram52_checked box27141_13_gram53_checked

def box27141_13_gram43 : Tree 12 := .split 3 0x93a46394a964 1 6 (131401637969664) box27141_13_gram44 box27141_13_gram51
theorem box27141_13_gram43_checked : box27141_13_gram43.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram43_run box27141_13_gram43_left_eq box27141_13_gram43_right_eq box27141_13_gram44_checked box27141_13_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
