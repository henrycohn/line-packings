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
private def box27686_30_gram1593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1592_left.bind (run row27686Orientation.signs 6 0x8490849397839830807387a1))).map Grid.toRows)
private def box27686_30_gram1593_run0 : Option (Grid 12) := box27686_30_gram1593_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1593_run0_eq : (box27686_30_gram1592_left.bind (run row27686Orientation.signs 6 0x8490849397839830807387a1)) = box27686_30_gram1593_run0 := by decide +kernel

private theorem box27686_30_gram1593_run : box27686_30_gram1592_left.bind (run row27686Orientation.signs 6 0x8490849397839830807387a1) = box27686_30_gram1593_run0 :=
  box27686_30_gram1593_run0_eq

private def box27686_30_gram1593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1593_run0 0 0 1 7 (-51781600320115) false).map Grid.toRows)
private def box27686_30_gram1593_left : Option (Grid 12) := box27686_30_gram1593_leftRows.map Grid.ofRows
private theorem box27686_30_gram1593_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1593_run0 0 0 1 7 (-51781600320115) false = box27686_30_gram1593_left := by decide +kernel

private def box27686_30_gram1593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1593_run0 0 0 1 7 (-51781600320115) true).map Grid.toRows)
private def box27686_30_gram1593_right : Option (Grid 12) := box27686_30_gram1593_rightRows.map Grid.ofRows
private theorem box27686_30_gram1593_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1593_run0 0 0 1 7 (-51781600320115) true = box27686_30_gram1593_right := by decide +kernel

private def box27686_30_gram1594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1593_left.bind (run row27686Orientation.signs 18 0x873181939183817387a198109174819397839180984084a791748173807387a1a4717031))).map Grid.toRows)
private def box27686_30_gram1594_run0 : Option (Grid 12) := box27686_30_gram1594_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1594_run0_eq : (box27686_30_gram1593_left.bind (run row27686Orientation.signs 18 0x873181939183817387a198109174819397839180984084a791748173807387a1a4717031)) = box27686_30_gram1594_run0 := by decide +kernel

private theorem box27686_30_gram1594_run : box27686_30_gram1593_left.bind (run row27686Orientation.signs 18 0x873181939183817387a198109174819397839180984084a791748173807387a1a4717031) = box27686_30_gram1594_run0 :=
  box27686_30_gram1594_run0_eq

def box27686_30_gram1594 : Tree 12 := .close 18 0x873181939183817387a198109174819397839180984084a791748173807387a1a4717031
private theorem box27686_30_gram1594_checked : box27686_30_gram1594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1593_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1594_run (by decide +kernel)

private theorem box27686_30_gram1595_run : box27686_30_gram1593_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1593_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1593_right

private def box27686_30_gram1595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1593_right 0 0 3 7 (80466550703160) false).map Grid.toRows)
private def box27686_30_gram1595_left : Option (Grid 12) := box27686_30_gram1595_leftRows.map Grid.ofRows
private theorem box27686_30_gram1595_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1593_right 0 0 3 7 (80466550703160) false = box27686_30_gram1595_left := by decide +kernel

private def box27686_30_gram1595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1593_right 0 0 3 7 (80466550703160) true).map Grid.toRows)
private def box27686_30_gram1595_right : Option (Grid 12) := box27686_30_gram1595_rightRows.map Grid.ofRows
private theorem box27686_30_gram1595_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1593_right 0 0 3 7 (80466550703160) true = box27686_30_gram1595_right := by decide +kernel

private def box27686_30_gram1596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1595_left.bind (run row27686Orientation.signs 4 0x6372327092747031))).map Grid.toRows)
private def box27686_30_gram1596_run0 : Option (Grid 12) := box27686_30_gram1596_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1596_run0_eq : (box27686_30_gram1595_left.bind (run row27686Orientation.signs 4 0x6372327092747031)) = box27686_30_gram1596_run0 := by decide +kernel

private theorem box27686_30_gram1596_run : box27686_30_gram1595_left.bind (run row27686Orientation.signs 4 0x6372327092747031) = box27686_30_gram1596_run0 :=
  box27686_30_gram1596_run0_eq

private def box27686_30_gram1596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1596_run0 0 0 1 10 (41103732437500) false).map Grid.toRows)
private def box27686_30_gram1596_left : Option (Grid 12) := box27686_30_gram1596_leftRows.map Grid.ofRows
private theorem box27686_30_gram1596_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1596_run0 0 0 1 10 (41103732437500) false = box27686_30_gram1596_left := by decide +kernel

private def box27686_30_gram1596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1596_run0 0 0 1 10 (41103732437500) true).map Grid.toRows)
private def box27686_30_gram1596_right : Option (Grid 12) := box27686_30_gram1596_rightRows.map Grid.ofRows
private theorem box27686_30_gram1596_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1596_run0 0 0 1 10 (41103732437500) true = box27686_30_gram1596_right := by decide +kernel

private def box27686_30_gram1597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1596_left.bind (run row27686Orientation.signs 25 0x984040818490984084a14081849097838173807387a184a14081817387a184a1a451983084a78173807387a154a1a471a451))).map Grid.toRows)
private def box27686_30_gram1597_run0 : Option (Grid 12) := box27686_30_gram1597_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1597_run0_eq : (box27686_30_gram1596_left.bind (run row27686Orientation.signs 25 0x984040818490984084a14081849097838173807387a184a14081817387a184a1a451983084a78173807387a154a1a471a451)) = box27686_30_gram1597_run0 := by decide +kernel

private theorem box27686_30_gram1597_run : box27686_30_gram1596_left.bind (run row27686Orientation.signs 25 0x984040818490984084a14081849097838173807387a184a14081817387a184a1a451983084a78173807387a154a1a471a451) = box27686_30_gram1597_run0 :=
  box27686_30_gram1597_run0_eq

private def box27686_30_gram1597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1597_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram1597_left : Option (Grid 12) := box27686_30_gram1597_leftRows.map Grid.ofRows
private theorem box27686_30_gram1597_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1597_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram1597_left := by decide +kernel

private def box27686_30_gram1597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1597_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram1597_right : Option (Grid 12) := box27686_30_gram1597_rightRows.map Grid.ofRows
private theorem box27686_30_gram1597_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1597_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram1597_right := by decide +kernel

private def box27686_30_gram1598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1597_left.bind (run row27686Orientation.signs 29 0x719881a77194a18491748493819397839183817387a1879143919871a47184714371974143a771949174978391839173817387a184a1a471a371))).map Grid.toRows)
private def box27686_30_gram1598_run0 : Option (Grid 12) := box27686_30_gram1598_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1598_run0_eq : (box27686_30_gram1597_left.bind (run row27686Orientation.signs 29 0x719881a77194a18491748493819397839183817387a1879143919871a47184714371974143a771949174978391839173817387a184a1a471a371)) = box27686_30_gram1598_run0 := by decide +kernel

private theorem box27686_30_gram1598_run : box27686_30_gram1597_left.bind (run row27686Orientation.signs 29 0x719881a77194a18491748493819397839183817387a1879143919871a47184714371974143a771949174978391839173817387a184a1a471a371) = box27686_30_gram1598_run0 :=
  box27686_30_gram1598_run0_eq

def box27686_30_gram1598 : Tree 12 := .close 29 0x719881a77194a18491748493819397839183817387a1879143919871a47184714371974143a771949174978391839173817387a184a1a471a371
private theorem box27686_30_gram1598_checked : box27686_30_gram1598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1597_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1598_run (by decide +kernel)

private def box27686_30_gram1599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1597_right.bind (run row27686Orientation.signs 32 0xb5868640608776326387b39898408073763287a184a1408185418490638764a595749783b083857352738173a653408153717541849063709840864064a58073a653765387a184a140815371a45163703270b3a86087817380737653607287a175a154a1a471a371637175417031))).map Grid.toRows)
private def box27686_30_gram1599_run0 : Option (Grid 12) := box27686_30_gram1599_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1599_run0_eq : (box27686_30_gram1597_right.bind (run row27686Orientation.signs 32 0xb5868640608776326387b39898408073763287a184a1408185418490638764a595749783b083857352738173a653408153717541849063709840864064a58073a653765387a184a140815371a45163703270b3a86087817380737653607287a175a154a1a471a371637175417031)) = box27686_30_gram1599_run0 := by decide +kernel

private def box27686_30_gram1599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1599_run0.bind (run row27686Orientation.signs 23 0xb5868640608776326387b39898408073763287a184a1408185418490638764a595749783b083857352738173a653))).map Grid.toRows)
private def box27686_30_gram1599_run32 : Option (Grid 12) := box27686_30_gram1599_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1599_run32_eq : (box27686_30_gram1599_run0.bind (run row27686Orientation.signs 23 0xb5868640608776326387b39898408073763287a184a1408185418490638764a595749783b083857352738173a653)) = box27686_30_gram1599_run32 := by decide +kernel

private theorem box27686_30_gram1599_run : box27686_30_gram1597_right.bind (run row27686Orientation.signs 55 0xb5868640608776326387b39898408073763287a184a1408185418490638764a595749783b083857352738173a653408153717541849063709840864064a58073a653765387a184a140815371a45163703270b3a86087817380737653607287a175a154a1a471a371637175417031) = box27686_30_gram1599_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xb5868640608776326387b39898408073763287a184a1408185418490638764a595749783b083857352738173a653408153717541849063709840864064a58073a653765387a184a140815371a45163703270b3a86087817380737653607287a175a154a1a471a371637175417031 box27686_30_gram1599_run0_eq (box27686_30_gram1599_run32_eq)

private def box27686_30_gram1599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1599_run32 0 0 3 7 (74600751203487) false).map Grid.toRows)
private def box27686_30_gram1599_left : Option (Grid 12) := box27686_30_gram1599_leftRows.map Grid.ofRows
private theorem box27686_30_gram1599_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1599_run32 0 0 3 7 (74600751203487) false = box27686_30_gram1599_left := by decide +kernel

private def box27686_30_gram1599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1599_run32 0 0 3 7 (74600751203487) true).map Grid.toRows)
private def box27686_30_gram1599_right : Option (Grid 12) := box27686_30_gram1599_rightRows.map Grid.ofRows
private theorem box27686_30_gram1599_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1599_run32 0 0 3 7 (74600751203487) true = box27686_30_gram1599_right := by decide +kernel

private def box27686_30_gram1600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1599_left.bind (run row27686Orientation.signs 18 0xb490b480b06284a1b0986087b28585738273527381738073b25360727632537170313270))).map Grid.toRows)
private def box27686_30_gram1600_run0 : Option (Grid 12) := box27686_30_gram1600_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1600_run0_eq : (box27686_30_gram1599_left.bind (run row27686Orientation.signs 18 0xb490b480b06284a1b0986087b28585738273527381738073b25360727632537170313270)) = box27686_30_gram1600_run0 := by decide +kernel

private theorem box27686_30_gram1600_run : box27686_30_gram1599_left.bind (run row27686Orientation.signs 18 0xb490b480b06284a1b0986087b28585738273527381738073b25360727632537170313270) = box27686_30_gram1600_run0 :=
  box27686_30_gram1600_run0_eq

def box27686_30_gram1600 : Tree 12 := .close 18 0xb490b480b06284a1b0986087b28585738273527381738073b25360727632537170313270
private theorem box27686_30_gram1600_checked : box27686_30_gram1600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1599_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1600_run (by decide +kernel)

private def box27686_30_gram1601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1599_right.bind (run row27686Orientation.signs 18 0xb490b480b062b0986087b285859395738573827352738073b25376325371703163703270))).map Grid.toRows)
private def box27686_30_gram1601_run0 : Option (Grid 12) := box27686_30_gram1601_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1601_run0_eq : (box27686_30_gram1599_right.bind (run row27686Orientation.signs 18 0xb490b480b062b0986087b285859395738573827352738073b25376325371703163703270)) = box27686_30_gram1601_run0 := by decide +kernel

private theorem box27686_30_gram1601_run : box27686_30_gram1599_right.bind (run row27686Orientation.signs 18 0xb490b480b062b0986087b285859395738573827352738073b25376325371703163703270) = box27686_30_gram1601_run0 :=
  box27686_30_gram1601_run0_eq

def box27686_30_gram1601 : Tree 12 := .close 18 0xb490b480b062b0986087b285859395738573827352738073b25376325371703163703270
private theorem box27686_30_gram1601_checked : box27686_30_gram1601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1599_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1601_run (by decide +kernel)

def box27686_30_gram1599 : Tree 12 := .split 55 0xb5868640608776326387b39898408073763287a184a1408185418490638764a595749783b083857352738173a653408153717541849063709840864064a58073a653765387a184a140815371a45163703270b3a86087817380737653607287a175a154a1a471a371637175417031 3 7 (74600751203487) box27686_30_gram1600 box27686_30_gram1601
private theorem box27686_30_gram1599_checked : box27686_30_gram1599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1597_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1599_run box27686_30_gram1599_left_eq box27686_30_gram1599_right_eq box27686_30_gram1600_checked box27686_30_gram1601_checked

def box27686_30_gram1597 : Tree 12 := .split 25 0x984040818490984084a14081849097838173807387a184a14081817387a184a1a451983084a78173807387a154a1a471a451 1 7 (-40828986136859) box27686_30_gram1598 box27686_30_gram1599
private theorem box27686_30_gram1597_checked : box27686_30_gram1597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1596_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1597_run box27686_30_gram1597_left_eq box27686_30_gram1597_right_eq box27686_30_gram1598_checked box27686_30_gram1599_checked

private def box27686_30_gram1602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1596_right.bind (run row27686Orientation.signs 4 0x97839830807375a1))).map Grid.toRows)
private def box27686_30_gram1602_run0 : Option (Grid 12) := box27686_30_gram1602_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1602_run0_eq : (box27686_30_gram1596_right.bind (run row27686Orientation.signs 4 0x97839830807375a1)) = box27686_30_gram1602_run0 := by decide +kernel

private theorem box27686_30_gram1602_run : box27686_30_gram1596_right.bind (run row27686Orientation.signs 4 0x97839830807375a1) = box27686_30_gram1602_run0 :=
  box27686_30_gram1602_run0_eq

private def box27686_30_gram1602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1602_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram1602_left : Option (Grid 12) := box27686_30_gram1602_leftRows.map Grid.ofRows
private theorem box27686_30_gram1602_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1602_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram1602_left := by decide +kernel

private def box27686_30_gram1602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1602_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram1602_right : Option (Grid 12) := box27686_30_gram1602_rightRows.map Grid.ofRows
private theorem box27686_30_gram1602_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1602_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram1602_right := by decide +kernel

private def box27686_30_gram1603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1602_left.bind (run row27686Orientation.signs 32 0x87418490984071948193978391838173807387a184a140819731873190318031703184909840719491748193978391838173807387a184a14081987184a791749173817387a1a471))).map Grid.toRows)
private def box27686_30_gram1603_run0 : Option (Grid 12) := box27686_30_gram1603_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1603_run0_eq : (box27686_30_gram1602_left.bind (run row27686Orientation.signs 32 0x87418490984071948193978391838173807387a184a140819731873190318031703184909840719491748193978391838173807387a184a14081987184a791749173817387a1a471)) = box27686_30_gram1603_run0 := by decide +kernel

private def box27686_30_gram1603_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1603_run0.bind (run row27686Orientation.signs 4 0x8741849098407194))).map Grid.toRows)
private def box27686_30_gram1603_run32 : Option (Grid 12) := box27686_30_gram1603_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1603_run32_eq : (box27686_30_gram1603_run0.bind (run row27686Orientation.signs 4 0x8741849098407194)) = box27686_30_gram1603_run32 := by decide +kernel

private theorem box27686_30_gram1603_run : box27686_30_gram1602_left.bind (run row27686Orientation.signs 36 0x87418490984071948193978391838173807387a184a140819731873190318031703184909840719491748193978391838173807387a184a14081987184a791749173817387a1a471) = box27686_30_gram1603_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x87418490984071948193978391838173807387a184a140819731873190318031703184909840719491748193978391838173807387a184a14081987184a791749173817387a1a471 box27686_30_gram1603_run0_eq (box27686_30_gram1603_run32_eq)

def box27686_30_gram1603 : Tree 12 := .close 36 0x87418490984071948193978391838173807387a184a140819731873190318031703184909840719491748193978391838173807387a184a14081987184a791749173817387a1a471
private theorem box27686_30_gram1603_checked : box27686_30_gram1603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1602_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1603_run (by decide +kernel)

private def box27686_30_gram1604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1602_right.bind (run row27686Orientation.signs 32 0x408184909840608764a58173a6537653408184906370807376536372763287a184a153713270847563758573847381737653607287a175a18571a4715471a37140717031))).map Grid.toRows)
private def box27686_30_gram1604_run0 : Option (Grid 12) := box27686_30_gram1604_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1604_run0_eq : (box27686_30_gram1602_right.bind (run row27686Orientation.signs 32 0x408184909840608764a58173a6537653408184906370807376536372763287a184a153713270847563758573847381737653607287a175a18571a4715471a37140717031)) = box27686_30_gram1604_run0 := by decide +kernel

private def box27686_30_gram1604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1604_run0.bind (run row27686Orientation.signs 2 0x40818490))).map Grid.toRows)
private def box27686_30_gram1604_run32 : Option (Grid 12) := box27686_30_gram1604_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1604_run32_eq : (box27686_30_gram1604_run0.bind (run row27686Orientation.signs 2 0x40818490)) = box27686_30_gram1604_run32 := by decide +kernel

private theorem box27686_30_gram1604_run : box27686_30_gram1602_right.bind (run row27686Orientation.signs 34 0x408184909840608764a58173a6537653408184906370807376536372763287a184a153713270847563758573847381737653607287a175a18571a4715471a37140717031) = box27686_30_gram1604_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x408184909840608764a58173a6537653408184906370807376536372763287a184a153713270847563758573847381737653607287a175a18571a4715471a37140717031 box27686_30_gram1604_run0_eq (box27686_30_gram1604_run32_eq)

private def box27686_30_gram1604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1604_run32 0 0 3 7 (74600751203487) false).map Grid.toRows)
private def box27686_30_gram1604_left : Option (Grid 12) := box27686_30_gram1604_leftRows.map Grid.ofRows
private theorem box27686_30_gram1604_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1604_run32 0 0 3 7 (74600751203487) false = box27686_30_gram1604_left := by decide +kernel

private def box27686_30_gram1604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1604_run32 0 0 3 7 (74600751203487) true).map Grid.toRows)
private def box27686_30_gram1604_right : Option (Grid 12) := box27686_30_gram1604_rightRows.map Grid.ofRows
private theorem box27686_30_gram1604_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1604_run32 0 0 3 7 (74600751203487) true = box27686_30_gram1604_right := by decide +kernel

private def box27686_30_gram1605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1604_left.bind (run row27686Orientation.signs 32 0x91749783918398b090b8b098b0838073b362b06287a19840b28540818490b2976087b5869783867385738273817380739253763287a185a184a1b78140816370984063876087b18495749783b18395738573527391738173763287a184a140818490637032709840b3a863876087b78397838173807376536072a37153717031637098408640))).map Grid.toRows)
private def box27686_30_gram1605_run0 : Option (Grid 12) := box27686_30_gram1605_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1605_run0_eq : (box27686_30_gram1604_left.bind (run row27686Orientation.signs 32 0x91749783918398b090b8b098b0838073b362b06287a19840b28540818490b2976087b5869783867385738273817380739253763287a185a184a1b78140816370984063876087b18495749783b18395738573527391738173763287a184a140818490637032709840b3a863876087b78397838173807376536072a37153717031637098408640)) = box27686_30_gram1605_run0 := by decide +kernel

private def box27686_30_gram1605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1605_run0.bind (run row27686Orientation.signs 32 0x91749783918398b090b8b098b0838073b362b06287a19840b28540818490b2976087b5869783867385738273817380739253763287a185a184a1b78140816370984063876087))).map Grid.toRows)
private def box27686_30_gram1605_run32 : Option (Grid 12) := box27686_30_gram1605_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1605_run32_eq : (box27686_30_gram1605_run0.bind (run row27686Orientation.signs 32 0x91749783918398b090b8b098b0838073b362b06287a19840b28540818490b2976087b5869783867385738273817380739253763287a185a184a1b78140816370984063876087)) = box27686_30_gram1605_run32 := by decide +kernel

private def box27686_30_gram1605_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1605_run32.bind (run row27686Orientation.signs 3 0x917497839183))).map Grid.toRows)
private def box27686_30_gram1605_run64 : Option (Grid 12) := box27686_30_gram1605_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1605_run64_eq : (box27686_30_gram1605_run32.bind (run row27686Orientation.signs 3 0x917497839183)) = box27686_30_gram1605_run64 := by decide +kernel

private theorem box27686_30_gram1605_run : box27686_30_gram1604_left.bind (run row27686Orientation.signs 67 0x91749783918398b090b8b098b0838073b362b06287a19840b28540818490b2976087b5869783867385738273817380739253763287a185a184a1b78140816370984063876087b18495749783b18395738573527391738173763287a184a140818490637032709840b3a863876087b78397838173807376536072a37153717031637098408640) = box27686_30_gram1605_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x91749783918398b090b8b098b0838073b362b06287a19840b28540818490b2976087b5869783867385738273817380739253763287a185a184a1b78140816370984063876087b18495749783b18395738573527391738173763287a184a140818490637032709840b3a863876087b78397838173807376536072a37153717031637098408640 box27686_30_gram1605_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x91749783918398b090b8b098b0838073b362b06287a19840b28540818490b2976087b5869783867385738273817380739253763287a185a184a1b78140816370984063876087 box27686_30_gram1605_run32_eq (box27686_30_gram1605_run64_eq))

def box27686_30_gram1605 : Tree 12 := .close 67 0x91749783918398b090b8b098b0838073b362b06287a19840b28540818490b2976087b5869783867385738273817380739253763287a185a184a1b78140816370984063876087b18495749783b18395738573527391738173763287a184a140818490637032709840b3a863876087b78397838173807376536072a37153717031637098408640
private theorem box27686_30_gram1605_checked : box27686_30_gram1605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1604_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1605_run (by decide +kernel)

private def box27686_30_gram1606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1604_right.bind (run row27686Orientation.signs 32 0x9183917398b0b098b0626087b285b2537632b0a86387b586ba85867385738273763287a185a16387b58686738573817380737632637098406387763287a184a163703270b3a863876087637552738173a073807376536072a3715371703163708640))).map Grid.toRows)
private def box27686_30_gram1606_run0 : Option (Grid 12) := box27686_30_gram1606_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1606_run0_eq : (box27686_30_gram1604_right.bind (run row27686Orientation.signs 32 0x9183917398b0b098b0626087b285b2537632b0a86387b586ba85867385738273763287a185a16387b58686738573817380737632637098406387763287a184a163703270b3a863876087637552738173a073807376536072a3715371703163708640)) = box27686_30_gram1606_run0 := by decide +kernel

private def box27686_30_gram1606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1606_run0.bind (run row27686Orientation.signs 17 0x9183917398b0b098b0626087b285b2537632b0a86387b586ba858673857382737632))).map Grid.toRows)
private def box27686_30_gram1606_run32 : Option (Grid 12) := box27686_30_gram1606_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1606_run32_eq : (box27686_30_gram1606_run0.bind (run row27686Orientation.signs 17 0x9183917398b0b098b0626087b285b2537632b0a86387b586ba858673857382737632)) = box27686_30_gram1606_run32 := by decide +kernel

private theorem box27686_30_gram1606_run : box27686_30_gram1604_right.bind (run row27686Orientation.signs 49 0x9183917398b0b098b0626087b285b2537632b0a86387b586ba85867385738273763287a185a16387b58686738573817380737632637098406387763287a184a163703270b3a863876087637552738173a073807376536072a3715371703163708640) = box27686_30_gram1606_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x9183917398b0b098b0626087b285b2537632b0a86387b586ba85867385738273763287a185a16387b58686738573817380737632637098406387763287a184a163703270b3a863876087637552738173a073807376536072a3715371703163708640 box27686_30_gram1606_run0_eq (box27686_30_gram1606_run32_eq)

def box27686_30_gram1606 : Tree 12 := .close 49 0x9183917398b0b098b0626087b285b2537632b0a86387b586ba85867385738273763287a185a16387b58686738573817380737632637098406387763287a184a163703270b3a863876087637552738173a073807376536072a3715371703163708640
private theorem box27686_30_gram1606_checked : box27686_30_gram1606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1604_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1606_run (by decide +kernel)

def box27686_30_gram1604 : Tree 12 := .split 34 0x408184909840608764a58173a6537653408184906370807376536372763287a184a153713270847563758573847381737653607287a175a18571a4715471a37140717031 3 7 (74600751203487) box27686_30_gram1605 box27686_30_gram1606
private theorem box27686_30_gram1604_checked : box27686_30_gram1604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1602_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1604_run box27686_30_gram1604_left_eq box27686_30_gram1604_right_eq box27686_30_gram1605_checked box27686_30_gram1606_checked

def box27686_30_gram1602 : Tree 12 := .split 4 0x97839830807375a1 1 7 (-40828986136859) box27686_30_gram1603 box27686_30_gram1604
private theorem box27686_30_gram1602_checked : box27686_30_gram1602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1596_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1602_run box27686_30_gram1602_left_eq box27686_30_gram1602_right_eq box27686_30_gram1603_checked box27686_30_gram1604_checked

def box27686_30_gram1596 : Tree 12 := .split 4 0x6372327092747031 1 10 (41103732437500) box27686_30_gram1597 box27686_30_gram1602
private theorem box27686_30_gram1596_checked : box27686_30_gram1596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1595_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1596_run box27686_30_gram1596_left_eq box27686_30_gram1596_right_eq box27686_30_gram1597_checked box27686_30_gram1602_checked

private def box27686_30_gram1607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1595_right.bind (run row27686Orientation.signs 4 0x9273327091737031))).map Grid.toRows)
private def box27686_30_gram1607_run0 : Option (Grid 12) := box27686_30_gram1607_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1607_run0_eq : (box27686_30_gram1595_right.bind (run row27686Orientation.signs 4 0x9273327091737031)) = box27686_30_gram1607_run0 := by decide +kernel

private theorem box27686_30_gram1607_run : box27686_30_gram1595_right.bind (run row27686Orientation.signs 4 0x9273327091737031) = box27686_30_gram1607_run0 :=
  box27686_30_gram1607_run0_eq

private def box27686_30_gram1607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1607_run0 0 0 1 10 (41103732437500) false).map Grid.toRows)
private def box27686_30_gram1607_left : Option (Grid 12) := box27686_30_gram1607_leftRows.map Grid.ofRows
private theorem box27686_30_gram1607_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1607_run0 0 0 1 10 (41103732437500) false = box27686_30_gram1607_left := by decide +kernel

private def box27686_30_gram1607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1607_run0 0 0 1 10 (41103732437500) true).map Grid.toRows)
private def box27686_30_gram1607_right : Option (Grid 12) := box27686_30_gram1607_rightRows.map Grid.ofRows
private theorem box27686_30_gram1607_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1607_run0 0 0 1 10 (41103732437500) true = box27686_30_gram1607_right := by decide +kernel

private def box27686_30_gram1608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1607_left.bind (run row27686Orientation.signs 25 0x8490984097834081984084a14081849098404081b08381738073637287a184a1b3a884a78173765387a175a1a471a371a451))).map Grid.toRows)
private def box27686_30_gram1608_run0 : Option (Grid 12) := box27686_30_gram1608_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1608_run0_eq : (box27686_30_gram1607_left.bind (run row27686Orientation.signs 25 0x8490984097834081984084a14081849098404081b08381738073637287a184a1b3a884a78173765387a175a1a471a371a451)) = box27686_30_gram1608_run0 := by decide +kernel

private theorem box27686_30_gram1608_run : box27686_30_gram1607_left.bind (run row27686Orientation.signs 25 0x8490984097834081984084a14081849098404081b08381738073637287a184a1b3a884a78173765387a175a1a471a371a451) = box27686_30_gram1608_run0 :=
  box27686_30_gram1608_run0_eq

private def box27686_30_gram1608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1608_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram1608_left : Option (Grid 12) := box27686_30_gram1608_leftRows.map Grid.ofRows
private theorem box27686_30_gram1608_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1608_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram1608_left := by decide +kernel

private def box27686_30_gram1608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1608_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram1608_right : Option (Grid 12) := box27686_30_gram1608_rightRows.map Grid.ofRows
private theorem box27686_30_gram1608_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1608_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram1608_right := by decide +kernel

private def box27686_30_gram1609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1608_left.bind (run row27686Orientation.signs 13 0x81748493817387a143917194917481749183817387a184a1a471))).map Grid.toRows)
private def box27686_30_gram1609_run0 : Option (Grid 12) := box27686_30_gram1609_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1609_run0_eq : (box27686_30_gram1608_left.bind (run row27686Orientation.signs 13 0x81748493817387a143917194917481749183817387a184a1a471)) = box27686_30_gram1609_run0 := by decide +kernel

private theorem box27686_30_gram1609_run : box27686_30_gram1608_left.bind (run row27686Orientation.signs 13 0x81748493817387a143917194917481749183817387a184a1a471) = box27686_30_gram1609_run0 :=
  box27686_30_gram1609_run0_eq

def box27686_30_gram1609 : Tree 12 := .close 13 0x81748493817387a143917194917481749183817387a184a1a471
private theorem box27686_30_gram1609_checked : box27686_30_gram1609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1608_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1609_run (by decide +kernel)

private def box27686_30_gram1610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1608_right.bind (run row27686Orientation.signs 32 0xb586957485939783754198408640608764a5a653765384a1408154715371a4519541754184906370b3a860879574918385735273817380737653607287a175a154a1a471a371537175417031))).map Grid.toRows)
private def box27686_30_gram1610_run0 : Option (Grid 12) := box27686_30_gram1610_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1610_run0_eq : (box27686_30_gram1608_right.bind (run row27686Orientation.signs 32 0xb586957485939783754198408640608764a5a653765384a1408154715371a4519541754184906370b3a860879574918385735273817380737653607287a175a154a1a471a371537175417031)) = box27686_30_gram1610_run0 := by decide +kernel

private def box27686_30_gram1610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1610_run0.bind (run row27686Orientation.signs 6 0xb58695748593978375419840))).map Grid.toRows)
private def box27686_30_gram1610_run32 : Option (Grid 12) := box27686_30_gram1610_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1610_run32_eq : (box27686_30_gram1610_run0.bind (run row27686Orientation.signs 6 0xb58695748593978375419840)) = box27686_30_gram1610_run32 := by decide +kernel

private theorem box27686_30_gram1610_run : box27686_30_gram1608_right.bind (run row27686Orientation.signs 38 0xb586957485939783754198408640608764a5a653765384a1408154715371a4519541754184906370b3a860879574918385735273817380737653607287a175a154a1a471a371537175417031) = box27686_30_gram1610_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb586957485939783754198408640608764a5a653765384a1408154715371a4519541754184906370b3a860879574918385735273817380737653607287a175a154a1a471a371537175417031 box27686_30_gram1610_run0_eq (box27686_30_gram1610_run32_eq)

private def box27686_30_gram1610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1610_run32 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram1610_left : Option (Grid 12) := box27686_30_gram1610_leftRows.map Grid.ofRows
private theorem box27686_30_gram1610_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1610_run32 0 0 3 7 (86332350202833) false = box27686_30_gram1610_left := by decide +kernel

private def box27686_30_gram1610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1610_run32 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram1610_right : Option (Grid 12) := box27686_30_gram1610_rightRows.map Grid.ofRows
private theorem box27686_30_gram1610_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1610_run32 0 0 3 7 (86332350202833) true = box27686_30_gram1610_right := by decide +kernel

private def box27686_30_gram1611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1610_left.bind (run row27686Orientation.signs 21 0xb490b48090b8b0988073b06287a16087b2858593857382735273817380737653b2536072537170313270))).map Grid.toRows)
private def box27686_30_gram1611_run0 : Option (Grid 12) := box27686_30_gram1611_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1611_run0_eq : (box27686_30_gram1610_left.bind (run row27686Orientation.signs 21 0xb490b48090b8b0988073b06287a16087b2858593857382735273817380737653b2536072537170313270)) = box27686_30_gram1611_run0 := by decide +kernel

private theorem box27686_30_gram1611_run : box27686_30_gram1610_left.bind (run row27686Orientation.signs 21 0xb490b48090b8b0988073b06287a16087b2858593857382735273817380737653b2536072537170313270) = box27686_30_gram1611_run0 :=
  box27686_30_gram1611_run0_eq

def box27686_30_gram1611 : Tree 12 := .close 21 0xb490b48090b8b0988073b06287a16087b2858593857382735273817380737653b2536072537170313270
private theorem box27686_30_gram1611_checked : box27686_30_gram1611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1610_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1611_run (by decide +kernel)

private def box27686_30_gram1612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1610_right.bind (run row27686Orientation.signs 32 0x80b990b898b6b06298409640864096b8608764a5b2858073a6537653b25387a184a1408184906370327098408640b3a882735273817380736072a37170313270))).map Grid.toRows)
private def box27686_30_gram1612_run0 : Option (Grid 12) := box27686_30_gram1612_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1612_run0_eq : (box27686_30_gram1610_right.bind (run row27686Orientation.signs 32 0x80b990b898b6b06298409640864096b8608764a5b2858073a6537653b25387a184a1408184906370327098408640b3a882735273817380736072a37170313270)) = box27686_30_gram1612_run0 := by decide +kernel

private theorem box27686_30_gram1612_run : box27686_30_gram1610_right.bind (run row27686Orientation.signs 32 0x80b990b898b6b06298409640864096b8608764a5b2858073a6537653b25387a184a1408184906370327098408640b3a882735273817380736072a37170313270) = box27686_30_gram1612_run0 :=
  box27686_30_gram1612_run0_eq

def box27686_30_gram1612 : Tree 12 := .close 32 0x80b990b898b6b06298409640864096b8608764a5b2858073a6537653b25387a184a1408184906370327098408640b3a882735273817380736072a37170313270
private theorem box27686_30_gram1612_checked : box27686_30_gram1612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1610_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1612_run (by decide +kernel)

def box27686_30_gram1610 : Tree 12 := .split 38 0xb586957485939783754198408640608764a5a653765384a1408154715371a4519541754184906370b3a860879574918385735273817380737653607287a175a154a1a471a371537175417031 3 7 (86332350202833) box27686_30_gram1611 box27686_30_gram1612
private theorem box27686_30_gram1610_checked : box27686_30_gram1610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1608_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1610_run box27686_30_gram1610_left_eq box27686_30_gram1610_right_eq box27686_30_gram1611_checked box27686_30_gram1612_checked

def box27686_30_gram1608 : Tree 12 := .split 25 0x8490984097834081984084a14081849098404081b08381738073637287a184a1b3a884a78173765387a175a1a471a371a451 1 7 (-40828986136859) box27686_30_gram1609 box27686_30_gram1610
private theorem box27686_30_gram1608_checked : box27686_30_gram1608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1607_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1608_run box27686_30_gram1608_left_eq box27686_30_gram1608_right_eq box27686_30_gram1609_checked box27686_30_gram1610_checked

private def box27686_30_gram1613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1607_right.bind (run row27686Orientation.signs 8 0x84739783637298308073765387a175a1))).map Grid.toRows)
private def box27686_30_gram1613_run0 : Option (Grid 12) := box27686_30_gram1613_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1613_run0_eq : (box27686_30_gram1607_right.bind (run row27686Orientation.signs 8 0x84739783637298308073765387a175a1)) = box27686_30_gram1613_run0 := by decide +kernel

private theorem box27686_30_gram1613_run : box27686_30_gram1607_right.bind (run row27686Orientation.signs 8 0x84739783637298308073765387a175a1) = box27686_30_gram1613_run0 :=
  box27686_30_gram1613_run0_eq

private def box27686_30_gram1613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1613_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram1613_left : Option (Grid 12) := box27686_30_gram1613_leftRows.map Grid.ofRows
private theorem box27686_30_gram1613_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1613_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram1613_left := by decide +kernel

private def box27686_30_gram1613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1613_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram1613_right : Option (Grid 12) := box27686_30_gram1613_rightRows.map Grid.ofRows
private theorem box27686_30_gram1613_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1613_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram1613_right := by decide +kernel

private def box27686_30_gram1614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1613_left.bind (run row27686Orientation.signs 22 0x8174817387a18490984081938173807387a140818471903184909174918391738173807387a184a1a4717031))).map Grid.toRows)
private def box27686_30_gram1614_run0 : Option (Grid 12) := box27686_30_gram1614_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1614_run0_eq : (box27686_30_gram1613_left.bind (run row27686Orientation.signs 22 0x8174817387a18490984081938173807387a140818471903184909174918391738173807387a184a1a4717031)) = box27686_30_gram1614_run0 := by decide +kernel

private theorem box27686_30_gram1614_run : box27686_30_gram1613_left.bind (run row27686Orientation.signs 22 0x8174817387a18490984081938173807387a140818471903184909174918391738173807387a184a1a4717031) = box27686_30_gram1614_run0 :=
  box27686_30_gram1614_run0_eq

def box27686_30_gram1614 : Tree 12 := .close 22 0x8174817387a18490984081938173807387a140818471903184909174918391738173807387a184a1a4717031
private theorem box27686_30_gram1614_checked : box27686_30_gram1614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1613_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1614_run (by decide +kernel)

private def box27686_30_gram1615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1613_right.bind (run row27686Orientation.signs 11 0x8473917387a143906375817375a1a471547140717031))).map Grid.toRows)
private def box27686_30_gram1615_run0 : Option (Grid 12) := box27686_30_gram1615_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1615_run0_eq : (box27686_30_gram1613_right.bind (run row27686Orientation.signs 11 0x8473917387a143906375817375a1a471547140717031)) = box27686_30_gram1615_run0 := by decide +kernel

private theorem box27686_30_gram1615_run : box27686_30_gram1613_right.bind (run row27686Orientation.signs 11 0x8473917387a143906375817375a1a471547140717031) = box27686_30_gram1615_run0 :=
  box27686_30_gram1615_run0_eq

private def box27686_30_gram1615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1615_run0 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram1615_left : Option (Grid 12) := box27686_30_gram1615_leftRows.map Grid.ofRows
private theorem box27686_30_gram1615_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1615_run0 0 0 3 7 (86332350202833) false = box27686_30_gram1615_left := by decide +kernel

private def box27686_30_gram1615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1615_run0 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram1615_right : Option (Grid 12) := box27686_30_gram1615_rightRows.map Grid.ofRows
private theorem box27686_30_gram1615_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1615_run0 0 0 3 7 (86332350202833) true = box27686_30_gram1615_right := by decide +kernel

private def box27686_30_gram1616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1615_left.bind (run row27686Orientation.signs 32 0x918398b0b098b06298316087b2858073b253b58686738573827376326387763287a185a16387763263878173763287a163878173763287a16370638760879183b0838673527381738073763287a18571637032709830b3a9b3a8a974a983978381738073607376536072a37153717031))).map Grid.toRows)
private def box27686_30_gram1616_run0 : Option (Grid 12) := box27686_30_gram1616_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1616_run0_eq : (box27686_30_gram1615_left.bind (run row27686Orientation.signs 32 0x918398b0b098b06298316087b2858073b253b58686738573827376326387763287a185a16387763263878173763287a163878173763287a16370638760879183b0838673527381738073763287a18571637032709830b3a9b3a8a974a983978381738073607376536072a37153717031)) = box27686_30_gram1616_run0 := by decide +kernel

private def box27686_30_gram1616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1616_run0.bind (run row27686Orientation.signs 24 0x918398b0b098b06298316087b2858073b253b58686738573827376326387763287a185a16387763263878173763287a1))).map Grid.toRows)
private def box27686_30_gram1616_run32 : Option (Grid 12) := box27686_30_gram1616_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1616_run32_eq : (box27686_30_gram1616_run0.bind (run row27686Orientation.signs 24 0x918398b0b098b06298316087b2858073b253b58686738573827376326387763287a185a16387763263878173763287a1)) = box27686_30_gram1616_run32 := by decide +kernel

private theorem box27686_30_gram1616_run : box27686_30_gram1615_left.bind (run row27686Orientation.signs 56 0x918398b0b098b06298316087b2858073b253b58686738573827376326387763287a185a16387763263878173763287a163878173763287a16370638760879183b0838673527381738073763287a18571637032709830b3a9b3a8a974a983978381738073607376536072a37153717031) = box27686_30_gram1616_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x918398b0b098b06298316087b2858073b253b58686738573827376326387763287a185a16387763263878173763287a163878173763287a16370638760879183b0838673527381738073763287a18571637032709830b3a9b3a8a974a983978381738073607376536072a37153717031 box27686_30_gram1616_run0_eq (box27686_30_gram1616_run32_eq)

def box27686_30_gram1616 : Tree 12 := .close 56 0x918398b0b098b06298316087b2858073b253b58686738573827376326387763287a185a16387763263878173763287a163878173763287a16370638760879183b0838673527381738073763287a18571637032709830b3a9b3a8a974a983978381738073607376536072a37153717031
private theorem box27686_30_gram1616_checked : box27686_30_gram1616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1615_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1616_run (by decide +kernel)

private def box27686_30_gram1617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1615_right.bind (run row27686Orientation.signs 32 0x8173b58684908640608764a5a9748073a6539253763285a1a0814081a6718571a2719541849063706087763287a184a1637032709830b0a86375a983b78397839183527381732173a0738073607376536072a371537170313270))).map Grid.toRows)
private def box27686_30_gram1617_run0 : Option (Grid 12) := box27686_30_gram1617_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1617_run0_eq : (box27686_30_gram1615_right.bind (run row27686Orientation.signs 32 0x8173b58684908640608764a5a9748073a6539253763285a1a0814081a6718571a2719541849063706087763287a184a1637032709830b0a86375a983b78397839183527381732173a0738073607376536072a371537170313270)) = box27686_30_gram1617_run0 := by decide +kernel

private def box27686_30_gram1617_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1617_run0.bind (run row27686Orientation.signs 13 0x8173b58684908640608764a5a9748073a6539253763285a1a081))).map Grid.toRows)
private def box27686_30_gram1617_run32 : Option (Grid 12) := box27686_30_gram1617_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1617_run32_eq : (box27686_30_gram1617_run0.bind (run row27686Orientation.signs 13 0x8173b58684908640608764a5a9748073a6539253763285a1a081)) = box27686_30_gram1617_run32 := by decide +kernel

private theorem box27686_30_gram1617_run : box27686_30_gram1615_right.bind (run row27686Orientation.signs 45 0x8173b58684908640608764a5a9748073a6539253763285a1a0814081a6718571a2719541849063706087763287a184a1637032709830b0a86375a983b78397839183527381732173a0738073607376536072a371537170313270) = box27686_30_gram1617_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x8173b58684908640608764a5a9748073a6539253763285a1a0814081a6718571a2719541849063706087763287a184a1637032709830b0a86375a983b78397839183527381732173a0738073607376536072a371537170313270 box27686_30_gram1617_run0_eq (box27686_30_gram1617_run32_eq)

private def box27686_30_gram1617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1617_run32 0 0 1 10 (46717412679449) false).map Grid.toRows)
private def box27686_30_gram1617_left : Option (Grid 12) := box27686_30_gram1617_leftRows.map Grid.ofRows
private theorem box27686_30_gram1617_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1617_run32 0 0 1 10 (46717412679449) false = box27686_30_gram1617_left := by decide +kernel

private def box27686_30_gram1617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1617_run32 0 0 1 10 (46717412679449) true).map Grid.toRows)
private def box27686_30_gram1617_right : Option (Grid 12) := box27686_30_gram1617_rightRows.map Grid.ofRows
private theorem box27686_30_gram1617_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1617_run32 0 0 1 10 (46717412679449) true = box27686_30_gram1617_right := by decide +kernel

private def box27686_30_gram1618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1617_left.bind (run row27686Orientation.signs 32 0xb490b48090b8b0988073b06287a184a1408198406087b28585738273527381738073b253763287a185a184a140815371a451b3a8b5866375857375a184a154a1))).map Grid.toRows)
private def box27686_30_gram1618_run0 : Option (Grid 12) := box27686_30_gram1618_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1618_run0_eq : (box27686_30_gram1617_left.bind (run row27686Orientation.signs 32 0xb490b48090b8b0988073b06287a184a1408198406087b28585738273527381738073b253763287a185a184a140815371a451b3a8b5866375857375a184a154a1)) = box27686_30_gram1618_run0 := by decide +kernel

private theorem box27686_30_gram1618_run : box27686_30_gram1617_left.bind (run row27686Orientation.signs 32 0xb490b48090b8b0988073b06287a184a1408198406087b28585738273527381738073b253763287a185a184a140815371a451b3a8b5866375857375a184a154a1) = box27686_30_gram1618_run0 :=
  box27686_30_gram1618_run0_eq

def box27686_30_gram1618 : Tree 12 := .close 32 0xb490b48090b8b0988073b06287a184a1408198406087b28585738273527381738073b253763287a185a184a140815371a451b3a8b5866375857375a184a154a1
private theorem box27686_30_gram1618_checked : box27686_30_gram1618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1617_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1618_run (by decide +kernel)

private def box27686_30_gram1619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1617_right.bind (run row27686Orientation.signs 29 0x908398b0b062b0986087b2858573827352738073763287a185a15371983163a8b297b586b785a67597838573817387a185a175a1b78192a08640))).map Grid.toRows)
private def box27686_30_gram1619_run0 : Option (Grid 12) := box27686_30_gram1619_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1619_run0_eq : (box27686_30_gram1617_right.bind (run row27686Orientation.signs 29 0x908398b0b062b0986087b2858573827352738073763287a185a15371983163a8b297b586b785a67597838573817387a185a175a1b78192a08640)) = box27686_30_gram1619_run0 := by decide +kernel

private theorem box27686_30_gram1619_run : box27686_30_gram1617_right.bind (run row27686Orientation.signs 29 0x908398b0b062b0986087b2858573827352738073763287a185a15371983163a8b297b586b785a67597838573817387a185a175a1b78192a08640) = box27686_30_gram1619_run0 :=
  box27686_30_gram1619_run0_eq

def box27686_30_gram1619 : Tree 12 := .close 29 0x908398b0b062b0986087b2858573827352738073763287a185a15371983163a8b297b586b785a67597838573817387a185a175a1b78192a08640
private theorem box27686_30_gram1619_checked : box27686_30_gram1619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1617_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1619_run (by decide +kernel)

def box27686_30_gram1617 : Tree 12 := .split 45 0x8173b58684908640608764a5a9748073a6539253763285a1a0814081a6718571a2719541849063706087763287a184a1637032709830b0a86375a983b78397839183527381732173a0738073607376536072a371537170313270 1 10 (46717412679449) box27686_30_gram1618 box27686_30_gram1619
private theorem box27686_30_gram1617_checked : box27686_30_gram1617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1615_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1617_run box27686_30_gram1617_left_eq box27686_30_gram1617_right_eq box27686_30_gram1618_checked box27686_30_gram1619_checked

def box27686_30_gram1615 : Tree 12 := .split 11 0x8473917387a143906375817375a1a471547140717031 3 7 (86332350202833) box27686_30_gram1616 box27686_30_gram1617
private theorem box27686_30_gram1615_checked : box27686_30_gram1615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1613_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1615_run box27686_30_gram1615_left_eq box27686_30_gram1615_right_eq box27686_30_gram1616_checked box27686_30_gram1617_checked

def box27686_30_gram1613 : Tree 12 := .split 8 0x84739783637298308073765387a175a1 1 7 (-40828986136859) box27686_30_gram1614 box27686_30_gram1615
private theorem box27686_30_gram1613_checked : box27686_30_gram1613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1607_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1613_run box27686_30_gram1613_left_eq box27686_30_gram1613_right_eq box27686_30_gram1614_checked box27686_30_gram1615_checked

def box27686_30_gram1607 : Tree 12 := .split 4 0x9273327091737031 1 10 (41103732437500) box27686_30_gram1608 box27686_30_gram1613
private theorem box27686_30_gram1607_checked : box27686_30_gram1607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1595_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1607_run box27686_30_gram1607_left_eq box27686_30_gram1607_right_eq box27686_30_gram1608_checked box27686_30_gram1613_checked

def box27686_30_gram1595 : Tree 12 := .split 0 0x0 3 7 (80466550703160) box27686_30_gram1596 box27686_30_gram1607
private theorem box27686_30_gram1595_checked : box27686_30_gram1595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1593_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1595_run box27686_30_gram1595_left_eq box27686_30_gram1595_right_eq box27686_30_gram1596_checked box27686_30_gram1607_checked

def box27686_30_gram1593 : Tree 12 := .split 6 0x8490849397839830807387a1 1 7 (-51781600320115) box27686_30_gram1594 box27686_30_gram1595
theorem box27686_30_gram1593_checked : box27686_30_gram1593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1592_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1593_run box27686_30_gram1593_left_eq box27686_30_gram1593_right_eq box27686_30_gram1594_checked box27686_30_gram1595_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
