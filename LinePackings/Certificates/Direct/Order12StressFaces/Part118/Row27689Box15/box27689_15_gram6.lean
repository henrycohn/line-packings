module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.Bounds

/-! # Gram checks for row 27689 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram5_left.bind (run row27689Orientation.signs 9 0x43b943519541b4815471b38775a3b1939173))).map Grid.toRows)
private def box27689_15_gram6_run0 : Option (Grid 12) := box27689_15_gram6_run0Rows.map Grid.ofRows
private theorem box27689_15_gram6_run0_eq : (box27689_15_gram5_left.bind (run row27689Orientation.signs 9 0x43b943519541b4815471b38775a3b1939173)) = box27689_15_gram6_run0 := by decide +kernel

private theorem box27689_15_gram6_run : box27689_15_gram5_left.bind (run row27689Orientation.signs 9 0x43b943519541b4815471b38775a3b1939173) = box27689_15_gram6_run0 :=
  box27689_15_gram6_run0_eq

private def box27689_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram6_run0 0 0 1 7 (-93937178324863) false).map Grid.toRows)
private def box27689_15_gram6_left : Option (Grid 12) := box27689_15_gram6_leftRows.map Grid.ofRows
private theorem box27689_15_gram6_left_eq : splitChild? row27689Orientation.signs box27689_15_gram6_run0 0 0 1 7 (-93937178324863) false = box27689_15_gram6_left := by decide +kernel

private def box27689_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram6_run0 0 0 1 7 (-93937178324863) true).map Grid.toRows)
private def box27689_15_gram6_right : Option (Grid 12) := box27689_15_gram6_rightRows.map Grid.ofRows
private theorem box27689_15_gram6_right_eq : splitChild? row27689Orientation.signs box27689_15_gram6_run0 0 0 1 7 (-93937178324863) true = box27689_15_gram6_right := by decide +kernel

private def box27689_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram6_left.bind (run row27689Orientation.signs 7 0xb49097b4b0734031b18743717031))).map Grid.toRows)
private def box27689_15_gram7_run0 : Option (Grid 12) := box27689_15_gram7_run0Rows.map Grid.ofRows
private theorem box27689_15_gram7_run0_eq : (box27689_15_gram6_left.bind (run row27689Orientation.signs 7 0xb49097b4b0734031b18743717031)) = box27689_15_gram7_run0 := by decide +kernel

private theorem box27689_15_gram7_run : box27689_15_gram6_left.bind (run row27689Orientation.signs 7 0xb49097b4b0734031b18743717031) = box27689_15_gram7_run0 :=
  box27689_15_gram7_run0_eq

private def box27689_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram7_run0 0 0 3 7 (44750444456426) false).map Grid.toRows)
private def box27689_15_gram7_left : Option (Grid 12) := box27689_15_gram7_leftRows.map Grid.ofRows
private theorem box27689_15_gram7_left_eq : splitChild? row27689Orientation.signs box27689_15_gram7_run0 0 0 3 7 (44750444456426) false = box27689_15_gram7_left := by decide +kernel

private def box27689_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram7_run0 0 0 3 7 (44750444456426) true).map Grid.toRows)
private def box27689_15_gram7_right : Option (Grid 12) := box27689_15_gram7_rightRows.map Grid.ofRows
private theorem box27689_15_gram7_right_eq : splitChild? row27689Orientation.signs box27689_15_gram7_run0 0 0 3 7 (44750444456426) true = box27689_15_gram7_right := by decide +kernel

private def box27689_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram7_left.bind (run row27689Orientation.signs 17 0xb397b387b793b341974070b4b174b493b0839043403143b9b387b783807343717031))).map Grid.toRows)
private def box27689_15_gram8_run0 : Option (Grid 12) := box27689_15_gram8_run0Rows.map Grid.ofRows
private theorem box27689_15_gram8_run0_eq : (box27689_15_gram7_left.bind (run row27689Orientation.signs 17 0xb397b387b793b341974070b4b174b493b0839043403143b9b387b783807343717031)) = box27689_15_gram8_run0 := by decide +kernel

private theorem box27689_15_gram8_run : box27689_15_gram7_left.bind (run row27689Orientation.signs 17 0xb397b387b793b341974070b4b174b493b0839043403143b9b387b783807343717031) = box27689_15_gram8_run0 :=
  box27689_15_gram8_run0_eq

def box27689_15_gram8 : Tree 12 := .close 17 0xb397b387b793b341974070b4b174b493b0839043403143b9b387b783807343717031
private theorem box27689_15_gram8_checked : box27689_15_gram8.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box27689_15_gram8_run (by decide +kernel)

private def box27689_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram7_right.bind (run row27689Orientation.signs 27 0xb174b490b083b073403143b9b387b781b174b49075a3b083b0738073537170515031403143b9b38775a3537175a3a387507375317031))).map Grid.toRows)
private def box27689_15_gram9_run0 : Option (Grid 12) := box27689_15_gram9_run0Rows.map Grid.ofRows
private theorem box27689_15_gram9_run0_eq : (box27689_15_gram7_right.bind (run row27689Orientation.signs 27 0xb174b490b083b073403143b9b387b781b174b49075a3b083b0738073537170515031403143b9b38775a3537175a3a387507375317031)) = box27689_15_gram9_run0 := by decide +kernel

private theorem box27689_15_gram9_run : box27689_15_gram7_right.bind (run row27689Orientation.signs 27 0xb174b490b083b073403143b9b387b781b174b49075a3b083b0738073537170515031403143b9b38775a3537175a3a387507375317031) = box27689_15_gram9_run0 :=
  box27689_15_gram9_run0_eq

private def box27689_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram9_run0 0 0 1 7 (-104613979386740) false).map Grid.toRows)
private def box27689_15_gram9_left : Option (Grid 12) := box27689_15_gram9_leftRows.map Grid.ofRows
private theorem box27689_15_gram9_left_eq : splitChild? row27689Orientation.signs box27689_15_gram9_run0 0 0 1 7 (-104613979386740) false = box27689_15_gram9_left := by decide +kernel

private def box27689_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram9_run0 0 0 1 7 (-104613979386740) true).map Grid.toRows)
private def box27689_15_gram9_right : Option (Grid 12) := box27689_15_gram9_rightRows.map Grid.ofRows
private theorem box27689_15_gram9_right_eq : splitChild? row27689Orientation.signs box27689_15_gram9_run0 0 0 1 7 (-104613979386740) true = box27689_15_gram9_right := by decide +kernel

private def box27689_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram9_left.bind (run row27689Orientation.signs 18 0x543143b9b4a8b387a4758475b39475a3ba738573b7818571b47154715371437175315431))).map Grid.toRows)
private def box27689_15_gram10_run0 : Option (Grid 12) := box27689_15_gram10_run0Rows.map Grid.ofRows
private theorem box27689_15_gram10_run0_eq : (box27689_15_gram9_left.bind (run row27689Orientation.signs 18 0x543143b9b4a8b387a4758475b39475a3ba738573b7818571b47154715371437175315431)) = box27689_15_gram10_run0 := by decide +kernel

private theorem box27689_15_gram10_run : box27689_15_gram9_left.bind (run row27689Orientation.signs 18 0x543143b9b4a8b387a4758475b39475a3ba738573b7818571b47154715371437175315431) = box27689_15_gram10_run0 :=
  box27689_15_gram10_run0_eq

def box27689_15_gram10 : Tree 12 := .close 18 0x543143b9b4a8b387a4758475b39475a3ba738573b7818571b47154715371437175315431
private theorem box27689_15_gram10_checked : box27689_15_gram10.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box27689_15_gram10_run (by decide +kernel)

private def box27689_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram9_right.bind (run row27689Orientation.signs 16 0x417343b9b397b387b781b4719740b1744031b490b187b0838173807343717031))).map Grid.toRows)
private def box27689_15_gram11_run0 : Option (Grid 12) := box27689_15_gram11_run0Rows.map Grid.ofRows
private theorem box27689_15_gram11_run0_eq : (box27689_15_gram9_right.bind (run row27689Orientation.signs 16 0x417343b9b397b387b781b4719740b1744031b490b187b0838173807343717031)) = box27689_15_gram11_run0 := by decide +kernel

private theorem box27689_15_gram11_run : box27689_15_gram9_right.bind (run row27689Orientation.signs 16 0x417343b9b397b387b781b4719740b1744031b490b187b0838173807343717031) = box27689_15_gram11_run0 :=
  box27689_15_gram11_run0_eq

def box27689_15_gram11 : Tree 12 := .close 16 0x417343b9b397b387b781b4719740b1744031b490b187b0838173807343717031
private theorem box27689_15_gram11_checked : box27689_15_gram11.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box27689_15_gram11_run (by decide +kernel)

def box27689_15_gram9 : Tree 12 := .split 27 0xb174b490b083b073403143b9b387b781b174b49075a3b083b0738073537170515031403143b9b38775a3537175a3a387507375317031 1 7 (-104613979386740) box27689_15_gram10 box27689_15_gram11
private theorem box27689_15_gram9_checked : box27689_15_gram9.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram9_run box27689_15_gram9_left_eq box27689_15_gram9_right_eq box27689_15_gram10_checked box27689_15_gram11_checked

def box27689_15_gram7 : Tree 12 := .split 7 0xb49097b4b0734031b18743717031 3 7 (44750444456426) box27689_15_gram8 box27689_15_gram9
private theorem box27689_15_gram7_checked : box27689_15_gram7.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram7_run box27689_15_gram7_left_eq box27689_15_gram7_right_eq box27689_15_gram8_checked box27689_15_gram9_checked

private def box27689_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram6_right.bind (run row27689Orientation.signs 4 0xa087b49343717031))).map Grid.toRows)
private def box27689_15_gram12_run0 : Option (Grid 12) := box27689_15_gram12_run0Rows.map Grid.ofRows
private theorem box27689_15_gram12_run0_eq : (box27689_15_gram6_right.bind (run row27689Orientation.signs 4 0xa087b49343717031)) = box27689_15_gram12_run0 := by decide +kernel

private theorem box27689_15_gram12_run : box27689_15_gram6_right.bind (run row27689Orientation.signs 4 0xa087b49343717031) = box27689_15_gram12_run0 :=
  box27689_15_gram12_run0_eq

private def box27689_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram12_run0 0 0 3 7 (44750444456426) false).map Grid.toRows)
private def box27689_15_gram12_left : Option (Grid 12) := box27689_15_gram12_leftRows.map Grid.ofRows
private theorem box27689_15_gram12_left_eq : splitChild? row27689Orientation.signs box27689_15_gram12_run0 0 0 3 7 (44750444456426) false = box27689_15_gram12_left := by decide +kernel

private def box27689_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram12_run0 0 0 3 7 (44750444456426) true).map Grid.toRows)
private def box27689_15_gram12_right : Option (Grid 12) := box27689_15_gram12_rightRows.map Grid.ofRows
private theorem box27689_15_gram12_right_eq : splitChild? row27689Orientation.signs box27689_15_gram12_run0 0 0 3 7 (44750444456426) true = box27689_15_gram12_right := by decide +kernel

private def box27689_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram12_left.bind (run row27689Orientation.signs 13 0x3174714343b9b387b490b783b0839043403143b9b38780734371))).map Grid.toRows)
private def box27689_15_gram13_run0 : Option (Grid 12) := box27689_15_gram13_run0Rows.map Grid.ofRows
private theorem box27689_15_gram13_run0_eq : (box27689_15_gram12_left.bind (run row27689Orientation.signs 13 0x3174714343b9b387b490b783b0839043403143b9b38780734371)) = box27689_15_gram13_run0 := by decide +kernel

private theorem box27689_15_gram13_run : box27689_15_gram12_left.bind (run row27689Orientation.signs 13 0x3174714343b9b387b490b783b0839043403143b9b38780734371) = box27689_15_gram13_run0 :=
  box27689_15_gram13_run0_eq

def box27689_15_gram13 : Tree 12 := .close 13 0x3174714343b9b387b490b783b0839043403143b9b38780734371
private theorem box27689_15_gram13_checked : box27689_15_gram13.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box27689_15_gram13_run (by decide +kernel)

private def box27689_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram12_right.bind (run row27689Orientation.signs 2 0x97b4a387))).map Grid.toRows)
private def box27689_15_gram14_run0 : Option (Grid 12) := box27689_15_gram14_run0Rows.map Grid.ofRows
private theorem box27689_15_gram14_run0_eq : (box27689_15_gram12_right.bind (run row27689Orientation.signs 2 0x97b4a387)) = box27689_15_gram14_run0 := by decide +kernel

private theorem box27689_15_gram14_run : box27689_15_gram12_right.bind (run row27689Orientation.signs 2 0x97b4a387) = box27689_15_gram14_run0 :=
  box27689_15_gram14_run0_eq

private def box27689_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram14_run0 0 0 1 7 (-83260377262986) false).map Grid.toRows)
private def box27689_15_gram14_left : Option (Grid 12) := box27689_15_gram14_leftRows.map Grid.ofRows
private theorem box27689_15_gram14_left_eq : splitChild? row27689Orientation.signs box27689_15_gram14_run0 0 0 1 7 (-83260377262986) false = box27689_15_gram14_left := by decide +kernel

private def box27689_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram14_run0 0 0 1 7 (-83260377262986) true).map Grid.toRows)
private def box27689_15_gram14_right : Option (Grid 12) := box27689_15_gram14_rightRows.map Grid.ofRows
private theorem box27689_15_gram14_right_eq : splitChild? row27689Orientation.signs box27689_15_gram14_run0 0 0 1 7 (-83260377262986) true = box27689_15_gram14_right := by decide +kernel

private def box27689_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram14_left.bind (run row27689Orientation.signs 22 0xb387648575a3b781857154715371b17475a353715431b4908471403175a3b083817380738671537143717031))).map Grid.toRows)
private def box27689_15_gram15_run0 : Option (Grid 12) := box27689_15_gram15_run0Rows.map Grid.ofRows
private theorem box27689_15_gram15_run0_eq : (box27689_15_gram14_left.bind (run row27689Orientation.signs 22 0xb387648575a3b781857154715371b17475a353715431b4908471403175a3b083817380738671537143717031)) = box27689_15_gram15_run0 := by decide +kernel

private theorem box27689_15_gram15_run : box27689_15_gram14_left.bind (run row27689Orientation.signs 22 0xb387648575a3b781857154715371b17475a353715431b4908471403175a3b083817380738671537143717031) = box27689_15_gram15_run0 :=
  box27689_15_gram15_run0_eq

private def box27689_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram15_run0 0 0 3 7 (50248724896193) false).map Grid.toRows)
private def box27689_15_gram15_left : Option (Grid 12) := box27689_15_gram15_leftRows.map Grid.ofRows
private theorem box27689_15_gram15_left_eq : splitChild? row27689Orientation.signs box27689_15_gram15_run0 0 0 3 7 (50248724896193) false = box27689_15_gram15_left := by decide +kernel

private def box27689_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram15_run0 0 0 3 7 (50248724896193) true).map Grid.toRows)
private def box27689_15_gram15_right : Option (Grid 12) := box27689_15_gram15_rightRows.map Grid.ofRows
private theorem box27689_15_gram15_right_eq : splitChild? row27689Orientation.signs box27689_15_gram15_run0 0 0 3 7 (50248724896193) true = box27689_15_gram15_right := by decide +kernel

private def box27689_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram15_left.bind (run row27689Orientation.signs 30 0xb394b493b47143b9b397b387b174b793b173b781b4909740b397b387b394b174b0839043b7814031b490974043b9b387b08381738073904343717031))).map Grid.toRows)
private def box27689_15_gram16_run0 : Option (Grid 12) := box27689_15_gram16_run0Rows.map Grid.ofRows
private theorem box27689_15_gram16_run0_eq : (box27689_15_gram15_left.bind (run row27689Orientation.signs 30 0xb394b493b47143b9b397b387b174b793b173b781b4909740b397b387b394b174b0839043b7814031b490974043b9b387b08381738073904343717031)) = box27689_15_gram16_run0 := by decide +kernel

private theorem box27689_15_gram16_run : box27689_15_gram15_left.bind (run row27689Orientation.signs 30 0xb394b493b47143b9b397b387b174b793b173b781b4909740b397b387b394b174b0839043b7814031b490974043b9b387b08381738073904343717031) = box27689_15_gram16_run0 :=
  box27689_15_gram16_run0_eq

def box27689_15_gram16 : Tree 12 := .close 30 0xb394b493b47143b9b397b387b174b793b173b781b4909740b397b387b394b174b0839043b7814031b490974043b9b387b08381738073904343717031
private theorem box27689_15_gram16_checked : box27689_15_gram16.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box27689_15_gram16_run (by decide +kernel)

private def box27689_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram15_right.bind (run row27689Orientation.signs 32 0x7063637260727062763276b163b932b7b39761a5b174968360839873a673b1736372763286b176b1b781b261b490974063b932b7b397b38761a5b17496a3b0839083a9739873a673b173a6536372b072763276b1b781b261a9b0b490974063b9b397b38796856175b17498b397a375a390a3b083a97395738573b173763286b176b1b7815371a9b0b490974063b9b397b38795b6b58696856185b17498b375a390a3b083a97395738573b17386b1b78153714031a9b0b4909840974084a743a7b397ba87b38795b6b58696856185b17475a3b083a97395738573b173907386b1b781b5719571a4715371403132a0b49098409740914043a7b3876175b17475a3b083ba73b173a1732173a0739043b7817681a471847153714031b4903270b387a387a1876185618475a3b08398738573817380739043537143717031))).map Grid.toRows)
private def box27689_15_gram17_run0 : Option (Grid 12) := box27689_15_gram17_run0Rows.map Grid.ofRows
private theorem box27689_15_gram17_run0_eq : (box27689_15_gram15_right.bind (run row27689Orientation.signs 32 0x7063637260727062763276b163b932b7b39761a5b174968360839873a673b1736372763286b176b1b781b261b490974063b932b7b397b38761a5b17496a3b0839083a9739873a673b173a6536372b072763276b1b781b261a9b0b490974063b9b397b38796856175b17498b397a375a390a3b083a97395738573b173763286b176b1b7815371a9b0b490974063b9b397b38795b6b58696856185b17498b375a390a3b083a97395738573b17386b1b78153714031a9b0b4909840974084a743a7b397ba87b38795b6b58696856185b17475a3b083a97395738573b173907386b1b781b5719571a4715371403132a0b49098409740914043a7b3876175b17475a3b083ba73b173a1732173a0739043b7817681a471847153714031b4903270b387a387a1876185618475a3b08398738573817380739043537143717031)) = box27689_15_gram17_run0 := by decide +kernel

private def box27689_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram17_run0.bind (run row27689Orientation.signs 32 0x7063637260727062763276b163b932b7b39761a5b174968360839873a673b1736372763286b176b1b781b261b490974063b932b7b397b38761a5b17496a3b0839083a9739873a673b173a6536372b072763276b1b781b261a9b0b490974063b9b397b38796856175b17498b397a375a390a3b083a97395738573b173763286b176b1b7815371a9b0b490974063b9b397b38795b6b58696856185b17498b375a390a3b083a97395738573b17386b1b78153714031a9b0b4909840974084a743a7b397ba87b38795b6b58696856185b17475a3b083a97395738573b173907386b1b781b5719571a4715371403132a0b49098409740914043a7b3876175))).map Grid.toRows)
private def box27689_15_gram17_run32 : Option (Grid 12) := box27689_15_gram17_run32Rows.map Grid.ofRows
private theorem box27689_15_gram17_run32_eq : (box27689_15_gram17_run0.bind (run row27689Orientation.signs 32 0x7063637260727062763276b163b932b7b39761a5b174968360839873a673b1736372763286b176b1b781b261b490974063b932b7b397b38761a5b17496a3b0839083a9739873a673b173a6536372b072763276b1b781b261a9b0b490974063b9b397b38796856175b17498b397a375a390a3b083a97395738573b173763286b176b1b7815371a9b0b490974063b9b397b38795b6b58696856185b17498b375a390a3b083a97395738573b17386b1b78153714031a9b0b4909840974084a743a7b397ba87b38795b6b58696856185b17475a3b083a97395738573b173907386b1b781b5719571a4715371403132a0b49098409740914043a7b3876175)) = box27689_15_gram17_run32 := by decide +kernel

private def box27689_15_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram17_run32.bind (run row27689Orientation.signs 32 0x7063637260727062763276b163b932b7b39761a5b174968360839873a673b1736372763286b176b1b781b261b490974063b932b7b397b38761a5b17496a3b0839083a9739873a673b173a6536372b072763276b1b781b261a9b0b490974063b9b397b38796856175b17498b397a375a390a3b083a97395738573b173763286b176b1b7815371a9b0b490974063b9b397b38795b6b58696856185b17498b375a390a3b083a97395738573b17386b1b78153714031a9b0b49098409740))).map Grid.toRows)
private def box27689_15_gram17_run64 : Option (Grid 12) := box27689_15_gram17_run64Rows.map Grid.ofRows
private theorem box27689_15_gram17_run64_eq : (box27689_15_gram17_run32.bind (run row27689Orientation.signs 32 0x7063637260727062763276b163b932b7b39761a5b174968360839873a673b1736372763286b176b1b781b261b490974063b932b7b397b38761a5b17496a3b0839083a9739873a673b173a6536372b072763276b1b781b261a9b0b490974063b9b397b38796856175b17498b397a375a390a3b083a97395738573b173763286b176b1b7815371a9b0b490974063b9b397b38795b6b58696856185b17498b375a390a3b083a97395738573b17386b1b78153714031a9b0b49098409740)) = box27689_15_gram17_run64 := by decide +kernel

private def box27689_15_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram17_run64.bind (run row27689Orientation.signs 32 0x7063637260727062763276b163b932b7b39761a5b174968360839873a673b1736372763286b176b1b781b261b490974063b932b7b397b38761a5b17496a3b0839083a9739873a673b173a6536372b072763276b1b781b261a9b0b490974063b9b397b38796856175b17498b397a375a390a3b083a97395738573b173))).map Grid.toRows)
private def box27689_15_gram17_run96 : Option (Grid 12) := box27689_15_gram17_run96Rows.map Grid.ofRows
private theorem box27689_15_gram17_run96_eq : (box27689_15_gram17_run64.bind (run row27689Orientation.signs 32 0x7063637260727062763276b163b932b7b39761a5b174968360839873a673b1736372763286b176b1b781b261b490974063b932b7b397b38761a5b17496a3b0839083a9739873a673b173a6536372b072763276b1b781b261a9b0b490974063b9b397b38796856175b17498b397a375a390a3b083a97395738573b173)) = box27689_15_gram17_run96 := by decide +kernel

private def box27689_15_gram17_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram17_run96.bind (run row27689Orientation.signs 30 0x7063637260727062763276b163b932b7b39761a5b174968360839873a673b1736372763286b176b1b781b261b490974063b932b7b397b38761a5b174))).map Grid.toRows)
private def box27689_15_gram17_run128 : Option (Grid 12) := box27689_15_gram17_run128Rows.map Grid.ofRows
private theorem box27689_15_gram17_run128_eq : (box27689_15_gram17_run96.bind (run row27689Orientation.signs 30 0x7063637260727062763276b163b932b7b39761a5b174968360839873a673b1736372763286b176b1b781b261b490974063b932b7b397b38761a5b174)) = box27689_15_gram17_run128 := by decide +kernel

private theorem box27689_15_gram17_run : box27689_15_gram15_right.bind (run row27689Orientation.signs 158 0x7063637260727062763276b163b932b7b39761a5b174968360839873a673b1736372763286b176b1b781b261b490974063b932b7b397b38761a5b17496a3b0839083a9739873a673b173a6536372b072763276b1b781b261a9b0b490974063b9b397b38796856175b17498b397a375a390a3b083a97395738573b173763286b176b1b7815371a9b0b490974063b9b397b38795b6b58696856185b17498b375a390a3b083a97395738573b17386b1b78153714031a9b0b4909840974084a743a7b397ba87b38795b6b58696856185b17475a3b083a97395738573b173907386b1b781b5719571a4715371403132a0b49098409740914043a7b3876175b17475a3b083ba73b173a1732173a0739043b7817681a471847153714031b4903270b387a387a1876185618475a3b08398738573817380739043537143717031) = box27689_15_gram17_run128 :=
  run_from_eq row27689Orientation.signs 32 126 0x7063637260727062763276b163b932b7b39761a5b174968360839873a673b1736372763286b176b1b781b261b490974063b932b7b397b38761a5b17496a3b0839083a9739873a673b173a6536372b072763276b1b781b261a9b0b490974063b9b397b38796856175b17498b397a375a390a3b083a97395738573b173763286b176b1b7815371a9b0b490974063b9b397b38795b6b58696856185b17498b375a390a3b083a97395738573b17386b1b78153714031a9b0b4909840974084a743a7b397ba87b38795b6b58696856185b17475a3b083a97395738573b173907386b1b781b5719571a4715371403132a0b49098409740914043a7b3876175b17475a3b083ba73b173a1732173a0739043b7817681a471847153714031b4903270b387a387a1876185618475a3b08398738573817380739043537143717031 box27689_15_gram17_run0_eq (run_from_eq row27689Orientation.signs 32 94 0x7063637260727062763276b163b932b7b39761a5b174968360839873a673b1736372763286b176b1b781b261b490974063b932b7b397b38761a5b17496a3b0839083a9739873a673b173a6536372b072763276b1b781b261a9b0b490974063b9b397b38796856175b17498b397a375a390a3b083a97395738573b173763286b176b1b7815371a9b0b490974063b9b397b38795b6b58696856185b17498b375a390a3b083a97395738573b17386b1b78153714031a9b0b4909840974084a743a7b397ba87b38795b6b58696856185b17475a3b083a97395738573b173907386b1b781b5719571a4715371403132a0b49098409740914043a7b3876175 box27689_15_gram17_run32_eq (run_from_eq row27689Orientation.signs 32 62 0x7063637260727062763276b163b932b7b39761a5b174968360839873a673b1736372763286b176b1b781b261b490974063b932b7b397b38761a5b17496a3b0839083a9739873a673b173a6536372b072763276b1b781b261a9b0b490974063b9b397b38796856175b17498b397a375a390a3b083a97395738573b173763286b176b1b7815371a9b0b490974063b9b397b38795b6b58696856185b17498b375a390a3b083a97395738573b17386b1b78153714031a9b0b49098409740 box27689_15_gram17_run64_eq (run_from_eq row27689Orientation.signs 32 30 0x7063637260727062763276b163b932b7b39761a5b174968360839873a673b1736372763286b176b1b781b261b490974063b932b7b397b38761a5b17496a3b0839083a9739873a673b173a6536372b072763276b1b781b261a9b0b490974063b9b397b38796856175b17498b397a375a390a3b083a97395738573b173 box27689_15_gram17_run96_eq (box27689_15_gram17_run128_eq))))

def box27689_15_gram17 : Tree 12 := .close 158 0x7063637260727062763276b163b932b7b39761a5b174968360839873a673b1736372763286b176b1b781b261b490974063b932b7b397b38761a5b17496a3b0839083a9739873a673b173a6536372b072763276b1b781b261a9b0b490974063b9b397b38796856175b17498b397a375a390a3b083a97395738573b173763286b176b1b7815371a9b0b490974063b9b397b38795b6b58696856185b17498b375a390a3b083a97395738573b17386b1b78153714031a9b0b4909840974084a743a7b397ba87b38795b6b58696856185b17475a3b083a97395738573b173907386b1b781b5719571a4715371403132a0b49098409740914043a7b3876175b17475a3b083ba73b173a1732173a0739043b7817681a471847153714031b4903270b387a387a1876185618475a3b08398738573817380739043537143717031
private theorem box27689_15_gram17_checked : box27689_15_gram17.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box27689_15_gram17_run (by decide +kernel)

def box27689_15_gram15 : Tree 12 := .split 22 0xb387648575a3b781857154715371b17475a353715431b4908471403175a3b083817380738671537143717031 3 7 (50248724896193) box27689_15_gram16 box27689_15_gram17
private theorem box27689_15_gram15_checked : box27689_15_gram15.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram15_run box27689_15_gram15_left_eq box27689_15_gram15_right_eq box27689_15_gram16_checked box27689_15_gram17_checked

private def box27689_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram14_right.bind (run row27689Orientation.signs 10 0x5471b17475a3b4904031b0838073867143717031))).map Grid.toRows)
private def box27689_15_gram18_run0 : Option (Grid 12) := box27689_15_gram18_run0Rows.map Grid.ofRows
private theorem box27689_15_gram18_run0_eq : (box27689_15_gram14_right.bind (run row27689Orientation.signs 10 0x5471b17475a3b4904031b0838073867143717031)) = box27689_15_gram18_run0 := by decide +kernel

private theorem box27689_15_gram18_run : box27689_15_gram14_right.bind (run row27689Orientation.signs 10 0x5471b17475a3b4904031b0838073867143717031) = box27689_15_gram18_run0 :=
  box27689_15_gram18_run0_eq

private def box27689_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram18_run0 0 0 3 7 (50248724896193) false).map Grid.toRows)
private def box27689_15_gram18_left : Option (Grid 12) := box27689_15_gram18_leftRows.map Grid.ofRows
private theorem box27689_15_gram18_left_eq : splitChild? row27689Orientation.signs box27689_15_gram18_run0 0 0 3 7 (50248724896193) false = box27689_15_gram18_left := by decide +kernel

private def box27689_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram18_run0 0 0 3 7 (50248724896193) true).map Grid.toRows)
private def box27689_15_gram18_right : Option (Grid 12) := box27689_15_gram18_rightRows.map Grid.ofRows
private theorem box27689_15_gram18_right_eq : splitChild? row27689Orientation.signs box27689_15_gram18_run0 0 0 3 7 (50248724896193) true = box27689_15_gram18_right := by decide +kernel

private def box27689_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram18_left.bind (run row27689Orientation.signs 32 0xb761762161b721b721b661a521a5b174a673b2736372763276b1b781b261b49063b961b7b38752b696856175b394b17498b375a3b0838573b273b173b0739043763286b176b1b781b571957153414031b4909840974063b943b984a7b3879685618586b4b394b17475a3b08398738573a273b173b07391439043b7819571a4715471537197b032a0b49043b9b387b3946184b17475a3b083a1732173a07391439043b7816481847153414031b49032709840974043b9b387a3876485b394b0838573817380739043537143717031))).map Grid.toRows)
private def box27689_15_gram19_run0 : Option (Grid 12) := box27689_15_gram19_run0Rows.map Grid.ofRows
private theorem box27689_15_gram19_run0_eq : (box27689_15_gram18_left.bind (run row27689Orientation.signs 32 0xb761762161b721b721b661a521a5b174a673b2736372763276b1b781b261b49063b961b7b38752b696856175b394b17498b375a3b0838573b273b173b0739043763286b176b1b781b571957153414031b4909840974063b943b984a7b3879685618586b4b394b17475a3b08398738573a273b173b07391439043b7819571a4715471537197b032a0b49043b9b387b3946184b17475a3b083a1732173a07391439043b7816481847153414031b49032709840974043b9b387a3876485b394b0838573817380739043537143717031)) = box27689_15_gram19_run0 := by decide +kernel

private def box27689_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram19_run0.bind (run row27689Orientation.signs 32 0xb761762161b721b721b661a521a5b174a673b2736372763276b1b781b261b49063b961b7b38752b696856175b394b17498b375a3b0838573b273b173b0739043763286b176b1b781b571957153414031b4909840974063b943b984a7b3879685618586b4b394b17475a3b08398738573a273b173b07391439043b7819571a4715471537197b032a0b49043b9b387))).map Grid.toRows)
private def box27689_15_gram19_run32 : Option (Grid 12) := box27689_15_gram19_run32Rows.map Grid.ofRows
private theorem box27689_15_gram19_run32_eq : (box27689_15_gram19_run0.bind (run row27689Orientation.signs 32 0xb761762161b721b721b661a521a5b174a673b2736372763276b1b781b261b49063b961b7b38752b696856175b394b17498b375a3b0838573b273b173b0739043763286b176b1b781b571957153414031b4909840974063b943b984a7b3879685618586b4b394b17475a3b08398738573a273b173b07391439043b7819571a4715471537197b032a0b49043b9b387)) = box27689_15_gram19_run32 := by decide +kernel

private def box27689_15_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram19_run32.bind (run row27689Orientation.signs 32 0xb761762161b721b721b661a521a5b174a673b2736372763276b1b781b261b49063b961b7b38752b696856175b394b17498b375a3b0838573b273b173b0739043763286b176b1b781b57195715341))).map Grid.toRows)
private def box27689_15_gram19_run64 : Option (Grid 12) := box27689_15_gram19_run64Rows.map Grid.ofRows
private theorem box27689_15_gram19_run64_eq : (box27689_15_gram19_run32.bind (run row27689Orientation.signs 32 0xb761762161b721b721b661a521a5b174a673b2736372763276b1b781b261b49063b961b7b38752b696856175b394b17498b375a3b0838573b273b173b0739043763286b176b1b781b57195715341)) = box27689_15_gram19_run64 := by decide +kernel

private def box27689_15_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram19_run64.bind (run row27689Orientation.signs 7 0xb761762161b721b721b661a521a5))).map Grid.toRows)
private def box27689_15_gram19_run96 : Option (Grid 12) := box27689_15_gram19_run96Rows.map Grid.ofRows
private theorem box27689_15_gram19_run96_eq : (box27689_15_gram19_run64.bind (run row27689Orientation.signs 7 0xb761762161b721b721b661a521a5)) = box27689_15_gram19_run96 := by decide +kernel

private theorem box27689_15_gram19_run : box27689_15_gram18_left.bind (run row27689Orientation.signs 103 0xb761762161b721b721b661a521a5b174a673b2736372763276b1b781b261b49063b961b7b38752b696856175b394b17498b375a3b0838573b273b173b0739043763286b176b1b781b571957153414031b4909840974063b943b984a7b3879685618586b4b394b17475a3b08398738573a273b173b07391439043b7819571a4715471537197b032a0b49043b9b387b3946184b17475a3b083a1732173a07391439043b7816481847153414031b49032709840974043b9b387a3876485b394b0838573817380739043537143717031) = box27689_15_gram19_run96 :=
  run_from_eq row27689Orientation.signs 32 71 0xb761762161b721b721b661a521a5b174a673b2736372763276b1b781b261b49063b961b7b38752b696856175b394b17498b375a3b0838573b273b173b0739043763286b176b1b781b571957153414031b4909840974063b943b984a7b3879685618586b4b394b17475a3b08398738573a273b173b07391439043b7819571a4715471537197b032a0b49043b9b387b3946184b17475a3b083a1732173a07391439043b7816481847153414031b49032709840974043b9b387a3876485b394b0838573817380739043537143717031 box27689_15_gram19_run0_eq (run_from_eq row27689Orientation.signs 32 39 0xb761762161b721b721b661a521a5b174a673b2736372763276b1b781b261b49063b961b7b38752b696856175b394b17498b375a3b0838573b273b173b0739043763286b176b1b781b571957153414031b4909840974063b943b984a7b3879685618586b4b394b17475a3b08398738573a273b173b07391439043b7819571a4715471537197b032a0b49043b9b387 box27689_15_gram19_run32_eq (run_from_eq row27689Orientation.signs 32 7 0xb761762161b721b721b661a521a5b174a673b2736372763276b1b781b261b49063b961b7b38752b696856175b394b17498b375a3b0838573b273b173b0739043763286b176b1b781b57195715341 box27689_15_gram19_run64_eq (box27689_15_gram19_run96_eq)))

def box27689_15_gram19 : Tree 12 := .close 103 0xb761762161b721b721b661a521a5b174a673b2736372763276b1b781b261b49063b961b7b38752b696856175b394b17498b375a3b0838573b273b173b0739043763286b176b1b781b571957153414031b4909840974063b943b984a7b3879685618586b4b394b17475a3b08398738573a273b173b07391439043b7819571a4715471537197b032a0b49043b9b387b3946184b17475a3b083a1732173a07391439043b7816481847153414031b49032709840974043b9b387a3876485b394b0838573817380739043537143717031
private theorem box27689_15_gram19_checked : box27689_15_gram19.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box27689_15_gram19_run (by decide +kernel)

private def box27689_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram18_right.bind (run row27689Orientation.signs 32 0x6175b394b17497a3b083b173a9b0b490b387b394b083b781b490b394b174b083b490b38791439043b78140317621a940984084a743a7618586b4b3946184b17475a3b0838571a4715371b490974084a76485b39475a3b083a1732173a073904364818571a4718471547153714031a9b0b4903270b387a387a18775a3b0838173a07380739043537143717031))).map Grid.toRows)
private def box27689_15_gram20_run0 : Option (Grid 12) := box27689_15_gram20_run0Rows.map Grid.ofRows
private theorem box27689_15_gram20_run0_eq : (box27689_15_gram18_right.bind (run row27689Orientation.signs 32 0x6175b394b17497a3b083b173a9b0b490b387b394b083b781b490b394b174b083b490b38791439043b78140317621a940984084a743a7618586b4b3946184b17475a3b0838571a4715371b490974084a76485b39475a3b083a1732173a073904364818571a4718471547153714031a9b0b4903270b387a387a18775a3b0838173a07380739043537143717031)) = box27689_15_gram20_run0 := by decide +kernel

private def box27689_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram20_run0.bind (run row27689Orientation.signs 32 0x6175b394b17497a3b083b173a9b0b490b387b394b083b781b490b394b174b083b490b38791439043b78140317621a940984084a743a7618586b4b3946184b17475a3b0838571a4715371b490))).map Grid.toRows)
private def box27689_15_gram20_run32 : Option (Grid 12) := box27689_15_gram20_run32Rows.map Grid.ofRows
private theorem box27689_15_gram20_run32_eq : (box27689_15_gram20_run0.bind (run row27689Orientation.signs 32 0x6175b394b17497a3b083b173a9b0b490b387b394b083b781b490b394b174b083b490b38791439043b78140317621a940984084a743a7618586b4b3946184b17475a3b0838571a4715371b490)) = box27689_15_gram20_run32 := by decide +kernel

private def box27689_15_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram20_run32.bind (run row27689Orientation.signs 6 0x6175b394b17497a3b083b173))).map Grid.toRows)
private def box27689_15_gram20_run64 : Option (Grid 12) := box27689_15_gram20_run64Rows.map Grid.ofRows
private theorem box27689_15_gram20_run64_eq : (box27689_15_gram20_run32.bind (run row27689Orientation.signs 6 0x6175b394b17497a3b083b173)) = box27689_15_gram20_run64 := by decide +kernel

private theorem box27689_15_gram20_run : box27689_15_gram18_right.bind (run row27689Orientation.signs 70 0x6175b394b17497a3b083b173a9b0b490b387b394b083b781b490b394b174b083b490b38791439043b78140317621a940984084a743a7618586b4b3946184b17475a3b0838571a4715371b490974084a76485b39475a3b083a1732173a073904364818571a4718471547153714031a9b0b4903270b387a387a18775a3b0838173a07380739043537143717031) = box27689_15_gram20_run64 :=
  run_from_eq row27689Orientation.signs 32 38 0x6175b394b17497a3b083b173a9b0b490b387b394b083b781b490b394b174b083b490b38791439043b78140317621a940984084a743a7618586b4b3946184b17475a3b0838571a4715371b490974084a76485b39475a3b083a1732173a073904364818571a4718471547153714031a9b0b4903270b387a387a18775a3b0838173a07380739043537143717031 box27689_15_gram20_run0_eq (run_from_eq row27689Orientation.signs 32 6 0x6175b394b17497a3b083b173a9b0b490b387b394b083b781b490b394b174b083b490b38791439043b78140317621a940984084a743a7618586b4b3946184b17475a3b0838571a4715371b490 box27689_15_gram20_run32_eq (box27689_15_gram20_run64_eq))

private def box27689_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram20_run64 0 0 1 7 (-77921976732048) false).map Grid.toRows)
private def box27689_15_gram20_left : Option (Grid 12) := box27689_15_gram20_leftRows.map Grid.ofRows
private theorem box27689_15_gram20_left_eq : splitChild? row27689Orientation.signs box27689_15_gram20_run64 0 0 1 7 (-77921976732048) false = box27689_15_gram20_left := by decide +kernel

private def box27689_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram20_run64 0 0 1 7 (-77921976732048) true).map Grid.toRows)
private def box27689_15_gram20_right : Option (Grid 12) := box27689_15_gram20_rightRows.map Grid.ofRows
private theorem box27689_15_gram20_right_eq : splitChild? row27689Orientation.signs box27689_15_gram20_run64 0 0 1 7 (-77921976732048) true = box27689_15_gram20_right := by decide +kernel

private def box27689_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram20_left.bind (run row27689Orientation.signs 32 0xb271b26161b721b6b17661a5b174a673b27321736372763276b1b78132a0b490327063b9b387b18796856185b394b174b0839873a1738173a07380739543904386b1b781957185715471537143717031b490))).map Grid.toRows)
private def box27689_15_gram21_run0 : Option (Grid 12) := box27689_15_gram21_run0Rows.map Grid.ofRows
private theorem box27689_15_gram21_run0_eq : (box27689_15_gram20_left.bind (run row27689Orientation.signs 32 0xb271b26161b721b6b17661a5b174a673b27321736372763276b1b78132a0b490327063b9b387b18796856185b394b174b0839873a1738173a07380739543904386b1b781957185715471537143717031b490)) = box27689_15_gram21_run0 := by decide +kernel

private def box27689_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram21_run0.bind (run row27689Orientation.signs 9 0xb271b26161b721b6b17661a5b174a673b273))).map Grid.toRows)
private def box27689_15_gram21_run32 : Option (Grid 12) := box27689_15_gram21_run32Rows.map Grid.ofRows
private theorem box27689_15_gram21_run32_eq : (box27689_15_gram21_run0.bind (run row27689Orientation.signs 9 0xb271b26161b721b6b17661a5b174a673b273)) = box27689_15_gram21_run32 := by decide +kernel

private theorem box27689_15_gram21_run : box27689_15_gram20_left.bind (run row27689Orientation.signs 41 0xb271b26161b721b6b17661a5b174a673b27321736372763276b1b78132a0b490327063b9b387b18796856185b394b174b0839873a1738173a07380739543904386b1b781957185715471537143717031b490) = box27689_15_gram21_run32 :=
  run_from_eq row27689Orientation.signs 32 9 0xb271b26161b721b6b17661a5b174a673b27321736372763276b1b78132a0b490327063b9b387b18796856185b394b174b0839873a1738173a07380739543904386b1b781957185715471537143717031b490 box27689_15_gram21_run0_eq (box27689_15_gram21_run32_eq)

def box27689_15_gram21 : Tree 12 := .close 41 0xb271b26161b721b6b17661a5b174a673b27321736372763276b1b78132a0b490327063b9b387b18796856185b394b174b0839873a1738173a07380739543904386b1b781957185715471537143717031b490
private theorem box27689_15_gram21_checked : box27689_15_gram21.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box27689_15_gram21_run (by decide +kernel)

private def box27689_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram20_right.bind (run row27689Orientation.signs 32 0xb761762161b721b6b17661a5b174a673b2737632632132a0b490327063b9b38796856175b39475a3b08398738573a173a07380739543904386b1b781957154715371437170317621b490))).map Grid.toRows)
private def box27689_15_gram22_run0 : Option (Grid 12) := box27689_15_gram22_run0Rows.map Grid.ofRows
private theorem box27689_15_gram22_run0_eq : (box27689_15_gram20_right.bind (run row27689Orientation.signs 32 0xb761762161b721b6b17661a5b174a673b2737632632132a0b490327063b9b38796856175b39475a3b08398738573a173a07380739543904386b1b781957154715371437170317621b490)) = box27689_15_gram22_run0 := by decide +kernel

private def box27689_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram22_run0.bind (run row27689Orientation.signs 5 0xb761762161b721b6b176))).map Grid.toRows)
private def box27689_15_gram22_run32 : Option (Grid 12) := box27689_15_gram22_run32Rows.map Grid.ofRows
private theorem box27689_15_gram22_run32_eq : (box27689_15_gram22_run0.bind (run row27689Orientation.signs 5 0xb761762161b721b6b176)) = box27689_15_gram22_run32 := by decide +kernel

private theorem box27689_15_gram22_run : box27689_15_gram20_right.bind (run row27689Orientation.signs 37 0xb761762161b721b6b17661a5b174a673b2737632632132a0b490327063b9b38796856175b39475a3b08398738573a173a07380739543904386b1b781957154715371437170317621b490) = box27689_15_gram22_run32 :=
  run_from_eq row27689Orientation.signs 32 5 0xb761762161b721b6b17661a5b174a673b2737632632132a0b490327063b9b38796856175b39475a3b08398738573a173a07380739543904386b1b781957154715371437170317621b490 box27689_15_gram22_run0_eq (box27689_15_gram22_run32_eq)

def box27689_15_gram22 : Tree 12 := .close 37 0xb761762161b721b6b17661a5b174a673b2737632632132a0b490327063b9b38796856175b39475a3b08398738573a173a07380739543904386b1b781957154715371437170317621b490
private theorem box27689_15_gram22_checked : box27689_15_gram22.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box27689_15_gram22_run (by decide +kernel)

def box27689_15_gram20 : Tree 12 := .split 70 0x6175b394b17497a3b083b173a9b0b490b387b394b083b781b490b394b174b083b490b38791439043b78140317621a940984084a743a7618586b4b3946184b17475a3b0838571a4715371b490974084a76485b39475a3b083a1732173a073904364818571a4718471547153714031a9b0b4903270b387a387a18775a3b0838173a07380739043537143717031 1 7 (-77921976732048) box27689_15_gram21 box27689_15_gram22
private theorem box27689_15_gram20_checked : box27689_15_gram20.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram20_run box27689_15_gram20_left_eq box27689_15_gram20_right_eq box27689_15_gram21_checked box27689_15_gram22_checked

def box27689_15_gram18 : Tree 12 := .split 10 0x5471b17475a3b4904031b0838073867143717031 3 7 (50248724896193) box27689_15_gram19 box27689_15_gram20
private theorem box27689_15_gram18_checked : box27689_15_gram18.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram18_run box27689_15_gram18_left_eq box27689_15_gram18_right_eq box27689_15_gram19_checked box27689_15_gram20_checked

def box27689_15_gram14 : Tree 12 := .split 2 0x97b4a387 1 7 (-83260377262986) box27689_15_gram15 box27689_15_gram18
private theorem box27689_15_gram14_checked : box27689_15_gram14.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram14_run box27689_15_gram14_left_eq box27689_15_gram14_right_eq box27689_15_gram15_checked box27689_15_gram18_checked

def box27689_15_gram12 : Tree 12 := .split 4 0xa087b49343717031 3 7 (44750444456426) box27689_15_gram13 box27689_15_gram14
private theorem box27689_15_gram12_checked : box27689_15_gram12.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram12_run box27689_15_gram12_left_eq box27689_15_gram12_right_eq box27689_15_gram13_checked box27689_15_gram14_checked

def box27689_15_gram6 : Tree 12 := .split 9 0x43b943519541b4815471b38775a3b1939173 1 7 (-93937178324863) box27689_15_gram7 box27689_15_gram12
theorem box27689_15_gram6_checked : box27689_15_gram6.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram6_run box27689_15_gram6_left_eq box27689_15_gram6_right_eq box27689_15_gram7_checked box27689_15_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
