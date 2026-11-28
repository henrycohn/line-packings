module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.Bounds

/-! # Gram checks for row 27689 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram5_left.bind (run row27689Orientation.signs 5 0x4375547143b9b38775a3))).map Grid.toRows)
private def box27689_12_gram6_run0 : Option (Grid 12) := box27689_12_gram6_run0Rows.map Grid.ofRows
private theorem box27689_12_gram6_run0_eq : (box27689_12_gram5_left.bind (run row27689Orientation.signs 5 0x4375547143b9b38775a3)) = box27689_12_gram6_run0 := by decide +kernel

private theorem box27689_12_gram6_run : box27689_12_gram5_left.bind (run row27689Orientation.signs 5 0x4375547143b9b38775a3) = box27689_12_gram6_run0 :=
  box27689_12_gram6_run0_eq

private def box27689_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram6_run0 0 0 1 7 (-92997719735622) false).map Grid.toRows)
private def box27689_12_gram6_left : Option (Grid 12) := box27689_12_gram6_leftRows.map Grid.ofRows
private theorem box27689_12_gram6_left_eq : splitChild? row27689Orientation.signs box27689_12_gram6_run0 0 0 1 7 (-92997719735622) false = box27689_12_gram6_left := by decide +kernel

private def box27689_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram6_run0 0 0 1 7 (-92997719735622) true).map Grid.toRows)
private def box27689_12_gram6_right : Option (Grid 12) := box27689_12_gram6_rightRows.map Grid.ofRows
private theorem box27689_12_gram6_right_eq : splitChild? row27689Orientation.signs box27689_12_gram6_run0 0 0 1 7 (-92997719735622) true = box27689_12_gram6_right := by decide +kernel

private def box27689_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram6_left.bind (run row27689Orientation.signs 32 0x43b9b387b17475a3b073b781b490b174b07370515341504154314031b49043b9b387b073b781b174b490b387b073b78170515041403143b9b387b174b7815471b490403143b9b174b490b07397b4b08380734031b18743717031))).map Grid.toRows)
private def box27689_12_gram7_run0 : Option (Grid 12) := box27689_12_gram7_run0Rows.map Grid.ofRows
private theorem box27689_12_gram7_run0_eq : (box27689_12_gram6_left.bind (run row27689Orientation.signs 32 0x43b9b387b17475a3b073b781b490b174b07370515341504154314031b49043b9b387b073b781b174b490b387b073b78170515041403143b9b387b174b7815471b490403143b9b174b490b07397b4b08380734031b18743717031)) = box27689_12_gram7_run0 := by decide +kernel

private def box27689_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram7_run0.bind (run row27689Orientation.signs 13 0x43b9b387b17475a3b073b781b490b174b0737051534150415431))).map Grid.toRows)
private def box27689_12_gram7_run32 : Option (Grid 12) := box27689_12_gram7_run32Rows.map Grid.ofRows
private theorem box27689_12_gram7_run32_eq : (box27689_12_gram7_run0.bind (run row27689Orientation.signs 13 0x43b9b387b17475a3b073b781b490b174b0737051534150415431)) = box27689_12_gram7_run32 := by decide +kernel

private theorem box27689_12_gram7_run : box27689_12_gram6_left.bind (run row27689Orientation.signs 45 0x43b9b387b17475a3b073b781b490b174b07370515341504154314031b49043b9b387b073b781b174b490b387b073b78170515041403143b9b387b174b7815471b490403143b9b174b490b07397b4b08380734031b18743717031) = box27689_12_gram7_run32 :=
  run_from_eq row27689Orientation.signs 32 13 0x43b9b387b17475a3b073b781b490b174b07370515341504154314031b49043b9b387b073b781b174b490b387b073b78170515041403143b9b387b174b7815471b490403143b9b174b490b07397b4b08380734031b18743717031 box27689_12_gram7_run0_eq (box27689_12_gram7_run32_eq)

private def box27689_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram7_run32 0 0 3 7 (41773738282197) false).map Grid.toRows)
private def box27689_12_gram7_left : Option (Grid 12) := box27689_12_gram7_leftRows.map Grid.ofRows
private theorem box27689_12_gram7_left_eq : splitChild? row27689Orientation.signs box27689_12_gram7_run32 0 0 3 7 (41773738282197) false = box27689_12_gram7_left := by decide +kernel

private def box27689_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram7_run32 0 0 3 7 (41773738282197) true).map Grid.toRows)
private def box27689_12_gram7_right : Option (Grid 12) := box27689_12_gram7_rightRows.map Grid.ofRows
private theorem box27689_12_gram7_right_eq : splitChild? row27689Orientation.signs box27689_12_gram7_run32 0 0 3 7 (41773738282197) true = box27689_12_gram7_right := by decide +kernel

private def box27689_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram7_left.bind (run row27689Orientation.signs 4 0x417343b9b3874371))).map Grid.toRows)
private def box27689_12_gram8_run0 : Option (Grid 12) := box27689_12_gram8_run0Rows.map Grid.ofRows
private theorem box27689_12_gram8_run0_eq : (box27689_12_gram7_left.bind (run row27689Orientation.signs 4 0x417343b9b3874371)) = box27689_12_gram8_run0 := by decide +kernel

private theorem box27689_12_gram8_run : box27689_12_gram7_left.bind (run row27689Orientation.signs 4 0x417343b9b3874371) = box27689_12_gram8_run0 :=
  box27689_12_gram8_run0_eq

def box27689_12_gram8 : Tree 12 := .close 4 0x417343b9b3874371
private theorem box27689_12_gram8_checked : box27689_12_gram8.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram8_run (by decide +kernel)

private def box27689_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram7_right.bind (run row27689Orientation.signs 32 0x5473543143b9b397b38775a3b781b471547153719740a3b881b7b397b17475a3b493b7815371705150314031974043b9a3b8b397b387b17475a3b7815371705150314031b490974043b9b097b387b17475a3ba73b073b7815371705150314031b490974043b9b387a387b17475a3b073b7815371753170314031b490))).map Grid.toRows)
private def box27689_12_gram9_run0 : Option (Grid 12) := box27689_12_gram9_run0Rows.map Grid.ofRows
private theorem box27689_12_gram9_run0_eq : (box27689_12_gram7_right.bind (run row27689Orientation.signs 32 0x5473543143b9b397b38775a3b781b471547153719740a3b881b7b397b17475a3b493b7815371705150314031974043b9a3b8b397b387b17475a3b7815371705150314031b490974043b9b097b387b17475a3ba73b073b7815371705150314031b490974043b9b387a387b17475a3b073b7815371753170314031b490)) = box27689_12_gram9_run0 := by decide +kernel

private def box27689_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram9_run0.bind (run row27689Orientation.signs 30 0x5473543143b9b397b38775a3b781b471547153719740a3b881b7b397b17475a3b493b7815371705150314031974043b9a3b8b397b387b17475a3b781))).map Grid.toRows)
private def box27689_12_gram9_run32 : Option (Grid 12) := box27689_12_gram9_run32Rows.map Grid.ofRows
private theorem box27689_12_gram9_run32_eq : (box27689_12_gram9_run0.bind (run row27689Orientation.signs 30 0x5473543143b9b397b38775a3b781b471547153719740a3b881b7b397b17475a3b493b7815371705150314031974043b9a3b8b397b387b17475a3b781)) = box27689_12_gram9_run32 := by decide +kernel

private theorem box27689_12_gram9_run : box27689_12_gram7_right.bind (run row27689Orientation.signs 62 0x5473543143b9b397b38775a3b781b471547153719740a3b881b7b397b17475a3b493b7815371705150314031974043b9a3b8b397b387b17475a3b7815371705150314031b490974043b9b097b387b17475a3ba73b073b7815371705150314031b490974043b9b387a387b17475a3b073b7815371753170314031b490) = box27689_12_gram9_run32 :=
  run_from_eq row27689Orientation.signs 32 30 0x5473543143b9b397b38775a3b781b471547153719740a3b881b7b397b17475a3b493b7815371705150314031974043b9a3b8b397b387b17475a3b7815371705150314031b490974043b9b097b387b17475a3ba73b073b7815371705150314031b490974043b9b387a387b17475a3b073b7815371753170314031b490 box27689_12_gram9_run0_eq (box27689_12_gram9_run32_eq)

def box27689_12_gram9 : Tree 12 := .close 62 0x5473543143b9b397b38775a3b781b471547153719740a3b881b7b397b17475a3b493b7815371705150314031974043b9a3b8b397b387b17475a3b7815371705150314031b490974043b9b097b387b17475a3ba73b073b7815371705150314031b490974043b9b387a387b17475a3b073b7815371753170314031b490
private theorem box27689_12_gram9_checked : box27689_12_gram9.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram9_run (by decide +kernel)

def box27689_12_gram7 : Tree 12 := .split 45 0x43b9b387b17475a3b073b781b490b174b07370515341504154314031b49043b9b387b073b781b174b490b387b073b78170515041403143b9b387b174b7815471b490403143b9b174b490b07397b4b08380734031b18743717031 3 7 (41773738282197) box27689_12_gram8 box27689_12_gram9
private theorem box27689_12_gram7_checked : box27689_12_gram7.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram7_run box27689_12_gram7_left_eq box27689_12_gram7_right_eq box27689_12_gram8_checked box27689_12_gram9_checked

private def box27689_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram6_right.bind (run row27689Orientation.signs 5 0xb490b083807343717031))).map Grid.toRows)
private def box27689_12_gram10_run0 : Option (Grid 12) := box27689_12_gram10_run0Rows.map Grid.ofRows
private theorem box27689_12_gram10_run0_eq : (box27689_12_gram6_right.bind (run row27689Orientation.signs 5 0xb490b083807343717031)) = box27689_12_gram10_run0 := by decide +kernel

private theorem box27689_12_gram10_run : box27689_12_gram6_right.bind (run row27689Orientation.signs 5 0xb490b083807343717031) = box27689_12_gram10_run0 :=
  box27689_12_gram10_run0_eq

private def box27689_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram10_run0 0 0 3 7 (41773738282197) false).map Grid.toRows)
private def box27689_12_gram10_left : Option (Grid 12) := box27689_12_gram10_leftRows.map Grid.ofRows
private theorem box27689_12_gram10_left_eq : splitChild? row27689Orientation.signs box27689_12_gram10_run0 0 0 3 7 (41773738282197) false = box27689_12_gram10_left := by decide +kernel

private def box27689_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram10_run0 0 0 3 7 (41773738282197) true).map Grid.toRows)
private def box27689_12_gram10_right : Option (Grid 12) := box27689_12_gram10_rightRows.map Grid.ofRows
private theorem box27689_12_gram10_right_eq : splitChild? row27689Orientation.signs box27689_12_gram10_run0 0 0 3 7 (41773738282197) true = box27689_12_gram10_right := by decide +kernel

private def box27689_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram10_left.bind (run row27689Orientation.signs 4 0x714343b9b3874371))).map Grid.toRows)
private def box27689_12_gram11_run0 : Option (Grid 12) := box27689_12_gram11_run0Rows.map Grid.ofRows
private theorem box27689_12_gram11_run0_eq : (box27689_12_gram10_left.bind (run row27689Orientation.signs 4 0x714343b9b3874371)) = box27689_12_gram11_run0 := by decide +kernel

private theorem box27689_12_gram11_run : box27689_12_gram10_left.bind (run row27689Orientation.signs 4 0x714343b9b3874371) = box27689_12_gram11_run0 :=
  box27689_12_gram11_run0_eq

def box27689_12_gram11 : Tree 12 := .close 4 0x714343b9b3874371
private theorem box27689_12_gram11_checked : box27689_12_gram11.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram11_run (by decide +kernel)

private def box27689_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram10_right.bind (run row27689Orientation.signs 7 0xb490403143b9a387b08380737031))).map Grid.toRows)
private def box27689_12_gram12_run0 : Option (Grid 12) := box27689_12_gram12_run0Rows.map Grid.ofRows
private theorem box27689_12_gram12_run0_eq : (box27689_12_gram10_right.bind (run row27689Orientation.signs 7 0xb490403143b9a387b08380737031)) = box27689_12_gram12_run0 := by decide +kernel

private theorem box27689_12_gram12_run : box27689_12_gram10_right.bind (run row27689Orientation.signs 7 0xb490403143b9a387b08380737031) = box27689_12_gram12_run0 :=
  box27689_12_gram12_run0_eq

private def box27689_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram12_run0 0 0 1 7 (-81929460027095) false).map Grid.toRows)
private def box27689_12_gram12_left : Option (Grid 12) := box27689_12_gram12_leftRows.map Grid.ofRows
private theorem box27689_12_gram12_left_eq : splitChild? row27689Orientation.signs box27689_12_gram12_run0 0 0 1 7 (-81929460027095) false = box27689_12_gram12_left := by decide +kernel

private def box27689_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram12_run0 0 0 1 7 (-81929460027095) true).map Grid.toRows)
private def box27689_12_gram12_right : Option (Grid 12) := box27689_12_gram12_rightRows.map Grid.ofRows
private theorem box27689_12_gram12_right_eq : splitChild? row27689Orientation.signs box27689_12_gram12_run0 0 0 1 7 (-81929460027095) true = box27689_12_gram12_right := by decide +kernel

private def box27689_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram12_left.bind (run row27689Orientation.signs 32 0x76527632753276b163b952b6b57696756175b17497b375a3b273527376537632b781b5719571b49063b9a3b8b397b38795b69685b17498b397b375a3b08386b1b781957197b0b490984097409140a3b895b7b397b097b387618586b4b3946184b174b08391439043b781b5719571857153714031b4909740914043b9b387648586b4b17475a3b083ba739043b781648185718471547153714031b490327043b9b387b187648597b4b17475a3b08381738073867185715471537143717031))).map Grid.toRows)
private def box27689_12_gram13_run0 : Option (Grid 12) := box27689_12_gram13_run0Rows.map Grid.ofRows
private theorem box27689_12_gram13_run0_eq : (box27689_12_gram12_left.bind (run row27689Orientation.signs 32 0x76527632753276b163b952b6b57696756175b17497b375a3b273527376537632b781b5719571b49063b9a3b8b397b38795b69685b17498b397b375a3b08386b1b781957197b0b490984097409140a3b895b7b397b097b387618586b4b3946184b174b08391439043b781b5719571857153714031b4909740914043b9b387648586b4b17475a3b083ba739043b781648185718471547153714031b490327043b9b387b187648597b4b17475a3b08381738073867185715471537143717031)) = box27689_12_gram13_run0 := by decide +kernel

private def box27689_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram13_run0.bind (run row27689Orientation.signs 32 0x76527632753276b163b952b6b57696756175b17497b375a3b273527376537632b781b5719571b49063b9a3b8b397b38795b69685b17498b397b375a3b08386b1b781957197b0b490984097409140a3b895b7b397b097b387618586b4b3946184b174b08391439043b781b5719571857153714031b4909740914043b9b387))).map Grid.toRows)
private def box27689_12_gram13_run32 : Option (Grid 12) := box27689_12_gram13_run32Rows.map Grid.ofRows
private theorem box27689_12_gram13_run32_eq : (box27689_12_gram13_run0.bind (run row27689Orientation.signs 32 0x76527632753276b163b952b6b57696756175b17497b375a3b273527376537632b781b5719571b49063b9a3b8b397b38795b69685b17498b397b375a3b08386b1b781957197b0b490984097409140a3b895b7b397b097b387618586b4b3946184b174b08391439043b781b5719571857153714031b4909740914043b9b387)) = box27689_12_gram13_run32 := by decide +kernel

private def box27689_12_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram13_run32.bind (run row27689Orientation.signs 31 0x76527632753276b163b952b6b57696756175b17497b375a3b273527376537632b781b5719571b49063b9a3b8b397b38795b69685b17498b397b375a3b083))).map Grid.toRows)
private def box27689_12_gram13_run64 : Option (Grid 12) := box27689_12_gram13_run64Rows.map Grid.ofRows
private theorem box27689_12_gram13_run64_eq : (box27689_12_gram13_run32.bind (run row27689Orientation.signs 31 0x76527632753276b163b952b6b57696756175b17497b375a3b273527376537632b781b5719571b49063b9a3b8b397b38795b69685b17498b397b375a3b083)) = box27689_12_gram13_run64 := by decide +kernel

private theorem box27689_12_gram13_run : box27689_12_gram12_left.bind (run row27689Orientation.signs 95 0x76527632753276b163b952b6b57696756175b17497b375a3b273527376537632b781b5719571b49063b9a3b8b397b38795b69685b17498b397b375a3b08386b1b781957197b0b490984097409140a3b895b7b397b097b387618586b4b3946184b174b08391439043b781b5719571857153714031b4909740914043b9b387648586b4b17475a3b083ba739043b781648185718471547153714031b490327043b9b387b187648597b4b17475a3b08381738073867185715471537143717031) = box27689_12_gram13_run64 :=
  run_from_eq row27689Orientation.signs 32 63 0x76527632753276b163b952b6b57696756175b17497b375a3b273527376537632b781b5719571b49063b9a3b8b397b38795b69685b17498b397b375a3b08386b1b781957197b0b490984097409140a3b895b7b397b097b387618586b4b3946184b174b08391439043b781b5719571857153714031b4909740914043b9b387648586b4b17475a3b083ba739043b781648185718471547153714031b490327043b9b387b187648597b4b17475a3b08381738073867185715471537143717031 box27689_12_gram13_run0_eq (run_from_eq row27689Orientation.signs 32 31 0x76527632753276b163b952b6b57696756175b17497b375a3b273527376537632b781b5719571b49063b9a3b8b397b38795b69685b17498b397b375a3b08386b1b781957197b0b490984097409140a3b895b7b397b097b387618586b4b3946184b174b08391439043b781b5719571857153714031b4909740914043b9b387 box27689_12_gram13_run32_eq (box27689_12_gram13_run64_eq))

def box27689_12_gram13 : Tree 12 := .close 95 0x76527632753276b163b952b6b57696756175b17497b375a3b273527376537632b781b5719571b49063b9a3b8b397b38795b69685b17498b397b375a3b08386b1b781957197b0b490984097409140a3b895b7b397b097b387618586b4b3946184b174b08391439043b781b5719571857153714031b4909740914043b9b387648586b4b17475a3b083ba739043b781648185718471547153714031b490327043b9b387b187648597b4b17475a3b08381738073867185715471537143717031
private theorem box27689_12_gram13_checked : box27689_12_gram13.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram13_run (by decide +kernel)

private def box27689_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram12_right.bind (run row27689Orientation.signs 32 0xb38752b6b394b174b2737532b781b571b49043b9b38752b6b394b174b083b273b0739043b781b5714031b49043b9b387b394b174b083b173b0739043b7814031b49043b9b387b394b174b083b0739043b7814031b49043b9b387b394b174b073b781b490b394b174b08390434031b49043b9b387b0835273b0739043b7814031b394b174b49043b9b38775a3b083b0739043b7815371403143b9b387b394b17475a3b781b490b174b07390434031b4903270b394b0838173b0738073904343717031))).map Grid.toRows)
private def box27689_12_gram14_run0 : Option (Grid 12) := box27689_12_gram14_run0Rows.map Grid.ofRows
private theorem box27689_12_gram14_run0_eq : (box27689_12_gram12_right.bind (run row27689Orientation.signs 32 0xb38752b6b394b174b2737532b781b571b49043b9b38752b6b394b174b083b273b0739043b781b5714031b49043b9b387b394b174b083b173b0739043b7814031b49043b9b387b394b174b083b0739043b7814031b49043b9b387b394b174b073b781b490b394b174b08390434031b49043b9b387b0835273b0739043b7814031b394b174b49043b9b38775a3b083b0739043b7815371403143b9b387b394b17475a3b781b490b174b07390434031b4903270b394b0838173b0738073904343717031)) = box27689_12_gram14_run0 := by decide +kernel

private def box27689_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram14_run0.bind (run row27689Orientation.signs 32 0xb38752b6b394b174b2737532b781b571b49043b9b38752b6b394b174b083b273b0739043b781b5714031b49043b9b387b394b174b083b173b0739043b7814031b49043b9b387b394b174b083b0739043b7814031b49043b9b387b394b174b073b781b490b394b174b08390434031b49043b9b387b0835273b0739043b7814031b394))).map Grid.toRows)
private def box27689_12_gram14_run32 : Option (Grid 12) := box27689_12_gram14_run32Rows.map Grid.ofRows
private theorem box27689_12_gram14_run32_eq : (box27689_12_gram14_run0.bind (run row27689Orientation.signs 32 0xb38752b6b394b174b2737532b781b571b49043b9b38752b6b394b174b083b273b0739043b781b5714031b49043b9b387b394b174b083b173b0739043b7814031b49043b9b387b394b174b083b0739043b7814031b49043b9b387b394b174b073b781b490b394b174b08390434031b49043b9b387b0835273b0739043b7814031b394)) = box27689_12_gram14_run32 := by decide +kernel

private def box27689_12_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram14_run32.bind (run row27689Orientation.signs 32 0xb38752b6b394b174b2737532b781b571b49043b9b38752b6b394b174b083b273b0739043b781b5714031b49043b9b387b394b174b083b173b0739043b7814031b490))).map Grid.toRows)
private def box27689_12_gram14_run64 : Option (Grid 12) := box27689_12_gram14_run64Rows.map Grid.ofRows
private theorem box27689_12_gram14_run64_eq : (box27689_12_gram14_run32.bind (run row27689Orientation.signs 32 0xb38752b6b394b174b2737532b781b571b49043b9b38752b6b394b174b083b273b0739043b781b5714031b49043b9b387b394b174b083b173b0739043b7814031b490)) = box27689_12_gram14_run64 := by decide +kernel

private def box27689_12_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram14_run64.bind (run row27689Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27689_12_gram14_run96 : Option (Grid 12) := box27689_12_gram14_run96Rows.map Grid.ofRows
private theorem box27689_12_gram14_run96_eq : (box27689_12_gram14_run64.bind (run row27689Orientation.signs 1 0xb387)) = box27689_12_gram14_run96 := by decide +kernel

private theorem box27689_12_gram14_run : box27689_12_gram12_right.bind (run row27689Orientation.signs 97 0xb38752b6b394b174b2737532b781b571b49043b9b38752b6b394b174b083b273b0739043b781b5714031b49043b9b387b394b174b083b173b0739043b7814031b49043b9b387b394b174b083b0739043b7814031b49043b9b387b394b174b073b781b490b394b174b08390434031b49043b9b387b0835273b0739043b7814031b394b174b49043b9b38775a3b083b0739043b7815371403143b9b387b394b17475a3b781b490b174b07390434031b4903270b394b0838173b0738073904343717031) = box27689_12_gram14_run96 :=
  run_from_eq row27689Orientation.signs 32 65 0xb38752b6b394b174b2737532b781b571b49043b9b38752b6b394b174b083b273b0739043b781b5714031b49043b9b387b394b174b083b173b0739043b7814031b49043b9b387b394b174b083b0739043b7814031b49043b9b387b394b174b073b781b490b394b174b08390434031b49043b9b387b0835273b0739043b7814031b394b174b49043b9b38775a3b083b0739043b7815371403143b9b387b394b17475a3b781b490b174b07390434031b4903270b394b0838173b0738073904343717031 box27689_12_gram14_run0_eq (run_from_eq row27689Orientation.signs 32 33 0xb38752b6b394b174b2737532b781b571b49043b9b38752b6b394b174b083b273b0739043b781b5714031b49043b9b387b394b174b083b173b0739043b7814031b49043b9b387b394b174b083b0739043b7814031b49043b9b387b394b174b073b781b490b394b174b08390434031b49043b9b387b0835273b0739043b7814031b394 box27689_12_gram14_run32_eq (run_from_eq row27689Orientation.signs 32 1 0xb38752b6b394b174b2737532b781b571b49043b9b38752b6b394b174b083b273b0739043b781b5714031b49043b9b387b394b174b083b173b0739043b7814031b490 box27689_12_gram14_run64_eq (box27689_12_gram14_run96_eq)))

private def box27689_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram14_run96 0 0 3 7 (47334298670412) false).map Grid.toRows)
private def box27689_12_gram14_left : Option (Grid 12) := box27689_12_gram14_leftRows.map Grid.ofRows
private theorem box27689_12_gram14_left_eq : splitChild? row27689Orientation.signs box27689_12_gram14_run96 0 0 3 7 (47334298670412) false = box27689_12_gram14_left := by decide +kernel

private def box27689_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram14_run96 0 0 3 7 (47334298670412) true).map Grid.toRows)
private def box27689_12_gram14_right : Option (Grid 12) := box27689_12_gram14_rightRows.map Grid.ofRows
private theorem box27689_12_gram14_right_eq : splitChild? row27689Orientation.signs box27689_12_gram14_run96 0 0 3 7 (47334298670412) true = box27689_12_gram14_right := by decide +kernel

private def box27689_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram14_left.bind (run row27689Orientation.signs 16 0x327575a353a2753253713270a38752b6b273a27352737532b571537170313270))).map Grid.toRows)
private def box27689_12_gram15_run0 : Option (Grid 12) := box27689_12_gram15_run0Rows.map Grid.ofRows
private theorem box27689_12_gram15_run0_eq : (box27689_12_gram14_left.bind (run row27689Orientation.signs 16 0x327575a353a2753253713270a38752b6b273a27352737532b571537170313270)) = box27689_12_gram15_run0 := by decide +kernel

private theorem box27689_12_gram15_run : box27689_12_gram14_left.bind (run row27689Orientation.signs 16 0x327575a353a2753253713270a38752b6b273a27352737532b571537170313270) = box27689_12_gram15_run0 :=
  box27689_12_gram15_run0_eq

def box27689_12_gram15 : Tree 12 := .close 16 0x327575a353a2753253713270a38752b6b273a27352737532b571537170313270
private theorem box27689_12_gram15_checked : box27689_12_gram15.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram15_run (by decide +kernel)

private def box27689_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram14_right.bind (run row27689Orientation.signs 12 0xa173a152a387a18752b6b273a27352732173b57153713270))).map Grid.toRows)
private def box27689_12_gram16_run0 : Option (Grid 12) := box27689_12_gram16_run0Rows.map Grid.ofRows
private theorem box27689_12_gram16_run0_eq : (box27689_12_gram14_right.bind (run row27689Orientation.signs 12 0xa173a152a387a18752b6b273a27352732173b57153713270)) = box27689_12_gram16_run0 := by decide +kernel

private theorem box27689_12_gram16_run : box27689_12_gram14_right.bind (run row27689Orientation.signs 12 0xa173a152a387a18752b6b273a27352732173b57153713270) = box27689_12_gram16_run0 :=
  box27689_12_gram16_run0_eq

def box27689_12_gram16 : Tree 12 := .close 12 0xa173a152a387a18752b6b273a27352732173b57153713270
private theorem box27689_12_gram16_checked : box27689_12_gram16.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram16_run (by decide +kernel)

def box27689_12_gram14 : Tree 12 := .split 97 0xb38752b6b394b174b2737532b781b571b49043b9b38752b6b394b174b083b273b0739043b781b5714031b49043b9b387b394b174b083b173b0739043b7814031b49043b9b387b394b174b083b0739043b7814031b49043b9b387b394b174b073b781b490b394b174b08390434031b49043b9b387b0835273b0739043b7814031b394b174b49043b9b38775a3b083b0739043b7815371403143b9b387b394b17475a3b781b490b174b07390434031b4903270b394b0838173b0738073904343717031 3 7 (47334298670412) box27689_12_gram15 box27689_12_gram16
private theorem box27689_12_gram14_checked : box27689_12_gram14.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram14_run box27689_12_gram14_left_eq box27689_12_gram14_right_eq box27689_12_gram15_checked box27689_12_gram16_checked

def box27689_12_gram12 : Tree 12 := .split 7 0xb490403143b9a387b08380737031 1 7 (-81929460027095) box27689_12_gram13 box27689_12_gram14
private theorem box27689_12_gram12_checked : box27689_12_gram12.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram12_run box27689_12_gram12_left_eq box27689_12_gram12_right_eq box27689_12_gram13_checked box27689_12_gram14_checked

def box27689_12_gram10 : Tree 12 := .split 5 0xb490b083807343717031 3 7 (41773738282197) box27689_12_gram11 box27689_12_gram12
private theorem box27689_12_gram10_checked : box27689_12_gram10.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram10_run box27689_12_gram10_left_eq box27689_12_gram10_right_eq box27689_12_gram11_checked box27689_12_gram12_checked

def box27689_12_gram6 : Tree 12 := .split 5 0x4375547143b9b38775a3 1 7 (-92997719735622) box27689_12_gram7 box27689_12_gram10
theorem box27689_12_gram6_checked : box27689_12_gram6.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram6_run box27689_12_gram6_left_eq box27689_12_gram6_right_eq box27689_12_gram7_checked box27689_12_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
