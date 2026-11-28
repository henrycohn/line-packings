module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram642_right.bind (run row36647Orientation.signs 3 0x429774654251))).map Grid.toRows)
private def box36647_13_gram666_run0 : Option (Grid 11) := box36647_13_gram666_run0Rows.map Grid.ofRows
private theorem box36647_13_gram666_run0_eq : (box36647_13_gram642_right.bind (run row36647Orientation.signs 3 0x429774654251)) = box36647_13_gram666_run0 := by decide +kernel

private theorem box36647_13_gram666_run : box36647_13_gram642_right.bind (run row36647Orientation.signs 3 0x429774654251) = box36647_13_gram666_run0 :=
  box36647_13_gram666_run0_eq

private def box36647_13_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram666_run0 0 0 4 6 (-175480232555113) false).map Grid.toRows)
private def box36647_13_gram666_left : Option (Grid 11) := box36647_13_gram666_leftRows.map Grid.ofRows
private theorem box36647_13_gram666_left_eq : splitChild? row36647Orientation.signs box36647_13_gram666_run0 0 0 4 6 (-175480232555113) false = box36647_13_gram666_left := by decide +kernel

private def box36647_13_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram666_run0 0 0 4 6 (-175480232555113) true).map Grid.toRows)
private def box36647_13_gram666_right : Option (Grid 11) := box36647_13_gram666_rightRows.map Grid.ofRows
private theorem box36647_13_gram666_right_eq : splitChild? row36647Orientation.signs box36647_13_gram666_run0 0 0 4 6 (-175480232555113) true = box36647_13_gram666_right := by decide +kernel

private def box36647_13_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram666_left.bind (run row36647Orientation.signs 8 0x429692544372a452704174964296927676949574925474964296769495747496925476944251405174964296217661757694925471547496429692767694619492549154a75242514297749621a57465a26565949564))).map Grid.toRows)
private def box36647_13_gram667_run0 : Option (Grid 11) := box36647_13_gram667_run0Rows.map Grid.ofRows
private theorem box36647_13_gram667_run0_eq : (box36647_13_gram666_left.bind (run row36647Orientation.signs 8 0x429692544372a452704174964296927676949574925474964296769495747496925476944251405174964296217661757694925471547496429692767694619492549154a75242514297749621a57465a26565949564)) = box36647_13_gram667_run0 := by decide +kernel

private def box36647_13_gram667_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram667_run0.bind (run row36647Orientation.signs 8 0x429692544372a452704174964296927676949574925474964296769495747496925476944251405174964296217661757694925471547496429692767694619492549154a752))).map Grid.toRows)
private def box36647_13_gram667_run8 : Option (Grid 11) := box36647_13_gram667_run8Rows.map Grid.ofRows
private theorem box36647_13_gram667_run8_eq : (box36647_13_gram667_run0.bind (run row36647Orientation.signs 8 0x429692544372a452704174964296927676949574925474964296769495747496925476944251405174964296217661757694925471547496429692767694619492549154a752)) = box36647_13_gram667_run8 := by decide +kernel

private def box36647_13_gram667_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram667_run8.bind (run row36647Orientation.signs 8 0x429692544372a45270417496429692767694957492547496429676949574749692547694425140517496429621766175769492547154))).map Grid.toRows)
private def box36647_13_gram667_run16 : Option (Grid 11) := box36647_13_gram667_run16Rows.map Grid.ofRows
private theorem box36647_13_gram667_run16_eq : (box36647_13_gram667_run8.bind (run row36647Orientation.signs 8 0x429692544372a45270417496429692767694957492547496429676949574749692547694425140517496429621766175769492547154)) = box36647_13_gram667_run16 := by decide +kernel

private def box36647_13_gram667_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram667_run16.bind (run row36647Orientation.signs 8 0x429692544372a452704174964296927676949574925474964296769495747496925476944251))).map Grid.toRows)
private def box36647_13_gram667_run24 : Option (Grid 11) := box36647_13_gram667_run24Rows.map Grid.ofRows
private theorem box36647_13_gram667_run24_eq : (box36647_13_gram667_run16.bind (run row36647Orientation.signs 8 0x429692544372a452704174964296927676949574925474964296769495747496925476944251)) = box36647_13_gram667_run24 := by decide +kernel

private def box36647_13_gram667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram667_run24.bind (run row36647Orientation.signs 8 0x429692544372a4527041749642969276769495749254))).map Grid.toRows)
private def box36647_13_gram667_run32 : Option (Grid 11) := box36647_13_gram667_run32Rows.map Grid.ofRows
private theorem box36647_13_gram667_run32_eq : (box36647_13_gram667_run24.bind (run row36647Orientation.signs 8 0x429692544372a4527041749642969276769495749254)) = box36647_13_gram667_run32 := by decide +kernel

private def box36647_13_gram667_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram667_run32.bind (run row36647Orientation.signs 3 0x429692544372))).map Grid.toRows)
private def box36647_13_gram667_run40 : Option (Grid 11) := box36647_13_gram667_run40Rows.map Grid.ofRows
private theorem box36647_13_gram667_run40_eq : (box36647_13_gram667_run32.bind (run row36647Orientation.signs 3 0x429692544372)) = box36647_13_gram667_run40 := by decide +kernel

private theorem box36647_13_gram667_run : box36647_13_gram666_left.bind (run row36647Orientation.signs 43 0x429692544372a452704174964296927676949574925474964296769495747496925476944251405174964296217661757694925471547496429692767694619492549154a75242514297749621a57465a26565949564) = box36647_13_gram667_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x429692544372a452704174964296927676949574925474964296769495747496925476944251405174964296217661757694925471547496429692767694619492549154a75242514297749621a57465a26565949564 box36647_13_gram667_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x429692544372a452704174964296927676949574925474964296769495747496925476944251405174964296217661757694925471547496429692767694619492549154a752 box36647_13_gram667_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x429692544372a45270417496429692767694957492547496429676949574749692547694425140517496429621766175769492547154 box36647_13_gram667_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x429692544372a452704174964296927676949574925474964296769495747496925476944251 box36647_13_gram667_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x429692544372a4527041749642969276769495749254 box36647_13_gram667_run32_eq (box36647_13_gram667_run40_eq)))))

private def box36647_13_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram667_run40 0 0 4 5 (39324364909651) false).map Grid.toRows)
private def box36647_13_gram667_left : Option (Grid 11) := box36647_13_gram667_leftRows.map Grid.ofRows
private theorem box36647_13_gram667_left_eq : splitChild? row36647Orientation.signs box36647_13_gram667_run40 0 0 4 5 (39324364909651) false = box36647_13_gram667_left := by decide +kernel

private def box36647_13_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram667_run40 0 0 4 5 (39324364909651) true).map Grid.toRows)
private def box36647_13_gram667_right : Option (Grid 11) := box36647_13_gram667_rightRows.map Grid.ofRows
private theorem box36647_13_gram667_right_eq : splitChild? row36647Orientation.signs box36647_13_gram667_run40 0 0 4 5 (39324364909651) true = box36647_13_gram667_right := by decide +kernel

private def box36647_13_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram667_left.bind (run row36647Orientation.signs 8 0x21a0a120a17571542154a0838043a342a7614051a021327043a874964296a475a175617576549254715461542154a0625062a4526052a342a7615061704143a8749642962176a475a1756175a765a465a2656594619495747654925491547154a34242513270))).map Grid.toRows)
private def box36647_13_gram668_run0 : Option (Grid 11) := box36647_13_gram668_run0Rows.map Grid.ofRows
private theorem box36647_13_gram668_run0_eq : (box36647_13_gram667_left.bind (run row36647Orientation.signs 8 0x21a0a120a17571542154a0838043a342a7614051a021327043a874964296a475a175617576549254715461542154a0625062a4526052a342a7615061704143a8749642962176a475a1756175a765a465a2656594619495747654925491547154a34242513270)) = box36647_13_gram668_run0 := by decide +kernel

private def box36647_13_gram668_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram668_run0.bind (run row36647Orientation.signs 8 0x21a0a120a17571542154a0838043a342a7614051a021327043a874964296a475a175617576549254715461542154a0625062a4526052a342a7615061704143a8749642962176a475a1756175a765a465a26565946194))).map Grid.toRows)
private def box36647_13_gram668_run8 : Option (Grid 11) := box36647_13_gram668_run8Rows.map Grid.ofRows
private theorem box36647_13_gram668_run8_eq : (box36647_13_gram668_run0.bind (run row36647Orientation.signs 8 0x21a0a120a17571542154a0838043a342a7614051a021327043a874964296a475a175617576549254715461542154a0625062a4526052a342a7615061704143a8749642962176a475a1756175a765a465a26565946194)) = box36647_13_gram668_run8 := by decide +kernel

private def box36647_13_gram668_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram668_run8.bind (run row36647Orientation.signs 8 0x21a0a120a17571542154a0838043a342a7614051a021327043a874964296a475a175617576549254715461542154a0625062a4526052a342a7615061704143a8749642962176))).map Grid.toRows)
private def box36647_13_gram668_run16 : Option (Grid 11) := box36647_13_gram668_run16Rows.map Grid.ofRows
private theorem box36647_13_gram668_run16_eq : (box36647_13_gram668_run8.bind (run row36647Orientation.signs 8 0x21a0a120a17571542154a0838043a342a7614051a021327043a874964296a475a175617576549254715461542154a0625062a4526052a342a7615061704143a8749642962176)) = box36647_13_gram668_run16 := by decide +kernel

private def box36647_13_gram668_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram668_run16.bind (run row36647Orientation.signs 8 0x21a0a120a17571542154a0838043a342a7614051a021327043a874964296a475a175617576549254715461542154a0625062a4526052))).map Grid.toRows)
private def box36647_13_gram668_run24 : Option (Grid 11) := box36647_13_gram668_run24Rows.map Grid.ofRows
private theorem box36647_13_gram668_run24_eq : (box36647_13_gram668_run16.bind (run row36647Orientation.signs 8 0x21a0a120a17571542154a0838043a342a7614051a021327043a874964296a475a175617576549254715461542154a0625062a4526052)) = box36647_13_gram668_run24 := by decide +kernel

private def box36647_13_gram668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram668_run24.bind (run row36647Orientation.signs 8 0x21a0a120a17571542154a0838043a342a7614051a021327043a874964296a475a17561757654))).map Grid.toRows)
private def box36647_13_gram668_run32 : Option (Grid 11) := box36647_13_gram668_run32Rows.map Grid.ofRows
private theorem box36647_13_gram668_run32_eq : (box36647_13_gram668_run24.bind (run row36647Orientation.signs 8 0x21a0a120a17571542154a0838043a342a7614051a021327043a874964296a475a17561757654)) = box36647_13_gram668_run32 := by decide +kernel

private def box36647_13_gram668_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram668_run32.bind (run row36647Orientation.signs 8 0x21a0a120a17571542154a0838043a342a7614051a021))).map Grid.toRows)
private def box36647_13_gram668_run40 : Option (Grid 11) := box36647_13_gram668_run40Rows.map Grid.ofRows
private theorem box36647_13_gram668_run40_eq : (box36647_13_gram668_run32.bind (run row36647Orientation.signs 8 0x21a0a120a17571542154a0838043a342a7614051a021)) = box36647_13_gram668_run40 := by decide +kernel

private def box36647_13_gram668_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram668_run40.bind (run row36647Orientation.signs 3 0x21a0a120a175))).map Grid.toRows)
private def box36647_13_gram668_run48 : Option (Grid 11) := box36647_13_gram668_run48Rows.map Grid.ofRows
private theorem box36647_13_gram668_run48_eq : (box36647_13_gram668_run40.bind (run row36647Orientation.signs 3 0x21a0a120a175)) = box36647_13_gram668_run48 := by decide +kernel

private theorem box36647_13_gram668_run : box36647_13_gram667_left.bind (run row36647Orientation.signs 51 0x21a0a120a17571542154a0838043a342a7614051a021327043a874964296a475a175617576549254715461542154a0625062a4526052a342a7615061704143a8749642962176a475a1756175a765a465a2656594619495747654925491547154a34242513270) = box36647_13_gram668_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x21a0a120a17571542154a0838043a342a7614051a021327043a874964296a475a175617576549254715461542154a0625062a4526052a342a7615061704143a8749642962176a475a1756175a765a465a2656594619495747654925491547154a34242513270 box36647_13_gram668_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x21a0a120a17571542154a0838043a342a7614051a021327043a874964296a475a175617576549254715461542154a0625062a4526052a342a7615061704143a8749642962176a475a1756175a765a465a26565946194 box36647_13_gram668_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x21a0a120a17571542154a0838043a342a7614051a021327043a874964296a475a175617576549254715461542154a0625062a4526052a342a7615061704143a8749642962176 box36647_13_gram668_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x21a0a120a17571542154a0838043a342a7614051a021327043a874964296a475a175617576549254715461542154a0625062a4526052 box36647_13_gram668_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x21a0a120a17571542154a0838043a342a7614051a021327043a874964296a475a17561757654 box36647_13_gram668_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x21a0a120a17571542154a0838043a342a7614051a021 box36647_13_gram668_run40_eq (box36647_13_gram668_run48_eq))))))

def box36647_13_gram668 : Tree 11 := .close 51 0x21a0a120a17571542154a0838043a342a7614051a021327043a874964296a475a175617576549254715461542154a0625062a4526052a342a7615061704143a8749642962176a475a1756175a765a465a2656594619495747654925491547154a34242513270
private theorem box36647_13_gram668_checked : box36647_13_gram668.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram667_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram668_run (by decide +kernel)

private def box36647_13_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram667_right.bind (run row36647Orientation.signs 3 0x649774657654))).map Grid.toRows)
private def box36647_13_gram669_run0 : Option (Grid 11) := box36647_13_gram669_run0Rows.map Grid.ofRows
private theorem box36647_13_gram669_run0_eq : (box36647_13_gram667_right.bind (run row36647Orientation.signs 3 0x649774657654)) = box36647_13_gram669_run0 := by decide +kernel

private theorem box36647_13_gram669_run : box36647_13_gram667_right.bind (run row36647Orientation.signs 3 0x649774657654) = box36647_13_gram669_run0 :=
  box36647_13_gram669_run0_eq

def box36647_13_gram669 : Tree 11 := .close 3 0x649774657654
private theorem box36647_13_gram669_checked : box36647_13_gram669.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram667_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram669_run (by decide +kernel)

def box36647_13_gram667 : Tree 11 := .split 43 0x429692544372a452704174964296927676949574925474964296769495747496925476944251405174964296217661757694925471547496429692767694619492549154a75242514297749621a57465a26565949564 4 5 (39324364909651) box36647_13_gram668 box36647_13_gram669
private theorem box36647_13_gram667_checked : box36647_13_gram667.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram666_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram667_run box36647_13_gram667_left_eq box36647_13_gram667_right_eq box36647_13_gram668_checked box36647_13_gram669_checked

private def box36647_13_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram666_right.bind (run row36647Orientation.signs 8 0x42969254956242969254956242969254956292549562429692549562429692549562925442969254427674969564))).map Grid.toRows)
private def box36647_13_gram670_run0 : Option (Grid 11) := box36647_13_gram670_run0Rows.map Grid.ofRows
private theorem box36647_13_gram670_run0_eq : (box36647_13_gram666_right.bind (run row36647Orientation.signs 8 0x42969254956242969254956242969254956292549562429692549562429692549562925442969254427674969564)) = box36647_13_gram670_run0 := by decide +kernel

private def box36647_13_gram670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram670_run0.bind (run row36647Orientation.signs 8 0x429692549562429692549562429692549562925495624296925495624296))).map Grid.toRows)
private def box36647_13_gram670_run8 : Option (Grid 11) := box36647_13_gram670_run8Rows.map Grid.ofRows
private theorem box36647_13_gram670_run8_eq : (box36647_13_gram670_run0.bind (run row36647Orientation.signs 8 0x429692549562429692549562429692549562925495624296925495624296)) = box36647_13_gram670_run8 := by decide +kernel

private def box36647_13_gram670_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram670_run8.bind (run row36647Orientation.signs 7 0x4296925495624296925495624296))).map Grid.toRows)
private def box36647_13_gram670_run16 : Option (Grid 11) := box36647_13_gram670_run16Rows.map Grid.ofRows
private theorem box36647_13_gram670_run16_eq : (box36647_13_gram670_run8.bind (run row36647Orientation.signs 7 0x4296925495624296925495624296)) = box36647_13_gram670_run16 := by decide +kernel

private theorem box36647_13_gram670_run : box36647_13_gram666_right.bind (run row36647Orientation.signs 23 0x42969254956242969254956242969254956292549562429692549562429692549562925442969254427674969564) = box36647_13_gram670_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x42969254956242969254956242969254956292549562429692549562429692549562925442969254427674969564 box36647_13_gram670_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x429692549562429692549562429692549562925495624296925495624296 box36647_13_gram670_run8_eq (box36647_13_gram670_run16_eq))

private def box36647_13_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram670_run16 0 0 4 5 (39324364909651) false).map Grid.toRows)
private def box36647_13_gram670_left : Option (Grid 11) := box36647_13_gram670_leftRows.map Grid.ofRows
private theorem box36647_13_gram670_left_eq : splitChild? row36647Orientation.signs box36647_13_gram670_run16 0 0 4 5 (39324364909651) false = box36647_13_gram670_left := by decide +kernel

private def box36647_13_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram670_run16 0 0 4 5 (39324364909651) true).map Grid.toRows)
private def box36647_13_gram670_right : Option (Grid 11) := box36647_13_gram670_rightRows.map Grid.ofRows
private theorem box36647_13_gram670_right_eq : splitChild? row36647Orientation.signs box36647_13_gram670_run16 0 0 4 5 (39324364909651) true = box36647_13_gram670_right := by decide +kernel

private def box36647_13_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram670_left.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a9819580959854502185a99854215490548542a9614051502182a982a6a295925491549562a96142969254915490729562615292542154956242962194a96492549154956242969254956242514296219492549562425142962194986486549254915495624251))).map Grid.toRows)
private def box36647_13_gram671_run0 : Option (Grid 11) := box36647_13_gram671_run0Rows.map Grid.ofRows
private theorem box36647_13_gram671_run0_eq : (box36647_13_gram670_left.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a9819580959854502185a99854215490548542a9614051502182a982a6a295925491549562a96142969254915490729562615292542154956242962194a96492549154956242969254956242514296219492549562425142962194986486549254915495624251)) = box36647_13_gram671_run0 := by decide +kernel

private def box36647_13_gram671_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram671_run0.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a9819580959854502185a99854215490548542a9614051502182a982a6a295925491549562a96142969254915490729562615292542154956242962194a964925491549562429692549562425142962194925495624251))).map Grid.toRows)
private def box36647_13_gram671_run8 : Option (Grid 11) := box36647_13_gram671_run8Rows.map Grid.ofRows
private theorem box36647_13_gram671_run8_eq : (box36647_13_gram671_run0.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a9819580959854502185a99854215490548542a9614051502182a982a6a295925491549562a96142969254915490729562615292542154956242962194a964925491549562429692549562425142962194925495624251)) = box36647_13_gram671_run8 := by decide +kernel

private def box36647_13_gram671_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram671_run8.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a9819580959854502185a99854215490548542a9614051502182a982a6a295925491549562a96142969254915490729562615292542154956242962194a9649254915495624296))).map Grid.toRows)
private def box36647_13_gram671_run16 : Option (Grid 11) := box36647_13_gram671_run16Rows.map Grid.ofRows
private theorem box36647_13_gram671_run16_eq : (box36647_13_gram671_run8.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a9819580959854502185a99854215490548542a9614051502182a982a6a295925491549562a96142969254915490729562615292542154956242962194a9649254915495624296)) = box36647_13_gram671_run16 := by decide +kernel

private def box36647_13_gram671_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram671_run16.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a9819580959854502185a99854215490548542a9614051502182a982a6a295925491549562a96142969254915490729562615292542154))).map Grid.toRows)
private def box36647_13_gram671_run24 : Option (Grid 11) := box36647_13_gram671_run24Rows.map Grid.ofRows
private theorem box36647_13_gram671_run24_eq : (box36647_13_gram671_run16.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a9819580959854502185a99854215490548542a9614051502182a982a6a295925491549562a96142969254915490729562615292542154)) = box36647_13_gram671_run24 := by decide +kernel

private def box36647_13_gram671_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram671_run24.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a9819580959854502185a99854215490548542a9614051502182a982a6a295925491549562a961))).map Grid.toRows)
private def box36647_13_gram671_run32 : Option (Grid 11) := box36647_13_gram671_run32Rows.map Grid.ofRows
private theorem box36647_13_gram671_run32_eq : (box36647_13_gram671_run24.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a9819580959854502185a99854215490548542a9614051502182a982a6a295925491549562a961)) = box36647_13_gram671_run32 := by decide +kernel

private def box36647_13_gram671_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram671_run32.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a9819580959854502185a99854215490548542a9614051))).map Grid.toRows)
private def box36647_13_gram671_run40 : Option (Grid 11) := box36647_13_gram671_run40Rows.map Grid.ofRows
private theorem box36647_13_gram671_run40_eq : (box36647_13_gram671_run32.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a9819580959854502185a99854215490548542a9614051)) = box36647_13_gram671_run40 := by decide +kernel

private def box36647_13_gram671_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram671_run40.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a9819580959854))).map Grid.toRows)
private def box36647_13_gram671_run48 : Option (Grid 11) := box36647_13_gram671_run48Rows.map Grid.ofRows
private theorem box36647_13_gram671_run48_eq : (box36647_13_gram671_run40.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a9819580959854)) = box36647_13_gram671_run48 := by decide +kernel

private def box36647_13_gram671_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram671_run48.bind (run row36647Orientation.signs 3 0x105440825042))).map Grid.toRows)
private def box36647_13_gram671_run56 : Option (Grid 11) := box36647_13_gram671_run56Rows.map Grid.ofRows
private theorem box36647_13_gram671_run56_eq : (box36647_13_gram671_run48.bind (run row36647Orientation.signs 3 0x105440825042)) = box36647_13_gram671_run56 := by decide +kernel

private theorem box36647_13_gram671_run : box36647_13_gram670_left.bind (run row36647Orientation.signs 59 0x105440825042408180418120821082a9819580959854502185a99854215490548542a9614051502182a982a6a295925491549562a96142969254915490729562615292542154956242962194a96492549154956242969254956242514296219492549562425142962194986486549254915495624251) = box36647_13_gram671_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x105440825042408180418120821082a9819580959854502185a99854215490548542a9614051502182a982a6a295925491549562a96142969254915490729562615292542154956242962194a96492549154956242969254956242514296219492549562425142962194986486549254915495624251 box36647_13_gram671_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x105440825042408180418120821082a9819580959854502185a99854215490548542a9614051502182a982a6a295925491549562a96142969254915490729562615292542154956242962194a964925491549562429692549562425142962194925495624251 box36647_13_gram671_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x105440825042408180418120821082a9819580959854502185a99854215490548542a9614051502182a982a6a295925491549562a96142969254915490729562615292542154956242962194a9649254915495624296 box36647_13_gram671_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x105440825042408180418120821082a9819580959854502185a99854215490548542a9614051502182a982a6a295925491549562a96142969254915490729562615292542154 box36647_13_gram671_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x105440825042408180418120821082a9819580959854502185a99854215490548542a9614051502182a982a6a295925491549562a961 box36647_13_gram671_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x105440825042408180418120821082a9819580959854502185a99854215490548542a9614051 box36647_13_gram671_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x105440825042408180418120821082a9819580959854 box36647_13_gram671_run48_eq (box36647_13_gram671_run56_eq)))))))

def box36647_13_gram671 : Tree 11 := .close 59 0x105440825042408180418120821082a9819580959854502185a99854215490548542a9614051502182a982a6a295925491549562a96142969254915490729562615292542154956242962194a96492549154956242969254956242514296219492549562425142962194986486549254915495624251
private theorem box36647_13_gram671_checked : box36647_13_gram671.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram670_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram671_run (by decide +kernel)

private def box36647_13_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram670_right.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a3428041502181a943a8a495a195915421549562a452a942a3424051502143a842969276a96492542154a492a4729562a452a052a342a96142514296a765a265659461942194a9649864865492549154615443729562a4524251))).map Grid.toRows)
private def box36647_13_gram672_run0 : Option (Grid 11) := box36647_13_gram672_run0Rows.map Grid.ofRows
private theorem box36647_13_gram672_run0_eq : (box36647_13_gram670_right.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a3428041502181a943a8a495a195915421549562a452a942a3424051502143a842969276a96492542154a492a4729562a452a052a342a96142514296a765a265659461942194a9649864865492549154615443729562a4524251)) = box36647_13_gram672_run0 := by decide +kernel

private def box36647_13_gram672_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram672_run0.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a3428041502181a943a8a495a195915421549562a452a942a3424051502143a842969276a96492542154a492a4729562a452a052a342a96142514296a765a265659461942194a9649864))).map Grid.toRows)
private def box36647_13_gram672_run8 : Option (Grid 11) := box36647_13_gram672_run8Rows.map Grid.ofRows
private theorem box36647_13_gram672_run8_eq : (box36647_13_gram672_run0.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a3428041502181a943a8a495a195915421549562a452a942a3424051502143a842969276a96492542154a492a4729562a452a052a342a96142514296a765a265659461942194a9649864)) = box36647_13_gram672_run8 := by decide +kernel

private def box36647_13_gram672_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram672_run8.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a3428041502181a943a8a495a195915421549562a452a942a3424051502143a842969276a96492542154a492a4729562a452a052a342a9614251))).map Grid.toRows)
private def box36647_13_gram672_run16 : Option (Grid 11) := box36647_13_gram672_run16Rows.map Grid.ofRows
private theorem box36647_13_gram672_run16_eq : (box36647_13_gram672_run8.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a3428041502181a943a8a495a195915421549562a452a942a3424051502143a842969276a96492542154a492a4729562a452a052a342a9614251)) = box36647_13_gram672_run16 := by decide +kernel

private def box36647_13_gram672_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram672_run16.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a3428041502181a943a8a495a195915421549562a452a942a3424051502143a842969276a96492542154))).map Grid.toRows)
private def box36647_13_gram672_run24 : Option (Grid 11) := box36647_13_gram672_run24Rows.map Grid.ofRows
private theorem box36647_13_gram672_run24_eq : (box36647_13_gram672_run16.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a3428041502181a943a8a495a195915421549562a452a942a3424051502143a842969276a96492542154)) = box36647_13_gram672_run24 := by decide +kernel

private def box36647_13_gram672_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram672_run24.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a3428041502181a943a8a495a195915421549562a452a942a342))).map Grid.toRows)
private def box36647_13_gram672_run32 : Option (Grid 11) := box36647_13_gram672_run32Rows.map Grid.ofRows
private theorem box36647_13_gram672_run32_eq : (box36647_13_gram672_run24.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a3428041502181a943a8a495a195915421549562a452a942a342)) = box36647_13_gram672_run32 := by decide +kernel

private def box36647_13_gram672_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram672_run32.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a3428041502181a943a8))).map Grid.toRows)
private def box36647_13_gram672_run40 : Option (Grid 11) := box36647_13_gram672_run40Rows.map Grid.ofRows
private theorem box36647_13_gram672_run40_eq : (box36647_13_gram672_run32.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a3428041502181a943a8)) = box36647_13_gram672_run40 := by decide +kernel

private def box36647_13_gram672_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram672_run40.bind (run row36647Orientation.signs 1 0x50a6))).map Grid.toRows)
private def box36647_13_gram672_run48 : Option (Grid 11) := box36647_13_gram672_run48Rows.map Grid.ofRows
private theorem box36647_13_gram672_run48_eq : (box36647_13_gram672_run40.bind (run row36647Orientation.signs 1 0x50a6)) = box36647_13_gram672_run48 := by decide +kernel

private theorem box36647_13_gram672_run : box36647_13_gram670_right.bind (run row36647Orientation.signs 49 0x50a660a5a0836052a3428041502181a943a8a495a195915421549562a452a942a3424051502143a842969276a96492542154a492a4729562a452a052a342a96142514296a765a265659461942194a9649864865492549154615443729562a4524251) = box36647_13_gram672_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x50a660a5a0836052a3428041502181a943a8a495a195915421549562a452a942a3424051502143a842969276a96492542154a492a4729562a452a052a342a96142514296a765a265659461942194a9649864865492549154615443729562a4524251 box36647_13_gram672_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x50a660a5a0836052a3428041502181a943a8a495a195915421549562a452a942a3424051502143a842969276a96492542154a492a4729562a452a052a342a96142514296a765a265659461942194a9649864 box36647_13_gram672_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x50a660a5a0836052a3428041502181a943a8a495a195915421549562a452a942a3424051502143a842969276a96492542154a492a4729562a452a052a342a9614251 box36647_13_gram672_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x50a660a5a0836052a3428041502181a943a8a495a195915421549562a452a942a3424051502143a842969276a96492542154 box36647_13_gram672_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x50a660a5a0836052a3428041502181a943a8a495a195915421549562a452a942a342 box36647_13_gram672_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x50a660a5a0836052a3428041502181a943a8 box36647_13_gram672_run40_eq (box36647_13_gram672_run48_eq))))))

def box36647_13_gram672 : Tree 11 := .close 49 0x50a660a5a0836052a3428041502181a943a8a495a195915421549562a452a942a3424051502143a842969276a96492542154a492a4729562a452a052a342a96142514296a765a265659461942194a9649864865492549154615443729562a4524251
private theorem box36647_13_gram672_checked : box36647_13_gram672.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram670_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram672_run (by decide +kernel)

def box36647_13_gram670 : Tree 11 := .split 23 0x42969254956242969254956242969254956292549562429692549562429692549562925442969254427674969564 4 5 (39324364909651) box36647_13_gram671 box36647_13_gram672
private theorem box36647_13_gram670_checked : box36647_13_gram670.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram666_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram670_run box36647_13_gram670_left_eq box36647_13_gram670_right_eq box36647_13_gram671_checked box36647_13_gram672_checked

def box36647_13_gram666 : Tree 11 := .split 3 0x429774654251 4 6 (-175480232555113) box36647_13_gram667 box36647_13_gram670
theorem box36647_13_gram666_checked : box36647_13_gram666.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram642_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram666_run box36647_13_gram666_left_eq box36647_13_gram666_right_eq box36647_13_gram667_checked box36647_13_gram670_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
