module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box11.Bounds

/-! # Gram checks for row 27696 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram10_left.bind (run row27696Orientation.signs 5 0xa673a395a3b87386b376))).map Grid.toRows)
private def box27696_11_gram11_run0 : Option (Grid 12) := box27696_11_gram11_run0Rows.map Grid.ofRows
private theorem box27696_11_gram11_run0_eq : (box27696_11_gram10_left.bind (run row27696Orientation.signs 5 0xa673a395a3b87386b376)) = box27696_11_gram11_run0 := by decide +kernel

private theorem box27696_11_gram11_run : box27696_11_gram10_left.bind (run row27696Orientation.signs 5 0xa673a395a3b87386b376) = box27696_11_gram11_run0 :=
  box27696_11_gram11_run0_eq

private def box27696_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram11_run0 0 0 7 11 (-89385585287854) false).map Grid.toRows)
private def box27696_11_gram11_left : Option (Grid 12) := box27696_11_gram11_leftRows.map Grid.ofRows
private theorem box27696_11_gram11_left_eq : splitChild? row27696Orientation.signs box27696_11_gram11_run0 0 0 7 11 (-89385585287854) false = box27696_11_gram11_left := by decide +kernel

private def box27696_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram11_run0 0 0 7 11 (-89385585287854) true).map Grid.toRows)
private def box27696_11_gram11_right : Option (Grid 12) := box27696_11_gram11_rightRows.map Grid.ofRows
private theorem box27696_11_gram11_right_eq : splitChild? row27696Orientation.signs box27696_11_gram11_run0 0 0 7 11 (-89385585287854) true = box27696_11_gram11_right := by decide +kernel

private def box27696_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram11_left.bind (run row27696Orientation.signs 9 0x75a3a3657563a653a3b873b8a8b7a6b7b376))).map Grid.toRows)
private def box27696_11_gram12_run0 : Option (Grid 12) := box27696_11_gram12_run0Rows.map Grid.ofRows
private theorem box27696_11_gram12_run0_eq : (box27696_11_gram11_left.bind (run row27696Orientation.signs 9 0x75a3a3657563a653a3b873b8a8b7a6b7b376)) = box27696_11_gram12_run0 := by decide +kernel

private theorem box27696_11_gram12_run : box27696_11_gram11_left.bind (run row27696Orientation.signs 9 0x75a3a3657563a653a3b873b8a8b7a6b7b376) = box27696_11_gram12_run0 :=
  box27696_11_gram12_run0_eq

private def box27696_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram12_run0 0 0 6 7 (44204406539927) false).map Grid.toRows)
private def box27696_11_gram12_left : Option (Grid 12) := box27696_11_gram12_leftRows.map Grid.ofRows
private theorem box27696_11_gram12_left_eq : splitChild? row27696Orientation.signs box27696_11_gram12_run0 0 0 6 7 (44204406539927) false = box27696_11_gram12_left := by decide +kernel

private def box27696_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram12_run0 0 0 6 7 (44204406539927) true).map Grid.toRows)
private def box27696_11_gram12_right : Option (Grid 12) := box27696_11_gram12_rightRows.map Grid.ofRows
private theorem box27696_11_gram12_right_eq : splitChild? row27696Orientation.signs box27696_11_gram12_run0 0 0 6 7 (44204406539927) true = box27696_11_gram12_right := by decide +kernel

private def box27696_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram12_left.bind (run row27696Orientation.signs 32 0x71b6b19661a5a195a675a17571949174b193a19375637163a653915375ba63b9a3b873b8b3a7a9b695b6918653766185a865a365917475a3b583a67385639853865385ba63b9a3b873b8b5a7b3a7b587718653766185a865a36575a3a6738563756363b9a3b873b8b3a773865376a865a36575a3856385ba63b973b8a6b786b797b6b576b376a365a6737563))).map Grid.toRows)
private def box27696_11_gram13_run0 : Option (Grid 12) := box27696_11_gram13_run0Rows.map Grid.ofRows
private theorem box27696_11_gram13_run0_eq : (box27696_11_gram12_left.bind (run row27696Orientation.signs 32 0x71b6b19661a5a195a675a17571949174b193a19375637163a653915375ba63b9a3b873b8b3a7a9b695b6918653766185a865a365917475a3b583a67385639853865385ba63b9a3b873b8b5a7b3a7b587718653766185a865a36575a3a6738563756363b9a3b873b8b3a773865376a865a36575a3856385ba63b973b8a6b786b797b6b576b376a365a6737563)) = box27696_11_gram13_run0 := by decide +kernel

private def box27696_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram13_run0.bind (run row27696Orientation.signs 32 0x71b6b19661a5a195a675a17571949174b193a19375637163a653915375ba63b9a3b873b8b3a7a9b695b6918653766185a865a365917475a3b583a67385639853865385ba63b9a3b873b8b5a7))).map Grid.toRows)
private def box27696_11_gram13_run32 : Option (Grid 12) := box27696_11_gram13_run32Rows.map Grid.ofRows
private theorem box27696_11_gram13_run32_eq : (box27696_11_gram13_run0.bind (run row27696Orientation.signs 32 0x71b6b19661a5a195a675a17571949174b193a19375637163a653915375ba63b9a3b873b8b3a7a9b695b6918653766185a865a365917475a3b583a67385639853865385ba63b9a3b873b8b5a7)) = box27696_11_gram13_run32 := by decide +kernel

private def box27696_11_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram13_run32.bind (run row27696Orientation.signs 6 0x71b6b19661a5a195a675a175))).map Grid.toRows)
private def box27696_11_gram13_run64 : Option (Grid 12) := box27696_11_gram13_run64Rows.map Grid.ofRows
private theorem box27696_11_gram13_run64_eq : (box27696_11_gram13_run32.bind (run row27696Orientation.signs 6 0x71b6b19661a5a195a675a175)) = box27696_11_gram13_run64 := by decide +kernel

private theorem box27696_11_gram13_run : box27696_11_gram12_left.bind (run row27696Orientation.signs 70 0x71b6b19661a5a195a675a17571949174b193a19375637163a653915375ba63b9a3b873b8b3a7a9b695b6918653766185a865a365917475a3b583a67385639853865385ba63b9a3b873b8b5a7b3a7b587718653766185a865a36575a3a6738563756363b9a3b873b8b3a773865376a865a36575a3856385ba63b973b8a6b786b797b6b576b376a365a6737563) = box27696_11_gram13_run64 :=
  run_from_eq row27696Orientation.signs 32 38 0x71b6b19661a5a195a675a17571949174b193a19375637163a653915375ba63b9a3b873b8b3a7a9b695b6918653766185a865a365917475a3b583a67385639853865385ba63b9a3b873b8b5a7b3a7b587718653766185a865a36575a3a6738563756363b9a3b873b8b3a773865376a865a36575a3856385ba63b973b8a6b786b797b6b576b376a365a6737563 box27696_11_gram13_run0_eq (run_from_eq row27696Orientation.signs 32 6 0x71b6b19661a5a195a675a17571949174b193a19375637163a653915375ba63b9a3b873b8b3a7a9b695b6918653766185a865a365917475a3b583a67385639853865385ba63b9a3b873b8b5a7 box27696_11_gram13_run32_eq (box27696_11_gram13_run64_eq))

def box27696_11_gram13 : Tree 12 := .close 70 0x71b6b19661a5a195a675a17571949174b193a19375637163a653915375ba63b9a3b873b8b3a7a9b695b6918653766185a865a365917475a3b583a67385639853865385ba63b9a3b873b8b5a7b3a7b587718653766185a865a36575a3a6738563756363b9a3b873b8b3a773865376a865a36575a3856385ba63b973b8a6b786b797b6b576b376a365a6737563
private theorem box27696_11_gram13_checked : box27696_11_gram13.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box27696_11_gram13_run (by decide +kernel)

private def box27696_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram12_right.bind (run row27696Orientation.signs 10 0x756375ba7386b576a365756373b8a6b786b7b376))).map Grid.toRows)
private def box27696_11_gram14_run0 : Option (Grid 12) := box27696_11_gram14_run0Rows.map Grid.ofRows
private theorem box27696_11_gram14_run0_eq : (box27696_11_gram12_right.bind (run row27696Orientation.signs 10 0x756375ba7386b576a365756373b8a6b786b7b376)) = box27696_11_gram14_run0 := by decide +kernel

private theorem box27696_11_gram14_run : box27696_11_gram12_right.bind (run row27696Orientation.signs 10 0x756375ba7386b576a365756373b8a6b786b7b376) = box27696_11_gram14_run0 :=
  box27696_11_gram14_run0_eq

private def box27696_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram14_run0 0 0 7 11 (-99851822588420) false).map Grid.toRows)
private def box27696_11_gram14_left : Option (Grid 12) := box27696_11_gram14_leftRows.map Grid.ofRows
private theorem box27696_11_gram14_left_eq : splitChild? row27696Orientation.signs box27696_11_gram14_run0 0 0 7 11 (-99851822588420) false = box27696_11_gram14_left := by decide +kernel

private def box27696_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram14_run0 0 0 7 11 (-99851822588420) true).map Grid.toRows)
private def box27696_11_gram14_right : Option (Grid 12) := box27696_11_gram14_rightRows.map Grid.ofRows
private theorem box27696_11_gram14_right_eq : splitChild? row27696Orientation.signs box27696_11_gram14_run0 0 0 7 11 (-99851822588420) true = box27696_11_gram14_right := by decide +kernel

private def box27696_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram14_left.bind (run row27696Orientation.signs 24 0x87a58563756385ba75ba63b973b8b5a8b3a8b5a785a7a865a3658563756385ba75ba63b973b8b3a8a8b7a6b786b7b576))).map Grid.toRows)
private def box27696_11_gram15_run0 : Option (Grid 12) := box27696_11_gram15_run0Rows.map Grid.ofRows
private theorem box27696_11_gram15_run0_eq : (box27696_11_gram14_left.bind (run row27696Orientation.signs 24 0x87a58563756385ba75ba63b973b8b5a8b3a8b5a785a7a865a3658563756385ba75ba63b973b8b3a8a8b7a6b786b7b576)) = box27696_11_gram15_run0 := by decide +kernel

private theorem box27696_11_gram15_run : box27696_11_gram14_left.bind (run row27696Orientation.signs 24 0x87a58563756385ba75ba63b973b8b5a8b3a8b5a785a7a865a3658563756385ba75ba63b973b8b3a8a8b7a6b786b7b576) = box27696_11_gram15_run0 :=
  box27696_11_gram15_run0_eq

def box27696_11_gram15 : Tree 12 := .close 24 0x87a58563756385ba75ba63b973b8b5a8b3a8b5a785a7a865a3658563756385ba75ba63b973b8b3a8a8b7a6b786b7b576
private theorem box27696_11_gram15_checked : box27696_11_gram15.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box27696_11_gram15_run (by decide +kernel)

private def box27696_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram14_right.bind (run row27696Orientation.signs 32 0x7196917661a5719491749754a1937563548185ba71b85498b576b176817691a561a5719475a3b193a1938163985384a795b65386b57691a56385618575a3a1939863856385ba53a973b8b3a8a4b7a9b695b6b5a6a486a18663a591856185a36585639853a65385baa3b8a8b7a6b786b7649797b6b576))).map Grid.toRows)
private def box27696_11_gram16_run0 : Option (Grid 12) := box27696_11_gram16_run0Rows.map Grid.ofRows
private theorem box27696_11_gram16_run0_eq : (box27696_11_gram14_right.bind (run row27696Orientation.signs 32 0x7196917661a5719491749754a1937563548185ba71b85498b576b176817691a561a5719475a3b193a1938163985384a795b65386b57691a56385618575a3a1939863856385ba53a973b8b3a8a4b7a9b695b6b5a6a486a18663a591856185a36585639853a65385baa3b8a8b7a6b786b7649797b6b576)) = box27696_11_gram16_run0 := by decide +kernel

private def box27696_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram16_run0.bind (run row27696Orientation.signs 27 0x7196917661a5719491749754a1937563548185ba71b85498b576b176817691a561a5719475a3b193a1938163985384a795b65386b576))).map Grid.toRows)
private def box27696_11_gram16_run32 : Option (Grid 12) := box27696_11_gram16_run32Rows.map Grid.ofRows
private theorem box27696_11_gram16_run32_eq : (box27696_11_gram16_run0.bind (run row27696Orientation.signs 27 0x7196917661a5719491749754a1937563548185ba71b85498b576b176817691a561a5719475a3b193a1938163985384a795b65386b576)) = box27696_11_gram16_run32 := by decide +kernel

private theorem box27696_11_gram16_run : box27696_11_gram14_right.bind (run row27696Orientation.signs 59 0x7196917661a5719491749754a1937563548185ba71b85498b576b176817691a561a5719475a3b193a1938163985384a795b65386b57691a56385618575a3a1939863856385ba53a973b8b3a8a4b7a9b695b6b5a6a486a18663a591856185a36585639853a65385baa3b8a8b7a6b786b7649797b6b576) = box27696_11_gram16_run32 :=
  run_from_eq row27696Orientation.signs 32 27 0x7196917661a5719491749754a1937563548185ba71b85498b576b176817691a561a5719475a3b193a1938163985384a795b65386b57691a56385618575a3a1939863856385ba53a973b8b3a8a4b7a9b695b6b5a6a486a18663a591856185a36585639853a65385baa3b8a8b7a6b786b7649797b6b576 box27696_11_gram16_run0_eq (box27696_11_gram16_run32_eq)

def box27696_11_gram16 : Tree 12 := .close 59 0x7196917661a5719491749754a1937563548185ba71b85498b576b176817691a561a5719475a3b193a1938163985384a795b65386b57691a56385618575a3a1939863856385ba53a973b8b3a8a4b7a9b695b6b5a6a486a18663a591856185a36585639853a65385baa3b8a8b7a6b786b7649797b6b576
private theorem box27696_11_gram16_checked : box27696_11_gram16.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box27696_11_gram16_run (by decide +kernel)

def box27696_11_gram14 : Tree 12 := .split 10 0x756375ba7386b576a365756373b8a6b786b7b376 7 11 (-99851822588420) box27696_11_gram15 box27696_11_gram16
private theorem box27696_11_gram14_checked : box27696_11_gram14.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box27696_11_gram14_run box27696_11_gram14_left_eq box27696_11_gram14_right_eq box27696_11_gram15_checked box27696_11_gram16_checked

def box27696_11_gram12 : Tree 12 := .split 9 0x75a3a3657563a653a3b873b8a8b7a6b7b376 6 7 (44204406539927) box27696_11_gram13 box27696_11_gram14
private theorem box27696_11_gram12_checked : box27696_11_gram12.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box27696_11_gram12_run box27696_11_gram12_left_eq box27696_11_gram12_right_eq box27696_11_gram13_checked box27696_11_gram14_checked

private def box27696_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram11_right.bind (run row27696Orientation.signs 10 0x63b9b37675a3756363b9a365a3b8a8b7a6b7b376))).map Grid.toRows)
private def box27696_11_gram17_run0 : Option (Grid 12) := box27696_11_gram17_run0Rows.map Grid.ofRows
private theorem box27696_11_gram17_run0_eq : (box27696_11_gram11_right.bind (run row27696Orientation.signs 10 0x63b9b37675a3756363b9a365a3b8a8b7a6b7b376)) = box27696_11_gram17_run0 := by decide +kernel

private theorem box27696_11_gram17_run : box27696_11_gram11_right.bind (run row27696Orientation.signs 10 0x63b9b37675a3756363b9a365a3b8a8b7a6b7b376) = box27696_11_gram17_run0 :=
  box27696_11_gram17_run0_eq

private def box27696_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram17_run0 0 0 6 7 (44204406539927) false).map Grid.toRows)
private def box27696_11_gram17_left : Option (Grid 12) := box27696_11_gram17_leftRows.map Grid.ofRows
private theorem box27696_11_gram17_left_eq : splitChild? row27696Orientation.signs box27696_11_gram17_run0 0 0 6 7 (44204406539927) false = box27696_11_gram17_left := by decide +kernel

private def box27696_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram17_run0 0 0 6 7 (44204406539927) true).map Grid.toRows)
private def box27696_11_gram17_right : Option (Grid 12) := box27696_11_gram17_rightRows.map Grid.ofRows
private theorem box27696_11_gram17_right_eq : splitChild? row27696Orientation.signs box27696_11_gram17_run0 0 0 6 7 (44204406539927) true = box27696_11_gram17_right := by decide +kernel

private def box27696_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram17_left.bind (run row27696Orientation.signs 32 0x97657594957497547563548185ba63b9549795b67396b5768476b376817664856185759471949754b593917385637563548185ba639795b6739654867186b5768476618575a3b5939763856385ba73b886b764b76497639797b695b6b576b376b5737563))).map Grid.toRows)
private def box27696_11_gram18_run0 : Option (Grid 12) := box27696_11_gram18_run0Rows.map Grid.ofRows
private theorem box27696_11_gram18_run0_eq : (box27696_11_gram17_left.bind (run row27696Orientation.signs 32 0x97657594957497547563548185ba63b9549795b67396b5768476b376817664856185759471949754b593917385637563548185ba639795b6739654867186b5768476618575a3b5939763856385ba73b886b764b76497639797b695b6b576b376b5737563)) = box27696_11_gram18_run0 := by decide +kernel

private def box27696_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram18_run0.bind (run row27696Orientation.signs 18 0x97657594957497547563548185ba63b9549795b67396b5768476b3768176648561857594))).map Grid.toRows)
private def box27696_11_gram18_run32 : Option (Grid 12) := box27696_11_gram18_run32Rows.map Grid.ofRows
private theorem box27696_11_gram18_run32_eq : (box27696_11_gram18_run0.bind (run row27696Orientation.signs 18 0x97657594957497547563548185ba63b9549795b67396b5768476b3768176648561857594)) = box27696_11_gram18_run32 := by decide +kernel

private theorem box27696_11_gram18_run : box27696_11_gram17_left.bind (run row27696Orientation.signs 50 0x97657594957497547563548185ba63b9549795b67396b5768476b376817664856185759471949754b593917385637563548185ba639795b6739654867186b5768476618575a3b5939763856385ba73b886b764b76497639797b695b6b576b376b5737563) = box27696_11_gram18_run32 :=
  run_from_eq row27696Orientation.signs 32 18 0x97657594957497547563548185ba63b9549795b67396b5768476b376817664856185759471949754b593917385637563548185ba639795b6739654867186b5768476618575a3b5939763856385ba73b886b764b76497639797b695b6b576b376b5737563 box27696_11_gram18_run0_eq (box27696_11_gram18_run32_eq)

def box27696_11_gram18 : Tree 12 := .close 50 0x97657594957497547563548185ba63b9549795b67396b5768476b376817664856185759471949754b593917385637563548185ba639795b6739654867186b5768476618575a3b5939763856385ba73b886b764b76497639797b695b6b576b376b5737563
private theorem box27696_11_gram18_checked : box27696_11_gram18.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box27696_11_gram18_run (by decide +kernel)

private def box27696_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram17_right.bind (run row27696Orientation.signs 10 0x75a3738663b9b376a36563b973b8a6b786b7b376))).map Grid.toRows)
private def box27696_11_gram19_run0 : Option (Grid 12) := box27696_11_gram19_run0Rows.map Grid.ofRows
private theorem box27696_11_gram19_run0_eq : (box27696_11_gram17_right.bind (run row27696Orientation.signs 10 0x75a3738663b9b376a36563b973b8a6b786b7b376)) = box27696_11_gram19_run0 := by decide +kernel

private theorem box27696_11_gram19_run : box27696_11_gram17_right.bind (run row27696Orientation.signs 10 0x75a3738663b9b376a36563b973b8a6b786b7b376) = box27696_11_gram19_run0 :=
  box27696_11_gram19_run0_eq

private def box27696_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram19_run0 0 0 7 11 (-78919347987288) false).map Grid.toRows)
private def box27696_11_gram19_left : Option (Grid 12) := box27696_11_gram19_leftRows.map Grid.ofRows
private theorem box27696_11_gram19_left_eq : splitChild? row27696Orientation.signs box27696_11_gram19_run0 0 0 7 11 (-78919347987288) false = box27696_11_gram19_left := by decide +kernel

private def box27696_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram19_run0 0 0 7 11 (-78919347987288) true).map Grid.toRows)
private def box27696_11_gram19_right : Option (Grid 12) := box27696_11_gram19_rightRows.map Grid.ofRows
private theorem box27696_11_gram19_right_eq : splitChild? row27696Orientation.signs box27696_11_gram19_run0 0 0 7 11 (-78919347987288) true = box27696_11_gram19_right := by decide +kernel

private def box27696_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram19_left.bind (run row27696Orientation.signs 32 0x9174976161b971b891b6b17661a571949174b193a1b871b891b6b176817661a57194b193a1b8b17691a5618571949174b193a193819385baa1b895b67186b576b176917661857194917475a3b1938193b573756385ba738653867186b576b376917661857194917475a3b5739173756385ba63b9a9b6738671869876b576b3766185a36575a3b57385637563a65385ba63b9a3b873b8a8b7a6b786b797b6b576b376b5737563))).map Grid.toRows)
private def box27696_11_gram20_run0 : Option (Grid 12) := box27696_11_gram20_run0Rows.map Grid.ofRows
private theorem box27696_11_gram20_run0_eq : (box27696_11_gram19_left.bind (run row27696Orientation.signs 32 0x9174976161b971b891b6b17661a571949174b193a1b871b891b6b176817661a57194b193a1b8b17691a5618571949174b193a193819385baa1b895b67186b576b176917661857194917475a3b1938193b573756385ba738653867186b576b376917661857194917475a3b5739173756385ba63b9a9b6738671869876b576b3766185a36575a3b57385637563a65385ba63b9a3b873b8a8b7a6b786b797b6b576b376b5737563)) = box27696_11_gram20_run0 := by decide +kernel

private def box27696_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram20_run0.bind (run row27696Orientation.signs 32 0x9174976161b971b891b6b17661a571949174b193a1b871b891b6b176817661a57194b193a1b8b17691a5618571949174b193a193819385baa1b895b67186b576b176917661857194917475a3b1938193b573756385ba738653867186b576b376917661857194))).map Grid.toRows)
private def box27696_11_gram20_run32 : Option (Grid 12) := box27696_11_gram20_run32Rows.map Grid.ofRows
private theorem box27696_11_gram20_run32_eq : (box27696_11_gram20_run0.bind (run row27696Orientation.signs 32 0x9174976161b971b891b6b17661a571949174b193a1b871b891b6b176817661a57194b193a1b8b17691a5618571949174b193a193819385baa1b895b67186b576b176917661857194917475a3b1938193b573756385ba738653867186b576b376917661857194)) = box27696_11_gram20_run32 := by decide +kernel

private def box27696_11_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram20_run32.bind (run row27696Orientation.signs 19 0x9174976161b971b891b6b17661a571949174b193a1b871b891b6b176817661a57194b193a1b8))).map Grid.toRows)
private def box27696_11_gram20_run64 : Option (Grid 12) := box27696_11_gram20_run64Rows.map Grid.ofRows
private theorem box27696_11_gram20_run64_eq : (box27696_11_gram20_run32.bind (run row27696Orientation.signs 19 0x9174976161b971b891b6b17661a571949174b193a1b871b891b6b176817661a57194b193a1b8)) = box27696_11_gram20_run64 := by decide +kernel

private theorem box27696_11_gram20_run : box27696_11_gram19_left.bind (run row27696Orientation.signs 83 0x9174976161b971b891b6b17661a571949174b193a1b871b891b6b176817661a57194b193a1b8b17691a5618571949174b193a193819385baa1b895b67186b576b176917661857194917475a3b1938193b573756385ba738653867186b576b376917661857194917475a3b5739173756385ba63b9a9b6738671869876b576b3766185a36575a3b57385637563a65385ba63b9a3b873b8a8b7a6b786b797b6b576b376b5737563) = box27696_11_gram20_run64 :=
  run_from_eq row27696Orientation.signs 32 51 0x9174976161b971b891b6b17661a571949174b193a1b871b891b6b176817661a57194b193a1b8b17691a5618571949174b193a193819385baa1b895b67186b576b176917661857194917475a3b1938193b573756385ba738653867186b576b376917661857194917475a3b5739173756385ba63b9a9b6738671869876b576b3766185a36575a3b57385637563a65385ba63b9a3b873b8a8b7a6b786b797b6b576b376b5737563 box27696_11_gram20_run0_eq (run_from_eq row27696Orientation.signs 32 19 0x9174976161b971b891b6b17661a571949174b193a1b871b891b6b176817661a57194b193a1b8b17691a5618571949174b193a193819385baa1b895b67186b576b176917661857194917475a3b1938193b573756385ba738653867186b576b376917661857194 box27696_11_gram20_run32_eq (box27696_11_gram20_run64_eq))

def box27696_11_gram20 : Tree 12 := .close 83 0x9174976161b971b891b6b17661a571949174b193a1b871b891b6b176817661a57194b193a1b8b17691a5618571949174b193a193819385baa1b895b67186b576b176917661857194917475a3b1938193b573756385ba738653867186b576b376917661857194917475a3b5739173756385ba63b9a9b6738671869876b576b3766185a36575a3b57385637563a65385ba63b9a3b873b8a8b7a6b786b797b6b576b376b5737563
private theorem box27696_11_gram20_checked : box27696_11_gram20.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box27696_11_gram20_run (by decide +kernel)

private def box27696_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram19_right.bind (run row27696Orientation.signs 26 0x976575949574548185ba75ba84a795b65486b57675a3b57385ba75baa4b77386b576a365a4b8a3b8a8b7a6b786b764b7649797b6))).map Grid.toRows)
private def box27696_11_gram21_run0 : Option (Grid 12) := box27696_11_gram21_run0Rows.map Grid.ofRows
private theorem box27696_11_gram21_run0_eq : (box27696_11_gram19_right.bind (run row27696Orientation.signs 26 0x976575949574548185ba75ba84a795b65486b57675a3b57385ba75baa4b77386b576a365a4b8a3b8a8b7a6b786b764b7649797b6)) = box27696_11_gram21_run0 := by decide +kernel

private theorem box27696_11_gram21_run : box27696_11_gram19_right.bind (run row27696Orientation.signs 26 0x976575949574548185ba75ba84a795b65486b57675a3b57385ba75baa4b77386b576a365a4b8a3b8a8b7a6b786b764b7649797b6) = box27696_11_gram21_run0 :=
  box27696_11_gram21_run0_eq

def box27696_11_gram21 : Tree 12 := .close 26 0x976575949574548185ba75ba84a795b65486b57675a3b57385ba75baa4b77386b576a365a4b8a3b8a8b7a6b786b764b7649797b6
private theorem box27696_11_gram21_checked : box27696_11_gram21.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box27696_11_gram21_run (by decide +kernel)

def box27696_11_gram19 : Tree 12 := .split 10 0x75a3738663b9b376a36563b973b8a6b786b7b376 7 11 (-78919347987288) box27696_11_gram20 box27696_11_gram21
private theorem box27696_11_gram19_checked : box27696_11_gram19.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box27696_11_gram19_run box27696_11_gram19_left_eq box27696_11_gram19_right_eq box27696_11_gram20_checked box27696_11_gram21_checked

def box27696_11_gram17 : Tree 12 := .split 10 0x63b9b37675a3756363b9a365a3b8a8b7a6b7b376 6 7 (44204406539927) box27696_11_gram18 box27696_11_gram19
private theorem box27696_11_gram17_checked : box27696_11_gram17.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box27696_11_gram17_run box27696_11_gram17_left_eq box27696_11_gram17_right_eq box27696_11_gram18_checked box27696_11_gram19_checked

def box27696_11_gram11 : Tree 12 := .split 5 0xa673a395a3b87386b376 7 11 (-89385585287854) box27696_11_gram12 box27696_11_gram17
theorem box27696_11_gram11_checked : box27696_11_gram11.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box27696_11_gram11_run box27696_11_gram11_left_eq box27696_11_gram11_right_eq box27696_11_gram12_checked box27696_11_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
