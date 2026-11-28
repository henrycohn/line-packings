module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram806_right.bind (run row17503Orientation.signs 6 0xa371903191a891a4718387a1))).map Grid.toRows)
private def box17503_12_gram840_run0 : Option (Grid 11) := box17503_12_gram840_run0Rows.map Grid.ofRows
private theorem box17503_12_gram840_run0_eq : (box17503_12_gram806_right.bind (run row17503Orientation.signs 6 0xa371903191a891a4718387a1)) = box17503_12_gram840_run0 := by decide +kernel

private theorem box17503_12_gram840_run : box17503_12_gram806_right.bind (run row17503Orientation.signs 6 0xa371903191a891a4718387a1) = box17503_12_gram840_run0 :=
  box17503_12_gram840_run0_eq

private def box17503_12_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram840_run0 0 0 8 10 (-174951694146126) false).map Grid.toRows)
private def box17503_12_gram840_left : Option (Grid 11) := box17503_12_gram840_leftRows.map Grid.ofRows
private theorem box17503_12_gram840_left_eq : splitChild? row17503Orientation.signs box17503_12_gram840_run0 0 0 8 10 (-174951694146126) false = box17503_12_gram840_left := by decide +kernel

private def box17503_12_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram840_run0 0 0 8 10 (-174951694146126) true).map Grid.toRows)
private def box17503_12_gram840_right : Option (Grid 11) := box17503_12_gram840_rightRows.map Grid.ofRows
private theorem box17503_12_gram840_right_eq : splitChild? row17503Orientation.signs box17503_12_gram840_run0 0 0 8 10 (-174951694146126) true = box17503_12_gram840_right := by decide +kernel

private def box17503_12_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram840_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_12_gram841_run0 : Option (Grid 11) := box17503_12_gram841_run0Rows.map Grid.ofRows
private theorem box17503_12_gram841_run0_eq : (box17503_12_gram840_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_12_gram841_run0 := by decide +kernel

private theorem box17503_12_gram841_run : box17503_12_gram840_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_12_gram841_run0 :=
  box17503_12_gram841_run0_eq

def box17503_12_gram841 : Tree 11 := .close 1 0x91a8
private theorem box17503_12_gram841_checked : box17503_12_gram841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram840_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram841_run (by decide +kernel)

private def box17503_12_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram840_right.bind (run row17503Orientation.signs 2 0xa38553a8))).map Grid.toRows)
private def box17503_12_gram842_run0 : Option (Grid 11) := box17503_12_gram842_run0Rows.map Grid.ofRows
private theorem box17503_12_gram842_run0_eq : (box17503_12_gram840_right.bind (run row17503Orientation.signs 2 0xa38553a8)) = box17503_12_gram842_run0 := by decide +kernel

private theorem box17503_12_gram842_run : box17503_12_gram840_right.bind (run row17503Orientation.signs 2 0xa38553a8) = box17503_12_gram842_run0 :=
  box17503_12_gram842_run0_eq

private def box17503_12_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram842_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram842_left : Option (Grid 11) := box17503_12_gram842_leftRows.map Grid.ofRows
private theorem box17503_12_gram842_left_eq : splitChild? row17503Orientation.signs box17503_12_gram842_run0 0 0 1 8 (127412003606019) false = box17503_12_gram842_left := by decide +kernel

private def box17503_12_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram842_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram842_right : Option (Grid 11) := box17503_12_gram842_rightRows.map Grid.ofRows
private theorem box17503_12_gram842_right_eq : splitChild? row17503Orientation.signs box17503_12_gram842_run0 0 0 1 8 (127412003606019) true = box17503_12_gram842_right := by decide +kernel

private def box17503_12_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram842_left.bind (run row17503Orientation.signs 8 0x619464a97481a98084a1a08190818031))).map Grid.toRows)
private def box17503_12_gram843_run0 : Option (Grid 11) := box17503_12_gram843_run0Rows.map Grid.ofRows
private theorem box17503_12_gram843_run0_eq : (box17503_12_gram842_left.bind (run row17503Orientation.signs 8 0x619464a97481a98084a1a08190818031)) = box17503_12_gram843_run0 := by decide +kernel

private theorem box17503_12_gram843_run : box17503_12_gram842_left.bind (run row17503Orientation.signs 8 0x619464a97481a98084a1a08190818031) = box17503_12_gram843_run0 :=
  box17503_12_gram843_run0_eq

private def box17503_12_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram843_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram843_left : Option (Grid 11) := box17503_12_gram843_leftRows.map Grid.ofRows
private theorem box17503_12_gram843_left_eq : splitChild? row17503Orientation.signs box17503_12_gram843_run0 0 0 1 10 (137670265682877) false = box17503_12_gram843_left := by decide +kernel

private def box17503_12_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram843_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram843_right : Option (Grid 11) := box17503_12_gram843_rightRows.map Grid.ofRows
private theorem box17503_12_gram843_right_eq : splitChild? row17503Orientation.signs box17503_12_gram843_run0 0 0 1 10 (137670265682877) true = box17503_12_gram843_right := by decide +kernel

private def box17503_12_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram843_left.bind (run row17503Orientation.signs 1 0x74a1))).map Grid.toRows)
private def box17503_12_gram844_run0 : Option (Grid 11) := box17503_12_gram844_run0Rows.map Grid.ofRows
private theorem box17503_12_gram844_run0_eq : (box17503_12_gram843_left.bind (run row17503Orientation.signs 1 0x74a1)) = box17503_12_gram844_run0 := by decide +kernel

private theorem box17503_12_gram844_run : box17503_12_gram843_left.bind (run row17503Orientation.signs 1 0x74a1) = box17503_12_gram844_run0 :=
  box17503_12_gram844_run0_eq

private def box17503_12_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram844_run0 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram844_left : Option (Grid 11) := box17503_12_gram844_leftRows.map Grid.ofRows
private theorem box17503_12_gram844_left_eq : splitChild? row17503Orientation.signs box17503_12_gram844_run0 0 0 8 10 (-162524551325044) false = box17503_12_gram844_left := by decide +kernel

private def box17503_12_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram844_run0 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram844_right : Option (Grid 11) := box17503_12_gram844_rightRows.map Grid.ofRows
private theorem box17503_12_gram844_right_eq : splitChild? row17503Orientation.signs box17503_12_gram844_run0 0 0 8 10 (-162524551325044) true = box17503_12_gram844_right := by decide +kernel

private def box17503_12_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram844_left.bind (run row17503Orientation.signs 8 0x21a5517275a1a2717261218061a95198619495a39381a371a94121a064a995a875a891a8a098718387a1a081a980))).map Grid.toRows)
private def box17503_12_gram845_run0 : Option (Grid 11) := box17503_12_gram845_run0Rows.map Grid.ofRows
private theorem box17503_12_gram845_run0_eq : (box17503_12_gram844_left.bind (run row17503Orientation.signs 8 0x21a5517275a1a2717261218061a95198619495a39381a371a94121a064a995a875a891a8a098718387a1a081a980)) = box17503_12_gram845_run0 := by decide +kernel

private def box17503_12_gram845_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram845_run0.bind (run row17503Orientation.signs 8 0x21a5517275a1a2717261218061a95198619495a39381a371a94121a064a9))).map Grid.toRows)
private def box17503_12_gram845_run8 : Option (Grid 11) := box17503_12_gram845_run8Rows.map Grid.ofRows
private theorem box17503_12_gram845_run8_eq : (box17503_12_gram845_run0.bind (run row17503Orientation.signs 8 0x21a5517275a1a2717261218061a95198619495a39381a371a94121a064a9)) = box17503_12_gram845_run8 := by decide +kernel

private def box17503_12_gram845_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram845_run8.bind (run row17503Orientation.signs 7 0x21a5517275a1a2717261218061a9))).map Grid.toRows)
private def box17503_12_gram845_run16 : Option (Grid 11) := box17503_12_gram845_run16Rows.map Grid.ofRows
private theorem box17503_12_gram845_run16_eq : (box17503_12_gram845_run8.bind (run row17503Orientation.signs 7 0x21a5517275a1a2717261218061a9)) = box17503_12_gram845_run16 := by decide +kernel

private theorem box17503_12_gram845_run : box17503_12_gram844_left.bind (run row17503Orientation.signs 23 0x21a5517275a1a2717261218061a95198619495a39381a371a94121a064a995a875a891a8a098718387a1a081a980) = box17503_12_gram845_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a5517275a1a2717261218061a95198619495a39381a371a94121a064a995a875a891a8a098718387a1a081a980 box17503_12_gram845_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a5517275a1a2717261218061a95198619495a39381a371a94121a064a9 box17503_12_gram845_run8_eq (box17503_12_gram845_run16_eq))

def box17503_12_gram845 : Tree 11 := .close 23 0x21a5517275a1a2717261218061a95198619495a39381a371a94121a064a995a875a891a8a098718387a1a081a980
private theorem box17503_12_gram845_checked : box17503_12_gram845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram844_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram845_run (by decide +kernel)

private def box17503_12_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram844_right.bind (run row17503Orientation.signs 4 0x95a875a853a882a5))).map Grid.toRows)
private def box17503_12_gram846_run0 : Option (Grid 11) := box17503_12_gram846_run0Rows.map Grid.ofRows
private theorem box17503_12_gram846_run0_eq : (box17503_12_gram844_right.bind (run row17503Orientation.signs 4 0x95a875a853a882a5)) = box17503_12_gram846_run0 := by decide +kernel

private theorem box17503_12_gram846_run : box17503_12_gram844_right.bind (run row17503Orientation.signs 4 0x95a875a853a882a5) = box17503_12_gram846_run0 :=
  box17503_12_gram846_run0_eq

private def box17503_12_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram846_run0 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram846_left : Option (Grid 11) := box17503_12_gram846_leftRows.map Grid.ofRows
private theorem box17503_12_gram846_left_eq : splitChild? row17503Orientation.signs box17503_12_gram846_run0 0 0 1 8 (115346340908974) false = box17503_12_gram846_left := by decide +kernel

private def box17503_12_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram846_run0 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram846_right : Option (Grid 11) := box17503_12_gram846_rightRows.map Grid.ofRows
private theorem box17503_12_gram846_right_eq : splitChild? row17503Orientation.signs box17503_12_gram846_run0 0 0 1 8 (115346340908974) true = box17503_12_gram846_right := by decide +kernel

private def box17503_12_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram846_left.bind (run row17503Orientation.signs 8 0x619464926482917261729762615292a172a172612180824064206120427682a5a28560846592605292a1408186717261a2517251823184904280218061204210321051a850a85198a098729695a384a192a1a3819381408180312180))).map Grid.toRows)
private def box17503_12_gram847_run0 : Option (Grid 11) := box17503_12_gram847_run0Rows.map Grid.ofRows
private theorem box17503_12_gram847_run0_eq : (box17503_12_gram846_left.bind (run row17503Orientation.signs 8 0x619464926482917261729762615292a172a172612180824064206120427682a5a28560846592605292a1408186717261a2517251823184904280218061204210321051a850a85198a098729695a384a192a1a3819381408180312180)) = box17503_12_gram847_run0 := by decide +kernel

private def box17503_12_gram847_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram847_run0.bind (run row17503Orientation.signs 8 0x619464926482917261729762615292a172a172612180824064206120427682a5a28560846592605292a1408186717261a2517251823184904280218061204210321051a850a85198a0987296))).map Grid.toRows)
private def box17503_12_gram847_run8 : Option (Grid 11) := box17503_12_gram847_run8Rows.map Grid.ofRows
private theorem box17503_12_gram847_run8_eq : (box17503_12_gram847_run0.bind (run row17503Orientation.signs 8 0x619464926482917261729762615292a172a172612180824064206120427682a5a28560846592605292a1408186717261a2517251823184904280218061204210321051a850a85198a0987296)) = box17503_12_gram847_run8 := by decide +kernel

private def box17503_12_gram847_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram847_run8.bind (run row17503Orientation.signs 8 0x619464926482917261729762615292a172a172612180824064206120427682a5a28560846592605292a1408186717261a25172518231849042802180))).map Grid.toRows)
private def box17503_12_gram847_run16 : Option (Grid 11) := box17503_12_gram847_run16Rows.map Grid.ofRows
private theorem box17503_12_gram847_run16_eq : (box17503_12_gram847_run8.bind (run row17503Orientation.signs 8 0x619464926482917261729762615292a172a172612180824064206120427682a5a28560846592605292a1408186717261a25172518231849042802180)) = box17503_12_gram847_run16 := by decide +kernel

private def box17503_12_gram847_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram847_run16.bind (run row17503Orientation.signs 8 0x619464926482917261729762615292a172a172612180824064206120427682a5a28560846592605292a14081))).map Grid.toRows)
private def box17503_12_gram847_run24 : Option (Grid 11) := box17503_12_gram847_run24Rows.map Grid.ofRows
private theorem box17503_12_gram847_run24_eq : (box17503_12_gram847_run16.bind (run row17503Orientation.signs 8 0x619464926482917261729762615292a172a172612180824064206120427682a5a28560846592605292a14081)) = box17503_12_gram847_run24 := by decide +kernel

private def box17503_12_gram847_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram847_run24.bind (run row17503Orientation.signs 8 0x619464926482917261729762615292a172a172612180824064206120))).map Grid.toRows)
private def box17503_12_gram847_run32 : Option (Grid 11) := box17503_12_gram847_run32Rows.map Grid.ofRows
private theorem box17503_12_gram847_run32_eq : (box17503_12_gram847_run24.bind (run row17503Orientation.signs 8 0x619464926482917261729762615292a172a172612180824064206120)) = box17503_12_gram847_run32 := by decide +kernel

private def box17503_12_gram847_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram847_run32.bind (run row17503Orientation.signs 6 0x619464926482917261729762))).map Grid.toRows)
private def box17503_12_gram847_run40 : Option (Grid 11) := box17503_12_gram847_run40Rows.map Grid.ofRows
private theorem box17503_12_gram847_run40_eq : (box17503_12_gram847_run32.bind (run row17503Orientation.signs 6 0x619464926482917261729762)) = box17503_12_gram847_run40 := by decide +kernel

private theorem box17503_12_gram847_run : box17503_12_gram846_left.bind (run row17503Orientation.signs 46 0x619464926482917261729762615292a172a172612180824064206120427682a5a28560846592605292a1408186717261a2517251823184904280218061204210321051a850a85198a098729695a384a192a1a3819381408180312180) = box17503_12_gram847_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x619464926482917261729762615292a172a172612180824064206120427682a5a28560846592605292a1408186717261a2517251823184904280218061204210321051a850a85198a098729695a384a192a1a3819381408180312180 box17503_12_gram847_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x619464926482917261729762615292a172a172612180824064206120427682a5a28560846592605292a1408186717261a2517251823184904280218061204210321051a850a85198a0987296 box17503_12_gram847_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x619464926482917261729762615292a172a172612180824064206120427682a5a28560846592605292a1408186717261a25172518231849042802180 box17503_12_gram847_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x619464926482917261729762615292a172a172612180824064206120427682a5a28560846592605292a14081 box17503_12_gram847_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x619464926482917261729762615292a172a172612180824064206120 box17503_12_gram847_run32_eq (box17503_12_gram847_run40_eq)))))

def box17503_12_gram847 : Tree 11 := .close 46 0x619464926482917261729762615292a172a172612180824064206120427682a5a28560846592605292a1408186717261a2517251823184904280218061204210321051a850a85198a098729695a384a192a1a3819381408180312180
private theorem box17503_12_gram847_checked : box17503_12_gram847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram846_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram847_run (by decide +kernel)

private def box17503_12_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram846_right.bind (run row17503Orientation.signs 8 0x90626052608165718690652061209276619460849052605297a175a192a140818671a25172512180215064a961a975a851a850a85198a09895a3718387a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_12_gram848_run0 : Option (Grid 11) := box17503_12_gram848_run0Rows.map Grid.ofRows
private theorem box17503_12_gram848_run0_eq : (box17503_12_gram846_right.bind (run row17503Orientation.signs 8 0x90626052608165718690652061209276619460849052605297a175a192a140818671a25172512180215064a961a975a851a850a85198a09895a3718387a1a981a3819381a08190818031)) = box17503_12_gram848_run0 := by decide +kernel

private def box17503_12_gram848_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram848_run0.bind (run row17503Orientation.signs 8 0x90626052608165718690652061209276619460849052605297a175a192a140818671a25172512180215064a961a975a851a850a85198a09895a3))).map Grid.toRows)
private def box17503_12_gram848_run8 : Option (Grid 11) := box17503_12_gram848_run8Rows.map Grid.ofRows
private theorem box17503_12_gram848_run8_eq : (box17503_12_gram848_run0.bind (run row17503Orientation.signs 8 0x90626052608165718690652061209276619460849052605297a175a192a140818671a25172512180215064a961a975a851a850a85198a09895a3)) = box17503_12_gram848_run8 := by decide +kernel

private def box17503_12_gram848_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram848_run8.bind (run row17503Orientation.signs 8 0x90626052608165718690652061209276619460849052605297a175a192a140818671a251725121802150))).map Grid.toRows)
private def box17503_12_gram848_run16 : Option (Grid 11) := box17503_12_gram848_run16Rows.map Grid.ofRows
private theorem box17503_12_gram848_run16_eq : (box17503_12_gram848_run8.bind (run row17503Orientation.signs 8 0x90626052608165718690652061209276619460849052605297a175a192a140818671a251725121802150)) = box17503_12_gram848_run16 := by decide +kernel

private def box17503_12_gram848_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram848_run16.bind (run row17503Orientation.signs 8 0x90626052608165718690652061209276619460849052605297a1))).map Grid.toRows)
private def box17503_12_gram848_run24 : Option (Grid 11) := box17503_12_gram848_run24Rows.map Grid.ofRows
private theorem box17503_12_gram848_run24_eq : (box17503_12_gram848_run16.bind (run row17503Orientation.signs 8 0x90626052608165718690652061209276619460849052605297a1)) = box17503_12_gram848_run24 := by decide +kernel

private def box17503_12_gram848_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram848_run24.bind (run row17503Orientation.signs 5 0x90626052608165718690))).map Grid.toRows)
private def box17503_12_gram848_run32 : Option (Grid 11) := box17503_12_gram848_run32Rows.map Grid.ofRows
private theorem box17503_12_gram848_run32_eq : (box17503_12_gram848_run24.bind (run row17503Orientation.signs 5 0x90626052608165718690)) = box17503_12_gram848_run32 := by decide +kernel

private theorem box17503_12_gram848_run : box17503_12_gram846_right.bind (run row17503Orientation.signs 37 0x90626052608165718690652061209276619460849052605297a175a192a140818671a25172512180215064a961a975a851a850a85198a09895a3718387a1a981a3819381a08190818031) = box17503_12_gram848_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x90626052608165718690652061209276619460849052605297a175a192a140818671a25172512180215064a961a975a851a850a85198a09895a3718387a1a981a3819381a08190818031 box17503_12_gram848_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x90626052608165718690652061209276619460849052605297a175a192a140818671a25172512180215064a961a975a851a850a85198a09895a3 box17503_12_gram848_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x90626052608165718690652061209276619460849052605297a175a192a140818671a251725121802150 box17503_12_gram848_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x90626052608165718690652061209276619460849052605297a1 box17503_12_gram848_run24_eq (box17503_12_gram848_run32_eq))))

def box17503_12_gram848 : Tree 11 := .close 37 0x90626052608165718690652061209276619460849052605297a175a192a140818671a25172512180215064a961a975a851a850a85198a09895a3718387a1a981a3819381a08190818031
private theorem box17503_12_gram848_checked : box17503_12_gram848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram846_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram848_run (by decide +kernel)

def box17503_12_gram846 : Tree 11 := .split 4 0x95a875a853a882a5 1 8 (115346340908974) box17503_12_gram847 box17503_12_gram848
private theorem box17503_12_gram846_checked : box17503_12_gram846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram844_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram846_run box17503_12_gram846_left_eq box17503_12_gram846_right_eq box17503_12_gram847_checked box17503_12_gram848_checked

def box17503_12_gram844 : Tree 11 := .split 1 0x74a1 8 10 (-162524551325044) box17503_12_gram845 box17503_12_gram846
private theorem box17503_12_gram844_checked : box17503_12_gram844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram843_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram844_run box17503_12_gram844_left_eq box17503_12_gram844_right_eq box17503_12_gram845_checked box17503_12_gram846_checked

private def box17503_12_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram843_right.bind (run row17503Orientation.signs 8 0x21a7218682a5a2858671a271827172612180619421a064a961a9a0989081a94191a891a4718387a1a081))).map Grid.toRows)
private def box17503_12_gram849_run0 : Option (Grid 11) := box17503_12_gram849_run0Rows.map Grid.ofRows
private theorem box17503_12_gram849_run0_eq : (box17503_12_gram843_right.bind (run row17503Orientation.signs 8 0x21a7218682a5a2858671a271827172612180619421a064a961a9a0989081a94191a891a4718387a1a081)) = box17503_12_gram849_run0 := by decide +kernel

private def box17503_12_gram849_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram849_run0.bind (run row17503Orientation.signs 8 0x21a7218682a5a2858671a271827172612180619421a064a961a9))).map Grid.toRows)
private def box17503_12_gram849_run8 : Option (Grid 11) := box17503_12_gram849_run8Rows.map Grid.ofRows
private theorem box17503_12_gram849_run8_eq : (box17503_12_gram849_run0.bind (run row17503Orientation.signs 8 0x21a7218682a5a2858671a271827172612180619421a064a961a9)) = box17503_12_gram849_run8 := by decide +kernel

private def box17503_12_gram849_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram849_run8.bind (run row17503Orientation.signs 5 0x21a7218682a5a2858671))).map Grid.toRows)
private def box17503_12_gram849_run16 : Option (Grid 11) := box17503_12_gram849_run16Rows.map Grid.ofRows
private theorem box17503_12_gram849_run16_eq : (box17503_12_gram849_run8.bind (run row17503Orientation.signs 5 0x21a7218682a5a2858671)) = box17503_12_gram849_run16 := by decide +kernel

private theorem box17503_12_gram849_run : box17503_12_gram843_right.bind (run row17503Orientation.signs 21 0x21a7218682a5a2858671a271827172612180619421a064a961a9a0989081a94191a891a4718387a1a081) = box17503_12_gram849_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a7218682a5a2858671a271827172612180619421a064a961a9a0989081a94191a891a4718387a1a081 box17503_12_gram849_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7218682a5a2858671a271827172612180619421a064a961a9 box17503_12_gram849_run8_eq (box17503_12_gram849_run16_eq))

def box17503_12_gram849 : Tree 11 := .close 21 0x21a7218682a5a2858671a271827172612180619421a064a961a9a0989081a94191a891a4718387a1a081
private theorem box17503_12_gram849_checked : box17503_12_gram849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram843_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram849_run (by decide +kernel)

def box17503_12_gram843 : Tree 11 := .split 8 0x619464a97481a98084a1a08190818031 1 10 (137670265682877) box17503_12_gram844 box17503_12_gram849
private theorem box17503_12_gram843_checked : box17503_12_gram843.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram842_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram843_run box17503_12_gram843_left_eq box17503_12_gram843_right_eq box17503_12_gram844_checked box17503_12_gram849_checked

private def box17503_12_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram842_right.bind (run row17503Orientation.signs 8 0x40a5a085408554a35062439160816571869061a9519850986194608495a3605284a186716571a371a941903164a961a993a8a3985198a1946194508495a354a354a140a1849143919381a371a94164a975a853a891a85198a09895a3718387a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_12_gram850_run0 : Option (Grid 11) := box17503_12_gram850_run0Rows.map Grid.ofRows
private theorem box17503_12_gram850_run0_eq : (box17503_12_gram842_right.bind (run row17503Orientation.signs 8 0x40a5a085408554a35062439160816571869061a9519850986194608495a3605284a186716571a371a941903164a961a993a8a3985198a1946194508495a354a354a140a1849143919381a371a94164a975a853a891a85198a09895a3718387a1a981a3819381a08190818031)) = box17503_12_gram850_run0 := by decide +kernel

private def box17503_12_gram850_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram850_run0.bind (run row17503Orientation.signs 8 0x40a5a085408554a35062439160816571869061a9519850986194608495a3605284a186716571a371a941903164a961a993a8a3985198a1946194508495a354a354a140a1849143919381a371a94164a975a853a891a85198a09895a3))).map Grid.toRows)
private def box17503_12_gram850_run8 : Option (Grid 11) := box17503_12_gram850_run8Rows.map Grid.ofRows
private theorem box17503_12_gram850_run8_eq : (box17503_12_gram850_run0.bind (run row17503Orientation.signs 8 0x40a5a085408554a35062439160816571869061a9519850986194608495a3605284a186716571a371a941903164a961a993a8a3985198a1946194508495a354a354a140a1849143919381a371a94164a975a853a891a85198a09895a3)) = box17503_12_gram850_run8 := by decide +kernel

private def box17503_12_gram850_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram850_run8.bind (run row17503Orientation.signs 8 0x40a5a085408554a35062439160816571869061a9519850986194608495a3605284a186716571a371a941903164a961a993a8a3985198a1946194508495a354a354a140a1849143919381a371))).map Grid.toRows)
private def box17503_12_gram850_run16 : Option (Grid 11) := box17503_12_gram850_run16Rows.map Grid.ofRows
private theorem box17503_12_gram850_run16_eq : (box17503_12_gram850_run8.bind (run row17503Orientation.signs 8 0x40a5a085408554a35062439160816571869061a9519850986194608495a3605284a186716571a371a941903164a961a993a8a3985198a1946194508495a354a354a140a1849143919381a371)) = box17503_12_gram850_run16 := by decide +kernel

private def box17503_12_gram850_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram850_run16.bind (run row17503Orientation.signs 8 0x40a5a085408554a35062439160816571869061a9519850986194608495a3605284a186716571a371a941903164a961a993a8a3985198a19461945084))).map Grid.toRows)
private def box17503_12_gram850_run24 : Option (Grid 11) := box17503_12_gram850_run24Rows.map Grid.ofRows
private theorem box17503_12_gram850_run24_eq : (box17503_12_gram850_run16.bind (run row17503Orientation.signs 8 0x40a5a085408554a35062439160816571869061a9519850986194608495a3605284a186716571a371a941903164a961a993a8a3985198a19461945084)) = box17503_12_gram850_run24 := by decide +kernel

private def box17503_12_gram850_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram850_run24.bind (run row17503Orientation.signs 8 0x40a5a085408554a35062439160816571869061a9519850986194608495a3605284a186716571a371a9419031))).map Grid.toRows)
private def box17503_12_gram850_run32 : Option (Grid 11) := box17503_12_gram850_run32Rows.map Grid.ofRows
private theorem box17503_12_gram850_run32_eq : (box17503_12_gram850_run24.bind (run row17503Orientation.signs 8 0x40a5a085408554a35062439160816571869061a9519850986194608495a3605284a186716571a371a9419031)) = box17503_12_gram850_run32 := by decide +kernel

private def box17503_12_gram850_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram850_run32.bind (run row17503Orientation.signs 8 0x40a5a085408554a35062439160816571869061a95198509861946084))).map Grid.toRows)
private def box17503_12_gram850_run40 : Option (Grid 11) := box17503_12_gram850_run40Rows.map Grid.ofRows
private theorem box17503_12_gram850_run40_eq : (box17503_12_gram850_run32.bind (run row17503Orientation.signs 8 0x40a5a085408554a35062439160816571869061a95198509861946084)) = box17503_12_gram850_run40 := by decide +kernel

private def box17503_12_gram850_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram850_run40.bind (run row17503Orientation.signs 6 0x40a5a085408554a350624391))).map Grid.toRows)
private def box17503_12_gram850_run48 : Option (Grid 11) := box17503_12_gram850_run48Rows.map Grid.ofRows
private theorem box17503_12_gram850_run48_eq : (box17503_12_gram850_run40.bind (run row17503Orientation.signs 6 0x40a5a085408554a350624391)) = box17503_12_gram850_run48 := by decide +kernel

private theorem box17503_12_gram850_run : box17503_12_gram842_right.bind (run row17503Orientation.signs 54 0x40a5a085408554a35062439160816571869061a9519850986194608495a3605284a186716571a371a941903164a961a993a8a3985198a1946194508495a354a354a140a1849143919381a371a94164a975a853a891a85198a09895a3718387a1a981a3819381a08190818031) = box17503_12_gram850_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x40a5a085408554a35062439160816571869061a9519850986194608495a3605284a186716571a371a941903164a961a993a8a3985198a1946194508495a354a354a140a1849143919381a371a94164a975a853a891a85198a09895a3718387a1a981a3819381a08190818031 box17503_12_gram850_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x40a5a085408554a35062439160816571869061a9519850986194608495a3605284a186716571a371a941903164a961a993a8a3985198a1946194508495a354a354a140a1849143919381a371a94164a975a853a891a85198a09895a3 box17503_12_gram850_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x40a5a085408554a35062439160816571869061a9519850986194608495a3605284a186716571a371a941903164a961a993a8a3985198a1946194508495a354a354a140a1849143919381a371 box17503_12_gram850_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x40a5a085408554a35062439160816571869061a9519850986194608495a3605284a186716571a371a941903164a961a993a8a3985198a19461945084 box17503_12_gram850_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x40a5a085408554a35062439160816571869061a9519850986194608495a3605284a186716571a371a9419031 box17503_12_gram850_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x40a5a085408554a35062439160816571869061a95198509861946084 box17503_12_gram850_run40_eq (box17503_12_gram850_run48_eq))))))

def box17503_12_gram850 : Tree 11 := .close 54 0x40a5a085408554a35062439160816571869061a9519850986194608495a3605284a186716571a371a941903164a961a993a8a3985198a1946194508495a354a354a140a1849143919381a371a94164a975a853a891a85198a09895a3718387a1a981a3819381a08190818031
private theorem box17503_12_gram850_checked : box17503_12_gram850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram842_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram850_run (by decide +kernel)

def box17503_12_gram842 : Tree 11 := .split 2 0xa38553a8 1 8 (127412003606019) box17503_12_gram843 box17503_12_gram850
private theorem box17503_12_gram842_checked : box17503_12_gram842.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram840_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram842_run box17503_12_gram842_left_eq box17503_12_gram842_right_eq box17503_12_gram843_checked box17503_12_gram850_checked

def box17503_12_gram840 : Tree 11 := .split 6 0xa371903191a891a4718387a1 8 10 (-174951694146126) box17503_12_gram841 box17503_12_gram842
theorem box17503_12_gram840_checked : box17503_12_gram840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram806_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram840_run box17503_12_gram840_left_eq box17503_12_gram840_right_eq box17503_12_gram841_checked box17503_12_gram842_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
