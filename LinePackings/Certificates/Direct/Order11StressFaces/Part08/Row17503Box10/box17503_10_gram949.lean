module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram935_right.bind (run row17503Orientation.signs 2 0x75a891a8))).map Grid.toRows)
private def box17503_10_gram949_run0 : Option (Grid 11) := box17503_10_gram949_run0Rows.map Grid.ofRows
private theorem box17503_10_gram949_run0_eq : (box17503_10_gram935_right.bind (run row17503Orientation.signs 2 0x75a891a8)) = box17503_10_gram949_run0 := by decide +kernel

private theorem box17503_10_gram949_run : box17503_10_gram935_right.bind (run row17503Orientation.signs 2 0x75a891a8) = box17503_10_gram949_run0 :=
  box17503_10_gram949_run0_eq

private def box17503_10_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram949_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram949_left : Option (Grid 11) := box17503_10_gram949_leftRows.map Grid.ofRows
private theorem box17503_10_gram949_left_eq : splitChild? row17503Orientation.signs box17503_10_gram949_run0 0 0 1 10 (111268983051703) false = box17503_10_gram949_left := by decide +kernel

private def box17503_10_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram949_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram949_right : Option (Grid 11) := box17503_10_gram949_rightRows.map Grid.ofRows
private theorem box17503_10_gram949_right_eq : splitChild? row17503Orientation.signs box17503_10_gram949_run0 0 0 1 10 (111268983051703) true = box17503_10_gram949_right := by decide +kernel

private def box17503_10_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram949_left.bind (run row17503Orientation.signs 4 0x54a151a897a1a941))).map Grid.toRows)
private def box17503_10_gram950_run0 : Option (Grid 11) := box17503_10_gram950_run0Rows.map Grid.ofRows
private theorem box17503_10_gram950_run0_eq : (box17503_10_gram949_left.bind (run row17503Orientation.signs 4 0x54a151a897a1a941)) = box17503_10_gram950_run0 := by decide +kernel

private theorem box17503_10_gram950_run : box17503_10_gram949_left.bind (run row17503Orientation.signs 4 0x54a151a897a1a941) = box17503_10_gram950_run0 :=
  box17503_10_gram950_run0_eq

private def box17503_10_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram950_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram950_left : Option (Grid 11) := box17503_10_gram950_leftRows.map Grid.ofRows
private theorem box17503_10_gram950_left_eq : splitChild? row17503Orientation.signs box17503_10_gram950_run0 0 0 1 8 (186794272551659) false = box17503_10_gram950_left := by decide +kernel

private def box17503_10_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram950_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram950_right : Option (Grid 11) := box17503_10_gram950_rightRows.map Grid.ofRows
private theorem box17503_10_gram950_right_eq : splitChild? row17503Orientation.signs box17503_10_gram950_run0 0 0 1 8 (186794272551659) true = box17503_10_gram950_right := by decide +kernel

private def box17503_10_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram950_left.bind (run row17503Orientation.signs 8 0x74a17451a251a041403151a851989543438153a884a1a38193818031))).map Grid.toRows)
private def box17503_10_gram951_run0 : Option (Grid 11) := box17503_10_gram951_run0Rows.map Grid.ofRows
private theorem box17503_10_gram951_run0_eq : (box17503_10_gram950_left.bind (run row17503Orientation.signs 8 0x74a17451a251a041403151a851989543438153a884a1a38193818031)) = box17503_10_gram951_run0 := by decide +kernel

private def box17503_10_gram951_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram951_run0.bind (run row17503Orientation.signs 6 0x74a17451a251a041403151a8))).map Grid.toRows)
private def box17503_10_gram951_run8 : Option (Grid 11) := box17503_10_gram951_run8Rows.map Grid.ofRows
private theorem box17503_10_gram951_run8_eq : (box17503_10_gram951_run0.bind (run row17503Orientation.signs 6 0x74a17451a251a041403151a8)) = box17503_10_gram951_run8 := by decide +kernel

private theorem box17503_10_gram951_run : box17503_10_gram950_left.bind (run row17503Orientation.signs 14 0x74a17451a251a041403151a851989543438153a884a1a38193818031) = box17503_10_gram951_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x74a17451a251a041403151a851989543438153a884a1a38193818031 box17503_10_gram951_run0_eq (box17503_10_gram951_run8_eq)

private def box17503_10_gram951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram951_run8 0 0 8 10 (-105006321151376) false).map Grid.toRows)
private def box17503_10_gram951_left : Option (Grid 11) := box17503_10_gram951_leftRows.map Grid.ofRows
private theorem box17503_10_gram951_left_eq : splitChild? row17503Orientation.signs box17503_10_gram951_run8 0 0 8 10 (-105006321151376) false = box17503_10_gram951_left := by decide +kernel

private def box17503_10_gram951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram951_run8 0 0 8 10 (-105006321151376) true).map Grid.toRows)
private def box17503_10_gram951_right : Option (Grid 11) := box17503_10_gram951_rightRows.map Grid.ofRows
private theorem box17503_10_gram951_right_eq : splitChild? row17503Orientation.signs box17503_10_gram951_run8 0 0 8 10 (-105006321151376) true = box17503_10_gram951_right := by decide +kernel

private def box17503_10_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram951_left.bind (run row17503Orientation.signs 2 0x91a851a8))).map Grid.toRows)
private def box17503_10_gram952_run0 : Option (Grid 11) := box17503_10_gram952_run0Rows.map Grid.ofRows
private theorem box17503_10_gram952_run0_eq : (box17503_10_gram951_left.bind (run row17503Orientation.signs 2 0x91a851a8)) = box17503_10_gram952_run0 := by decide +kernel

private theorem box17503_10_gram952_run : box17503_10_gram951_left.bind (run row17503Orientation.signs 2 0x91a851a8) = box17503_10_gram952_run0 :=
  box17503_10_gram952_run0_eq

private def box17503_10_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram952_run0 0 0 1 10 (105006321151375) false).map Grid.toRows)
private def box17503_10_gram952_left : Option (Grid 11) := box17503_10_gram952_leftRows.map Grid.ofRows
private theorem box17503_10_gram952_left_eq : splitChild? row17503Orientation.signs box17503_10_gram952_run0 0 0 1 10 (105006321151375) false = box17503_10_gram952_left := by decide +kernel

private def box17503_10_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram952_run0 0 0 1 10 (105006321151375) true).map Grid.toRows)
private def box17503_10_gram952_right : Option (Grid 11) := box17503_10_gram952_rightRows.map Grid.ofRows
private theorem box17503_10_gram952_right_eq : splitChild? row17503Orientation.signs box17503_10_gram952_run0 0 0 1 10 (105006321151375) true = box17503_10_gram952_right := by decide +kernel

private def box17503_10_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram952_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a251725121a051a897a175a1a381a081a251a941))).map Grid.toRows)
private def box17503_10_gram953_run0 : Option (Grid 11) := box17503_10_gram953_run0Rows.map Grid.ofRows
private theorem box17503_10_gram953_run0_eq : (box17503_10_gram952_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a251725121a051a897a175a1a381a081a251a941)) = box17503_10_gram953_run0 := by decide +kernel

private def box17503_10_gram953_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram953_run0.bind (run row17503Orientation.signs 6 0x312032a921a99276a2517251))).map Grid.toRows)
private def box17503_10_gram953_run8 : Option (Grid 11) := box17503_10_gram953_run8Rows.map Grid.ofRows
private theorem box17503_10_gram953_run8_eq : (box17503_10_gram953_run0.bind (run row17503Orientation.signs 6 0x312032a921a99276a2517251)) = box17503_10_gram953_run8 := by decide +kernel

private theorem box17503_10_gram953_run : box17503_10_gram952_left.bind (run row17503Orientation.signs 14 0x312032a921a99276a251725121a051a897a175a1a381a081a251a941) = box17503_10_gram953_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x312032a921a99276a251725121a051a897a175a1a381a081a251a941 box17503_10_gram953_run0_eq (box17503_10_gram953_run8_eq)

def box17503_10_gram953 : Tree 11 := .close 14 0x312032a921a99276a251725121a051a897a175a1a381a081a251a941
private theorem box17503_10_gram953_checked : box17503_10_gram953.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram952_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram953_run (by decide +kernel)

private def box17503_10_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram952_right.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a14351a2517251213032107296927697a175a154a192a1a25172513251a94121a053a891a851a891a475a1a381a081a251))).map Grid.toRows)
private def box17503_10_gram954_run0 : Option (Grid 11) := box17503_10_gram954_run0Rows.map Grid.ofRows
private theorem box17503_10_gram954_run0_eq : (box17503_10_gram952_right.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a14351a2517251213032107296927697a175a154a192a1a25172513251a94121a053a891a851a891a475a1a381a081a251)) = box17503_10_gram954_run0 := by decide +kernel

private def box17503_10_gram954_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram954_run0.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a14351a2517251213032107296927697a175a154a192a1a25172513251a94121a0))).map Grid.toRows)
private def box17503_10_gram954_run8 : Option (Grid 11) := box17503_10_gram954_run8Rows.map Grid.ofRows
private theorem box17503_10_gram954_run8_eq : (box17503_10_gram954_run0.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a14351a2517251213032107296927697a175a154a192a1a25172513251a94121a0)) = box17503_10_gram954_run8 := by decide +kernel

private def box17503_10_gram954_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram954_run8.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a14351a2517251213032107296927697a1))).map Grid.toRows)
private def box17503_10_gram954_run16 : Option (Grid 11) := box17503_10_gram954_run16Rows.map Grid.ofRows
private theorem box17503_10_gram954_run16_eq : (box17503_10_gram954_run8.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a14351a2517251213032107296927697a1)) = box17503_10_gram954_run16 := by decide +kernel

private def box17503_10_gram954_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram954_run16.bind (run row17503Orientation.signs 7 0x21766194645365926372615292a1))).map Grid.toRows)
private def box17503_10_gram954_run24 : Option (Grid 11) := box17503_10_gram954_run24Rows.map Grid.ofRows
private theorem box17503_10_gram954_run24_eq : (box17503_10_gram954_run16.bind (run row17503Orientation.signs 7 0x21766194645365926372615292a1)) = box17503_10_gram954_run24 := by decide +kernel

private theorem box17503_10_gram954_run : box17503_10_gram952_right.bind (run row17503Orientation.signs 31 0x21766194645365926372615292a14351a2517251213032107296927697a175a154a192a1a25172513251a94121a053a891a851a891a475a1a381a081a251) = box17503_10_gram954_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x21766194645365926372615292a14351a2517251213032107296927697a175a154a192a1a25172513251a94121a053a891a851a891a475a1a381a081a251 box17503_10_gram954_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x21766194645365926372615292a14351a2517251213032107296927697a175a154a192a1a25172513251a94121a0 box17503_10_gram954_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x21766194645365926372615292a14351a2517251213032107296927697a1 box17503_10_gram954_run16_eq (box17503_10_gram954_run24_eq)))

def box17503_10_gram954 : Tree 11 := .close 31 0x21766194645365926372615292a14351a2517251213032107296927697a175a154a192a1a25172513251a94121a053a891a851a891a475a1a381a081a251
private theorem box17503_10_gram954_checked : box17503_10_gram954.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram952_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram954_run (by decide +kernel)

def box17503_10_gram952 : Tree 11 := .split 2 0x91a851a8 1 10 (105006321151375) box17503_10_gram953 box17503_10_gram954
private theorem box17503_10_gram952_checked : box17503_10_gram952.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram951_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram952_run box17503_10_gram952_left_eq box17503_10_gram952_right_eq box17503_10_gram953_checked box17503_10_gram954_checked

private def box17503_10_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram951_right.bind (run row17503Orientation.signs 8 0x312021766194325491a2643242a121306120321064974276a2856372976272513251823121303210649772969276976292a1a251725142513251213032107296927692a1a2517251325121303210325121303210325121303210325121a0a25121a075a154a1a251a94121a053a891a851a8a381a081))).map Grid.toRows)
private def box17503_10_gram955_run0 : Option (Grid 11) := box17503_10_gram955_run0Rows.map Grid.ofRows
private theorem box17503_10_gram955_run0_eq : (box17503_10_gram951_right.bind (run row17503Orientation.signs 8 0x312021766194325491a2643242a121306120321064974276a2856372976272513251823121303210649772969276976292a1a251725142513251213032107296927692a1a2517251325121303210325121303210325121303210325121a0a25121a075a154a1a251a94121a053a891a851a8a381a081)) = box17503_10_gram955_run0 := by decide +kernel

private def box17503_10_gram955_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram955_run0.bind (run row17503Orientation.signs 8 0x312021766194325491a2643242a121306120321064974276a2856372976272513251823121303210649772969276976292a1a251725142513251213032107296927692a1a2517251325121303210325121303210325121303210325121a0a25121a075a154a1))).map Grid.toRows)
private def box17503_10_gram955_run8 : Option (Grid 11) := box17503_10_gram955_run8Rows.map Grid.ofRows
private theorem box17503_10_gram955_run8_eq : (box17503_10_gram955_run0.bind (run row17503Orientation.signs 8 0x312021766194325491a2643242a121306120321064974276a2856372976272513251823121303210649772969276976292a1a251725142513251213032107296927692a1a2517251325121303210325121303210325121303210325121a0a25121a075a154a1)) = box17503_10_gram955_run8 := by decide +kernel

private def box17503_10_gram955_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram955_run8.bind (run row17503Orientation.signs 8 0x312021766194325491a2643242a121306120321064974276a2856372976272513251823121303210649772969276976292a1a251725142513251213032107296927692a1a25172513251213032103251213032103251))).map Grid.toRows)
private def box17503_10_gram955_run16 : Option (Grid 11) := box17503_10_gram955_run16Rows.map Grid.ofRows
private theorem box17503_10_gram955_run16_eq : (box17503_10_gram955_run8.bind (run row17503Orientation.signs 8 0x312021766194325491a2643242a121306120321064974276a2856372976272513251823121303210649772969276976292a1a251725142513251213032107296927692a1a25172513251213032103251213032103251)) = box17503_10_gram955_run16 := by decide +kernel

private def box17503_10_gram955_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram955_run16.bind (run row17503Orientation.signs 8 0x312021766194325491a2643242a121306120321064974276a2856372976272513251823121303210649772969276976292a1a251725142513251213032107296927692a1a251))).map Grid.toRows)
private def box17503_10_gram955_run24 : Option (Grid 11) := box17503_10_gram955_run24Rows.map Grid.ofRows
private theorem box17503_10_gram955_run24_eq : (box17503_10_gram955_run16.bind (run row17503Orientation.signs 8 0x312021766194325491a2643242a121306120321064974276a2856372976272513251823121303210649772969276976292a1a251725142513251213032107296927692a1a251)) = box17503_10_gram955_run24 := by decide +kernel

private def box17503_10_gram955_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram955_run24.bind (run row17503Orientation.signs 8 0x312021766194325491a2643242a121306120321064974276a2856372976272513251823121303210649772969276976292a1a2517251))).map Grid.toRows)
private def box17503_10_gram955_run32 : Option (Grid 11) := box17503_10_gram955_run32Rows.map Grid.ofRows
private theorem box17503_10_gram955_run32_eq : (box17503_10_gram955_run24.bind (run row17503Orientation.signs 8 0x312021766194325491a2643242a121306120321064974276a2856372976272513251823121303210649772969276976292a1a2517251)) = box17503_10_gram955_run32 := by decide +kernel

private def box17503_10_gram955_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram955_run32.bind (run row17503Orientation.signs 8 0x312021766194325491a2643242a121306120321064974276a285637297627251325182312130))).map Grid.toRows)
private def box17503_10_gram955_run40 : Option (Grid 11) := box17503_10_gram955_run40Rows.map Grid.ofRows
private theorem box17503_10_gram955_run40_eq : (box17503_10_gram955_run32.bind (run row17503Orientation.signs 8 0x312021766194325491a2643242a121306120321064974276a285637297627251325182312130)) = box17503_10_gram955_run40 := by decide +kernel

private def box17503_10_gram955_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram955_run40.bind (run row17503Orientation.signs 8 0x312021766194325491a2643242a12130612032106497))).map Grid.toRows)
private def box17503_10_gram955_run48 : Option (Grid 11) := box17503_10_gram955_run48Rows.map Grid.ofRows
private theorem box17503_10_gram955_run48_eq : (box17503_10_gram955_run40.bind (run row17503Orientation.signs 8 0x312021766194325491a2643242a12130612032106497)) = box17503_10_gram955_run48 := by decide +kernel

private def box17503_10_gram955_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram955_run48.bind (run row17503Orientation.signs 3 0x312021766194))).map Grid.toRows)
private def box17503_10_gram955_run56 : Option (Grid 11) := box17503_10_gram955_run56Rows.map Grid.ofRows
private theorem box17503_10_gram955_run56_eq : (box17503_10_gram955_run48.bind (run row17503Orientation.signs 3 0x312021766194)) = box17503_10_gram955_run56 := by decide +kernel

private theorem box17503_10_gram955_run : box17503_10_gram951_right.bind (run row17503Orientation.signs 59 0x312021766194325491a2643242a121306120321064974276a2856372976272513251823121303210649772969276976292a1a251725142513251213032107296927692a1a2517251325121303210325121303210325121303210325121a0a25121a075a154a1a251a94121a053a891a851a8a381a081) = box17503_10_gram955_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x312021766194325491a2643242a121306120321064974276a2856372976272513251823121303210649772969276976292a1a251725142513251213032107296927692a1a2517251325121303210325121303210325121303210325121a0a25121a075a154a1a251a94121a053a891a851a8a381a081 box17503_10_gram955_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x312021766194325491a2643242a121306120321064974276a2856372976272513251823121303210649772969276976292a1a251725142513251213032107296927692a1a2517251325121303210325121303210325121303210325121a0a25121a075a154a1 box17503_10_gram955_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x312021766194325491a2643242a121306120321064974276a2856372976272513251823121303210649772969276976292a1a251725142513251213032107296927692a1a25172513251213032103251213032103251 box17503_10_gram955_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x312021766194325491a2643242a121306120321064974276a2856372976272513251823121303210649772969276976292a1a251725142513251213032107296927692a1a251 box17503_10_gram955_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x312021766194325491a2643242a121306120321064974276a2856372976272513251823121303210649772969276976292a1a2517251 box17503_10_gram955_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x312021766194325491a2643242a121306120321064974276a285637297627251325182312130 box17503_10_gram955_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x312021766194325491a2643242a12130612032106497 box17503_10_gram955_run48_eq (box17503_10_gram955_run56_eq)))))))

def box17503_10_gram955 : Tree 11 := .close 59 0x312021766194325491a2643242a121306120321064974276a2856372976272513251823121303210649772969276976292a1a251725142513251213032107296927692a1a2517251325121303210325121303210325121303210325121a0a25121a075a154a1a251a94121a053a891a851a8a381a081
private theorem box17503_10_gram955_checked : box17503_10_gram955.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram951_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram955_run (by decide +kernel)

def box17503_10_gram951 : Tree 11 := .split 14 0x74a17451a251a041403151a851989543438153a884a1a38193818031 8 10 (-105006321151376) box17503_10_gram952 box17503_10_gram955
private theorem box17503_10_gram951_checked : box17503_10_gram951.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram950_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram951_run box17503_10_gram951_left_eq box17503_10_gram951_right_eq box17503_10_gram952_checked box17503_10_gram955_checked

private def box17503_10_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram950_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a054a1a251a341a0414031215051989543504354a193814381745153a891a851a884a140a1a381a08184318031))).map Grid.toRows)
private def box17503_10_gram956_run0 : Option (Grid 11) := box17503_10_gram956_run0Rows.map Grid.ofRows
private theorem box17503_10_gram956_run0_eq : (box17503_10_gram950_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a054a1a251a341a0414031215051989543504354a193814381745153a891a851a884a140a1a381a08184318031)) = box17503_10_gram956_run0 := by decide +kernel

private def box17503_10_gram956_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram956_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a054a1a251a341a0414031215051989543504354a193814381745153a8))).map Grid.toRows)
private def box17503_10_gram956_run8 : Option (Grid 11) := box17503_10_gram956_run8Rows.map Grid.ofRows
private theorem box17503_10_gram956_run8_eq : (box17503_10_gram956_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a054a1a251a341a0414031215051989543504354a193814381745153a8)) = box17503_10_gram956_run8 := by decide +kernel

private def box17503_10_gram956_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram956_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a054a1a251a341a04140312150))).map Grid.toRows)
private def box17503_10_gram956_run16 : Option (Grid 11) := box17503_10_gram956_run16Rows.map Grid.ofRows
private theorem box17503_10_gram956_run16_eq : (box17503_10_gram956_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a054a1a251a341a04140312150)) = box17503_10_gram956_run16 := by decide +kernel

private def box17503_10_gram956_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram956_run16.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0))).map Grid.toRows)
private def box17503_10_gram956_run24 : Option (Grid 11) := box17503_10_gram956_run24Rows.map Grid.ofRows
private theorem box17503_10_gram956_run24_eq : (box17503_10_gram956_run16.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0)) = box17503_10_gram956_run24 := by decide +kernel

private theorem box17503_10_gram956_run : box17503_10_gram950_right.bind (run row17503Orientation.signs 28 0xa25121a0a25121a0a25121a054a1a251a341a0414031215051989543504354a193814381745153a891a851a884a140a1a381a08184318031) = box17503_10_gram956_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa25121a0a25121a0a25121a054a1a251a341a0414031215051989543504354a193814381745153a891a851a884a140a1a381a08184318031 box17503_10_gram956_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa25121a0a25121a0a25121a054a1a251a341a0414031215051989543504354a193814381745153a8 box17503_10_gram956_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa25121a0a25121a0a25121a054a1a251a341a04140312150 box17503_10_gram956_run16_eq (box17503_10_gram956_run24_eq)))

private def box17503_10_gram956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram956_run24 0 0 8 10 (-105006321151376) false).map Grid.toRows)
private def box17503_10_gram956_left : Option (Grid 11) := box17503_10_gram956_leftRows.map Grid.ofRows
private theorem box17503_10_gram956_left_eq : splitChild? row17503Orientation.signs box17503_10_gram956_run24 0 0 8 10 (-105006321151376) false = box17503_10_gram956_left := by decide +kernel

private def box17503_10_gram956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram956_run24 0 0 8 10 (-105006321151376) true).map Grid.toRows)
private def box17503_10_gram956_right : Option (Grid 11) := box17503_10_gram956_rightRows.map Grid.ofRows
private theorem box17503_10_gram956_right_eq : splitChild? row17503Orientation.signs box17503_10_gram956_run24 0 0 8 10 (-105006321151376) true = box17503_10_gram956_right := by decide +kernel

private def box17503_10_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram956_left.bind (run row17503Orientation.signs 8 0x217661946482645272a142a18231652121306120321082a9a2858692659292a1a25132518231213032103251213053a832a84296a28561948243a3414280321064a982a5425354a192a142a14381a2514251a94121a0a2104210321053a891a851a884a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram957_run0 : Option (Grid 11) := box17503_10_gram957_run0Rows.map Grid.ofRows
private theorem box17503_10_gram957_run0_eq : (box17503_10_gram956_left.bind (run row17503Orientation.signs 8 0x217661946482645272a142a18231652121306120321082a9a2858692659292a1a25132518231213032103251213053a832a84296a28561948243a3414280321064a982a5425354a192a142a14381a2514251a94121a0a2104210321053a891a851a884a140a1a381a081a25121a0)) = box17503_10_gram957_run0 := by decide +kernel

private def box17503_10_gram957_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram957_run0.bind (run row17503Orientation.signs 8 0x217661946482645272a142a18231652121306120321082a9a2858692659292a1a25132518231213032103251213053a832a84296a28561948243a3414280321064a982a5425354a192a142a14381a2514251a94121a0a2104210321053a8))).map Grid.toRows)
private def box17503_10_gram957_run8 : Option (Grid 11) := box17503_10_gram957_run8Rows.map Grid.ofRows
private theorem box17503_10_gram957_run8_eq : (box17503_10_gram957_run0.bind (run row17503Orientation.signs 8 0x217661946482645272a142a18231652121306120321082a9a2858692659292a1a25132518231213032103251213053a832a84296a28561948243a3414280321064a982a5425354a192a142a14381a2514251a94121a0a2104210321053a8)) = box17503_10_gram957_run8 := by decide +kernel

private def box17503_10_gram957_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram957_run8.bind (run row17503Orientation.signs 8 0x217661946482645272a142a18231652121306120321082a9a2858692659292a1a25132518231213032103251213053a832a84296a28561948243a3414280321064a982a5425354a192a142a14381))).map Grid.toRows)
private def box17503_10_gram957_run16 : Option (Grid 11) := box17503_10_gram957_run16Rows.map Grid.ofRows
private theorem box17503_10_gram957_run16_eq : (box17503_10_gram957_run8.bind (run row17503Orientation.signs 8 0x217661946482645272a142a18231652121306120321082a9a2858692659292a1a25132518231213032103251213053a832a84296a28561948243a3414280321064a982a5425354a192a142a14381)) = box17503_10_gram957_run16 := by decide +kernel

private def box17503_10_gram957_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram957_run16.bind (run row17503Orientation.signs 8 0x217661946482645272a142a18231652121306120321082a9a2858692659292a1a25132518231213032103251213053a832a84296a28561948243a3414280))).map Grid.toRows)
private def box17503_10_gram957_run24 : Option (Grid 11) := box17503_10_gram957_run24Rows.map Grid.ofRows
private theorem box17503_10_gram957_run24_eq : (box17503_10_gram957_run16.bind (run row17503Orientation.signs 8 0x217661946482645272a142a18231652121306120321082a9a2858692659292a1a25132518231213032103251213053a832a84296a28561948243a3414280)) = box17503_10_gram957_run24 := by decide +kernel

private def box17503_10_gram957_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram957_run24.bind (run row17503Orientation.signs 8 0x217661946482645272a142a18231652121306120321082a9a2858692659292a1a251325182312130321032512130))).map Grid.toRows)
private def box17503_10_gram957_run32 : Option (Grid 11) := box17503_10_gram957_run32Rows.map Grid.ofRows
private theorem box17503_10_gram957_run32_eq : (box17503_10_gram957_run24.bind (run row17503Orientation.signs 8 0x217661946482645272a142a18231652121306120321082a9a2858692659292a1a251325182312130321032512130)) = box17503_10_gram957_run32 := by decide +kernel

private def box17503_10_gram957_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram957_run32.bind (run row17503Orientation.signs 8 0x217661946482645272a142a18231652121306120321082a9a28586926592))).map Grid.toRows)
private def box17503_10_gram957_run40 : Option (Grid 11) := box17503_10_gram957_run40Rows.map Grid.ofRows
private theorem box17503_10_gram957_run40_eq : (box17503_10_gram957_run32.bind (run row17503Orientation.signs 8 0x217661946482645272a142a18231652121306120321082a9a28586926592)) = box17503_10_gram957_run40 := by decide +kernel

private def box17503_10_gram957_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram957_run40.bind (run row17503Orientation.signs 7 0x217661946482645272a142a18231))).map Grid.toRows)
private def box17503_10_gram957_run48 : Option (Grid 11) := box17503_10_gram957_run48Rows.map Grid.ofRows
private theorem box17503_10_gram957_run48_eq : (box17503_10_gram957_run40.bind (run row17503Orientation.signs 7 0x217661946482645272a142a18231)) = box17503_10_gram957_run48 := by decide +kernel

private theorem box17503_10_gram957_run : box17503_10_gram956_left.bind (run row17503Orientation.signs 55 0x217661946482645272a142a18231652121306120321082a9a2858692659292a1a25132518231213032103251213053a832a84296a28561948243a3414280321064a982a5425354a192a142a14381a2514251a94121a0a2104210321053a891a851a884a140a1a381a081a25121a0) = box17503_10_gram957_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x217661946482645272a142a18231652121306120321082a9a2858692659292a1a25132518231213032103251213053a832a84296a28561948243a3414280321064a982a5425354a192a142a14381a2514251a94121a0a2104210321053a891a851a884a140a1a381a081a25121a0 box17503_10_gram957_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x217661946482645272a142a18231652121306120321082a9a2858692659292a1a25132518231213032103251213053a832a84296a28561948243a3414280321064a982a5425354a192a142a14381a2514251a94121a0a2104210321053a8 box17503_10_gram957_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x217661946482645272a142a18231652121306120321082a9a2858692659292a1a25132518231213032103251213053a832a84296a28561948243a3414280321064a982a5425354a192a142a14381 box17503_10_gram957_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x217661946482645272a142a18231652121306120321082a9a2858692659292a1a25132518231213032103251213053a832a84296a28561948243a3414280 box17503_10_gram957_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x217661946482645272a142a18231652121306120321082a9a2858692659292a1a251325182312130321032512130 box17503_10_gram957_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x217661946482645272a142a18231652121306120321082a9a28586926592 box17503_10_gram957_run40_eq (box17503_10_gram957_run48_eq))))))

def box17503_10_gram957 : Tree 11 := .close 55 0x217661946482645272a142a18231652121306120321082a9a2858692659292a1a25132518231213032103251213053a832a84296a28561948243a3414280321064a982a5425354a192a142a14381a2514251a94121a0a2104210321053a891a851a884a140a1a381a081a25121a0
private theorem box17503_10_gram957_checked : box17503_10_gram957.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram956_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram957_run (by decide +kernel)

private theorem box17503_10_gram958_run : box17503_10_gram956_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram956_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram956_right

private def box17503_10_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram956_right 0 0 1 10 (105006321151375) false).map Grid.toRows)
private def box17503_10_gram958_left : Option (Grid 11) := box17503_10_gram958_leftRows.map Grid.ofRows
private theorem box17503_10_gram958_left_eq : splitChild? row17503Orientation.signs box17503_10_gram956_right 0 0 1 10 (105006321151375) false = box17503_10_gram958_left := by decide +kernel

private def box17503_10_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram956_right 0 0 1 10 (105006321151375) true).map Grid.toRows)
private def box17503_10_gram958_right : Option (Grid 11) := box17503_10_gram958_rightRows.map Grid.ofRows
private theorem box17503_10_gram958_right_eq : splitChild? row17503Orientation.signs box17503_10_gram956_right 0 0 1 10 (105006321151375) true = box17503_10_gram958_right := by decide +kernel

private def box17503_10_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram958_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a2517251213075a1325121a093a853a851a897a1a381a251a941a04121a0))).map Grid.toRows)
private def box17503_10_gram959_run0 : Option (Grid 11) := box17503_10_gram959_run0Rows.map Grid.ofRows
private theorem box17503_10_gram959_run0_eq : (box17503_10_gram958_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a2517251213075a1325121a093a853a851a897a1a381a251a941a04121a0)) = box17503_10_gram959_run0 := by decide +kernel

private def box17503_10_gram959_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram959_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a2517251213075a1325121a093a8))).map Grid.toRows)
private def box17503_10_gram959_run8 : Option (Grid 11) := box17503_10_gram959_run8Rows.map Grid.ofRows
private theorem box17503_10_gram959_run8_eq : (box17503_10_gram959_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a2517251213075a1325121a093a8)) = box17503_10_gram959_run8 := by decide +kernel

private def box17503_10_gram959_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram959_run8.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_10_gram959_run16 : Option (Grid 11) := box17503_10_gram959_run16Rows.map Grid.ofRows
private theorem box17503_10_gram959_run16_eq : (box17503_10_gram959_run8.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_10_gram959_run16 := by decide +kernel

private theorem box17503_10_gram959_run : box17503_10_gram958_left.bind (run row17503Orientation.signs 19 0x321032a921a99276a2517251213075a1325121a093a853a851a897a1a381a251a941a04121a0) = box17503_10_gram959_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321032a921a99276a2517251213075a1325121a093a853a851a897a1a381a251a941a04121a0 box17503_10_gram959_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a99276a2517251213075a1325121a093a8 box17503_10_gram959_run8_eq (box17503_10_gram959_run16_eq))

def box17503_10_gram959 : Tree 11 := .close 19 0x321032a921a99276a2517251213075a1325121a093a853a851a897a1a381a251a941a04121a0
private theorem box17503_10_gram959_checked : box17503_10_gram959.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram958_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram959_run (by decide +kernel)

private def box17503_10_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram958_right.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a8509842768295a2859084905292a1a2517251a341823150212130321064a995a832a8729682a5504397a175a154a192a14351a2514251a94121a0a21053a891a851a8519891a484a174a154a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram960_run0 : Option (Grid 11) := box17503_10_gram960_run0Rows.map Grid.ofRows
private theorem box17503_10_gram960_run0_eq : (box17503_10_gram958_right.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a8509842768295a2859084905292a1a2517251a341823150212130321064a995a832a8729682a5504397a175a154a192a14351a2514251a94121a0a21053a891a851a8519891a484a174a154a140a1a381a081)) = box17503_10_gram960_run0 := by decide +kernel

private def box17503_10_gram960_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram960_run0.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a8509842768295a2859084905292a1a2517251a341823150212130321064a995a832a8729682a5504397a175a154a192a14351a2514251a94121a0a21053a891a851a8))).map Grid.toRows)
private def box17503_10_gram960_run8 : Option (Grid 11) := box17503_10_gram960_run8Rows.map Grid.ofRows
private theorem box17503_10_gram960_run8_eq : (box17503_10_gram960_run0.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a8509842768295a2859084905292a1a2517251a341823150212130321064a995a832a8729682a5504397a175a154a192a14351a2514251a94121a0a21053a891a851a8)) = box17503_10_gram960_run8 := by decide +kernel

private def box17503_10_gram960_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram960_run8.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a8509842768295a2859084905292a1a2517251a341823150212130321064a995a832a8729682a5504397a175a154a192a14351))).map Grid.toRows)
private def box17503_10_gram960_run16 : Option (Grid 11) := box17503_10_gram960_run16Rows.map Grid.ofRows
private theorem box17503_10_gram960_run16_eq : (box17503_10_gram960_run8.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a8509842768295a2859084905292a1a2517251a341823150212130321064a995a832a8729682a5504397a175a154a192a14351)) = box17503_10_gram960_run16 := by decide +kernel

private def box17503_10_gram960_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram960_run16.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a8509842768295a2859084905292a1a2517251a341823150212130321064a995a832a8))).map Grid.toRows)
private def box17503_10_gram960_run24 : Option (Grid 11) := box17503_10_gram960_run24Rows.map Grid.ofRows
private theorem box17503_10_gram960_run24_eq : (box17503_10_gram960_run16.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a8509842768295a2859084905292a1a2517251a341823150212130321064a995a832a8)) = box17503_10_gram960_run24 := by decide +kernel

private def box17503_10_gram960_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram960_run24.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a8509842768295a2859084905292a1a2517251))).map Grid.toRows)
private def box17503_10_gram960_run32 : Option (Grid 11) := box17503_10_gram960_run32Rows.map Grid.ofRows
private theorem box17503_10_gram960_run32_eq : (box17503_10_gram960_run24.bind (run row17503Orientation.signs 8 0xa251a24121305120321032a8509842768295a2859084905292a1a2517251)) = box17503_10_gram960_run32 := by decide +kernel

private def box17503_10_gram960_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram960_run32.bind (run row17503Orientation.signs 7 0xa251a24121305120321032a85098))).map Grid.toRows)
private def box17503_10_gram960_run40 : Option (Grid 11) := box17503_10_gram960_run40Rows.map Grid.ofRows
private theorem box17503_10_gram960_run40_eq : (box17503_10_gram960_run32.bind (run row17503Orientation.signs 7 0xa251a24121305120321032a85098)) = box17503_10_gram960_run40 := by decide +kernel

private theorem box17503_10_gram960_run : box17503_10_gram958_right.bind (run row17503Orientation.signs 47 0xa251a24121305120321032a8509842768295a2859084905292a1a2517251a341823150212130321064a995a832a8729682a5504397a175a154a192a14351a2514251a94121a0a21053a891a851a8519891a484a174a154a140a1a381a081) = box17503_10_gram960_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa251a24121305120321032a8509842768295a2859084905292a1a2517251a341823150212130321064a995a832a8729682a5504397a175a154a192a14351a2514251a94121a0a21053a891a851a8519891a484a174a154a140a1a381a081 box17503_10_gram960_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa251a24121305120321032a8509842768295a2859084905292a1a2517251a341823150212130321064a995a832a8729682a5504397a175a154a192a14351a2514251a94121a0a21053a891a851a8 box17503_10_gram960_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa251a24121305120321032a8509842768295a2859084905292a1a2517251a341823150212130321064a995a832a8729682a5504397a175a154a192a14351 box17503_10_gram960_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa251a24121305120321032a8509842768295a2859084905292a1a2517251a341823150212130321064a995a832a8 box17503_10_gram960_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa251a24121305120321032a8509842768295a2859084905292a1a2517251 box17503_10_gram960_run32_eq (box17503_10_gram960_run40_eq)))))

def box17503_10_gram960 : Tree 11 := .close 47 0xa251a24121305120321032a8509842768295a2859084905292a1a2517251a341823150212130321064a995a832a8729682a5504397a175a154a192a14351a2514251a94121a0a21053a891a851a8519891a484a174a154a140a1a381a081
private theorem box17503_10_gram960_checked : box17503_10_gram960.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram958_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram960_run (by decide +kernel)

def box17503_10_gram958 : Tree 11 := .split 0 0x0 1 10 (105006321151375) box17503_10_gram959 box17503_10_gram960
private theorem box17503_10_gram958_checked : box17503_10_gram958.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram956_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram958_run box17503_10_gram958_left_eq box17503_10_gram958_right_eq box17503_10_gram959_checked box17503_10_gram960_checked

def box17503_10_gram956 : Tree 11 := .split 28 0xa25121a0a25121a0a25121a054a1a251a341a0414031215051989543504354a193814381745153a891a851a884a140a1a381a08184318031 8 10 (-105006321151376) box17503_10_gram957 box17503_10_gram958
private theorem box17503_10_gram956_checked : box17503_10_gram956.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram950_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram956_run box17503_10_gram956_left_eq box17503_10_gram956_right_eq box17503_10_gram957_checked box17503_10_gram958_checked

def box17503_10_gram950 : Tree 11 := .split 4 0x54a151a897a1a941 1 8 (186794272551659) box17503_10_gram951 box17503_10_gram956
private theorem box17503_10_gram950_checked : box17503_10_gram950.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram949_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram950_run box17503_10_gram950_left_eq box17503_10_gram950_right_eq box17503_10_gram951_checked box17503_10_gram956_checked

private def box17503_10_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram949_right.bind (run row17503Orientation.signs 8 0x95a8954354a190a193814381a941903153a891a851a891a451a484a1a381a081))).map Grid.toRows)
private def box17503_10_gram961_run0 : Option (Grid 11) := box17503_10_gram961_run0Rows.map Grid.ofRows
private theorem box17503_10_gram961_run0_eq : (box17503_10_gram949_right.bind (run row17503Orientation.signs 8 0x95a8954354a190a193814381a941903153a891a851a891a451a484a1a381a081)) = box17503_10_gram961_run0 := by decide +kernel

private def box17503_10_gram961_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram961_run0.bind (run row17503Orientation.signs 8 0x95a8954354a190a193814381a9419031))).map Grid.toRows)
private def box17503_10_gram961_run8 : Option (Grid 11) := box17503_10_gram961_run8Rows.map Grid.ofRows
private theorem box17503_10_gram961_run8_eq : (box17503_10_gram961_run0.bind (run row17503Orientation.signs 8 0x95a8954354a190a193814381a9419031)) = box17503_10_gram961_run8 := by decide +kernel

private theorem box17503_10_gram961_run : box17503_10_gram949_right.bind (run row17503Orientation.signs 16 0x95a8954354a190a193814381a941903153a891a851a891a451a484a1a381a081) = box17503_10_gram961_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x95a8954354a190a193814381a941903153a891a851a891a451a484a1a381a081 box17503_10_gram961_run0_eq (box17503_10_gram961_run8_eq)

private def box17503_10_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram961_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram961_left : Option (Grid 11) := box17503_10_gram961_leftRows.map Grid.ofRows
private theorem box17503_10_gram961_left_eq : splitChild? row17503Orientation.signs box17503_10_gram961_run8 0 0 1 8 (186794272551659) false = box17503_10_gram961_left := by decide +kernel

private def box17503_10_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram961_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram961_right : Option (Grid 11) := box17503_10_gram961_rightRows.map Grid.ofRows
private theorem box17503_10_gram961_right_eq : splitChild? row17503Orientation.signs box17503_10_gram961_run8 0 0 1 8 (186794272551659) true = box17503_10_gram961_right := by decide +kernel

private def box17503_10_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram961_left.bind (run row17503Orientation.signs 3 0x519890818031))).map Grid.toRows)
private def box17503_10_gram962_run0 : Option (Grid 11) := box17503_10_gram962_run0Rows.map Grid.ofRows
private theorem box17503_10_gram962_run0_eq : (box17503_10_gram961_left.bind (run row17503Orientation.signs 3 0x519890818031)) = box17503_10_gram962_run0 := by decide +kernel

private theorem box17503_10_gram962_run : box17503_10_gram961_left.bind (run row17503Orientation.signs 3 0x519890818031) = box17503_10_gram962_run0 :=
  box17503_10_gram962_run0_eq

private def box17503_10_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram962_run0 0 0 1 10 (117531644952031) false).map Grid.toRows)
private def box17503_10_gram962_left : Option (Grid 11) := box17503_10_gram962_leftRows.map Grid.ofRows
private theorem box17503_10_gram962_left_eq : splitChild? row17503Orientation.signs box17503_10_gram962_run0 0 0 1 10 (117531644952031) false = box17503_10_gram962_left := by decide +kernel

private def box17503_10_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram962_run0 0 0 1 10 (117531644952031) true).map Grid.toRows)
private def box17503_10_gram962_right : Option (Grid 11) := box17503_10_gram962_rightRows.map Grid.ofRows
private theorem box17503_10_gram962_right_eq : splitChild? row17503Orientation.signs box17503_10_gram962_run0 0 0 1 10 (117531644952031) true = box17503_10_gram962_right := by decide +kernel

private def box17503_10_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram962_left.bind (run row17503Orientation.signs 8 0xa25121505043a0414031438153a851a897a184a154a140a1a381a941))).map Grid.toRows)
private def box17503_10_gram963_run0 : Option (Grid 11) := box17503_10_gram963_run0Rows.map Grid.ofRows
private theorem box17503_10_gram963_run0_eq : (box17503_10_gram962_left.bind (run row17503Orientation.signs 8 0xa25121505043a0414031438153a851a897a184a154a140a1a381a941)) = box17503_10_gram963_run0 := by decide +kernel

private def box17503_10_gram963_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram963_run0.bind (run row17503Orientation.signs 6 0xa25121505043a04140314381))).map Grid.toRows)
private def box17503_10_gram963_run8 : Option (Grid 11) := box17503_10_gram963_run8Rows.map Grid.ofRows
private theorem box17503_10_gram963_run8_eq : (box17503_10_gram963_run0.bind (run row17503Orientation.signs 6 0xa25121505043a04140314381)) = box17503_10_gram963_run8 := by decide +kernel

private theorem box17503_10_gram963_run : box17503_10_gram962_left.bind (run row17503Orientation.signs 14 0xa25121505043a0414031438153a851a897a184a154a140a1a381a941) = box17503_10_gram963_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa25121505043a0414031438153a851a897a184a154a140a1a381a941 box17503_10_gram963_run0_eq (box17503_10_gram963_run8_eq)

private def box17503_10_gram963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram963_run8 0 0 8 10 (-105006321151376) false).map Grid.toRows)
private def box17503_10_gram963_left : Option (Grid 11) := box17503_10_gram963_leftRows.map Grid.ofRows
private theorem box17503_10_gram963_left_eq : splitChild? row17503Orientation.signs box17503_10_gram963_run8 0 0 8 10 (-105006321151376) false = box17503_10_gram963_left := by decide +kernel

private def box17503_10_gram963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram963_run8 0 0 8 10 (-105006321151376) true).map Grid.toRows)
private def box17503_10_gram963_right : Option (Grid 11) := box17503_10_gram963_rightRows.map Grid.ofRows
private theorem box17503_10_gram963_right_eq : splitChild? row17503Orientation.signs box17503_10_gram963_run8 0 0 8 10 (-105006321151376) true = box17503_10_gram963_right := by decide +kernel

private def box17503_10_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram963_left.bind (run row17503Orientation.signs 8 0x964292a142a1a2717261a2516490648021306120321032a842969276907682a58295a285605297a192a16571a25172514031502121306120321032a88295619471835043605292a14351a25142514031215064a995a887a5504375a154a170a14351a94153a891a851a8718387a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram964_run0 : Option (Grid 11) := box17503_10_gram964_run0Rows.map Grid.ofRows
private theorem box17503_10_gram964_run0_eq : (box17503_10_gram963_left.bind (run row17503Orientation.signs 8 0x964292a142a1a2717261a2516490648021306120321032a842969276907682a58295a285605297a192a16571a25172514031502121306120321032a88295619471835043605292a14351a25142514031215064a995a887a5504375a154a170a14351a94153a891a851a8718387a140a1a381a081)) = box17503_10_gram964_run0 := by decide +kernel

private def box17503_10_gram964_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram964_run0.bind (run row17503Orientation.signs 8 0x964292a142a1a2717261a2516490648021306120321032a842969276907682a58295a285605297a192a16571a25172514031502121306120321032a88295619471835043605292a14351a25142514031215064a995a887a5504375a154a170a14351a941))).map Grid.toRows)
private def box17503_10_gram964_run8 : Option (Grid 11) := box17503_10_gram964_run8Rows.map Grid.ofRows
private theorem box17503_10_gram964_run8_eq : (box17503_10_gram964_run0.bind (run row17503Orientation.signs 8 0x964292a142a1a2717261a2516490648021306120321032a842969276907682a58295a285605297a192a16571a25172514031502121306120321032a88295619471835043605292a14351a25142514031215064a995a887a5504375a154a170a14351a941)) = box17503_10_gram964_run8 := by decide +kernel

private def box17503_10_gram964_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram964_run8.bind (run row17503Orientation.signs 8 0x964292a142a1a2717261a2516490648021306120321032a842969276907682a58295a285605297a192a16571a25172514031502121306120321032a88295619471835043605292a14351a25142514031215064a9))).map Grid.toRows)
private def box17503_10_gram964_run16 : Option (Grid 11) := box17503_10_gram964_run16Rows.map Grid.ofRows
private theorem box17503_10_gram964_run16_eq : (box17503_10_gram964_run8.bind (run row17503Orientation.signs 8 0x964292a142a1a2717261a2516490648021306120321032a842969276907682a58295a285605297a192a16571a25172514031502121306120321032a88295619471835043605292a14351a25142514031215064a9)) = box17503_10_gram964_run16 := by decide +kernel

private def box17503_10_gram964_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram964_run16.bind (run row17503Orientation.signs 8 0x964292a142a1a2717261a2516490648021306120321032a842969276907682a58295a285605297a192a16571a25172514031502121306120321032a88295619471835043))).map Grid.toRows)
private def box17503_10_gram964_run24 : Option (Grid 11) := box17503_10_gram964_run24Rows.map Grid.ofRows
private theorem box17503_10_gram964_run24_eq : (box17503_10_gram964_run16.bind (run row17503Orientation.signs 8 0x964292a142a1a2717261a2516490648021306120321032a842969276907682a58295a285605297a192a16571a25172514031502121306120321032a88295619471835043)) = box17503_10_gram964_run24 := by decide +kernel

private def box17503_10_gram964_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram964_run24.bind (run row17503Orientation.signs 8 0x964292a142a1a2717261a2516490648021306120321032a842969276907682a58295a285605297a192a16571a251725140315021))).map Grid.toRows)
private def box17503_10_gram964_run32 : Option (Grid 11) := box17503_10_gram964_run32Rows.map Grid.ofRows
private theorem box17503_10_gram964_run32_eq : (box17503_10_gram964_run24.bind (run row17503Orientation.signs 8 0x964292a142a1a2717261a2516490648021306120321032a842969276907682a58295a285605297a192a16571a251725140315021)) = box17503_10_gram964_run32 := by decide +kernel

private def box17503_10_gram964_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram964_run32.bind (run row17503Orientation.signs 8 0x964292a142a1a2717261a2516490648021306120321032a842969276907682a58295a285))).map Grid.toRows)
private def box17503_10_gram964_run40 : Option (Grid 11) := box17503_10_gram964_run40Rows.map Grid.ofRows
private theorem box17503_10_gram964_run40_eq : (box17503_10_gram964_run32.bind (run row17503Orientation.signs 8 0x964292a142a1a2717261a2516490648021306120321032a842969276907682a58295a285)) = box17503_10_gram964_run40 := by decide +kernel

private def box17503_10_gram964_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram964_run40.bind (run row17503Orientation.signs 8 0x964292a142a1a2717261a2516490648021306120))).map Grid.toRows)
private def box17503_10_gram964_run48 : Option (Grid 11) := box17503_10_gram964_run48Rows.map Grid.ofRows
private theorem box17503_10_gram964_run48_eq : (box17503_10_gram964_run40.bind (run row17503Orientation.signs 8 0x964292a142a1a2717261a2516490648021306120)) = box17503_10_gram964_run48 := by decide +kernel

private def box17503_10_gram964_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram964_run48.bind (run row17503Orientation.signs 2 0x964292a1))).map Grid.toRows)
private def box17503_10_gram964_run56 : Option (Grid 11) := box17503_10_gram964_run56Rows.map Grid.ofRows
private theorem box17503_10_gram964_run56_eq : (box17503_10_gram964_run48.bind (run row17503Orientation.signs 2 0x964292a1)) = box17503_10_gram964_run56 := by decide +kernel

private theorem box17503_10_gram964_run : box17503_10_gram963_left.bind (run row17503Orientation.signs 58 0x964292a142a1a2717261a2516490648021306120321032a842969276907682a58295a285605297a192a16571a25172514031502121306120321032a88295619471835043605292a14351a25142514031215064a995a887a5504375a154a170a14351a94153a891a851a8718387a140a1a381a081) = box17503_10_gram964_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x964292a142a1a2717261a2516490648021306120321032a842969276907682a58295a285605297a192a16571a25172514031502121306120321032a88295619471835043605292a14351a25142514031215064a995a887a5504375a154a170a14351a94153a891a851a8718387a140a1a381a081 box17503_10_gram964_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x964292a142a1a2717261a2516490648021306120321032a842969276907682a58295a285605297a192a16571a25172514031502121306120321032a88295619471835043605292a14351a25142514031215064a995a887a5504375a154a170a14351a941 box17503_10_gram964_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x964292a142a1a2717261a2516490648021306120321032a842969276907682a58295a285605297a192a16571a25172514031502121306120321032a88295619471835043605292a14351a25142514031215064a9 box17503_10_gram964_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x964292a142a1a2717261a2516490648021306120321032a842969276907682a58295a285605297a192a16571a25172514031502121306120321032a88295619471835043 box17503_10_gram964_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x964292a142a1a2717261a2516490648021306120321032a842969276907682a58295a285605297a192a16571a251725140315021 box17503_10_gram964_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x964292a142a1a2717261a2516490648021306120321032a842969276907682a58295a285 box17503_10_gram964_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x964292a142a1a2717261a2516490648021306120 box17503_10_gram964_run48_eq (box17503_10_gram964_run56_eq)))))))

def box17503_10_gram964 : Tree 11 := .close 58 0x964292a142a1a2717261a2516490648021306120321032a842969276907682a58295a285605297a192a16571a25172514031502121306120321032a88295619471835043605292a14351a25142514031215064a995a887a5504375a154a170a14351a94153a891a851a8718387a140a1a381a081
private theorem box17503_10_gram964_checked : box17503_10_gram964.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram963_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram964_run (by decide +kernel)

private def box17503_10_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram963_right.bind (run row17503Orientation.signs 8 0x9852953292a19381823191802130321082a921a99276a285905292a1a2517251325150212130321095a88295504375a192a13251a94121a095a853a891a851a8a381a081))).map Grid.toRows)
private def box17503_10_gram965_run0 : Option (Grid 11) := box17503_10_gram965_run0Rows.map Grid.ofRows
private theorem box17503_10_gram965_run0_eq : (box17503_10_gram963_right.bind (run row17503Orientation.signs 8 0x9852953292a19381823191802130321082a921a99276a285905292a1a2517251325150212130321095a88295504375a192a13251a94121a095a853a891a851a8a381a081)) = box17503_10_gram965_run0 := by decide +kernel

private def box17503_10_gram965_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram965_run0.bind (run row17503Orientation.signs 8 0x9852953292a19381823191802130321082a921a99276a285905292a1a2517251325150212130321095a88295504375a192a13251))).map Grid.toRows)
private def box17503_10_gram965_run8 : Option (Grid 11) := box17503_10_gram965_run8Rows.map Grid.ofRows
private theorem box17503_10_gram965_run8_eq : (box17503_10_gram965_run0.bind (run row17503Orientation.signs 8 0x9852953292a19381823191802130321082a921a99276a285905292a1a2517251325150212130321095a88295504375a192a13251)) = box17503_10_gram965_run8 := by decide +kernel

private def box17503_10_gram965_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram965_run8.bind (run row17503Orientation.signs 8 0x9852953292a19381823191802130321082a921a99276a285905292a1a251725132515021))).map Grid.toRows)
private def box17503_10_gram965_run16 : Option (Grid 11) := box17503_10_gram965_run16Rows.map Grid.ofRows
private theorem box17503_10_gram965_run16_eq : (box17503_10_gram965_run8.bind (run row17503Orientation.signs 8 0x9852953292a19381823191802130321082a921a99276a285905292a1a251725132515021)) = box17503_10_gram965_run16 := by decide +kernel

private def box17503_10_gram965_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram965_run16.bind (run row17503Orientation.signs 8 0x9852953292a19381823191802130321082a921a9))).map Grid.toRows)
private def box17503_10_gram965_run24 : Option (Grid 11) := box17503_10_gram965_run24Rows.map Grid.ofRows
private theorem box17503_10_gram965_run24_eq : (box17503_10_gram965_run16.bind (run row17503Orientation.signs 8 0x9852953292a19381823191802130321082a921a9)) = box17503_10_gram965_run24 := by decide +kernel

private def box17503_10_gram965_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram965_run24.bind (run row17503Orientation.signs 2 0x98529532))).map Grid.toRows)
private def box17503_10_gram965_run32 : Option (Grid 11) := box17503_10_gram965_run32Rows.map Grid.ofRows
private theorem box17503_10_gram965_run32_eq : (box17503_10_gram965_run24.bind (run row17503Orientation.signs 2 0x98529532)) = box17503_10_gram965_run32 := by decide +kernel

private theorem box17503_10_gram965_run : box17503_10_gram963_right.bind (run row17503Orientation.signs 34 0x9852953292a19381823191802130321082a921a99276a285905292a1a2517251325150212130321095a88295504375a192a13251a94121a095a853a891a851a8a381a081) = box17503_10_gram965_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x9852953292a19381823191802130321082a921a99276a285905292a1a2517251325150212130321095a88295504375a192a13251a94121a095a853a891a851a8a381a081 box17503_10_gram965_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x9852953292a19381823191802130321082a921a99276a285905292a1a2517251325150212130321095a88295504375a192a13251 box17503_10_gram965_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x9852953292a19381823191802130321082a921a99276a285905292a1a251725132515021 box17503_10_gram965_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9852953292a19381823191802130321082a921a9 box17503_10_gram965_run24_eq (box17503_10_gram965_run32_eq))))

def box17503_10_gram965 : Tree 11 := .close 34 0x9852953292a19381823191802130321082a921a99276a285905292a1a2517251325150212130321095a88295504375a192a13251a94121a095a853a891a851a8a381a081
private theorem box17503_10_gram965_checked : box17503_10_gram965.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram963_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram965_run (by decide +kernel)

def box17503_10_gram963 : Tree 11 := .split 14 0xa25121505043a0414031438153a851a897a184a154a140a1a381a941 8 10 (-105006321151376) box17503_10_gram964 box17503_10_gram965
private theorem box17503_10_gram963_checked : box17503_10_gram963.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram962_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram963_run box17503_10_gram963_left_eq box17503_10_gram963_right_eq box17503_10_gram964_checked box17503_10_gram965_checked

private def box17503_10_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram962_right.bind (run row17503Orientation.signs 8 0x80646052657186906480863061206310907661946052657164802150612050436052867165716194403164a997a175a154a190814351a941503153a891a861a851a8519891a4718387a184a154a170a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram966_run0 : Option (Grid 11) := box17503_10_gram966_run0Rows.map Grid.ofRows
private theorem box17503_10_gram966_run0_eq : (box17503_10_gram962_right.bind (run row17503Orientation.signs 8 0x80646052657186906480863061206310907661946052657164802150612050436052867165716194403164a997a175a154a190814351a941503153a891a861a851a8519891a4718387a184a154a170a140a1a381a081)) = box17503_10_gram966_run0 := by decide +kernel

private def box17503_10_gram966_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram966_run0.bind (run row17503Orientation.signs 8 0x80646052657186906480863061206310907661946052657164802150612050436052867165716194403164a997a175a154a190814351a941503153a891a861a851a8519891a4))).map Grid.toRows)
private def box17503_10_gram966_run8 : Option (Grid 11) := box17503_10_gram966_run8Rows.map Grid.ofRows
private theorem box17503_10_gram966_run8_eq : (box17503_10_gram966_run0.bind (run row17503Orientation.signs 8 0x80646052657186906480863061206310907661946052657164802150612050436052867165716194403164a997a175a154a190814351a941503153a891a861a851a8519891a4)) = box17503_10_gram966_run8 := by decide +kernel

private def box17503_10_gram966_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram966_run8.bind (run row17503Orientation.signs 8 0x80646052657186906480863061206310907661946052657164802150612050436052867165716194403164a997a175a154a190814351))).map Grid.toRows)
private def box17503_10_gram966_run16 : Option (Grid 11) := box17503_10_gram966_run16Rows.map Grid.ofRows
private theorem box17503_10_gram966_run16_eq : (box17503_10_gram966_run8.bind (run row17503Orientation.signs 8 0x80646052657186906480863061206310907661946052657164802150612050436052867165716194403164a997a175a154a190814351)) = box17503_10_gram966_run16 := by decide +kernel

private def box17503_10_gram966_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram966_run16.bind (run row17503Orientation.signs 8 0x8064605265718690648086306120631090766194605265716480215061205043605286716571))).map Grid.toRows)
private def box17503_10_gram966_run24 : Option (Grid 11) := box17503_10_gram966_run24Rows.map Grid.ofRows
private theorem box17503_10_gram966_run24_eq : (box17503_10_gram966_run16.bind (run row17503Orientation.signs 8 0x8064605265718690648086306120631090766194605265716480215061205043605286716571)) = box17503_10_gram966_run24 := by decide +kernel

private def box17503_10_gram966_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram966_run24.bind (run row17503Orientation.signs 8 0x80646052657186906480863061206310907661946052))).map Grid.toRows)
private def box17503_10_gram966_run32 : Option (Grid 11) := box17503_10_gram966_run32Rows.map Grid.ofRows
private theorem box17503_10_gram966_run32_eq : (box17503_10_gram966_run24.bind (run row17503Orientation.signs 8 0x80646052657186906480863061206310907661946052)) = box17503_10_gram966_run32 := by decide +kernel

private def box17503_10_gram966_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram966_run32.bind (run row17503Orientation.signs 3 0x806460526571))).map Grid.toRows)
private def box17503_10_gram966_run40 : Option (Grid 11) := box17503_10_gram966_run40Rows.map Grid.ofRows
private theorem box17503_10_gram966_run40_eq : (box17503_10_gram966_run32.bind (run row17503Orientation.signs 3 0x806460526571)) = box17503_10_gram966_run40 := by decide +kernel

private theorem box17503_10_gram966_run : box17503_10_gram962_right.bind (run row17503Orientation.signs 43 0x80646052657186906480863061206310907661946052657164802150612050436052867165716194403164a997a175a154a190814351a941503153a891a861a851a8519891a4718387a184a154a170a140a1a381a081) = box17503_10_gram966_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x80646052657186906480863061206310907661946052657164802150612050436052867165716194403164a997a175a154a190814351a941503153a891a861a851a8519891a4718387a184a154a170a140a1a381a081 box17503_10_gram966_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x80646052657186906480863061206310907661946052657164802150612050436052867165716194403164a997a175a154a190814351a941503153a891a861a851a8519891a4 box17503_10_gram966_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x80646052657186906480863061206310907661946052657164802150612050436052867165716194403164a997a175a154a190814351 box17503_10_gram966_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x8064605265718690648086306120631090766194605265716480215061205043605286716571 box17503_10_gram966_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x80646052657186906480863061206310907661946052 box17503_10_gram966_run32_eq (box17503_10_gram966_run40_eq)))))

def box17503_10_gram966 : Tree 11 := .close 43 0x80646052657186906480863061206310907661946052657164802150612050436052867165716194403164a997a175a154a190814351a941503153a891a861a851a8519891a4718387a184a154a170a140a1a381a081
private theorem box17503_10_gram966_checked : box17503_10_gram966.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram962_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram966_run (by decide +kernel)

def box17503_10_gram962 : Tree 11 := .split 3 0x519890818031 1 10 (117531644952031) box17503_10_gram963 box17503_10_gram966
private theorem box17503_10_gram962_checked : box17503_10_gram962.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram961_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram962_run box17503_10_gram962_left_eq box17503_10_gram962_right_eq box17503_10_gram963_checked box17503_10_gram966_checked

private def box17503_10_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram961_right.bind (run row17503Orientation.signs 8 0xa852a2717261a2518231213061205120321032a8509861949052605292a1a251823150212130321064a995a832a8519882a5504354a143819081a251a941403121a0a21053a891a851a8519884a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_10_gram967_run0 : Option (Grid 11) := box17503_10_gram967_run0Rows.map Grid.ofRows
private theorem box17503_10_gram967_run0_eq : (box17503_10_gram961_right.bind (run row17503Orientation.signs 8 0xa852a2717261a2518231213061205120321032a8509861949052605292a1a251823150212130321064a995a832a8519882a5504354a143819081a251a941403121a0a21053a891a851a8519884a140a1a3814381a08184318031)) = box17503_10_gram967_run0 := by decide +kernel

private def box17503_10_gram967_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram967_run0.bind (run row17503Orientation.signs 8 0xa852a2717261a2518231213061205120321032a8509861949052605292a1a251823150212130321064a995a832a8519882a5504354a143819081a251a941403121a0a21053a891a851a8))).map Grid.toRows)
private def box17503_10_gram967_run8 : Option (Grid 11) := box17503_10_gram967_run8Rows.map Grid.ofRows
private theorem box17503_10_gram967_run8_eq : (box17503_10_gram967_run0.bind (run row17503Orientation.signs 8 0xa852a2717261a2518231213061205120321032a8509861949052605292a1a251823150212130321064a995a832a8519882a5504354a143819081a251a941403121a0a21053a891a851a8)) = box17503_10_gram967_run8 := by decide +kernel

private def box17503_10_gram967_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram967_run8.bind (run row17503Orientation.signs 8 0xa852a2717261a2518231213061205120321032a8509861949052605292a1a251823150212130321064a995a832a8519882a5504354a143819081))).map Grid.toRows)
private def box17503_10_gram967_run16 : Option (Grid 11) := box17503_10_gram967_run16Rows.map Grid.ofRows
private theorem box17503_10_gram967_run16_eq : (box17503_10_gram967_run8.bind (run row17503Orientation.signs 8 0xa852a2717261a2518231213061205120321032a8509861949052605292a1a251823150212130321064a995a832a8519882a5504354a143819081)) = box17503_10_gram967_run16 := by decide +kernel

private def box17503_10_gram967_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram967_run16.bind (run row17503Orientation.signs 8 0xa852a2717261a2518231213061205120321032a8509861949052605292a1a251823150212130321064a9))).map Grid.toRows)
private def box17503_10_gram967_run24 : Option (Grid 11) := box17503_10_gram967_run24Rows.map Grid.ofRows
private theorem box17503_10_gram967_run24_eq : (box17503_10_gram967_run16.bind (run row17503Orientation.signs 8 0xa852a2717261a2518231213061205120321032a8509861949052605292a1a251823150212130321064a9)) = box17503_10_gram967_run24 := by decide +kernel

private def box17503_10_gram967_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram967_run24.bind (run row17503Orientation.signs 8 0xa852a2717261a2518231213061205120321032a8509861949052))).map Grid.toRows)
private def box17503_10_gram967_run32 : Option (Grid 11) := box17503_10_gram967_run32Rows.map Grid.ofRows
private theorem box17503_10_gram967_run32_eq : (box17503_10_gram967_run24.bind (run row17503Orientation.signs 8 0xa852a2717261a2518231213061205120321032a8509861949052)) = box17503_10_gram967_run32 := by decide +kernel

private def box17503_10_gram967_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram967_run32.bind (run row17503Orientation.signs 5 0xa852a2717261a2518231))).map Grid.toRows)
private def box17503_10_gram967_run40 : Option (Grid 11) := box17503_10_gram967_run40Rows.map Grid.ofRows
private theorem box17503_10_gram967_run40_eq : (box17503_10_gram967_run32.bind (run row17503Orientation.signs 5 0xa852a2717261a2518231)) = box17503_10_gram967_run40 := by decide +kernel

private theorem box17503_10_gram967_run : box17503_10_gram961_right.bind (run row17503Orientation.signs 45 0xa852a2717261a2518231213061205120321032a8509861949052605292a1a251823150212130321064a995a832a8519882a5504354a143819081a251a941403121a0a21053a891a851a8519884a140a1a3814381a08184318031) = box17503_10_gram967_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa852a2717261a2518231213061205120321032a8509861949052605292a1a251823150212130321064a995a832a8519882a5504354a143819081a251a941403121a0a21053a891a851a8519884a140a1a3814381a08184318031 box17503_10_gram967_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa852a2717261a2518231213061205120321032a8509861949052605292a1a251823150212130321064a995a832a8519882a5504354a143819081a251a941403121a0a21053a891a851a8 box17503_10_gram967_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa852a2717261a2518231213061205120321032a8509861949052605292a1a251823150212130321064a995a832a8519882a5504354a143819081 box17503_10_gram967_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa852a2717261a2518231213061205120321032a8509861949052605292a1a251823150212130321064a9 box17503_10_gram967_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa852a2717261a2518231213061205120321032a8509861949052 box17503_10_gram967_run32_eq (box17503_10_gram967_run40_eq)))))

def box17503_10_gram967 : Tree 11 := .close 45 0xa852a2717261a2518231213061205120321032a8509861949052605292a1a251823150212130321064a995a832a8519882a5504354a143819081a251a941403121a0a21053a891a851a8519884a140a1a3814381a08184318031
private theorem box17503_10_gram967_checked : box17503_10_gram967.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram961_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram967_run (by decide +kernel)

def box17503_10_gram961 : Tree 11 := .split 16 0x95a8954354a190a193814381a941903153a891a851a891a451a484a1a381a081 1 8 (186794272551659) box17503_10_gram962 box17503_10_gram967
private theorem box17503_10_gram961_checked : box17503_10_gram961.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram949_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram961_run box17503_10_gram961_left_eq box17503_10_gram961_right_eq box17503_10_gram962_checked box17503_10_gram967_checked

def box17503_10_gram949 : Tree 11 := .split 2 0x75a891a8 1 10 (111268983051703) box17503_10_gram950 box17503_10_gram961
theorem box17503_10_gram949_checked : box17503_10_gram949.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram935_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram949_run box17503_10_gram949_left_eq box17503_10_gram949_right_eq box17503_10_gram950_checked box17503_10_gram961_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
