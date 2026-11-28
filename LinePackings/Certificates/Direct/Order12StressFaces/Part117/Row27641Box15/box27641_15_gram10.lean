module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box15.Bounds

/-! # Gram checks for row 27641 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27641_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram9_left.bind (run row27641Orientation.signs 1 0x75a9))).map Grid.toRows)
private def box27641_15_gram10_run0 : Option (Grid 12) := box27641_15_gram10_run0Rows.map Grid.ofRows
private theorem box27641_15_gram10_run0_eq : (box27641_15_gram9_left.bind (run row27641Orientation.signs 1 0x75a9)) = box27641_15_gram10_run0 := by decide +kernel

private theorem box27641_15_gram10_run : box27641_15_gram9_left.bind (run row27641Orientation.signs 1 0x75a9) = box27641_15_gram10_run0 :=
  box27641_15_gram10_run0_eq

private def box27641_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram10_run0 0 0 1 9 (93695463457501) false).map Grid.toRows)
private def box27641_15_gram10_left : Option (Grid 12) := box27641_15_gram10_leftRows.map Grid.ofRows
private theorem box27641_15_gram10_left_eq : splitChild? row27641Orientation.signs box27641_15_gram10_run0 0 0 1 9 (93695463457501) false = box27641_15_gram10_left := by decide +kernel

private def box27641_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram10_run0 0 0 1 9 (93695463457501) true).map Grid.toRows)
private def box27641_15_gram10_right : Option (Grid 12) := box27641_15_gram10_rightRows.map Grid.ofRows
private theorem box27641_15_gram10_right_eq : splitChild? row27641Orientation.signs box27641_15_gram10_run0 0 0 1 9 (93695463457501) true = box27641_15_gram10_right := by decide +kernel

private def box27641_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram10_left.bind (run row27641Orientation.signs 14 0x86b9b8a95061a051a8416394a1946094918484938193439140919641))).map Grid.toRows)
private def box27641_15_gram11_run0 : Option (Grid 12) := box27641_15_gram11_run0Rows.map Grid.ofRows
private theorem box27641_15_gram11_run0_eq : (box27641_15_gram10_left.bind (run row27641Orientation.signs 14 0x86b9b8a95061a051a8416394a1946094918484938193439140919641)) = box27641_15_gram11_run0 := by decide +kernel

private theorem box27641_15_gram11_run : box27641_15_gram10_left.bind (run row27641Orientation.signs 14 0x86b9b8a95061a051a8416394a1946094918484938193439140919641) = box27641_15_gram11_run0 :=
  box27641_15_gram11_run0_eq

private def box27641_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram11_run0 0 0 5 9 (-86175587833886) false).map Grid.toRows)
private def box27641_15_gram11_left : Option (Grid 12) := box27641_15_gram11_leftRows.map Grid.ofRows
private theorem box27641_15_gram11_left_eq : splitChild? row27641Orientation.signs box27641_15_gram11_run0 0 0 5 9 (-86175587833886) false = box27641_15_gram11_left := by decide +kernel

private def box27641_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram11_run0 0 0 5 9 (-86175587833886) true).map Grid.toRows)
private def box27641_15_gram11_right : Option (Grid 12) := box27641_15_gram11_rightRows.map Grid.ofRows
private theorem box27641_15_gram11_right_eq : splitChild? row27641Orientation.signs box27641_15_gram11_run0 0 0 5 9 (-86175587833886) true = box27641_15_gram11_right := by decide +kernel

private def box27641_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram11_left.bind (run row27641Orientation.signs 1 0x65b9))).map Grid.toRows)
private def box27641_15_gram12_run0 : Option (Grid 12) := box27641_15_gram12_run0Rows.map Grid.ofRows
private theorem box27641_15_gram12_run0_eq : (box27641_15_gram11_left.bind (run row27641Orientation.signs 1 0x65b9)) = box27641_15_gram12_run0 := by decide +kernel

private theorem box27641_15_gram12_run : box27641_15_gram11_left.bind (run row27641Orientation.signs 1 0x65b9) = box27641_15_gram12_run0 :=
  box27641_15_gram12_run0_eq

private def box27641_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram12_run0 0 0 1 9 (76842825055741) false).map Grid.toRows)
private def box27641_15_gram12_left : Option (Grid 12) := box27641_15_gram12_leftRows.map Grid.ofRows
private theorem box27641_15_gram12_left_eq : splitChild? row27641Orientation.signs box27641_15_gram12_run0 0 0 1 9 (76842825055741) false = box27641_15_gram12_left := by decide +kernel

private def box27641_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram12_run0 0 0 1 9 (76842825055741) true).map Grid.toRows)
private def box27641_15_gram12_right : Option (Grid 12) := box27641_15_gram12_rightRows.map Grid.ofRows
private theorem box27641_15_gram12_right_eq : splitChild? row27641Orientation.signs box27641_15_gram12_run0 0 0 1 9 (76842825055741) true = box27641_15_gram12_right := by decide +kernel

private def box27641_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram12_left.bind (run row27641Orientation.signs 32 0xa920a28792618261a841a041216092306120321092b686946094968496548654a15484938691859154914391a091b2616051859054902160819491848493809343918091509140919041))).map Grid.toRows)
private def box27641_15_gram13_run0 : Option (Grid 12) := box27641_15_gram13_run0Rows.map Grid.ofRows
private theorem box27641_15_gram13_run0_eq : (box27641_15_gram12_left.bind (run row27641Orientation.signs 32 0xa920a28792618261a841a041216092306120321092b686946094968496548654a15484938691859154914391a091b2616051859054902160819491848493809343918091509140919041)) = box27641_15_gram13_run0 := by decide +kernel

private def box27641_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram13_run0.bind (run row27641Orientation.signs 5 0xa920a28792618261a841))).map Grid.toRows)
private def box27641_15_gram13_run32 : Option (Grid 12) := box27641_15_gram13_run32Rows.map Grid.ofRows
private theorem box27641_15_gram13_run32_eq : (box27641_15_gram13_run0.bind (run row27641Orientation.signs 5 0xa920a28792618261a841)) = box27641_15_gram13_run32 := by decide +kernel

private theorem box27641_15_gram13_run : box27641_15_gram12_left.bind (run row27641Orientation.signs 37 0xa920a28792618261a841a041216092306120321092b686946094968496548654a15484938691859154914391a091b2616051859054902160819491848493809343918091509140919041) = box27641_15_gram13_run32 :=
  run_from_eq row27641Orientation.signs 32 5 0xa920a28792618261a841a041216092306120321092b686946094968496548654a15484938691859154914391a091b2616051859054902160819491848493809343918091509140919041 box27641_15_gram13_run0_eq (box27641_15_gram13_run32_eq)

def box27641_15_gram13 : Tree 12 := .close 37 0xa920a28792618261a841a041216092306120321092b686946094968496548654a15484938691859154914391a091b2616051859054902160819491848493809343918091509140919041
private theorem box27641_15_gram13_checked : box27641_15_gram13.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box27641_15_gram13_run (by decide +kernel)

private def box27641_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram12_right.bind (run row27641Orientation.signs 8 0x50a9a0914031a1956394819343919031))).map Grid.toRows)
private def box27641_15_gram14_run0 : Option (Grid 12) := box27641_15_gram14_run0Rows.map Grid.ofRows
private theorem box27641_15_gram14_run0_eq : (box27641_15_gram12_right.bind (run row27641Orientation.signs 8 0x50a9a0914031a1956394819343919031)) = box27641_15_gram14_run0 := by decide +kernel

private theorem box27641_15_gram14_run : box27641_15_gram12_right.bind (run row27641Orientation.signs 8 0x50a9a0914031a1956394819343919031) = box27641_15_gram14_run0 :=
  box27641_15_gram14_run0_eq

private def box27641_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram14_run0 0 0 5 9 (-95558790480600) false).map Grid.toRows)
private def box27641_15_gram14_left : Option (Grid 12) := box27641_15_gram14_leftRows.map Grid.ofRows
private theorem box27641_15_gram14_left_eq : splitChild? row27641Orientation.signs box27641_15_gram14_run0 0 0 5 9 (-95558790480600) false = box27641_15_gram14_left := by decide +kernel

private def box27641_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram14_run0 0 0 5 9 (-95558790480600) true).map Grid.toRows)
private def box27641_15_gram14_right : Option (Grid 12) := box27641_15_gram14_rightRows.map Grid.ofRows
private theorem box27641_15_gram14_right_eq : splitChild? row27641Orientation.signs box27641_15_gram14_run0 0 0 5 9 (-95558790480600) true = box27641_15_gram14_right := by decide +kernel

private def box27641_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram14_left.bind (run row27641Orientation.signs 14 0x7193739897a8a89797a8a89785a997a871a5a841a34175a950a9a195))).map Grid.toRows)
private def box27641_15_gram15_run0 : Option (Grid 12) := box27641_15_gram15_run0Rows.map Grid.ofRows
private theorem box27641_15_gram15_run0_eq : (box27641_15_gram14_left.bind (run row27641Orientation.signs 14 0x7193739897a8a89797a8a89785a997a871a5a841a34175a950a9a195)) = box27641_15_gram15_run0 := by decide +kernel

private theorem box27641_15_gram15_run : box27641_15_gram14_left.bind (run row27641Orientation.signs 14 0x7193739897a8a89797a8a89785a997a871a5a841a34175a950a9a195) = box27641_15_gram15_run0 :=
  box27641_15_gram15_run0_eq

private def box27641_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram15_run0 0 0 1 9 (85269144256621) false).map Grid.toRows)
private def box27641_15_gram15_left : Option (Grid 12) := box27641_15_gram15_leftRows.map Grid.ofRows
private theorem box27641_15_gram15_left_eq : splitChild? row27641Orientation.signs box27641_15_gram15_run0 0 0 1 9 (85269144256621) false = box27641_15_gram15_left := by decide +kernel

private def box27641_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram15_run0 0 0 1 9 (85269144256621) true).map Grid.toRows)
private def box27641_15_gram15_right : Option (Grid 12) := box27641_15_gram15_rightRows.map Grid.ofRows
private theorem box27641_15_gram15_right_eq : splitChild? row27641Orientation.signs box27641_15_gram15_run0 0 0 1 9 (85269144256621) true = box27641_15_gram15_right := by decide +kernel

private def box27641_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram15_left.bind (run row27641Orientation.signs 32 0xa0877095706297817681612075a871a560949654865486918591849154918091a8415490965075a861a4609465b385938193a653a69185915391a0915091409196419031))).map Grid.toRows)
private def box27641_15_gram16_run0 : Option (Grid 12) := box27641_15_gram16_run0Rows.map Grid.ofRows
private theorem box27641_15_gram16_run0_eq : (box27641_15_gram15_left.bind (run row27641Orientation.signs 32 0xa0877095706297817681612075a871a560949654865486918591849154918091a8415490965075a861a4609465b385938193a653a69185915391a0915091409196419031)) = box27641_15_gram16_run0 := by decide +kernel

private def box27641_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram16_run0.bind (run row27641Orientation.signs 2 0xa0877095))).map Grid.toRows)
private def box27641_15_gram16_run32 : Option (Grid 12) := box27641_15_gram16_run32Rows.map Grid.ofRows
private theorem box27641_15_gram16_run32_eq : (box27641_15_gram16_run0.bind (run row27641Orientation.signs 2 0xa0877095)) = box27641_15_gram16_run32 := by decide +kernel

private theorem box27641_15_gram16_run : box27641_15_gram15_left.bind (run row27641Orientation.signs 34 0xa0877095706297817681612075a871a560949654865486918591849154918091a8415490965075a861a4609465b385938193a653a69185915391a0915091409196419031) = box27641_15_gram16_run32 :=
  run_from_eq row27641Orientation.signs 32 2 0xa0877095706297817681612075a871a560949654865486918591849154918091a8415490965075a861a4609465b385938193a653a69185915391a0915091409196419031 box27641_15_gram16_run0_eq (box27641_15_gram16_run32_eq)

def box27641_15_gram16 : Tree 12 := .close 34 0xa0877095706297817681612075a871a560949654865486918591849154918091a8415490965075a861a4609465b385938193a653a69185915391a0915091409196419031
private theorem box27641_15_gram16_checked : box27641_15_gram16.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box27641_15_gram16_run (by decide +kernel)

private def box27641_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram15_right.bind (run row27641Orientation.signs 29 0x80a770627681a8418641719070a861a460949654a6b37193a69186918491a0918091a841a34140315490a1956394819354914391509140919031))).map Grid.toRows)
private def box27641_15_gram17_run0 : Option (Grid 12) := box27641_15_gram17_run0Rows.map Grid.ofRows
private theorem box27641_15_gram17_run0_eq : (box27641_15_gram15_right.bind (run row27641Orientation.signs 29 0x80a770627681a8418641719070a861a460949654a6b37193a69186918491a0918091a841a34140315490a1956394819354914391509140919031)) = box27641_15_gram17_run0 := by decide +kernel

private theorem box27641_15_gram17_run : box27641_15_gram15_right.bind (run row27641Orientation.signs 29 0x80a770627681a8418641719070a861a460949654a6b37193a69186918491a0918091a841a34140315490a1956394819354914391509140919031) = box27641_15_gram17_run0 :=
  box27641_15_gram17_run0_eq

def box27641_15_gram17 : Tree 12 := .close 29 0x80a770627681a8418641719070a861a460949654a6b37193a69186918491a0918091a841a34140315490a1956394819354914391509140919031
private theorem box27641_15_gram17_checked : box27641_15_gram17.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box27641_15_gram17_run (by decide +kernel)

def box27641_15_gram15 : Tree 12 := .split 14 0x7193739897a8a89797a8a89785a997a871a5a841a34175a950a9a195 1 9 (85269144256621) box27641_15_gram16 box27641_15_gram17
private theorem box27641_15_gram15_checked : box27641_15_gram15.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box27641_15_gram15_run box27641_15_gram15_left_eq box27641_15_gram15_right_eq box27641_15_gram16_checked box27641_15_gram17_checked

private def box27641_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram14_right.bind (run row27641Orientation.signs 21 0x7398a897718397a87398a89765b3612097a86394609496545491b261a8415490b395a195859353915091))).map Grid.toRows)
private def box27641_15_gram18_run0 : Option (Grid 12) := box27641_15_gram18_run0Rows.map Grid.ofRows
private theorem box27641_15_gram18_run0_eq : (box27641_15_gram14_right.bind (run row27641Orientation.signs 21 0x7398a897718397a87398a89765b3612097a86394609496545491b261a8415490b395a195859353915091)) = box27641_15_gram18_run0 := by decide +kernel

private theorem box27641_15_gram18_run : box27641_15_gram14_right.bind (run row27641Orientation.signs 21 0x7398a897718397a87398a89765b3612097a86394609496545491b261a8415490b395a195859353915091) = box27641_15_gram18_run0 :=
  box27641_15_gram18_run0_eq

private def box27641_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram18_run0 0 0 1 9 (85269144256621) false).map Grid.toRows)
private def box27641_15_gram18_left : Option (Grid 12) := box27641_15_gram18_leftRows.map Grid.ofRows
private theorem box27641_15_gram18_left_eq : splitChild? row27641Orientation.signs box27641_15_gram18_run0 0 0 1 9 (85269144256621) false = box27641_15_gram18_left := by decide +kernel

private def box27641_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram18_run0 0 0 1 9 (85269144256621) true).map Grid.toRows)
private def box27641_15_gram18_right : Option (Grid 12) := box27641_15_gram18_rightRows.map Grid.ofRows
private theorem box27641_15_gram18_right_eq : splitChild? row27641Orientation.signs box27641_15_gram18_run0 0 0 1 9 (85269144256621) true = box27641_15_gram18_right := by decide +kernel

private def box27641_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram18_left.bind (run row27641Orientation.signs 24 0xa920a287926182619651a841216092b6a19561956094a964a6549654a0548193a6918691659154915091409196519031))).map Grid.toRows)
private def box27641_15_gram19_run0 : Option (Grid 12) := box27641_15_gram19_run0Rows.map Grid.ofRows
private theorem box27641_15_gram19_run0_eq : (box27641_15_gram18_left.bind (run row27641Orientation.signs 24 0xa920a287926182619651a841216092b6a19561956094a964a6549654a0548193a6918691659154915091409196519031)) = box27641_15_gram19_run0 := by decide +kernel

private theorem box27641_15_gram19_run : box27641_15_gram18_left.bind (run row27641Orientation.signs 24 0xa920a287926182619651a841216092b6a19561956094a964a6549654a0548193a6918691659154915091409196519031) = box27641_15_gram19_run0 :=
  box27641_15_gram19_run0_eq

def box27641_15_gram19 : Tree 12 := .close 24 0xa920a287926182619651a841216092b6a19561956094a964a6549654a0548193a6918691659154915091409196519031
private theorem box27641_15_gram19_checked : box27641_15_gram19.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box27641_15_gram19_run (by decide +kernel)

private def box27641_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram18_right.bind (run row27641Orientation.signs 28 0xa08770627681a841612071a56094865486918591849180914031612075a87598a195609496548593819371938591549153914391a0919031))).map Grid.toRows)
private def box27641_15_gram20_run0 : Option (Grid 12) := box27641_15_gram20_run0Rows.map Grid.ofRows
private theorem box27641_15_gram20_run0_eq : (box27641_15_gram18_right.bind (run row27641Orientation.signs 28 0xa08770627681a841612071a56094865486918591849180914031612075a87598a195609496548593819371938591549153914391a0919031)) = box27641_15_gram20_run0 := by decide +kernel

private theorem box27641_15_gram20_run : box27641_15_gram18_right.bind (run row27641Orientation.signs 28 0xa08770627681a841612071a56094865486918591849180914031612075a87598a195609496548593819371938591549153914391a0919031) = box27641_15_gram20_run0 :=
  box27641_15_gram20_run0_eq

def box27641_15_gram20 : Tree 12 := .close 28 0xa08770627681a841612071a56094865486918591849180914031612075a87598a195609496548593819371938591549153914391a0919031
private theorem box27641_15_gram20_checked : box27641_15_gram20.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box27641_15_gram20_run (by decide +kernel)

def box27641_15_gram18 : Tree 12 := .split 21 0x7398a897718397a87398a89765b3612097a86394609496545491b261a8415490b395a195859353915091 1 9 (85269144256621) box27641_15_gram19 box27641_15_gram20
private theorem box27641_15_gram18_checked : box27641_15_gram18.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box27641_15_gram18_run box27641_15_gram18_left_eq box27641_15_gram18_right_eq box27641_15_gram19_checked box27641_15_gram20_checked

def box27641_15_gram14 : Tree 12 := .split 8 0x50a9a0914031a1956394819343919031 5 9 (-95558790480600) box27641_15_gram15 box27641_15_gram18
private theorem box27641_15_gram14_checked : box27641_15_gram14.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box27641_15_gram14_run box27641_15_gram14_left_eq box27641_15_gram14_right_eq box27641_15_gram15_checked box27641_15_gram18_checked

def box27641_15_gram12 : Tree 12 := .split 1 0x65b9 1 9 (76842825055741) box27641_15_gram13 box27641_15_gram14
private theorem box27641_15_gram12_checked : box27641_15_gram12.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box27641_15_gram12_run box27641_15_gram12_left_eq box27641_15_gram12_right_eq box27641_15_gram13_checked box27641_15_gram14_checked

private def box27641_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram11_right.bind (run row27641Orientation.signs 3 0x739897a865b9))).map Grid.toRows)
private def box27641_15_gram21_run0 : Option (Grid 12) := box27641_15_gram21_run0Rows.map Grid.ofRows
private theorem box27641_15_gram21_run0_eq : (box27641_15_gram11_right.bind (run row27641Orientation.signs 3 0x739897a865b9)) = box27641_15_gram21_run0 := by decide +kernel

private theorem box27641_15_gram21_run : box27641_15_gram11_right.bind (run row27641Orientation.signs 3 0x739897a865b9) = box27641_15_gram21_run0 :=
  box27641_15_gram21_run0_eq

private def box27641_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram21_run0 0 0 1 9 (76842825055741) false).map Grid.toRows)
private def box27641_15_gram21_left : Option (Grid 12) := box27641_15_gram21_leftRows.map Grid.ofRows
private theorem box27641_15_gram21_left_eq : splitChild? row27641Orientation.signs box27641_15_gram21_run0 0 0 1 9 (76842825055741) false = box27641_15_gram21_left := by decide +kernel

private def box27641_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram21_run0 0 0 1 9 (76842825055741) true).map Grid.toRows)
private def box27641_15_gram21_right : Option (Grid 12) := box27641_15_gram21_rightRows.map Grid.ofRows
private theorem box27641_15_gram21_right_eq : splitChild? row27641Orientation.signs box27641_15_gram21_run0 0 0 1 9 (76842825055741) true = box27641_15_gram21_right := by decide +kernel

private def box27641_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram21_left.bind (run row27641Orientation.signs 20 0x65106095609496849654865465b38593849354938691659154916391539143915091409196419041))).map Grid.toRows)
private def box27641_15_gram22_run0 : Option (Grid 12) := box27641_15_gram22_run0Rows.map Grid.ofRows
private theorem box27641_15_gram22_run0_eq : (box27641_15_gram21_left.bind (run row27641Orientation.signs 20 0x65106095609496849654865465b38593849354938691659154916391539143915091409196419041)) = box27641_15_gram22_run0 := by decide +kernel

private theorem box27641_15_gram22_run : box27641_15_gram21_left.bind (run row27641Orientation.signs 20 0x65106095609496849654865465b38593849354938691659154916391539143915091409196419041) = box27641_15_gram22_run0 :=
  box27641_15_gram22_run0_eq

def box27641_15_gram22 : Tree 12 := .close 20 0x65106095609496849654865465b38593849354938691659154916391539143915091409196419041
private theorem box27641_15_gram22_checked : box27641_15_gram22.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box27641_15_gram22_run (by decide +kernel)

private def box27641_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram21_right.bind (run row27641Orientation.signs 32 0xa08770a5a09550a470627681a8417590a1907190a94086b9a08771a570628691a09197817681a841a1907190965061207598a897a08771a5609470628691768150619650612097a87598a89771a5b8956094865465b3869185419650635097a8759865b37183859184915491a091809150616051a84140315490a195639460948593819353914391509196419031))).map Grid.toRows)
private def box27641_15_gram23_run0 : Option (Grid 12) := box27641_15_gram23_run0Rows.map Grid.ofRows
private theorem box27641_15_gram23_run0_eq : (box27641_15_gram21_right.bind (run row27641Orientation.signs 32 0xa08770a5a09550a470627681a8417590a1907190a94086b9a08771a570628691a09197817681a841a1907190965061207598a897a08771a5609470628691768150619650612097a87598a89771a5b8956094865465b3869185419650635097a8759865b37183859184915491a091809150616051a84140315490a195639460948593819353914391509196419031)) = box27641_15_gram23_run0 := by decide +kernel

private def box27641_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram23_run0.bind (run row27641Orientation.signs 32 0xa08770a5a09550a470627681a8417590a1907190a94086b9a08771a570628691a09197817681a841a1907190965061207598a897a08771a5609470628691768150619650612097a87598a89771a5))).map Grid.toRows)
private def box27641_15_gram23_run32 : Option (Grid 12) := box27641_15_gram23_run32Rows.map Grid.ofRows
private theorem box27641_15_gram23_run32_eq : (box27641_15_gram23_run0.bind (run row27641Orientation.signs 32 0xa08770a5a09550a470627681a8417590a1907190a94086b9a08771a570628691a09197817681a841a1907190965061207598a897a08771a5609470628691768150619650612097a87598a89771a5)) = box27641_15_gram23_run32 := by decide +kernel

private def box27641_15_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram23_run32.bind (run row27641Orientation.signs 7 0xa08770a5a09550a470627681a841))).map Grid.toRows)
private def box27641_15_gram23_run64 : Option (Grid 12) := box27641_15_gram23_run64Rows.map Grid.ofRows
private theorem box27641_15_gram23_run64_eq : (box27641_15_gram23_run32.bind (run row27641Orientation.signs 7 0xa08770a5a09550a470627681a841)) = box27641_15_gram23_run64 := by decide +kernel

private theorem box27641_15_gram23_run : box27641_15_gram21_right.bind (run row27641Orientation.signs 71 0xa08770a5a09550a470627681a8417590a1907190a94086b9a08771a570628691a09197817681a841a1907190965061207598a897a08771a5609470628691768150619650612097a87598a89771a5b8956094865465b3869185419650635097a8759865b37183859184915491a091809150616051a84140315490a195639460948593819353914391509196419031) = box27641_15_gram23_run64 :=
  run_from_eq row27641Orientation.signs 32 39 0xa08770a5a09550a470627681a8417590a1907190a94086b9a08771a570628691a09197817681a841a1907190965061207598a897a08771a5609470628691768150619650612097a87598a89771a5b8956094865465b3869185419650635097a8759865b37183859184915491a091809150616051a84140315490a195639460948593819353914391509196419031 box27641_15_gram23_run0_eq (run_from_eq row27641Orientation.signs 32 7 0xa08770a5a09550a470627681a8417590a1907190a94086b9a08771a570628691a09197817681a841a1907190965061207598a897a08771a5609470628691768150619650612097a87598a89771a5 box27641_15_gram23_run32_eq (box27641_15_gram23_run64_eq))

def box27641_15_gram23 : Tree 12 := .close 71 0xa08770a5a09550a470627681a8417590a1907190a94086b9a08771a570628691a09197817681a841a1907190965061207598a897a08771a5609470628691768150619650612097a87598a89771a5b8956094865465b3869185419650635097a8759865b37183859184915491a091809150616051a84140315490a195639460948593819353914391509196419031
private theorem box27641_15_gram23_checked : box27641_15_gram23.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box27641_15_gram23_run (by decide +kernel)

def box27641_15_gram21 : Tree 12 := .split 3 0x739897a865b9 1 9 (76842825055741) box27641_15_gram22 box27641_15_gram23
private theorem box27641_15_gram21_checked : box27641_15_gram21.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box27641_15_gram21_run box27641_15_gram21_left_eq box27641_15_gram21_right_eq box27641_15_gram22_checked box27641_15_gram23_checked

def box27641_15_gram11 : Tree 12 := .split 14 0x86b9b8a95061a051a8416394a1946094918484938193439140919641 5 9 (-86175587833886) box27641_15_gram12 box27641_15_gram21
private theorem box27641_15_gram11_checked : box27641_15_gram11.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box27641_15_gram11_run box27641_15_gram11_left_eq box27641_15_gram11_right_eq box27641_15_gram12_checked box27641_15_gram21_checked

private def box27641_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram10_right.bind (run row27641Orientation.signs 9 0x7183739897a8a051a84171a5a195819396b1))).map Grid.toRows)
private def box27641_15_gram24_run0 : Option (Grid 12) := box27641_15_gram24_run0Rows.map Grid.ofRows
private theorem box27641_15_gram24_run0_eq : (box27641_15_gram10_right.bind (run row27641Orientation.signs 9 0x7183739897a8a051a84171a5a195819396b1)) = box27641_15_gram24_run0 := by decide +kernel

private theorem box27641_15_gram24_run : box27641_15_gram10_right.bind (run row27641Orientation.signs 9 0x7183739897a8a051a84171a5a195819396b1) = box27641_15_gram24_run0 :=
  box27641_15_gram24_run0_eq

private def box27641_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram24_run0 0 0 5 9 (-86175587833886) false).map Grid.toRows)
private def box27641_15_gram24_left : Option (Grid 12) := box27641_15_gram24_leftRows.map Grid.ofRows
private theorem box27641_15_gram24_left_eq : splitChild? row27641Orientation.signs box27641_15_gram24_run0 0 0 5 9 (-86175587833886) false = box27641_15_gram24_left := by decide +kernel

private def box27641_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram24_run0 0 0 5 9 (-86175587833886) true).map Grid.toRows)
private def box27641_15_gram24_right : Option (Grid 12) := box27641_15_gram24_rightRows.map Grid.ofRows
private theorem box27641_15_gram24_right_eq : splitChild? row27641Orientation.signs box27641_15_gram24_run0 0 0 5 9 (-86175587833886) true = box27641_15_gram24_right := by decide +kernel

private def box27641_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram24_left.bind (run row27641Orientation.signs 8 0x86b9a897b895b8a985a9a841a1958593))).map Grid.toRows)
private def box27641_15_gram25_run0 : Option (Grid 12) := box27641_15_gram25_run0Rows.map Grid.ofRows
private theorem box27641_15_gram25_run0_eq : (box27641_15_gram24_left.bind (run row27641Orientation.signs 8 0x86b9a897b895b8a985a9a841a1958593)) = box27641_15_gram25_run0 := by decide +kernel

private theorem box27641_15_gram25_run : box27641_15_gram24_left.bind (run row27641Orientation.signs 8 0x86b9a897b895b8a985a9a841a1958593) = box27641_15_gram25_run0 :=
  box27641_15_gram25_run0_eq

private def box27641_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram25_run0 0 0 1 9 (111548204751174) false).map Grid.toRows)
private def box27641_15_gram25_left : Option (Grid 12) := box27641_15_gram25_leftRows.map Grid.ofRows
private theorem box27641_15_gram25_left_eq : splitChild? row27641Orientation.signs box27641_15_gram25_run0 0 0 1 9 (111548204751174) false = box27641_15_gram25_left := by decide +kernel

private def box27641_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram25_run0 0 0 1 9 (111548204751174) true).map Grid.toRows)
private def box27641_15_gram25_right : Option (Grid 12) := box27641_15_gram25_rightRows.map Grid.ofRows
private theorem box27641_15_gram25_right_eq : splitChild? row27641Orientation.signs box27641_15_gram25_run0 0 0 1 9 (111548204751174) true = box27641_15_gram25_right := by decide +kernel

private def box27641_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram25_left.bind (run row27641Orientation.signs 23 0x719397a87398a89797a8a8972160a940b8a997a8a987609486918091a051a841a341403181934391a09150919031))).map Grid.toRows)
private def box27641_15_gram26_run0 : Option (Grid 12) := box27641_15_gram26_run0Rows.map Grid.ofRows
private theorem box27641_15_gram26_run0_eq : (box27641_15_gram25_left.bind (run row27641Orientation.signs 23 0x719397a87398a89797a8a8972160a940b8a997a8a987609486918091a051a841a341403181934391a09150919031)) = box27641_15_gram26_run0 := by decide +kernel

private theorem box27641_15_gram26_run : box27641_15_gram25_left.bind (run row27641Orientation.signs 23 0x719397a87398a89797a8a8972160a940b8a997a8a987609486918091a051a841a341403181934391a09150919031) = box27641_15_gram26_run0 :=
  box27641_15_gram26_run0_eq

private def box27641_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram26_run0 0 0 5 9 (-95558790480600) false).map Grid.toRows)
private def box27641_15_gram26_left : Option (Grid 12) := box27641_15_gram26_leftRows.map Grid.ofRows
private theorem box27641_15_gram26_left_eq : splitChild? row27641Orientation.signs box27641_15_gram26_run0 0 0 5 9 (-95558790480600) false = box27641_15_gram26_left := by decide +kernel

private def box27641_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram26_run0 0 0 5 9 (-95558790480600) true).map Grid.toRows)
private def box27641_15_gram26_right : Option (Grid 12) := box27641_15_gram26_rightRows.map Grid.ofRows
private theorem box27641_15_gram26_right_eq : splitChild? row27641Orientation.signs box27641_15_gram26_run0 0 0 5 9 (-95558790480600) true = box27641_15_gram26_right := by decide +kernel

private def box27641_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram26_left.bind (run row27641Orientation.signs 32 0x7062768186717130762071a970a96094706296b197817681a94071bab7a9b1a997a87398a897ba95719386b19781a051a841a94071bab7a9a9b5ba95b195a195a0955091))).map Grid.toRows)
private def box27641_15_gram27_run0 : Option (Grid 12) := box27641_15_gram27_run0Rows.map Grid.ofRows
private theorem box27641_15_gram27_run0_eq : (box27641_15_gram26_left.bind (run row27641Orientation.signs 32 0x7062768186717130762071a970a96094706296b197817681a94071bab7a9b1a997a87398a897ba95719386b19781a051a841a94071bab7a9a9b5ba95b195a195a0955091)) = box27641_15_gram27_run0 := by decide +kernel

private def box27641_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram27_run0.bind (run row27641Orientation.signs 2 0x70627681))).map Grid.toRows)
private def box27641_15_gram27_run32 : Option (Grid 12) := box27641_15_gram27_run32Rows.map Grid.ofRows
private theorem box27641_15_gram27_run32_eq : (box27641_15_gram27_run0.bind (run row27641Orientation.signs 2 0x70627681)) = box27641_15_gram27_run32 := by decide +kernel

private theorem box27641_15_gram27_run : box27641_15_gram26_left.bind (run row27641Orientation.signs 34 0x7062768186717130762071a970a96094706296b197817681a94071bab7a9b1a997a87398a897ba95719386b19781a051a841a94071bab7a9a9b5ba95b195a195a0955091) = box27641_15_gram27_run32 :=
  run_from_eq row27641Orientation.signs 32 2 0x7062768186717130762071a970a96094706296b197817681a94071bab7a9b1a997a87398a897ba95719386b19781a051a841a94071bab7a9a9b5ba95b195a195a0955091 box27641_15_gram27_run0_eq (box27641_15_gram27_run32_eq)

def box27641_15_gram27 : Tree 12 := .close 34 0x7062768186717130762071a970a96094706296b197817681a94071bab7a9b1a997a87398a897ba95719386b19781a051a841a94071bab7a9a9b5ba95b195a195a0955091
private theorem box27641_15_gram27_checked : box27641_15_gram27.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box27641_15_gram27_run (by decide +kernel)

private def box27641_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram26_right.bind (run row27641Orientation.signs 32 0x7062768186717130762073a971a970a9706297817681a94071a9a0877193706297817681a94071a97398a0877193706297817681762171bab7a973987193978173ba71bab7a973987193978171bab7a97398719386b1978171bab7a9ba95b195))).map Grid.toRows)
private def box27641_15_gram28_run0 : Option (Grid 12) := box27641_15_gram28_run0Rows.map Grid.ofRows
private theorem box27641_15_gram28_run0_eq : (box27641_15_gram26_right.bind (run row27641Orientation.signs 32 0x7062768186717130762073a971a970a9706297817681a94071a9a0877193706297817681a94071a97398a0877193706297817681762171bab7a973987193978173ba71bab7a973987193978171bab7a97398719386b1978171bab7a9ba95b195)) = box27641_15_gram28_run0 := by decide +kernel

private def box27641_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram28_run0.bind (run row27641Orientation.signs 16 0x7062768186717130762073a971a970a9706297817681a94071a9a08771937062))).map Grid.toRows)
private def box27641_15_gram28_run32 : Option (Grid 12) := box27641_15_gram28_run32Rows.map Grid.ofRows
private theorem box27641_15_gram28_run32_eq : (box27641_15_gram28_run0.bind (run row27641Orientation.signs 16 0x7062768186717130762073a971a970a9706297817681a94071a9a08771937062)) = box27641_15_gram28_run32 := by decide +kernel

private theorem box27641_15_gram28_run : box27641_15_gram26_right.bind (run row27641Orientation.signs 48 0x7062768186717130762073a971a970a9706297817681a94071a9a0877193706297817681a94071a97398a0877193706297817681762171bab7a973987193978173ba71bab7a973987193978171bab7a97398719386b1978171bab7a9ba95b195) = box27641_15_gram28_run32 :=
  run_from_eq row27641Orientation.signs 32 16 0x7062768186717130762073a971a970a9706297817681a94071a9a0877193706297817681a94071a97398a0877193706297817681762171bab7a973987193978173ba71bab7a973987193978171bab7a97398719386b1978171bab7a9ba95b195 box27641_15_gram28_run0_eq (box27641_15_gram28_run32_eq)

def box27641_15_gram28 : Tree 12 := .close 48 0x7062768186717130762073a971a970a9706297817681a94071a9a0877193706297817681a94071a97398a0877193706297817681762171bab7a973987193978173ba71bab7a973987193978171bab7a97398719386b1978171bab7a9ba95b195
private theorem box27641_15_gram28_checked : box27641_15_gram28.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box27641_15_gram28_run (by decide +kernel)

def box27641_15_gram26 : Tree 12 := .split 23 0x719397a87398a89797a8a8972160a940b8a997a8a987609486918091a051a841a341403181934391a09150919031 5 9 (-95558790480600) box27641_15_gram27 box27641_15_gram28
private theorem box27641_15_gram26_checked : box27641_15_gram26.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box27641_15_gram26_run box27641_15_gram26_left_eq box27641_15_gram26_right_eq box27641_15_gram27_checked box27641_15_gram28_checked

private def box27641_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram25_right.bind (run row27641Orientation.signs 32 0xb761713076206120b7a973a971a970a997a8a3987398a897a987ba9560949654706254a197817681a941a84186414031612071bab7a997a8ba95b195a19560948493819396b186914391a0914091a9519031))).map Grid.toRows)
private def box27641_15_gram29_run0 : Option (Grid 12) := box27641_15_gram29_run0Rows.map Grid.ofRows
private theorem box27641_15_gram29_run0_eq : (box27641_15_gram25_right.bind (run row27641Orientation.signs 32 0xb761713076206120b7a973a971a970a997a8a3987398a897a987ba9560949654706254a197817681a941a84186414031612071bab7a997a8ba95b195a19560948493819396b186914391a0914091a9519031)) = box27641_15_gram29_run0 := by decide +kernel

private def box27641_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram29_run0.bind (run row27641Orientation.signs 9 0xb761713076206120b7a973a971a970a997a8))).map Grid.toRows)
private def box27641_15_gram29_run32 : Option (Grid 12) := box27641_15_gram29_run32Rows.map Grid.ofRows
private theorem box27641_15_gram29_run32_eq : (box27641_15_gram29_run0.bind (run row27641Orientation.signs 9 0xb761713076206120b7a973a971a970a997a8)) = box27641_15_gram29_run32 := by decide +kernel

private theorem box27641_15_gram29_run : box27641_15_gram25_right.bind (run row27641Orientation.signs 41 0xb761713076206120b7a973a971a970a997a8a3987398a897a987ba9560949654706254a197817681a941a84186414031612071bab7a997a8ba95b195a19560948493819396b186914391a0914091a9519031) = box27641_15_gram29_run32 :=
  run_from_eq row27641Orientation.signs 32 9 0xb761713076206120b7a973a971a970a997a8a3987398a897a987ba9560949654706254a197817681a941a84186414031612071bab7a997a8ba95b195a19560948493819396b186914391a0914091a9519031 box27641_15_gram29_run0_eq (box27641_15_gram29_run32_eq)

def box27641_15_gram29 : Tree 12 := .close 41 0xb761713076206120b7a973a971a970a997a8a3987398a897a987ba9560949654706254a197817681a941a84186414031612071bab7a997a8ba95b195a19560948493819396b186914391a0914091a9519031
private theorem box27641_15_gram29_checked : box27641_15_gram29.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box27641_15_gram29_run (by decide +kernel)

def box27641_15_gram25 : Tree 12 := .split 8 0x86b9a897b895b8a985a9a841a1958593 1 9 (111548204751174) box27641_15_gram26 box27641_15_gram29
private theorem box27641_15_gram25_checked : box27641_15_gram25.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box27641_15_gram25_run box27641_15_gram25_left_eq box27641_15_gram25_right_eq box27641_15_gram26_checked box27641_15_gram29_checked

private def box27641_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram24_right.bind (run row27641Orientation.signs 8 0x7398a89797a8a89786b9ba95b8958593))).map Grid.toRows)
private def box27641_15_gram30_run0 : Option (Grid 12) := box27641_15_gram30_run0Rows.map Grid.ofRows
private theorem box27641_15_gram30_run0_eq : (box27641_15_gram24_right.bind (run row27641Orientation.signs 8 0x7398a89797a8a89786b9ba95b8958593)) = box27641_15_gram30_run0 := by decide +kernel

private theorem box27641_15_gram30_run : box27641_15_gram24_right.bind (run row27641Orientation.signs 8 0x7398a89797a8a89786b9ba95b8958593) = box27641_15_gram30_run0 :=
  box27641_15_gram30_run0_eq

private def box27641_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram30_run0 0 0 1 9 (111548204751174) false).map Grid.toRows)
private def box27641_15_gram30_left : Option (Grid 12) := box27641_15_gram30_leftRows.map Grid.ofRows
private theorem box27641_15_gram30_left_eq : splitChild? row27641Orientation.signs box27641_15_gram30_run0 0 0 1 9 (111548204751174) false = box27641_15_gram30_left := by decide +kernel

private def box27641_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram30_run0 0 0 1 9 (111548204751174) true).map Grid.toRows)
private def box27641_15_gram30_right : Option (Grid 12) := box27641_15_gram30_rightRows.map Grid.ofRows
private theorem box27641_15_gram30_right_eq : splitChild? row27641Orientation.signs box27641_15_gram30_run0 0 0 1 9 (111548204751174) true = box27641_15_gram30_right := by decide +kernel

private def box27641_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram30_left.bind (run row27641Orientation.signs 10 0x719397a886918091a841403181934391a0919031))).map Grid.toRows)
private def box27641_15_gram31_run0 : Option (Grid 12) := box27641_15_gram31_run0Rows.map Grid.ofRows
private theorem box27641_15_gram31_run0_eq : (box27641_15_gram30_left.bind (run row27641Orientation.signs 10 0x719397a886918091a841403181934391a0919031)) = box27641_15_gram31_run0 := by decide +kernel

private theorem box27641_15_gram31_run : box27641_15_gram30_left.bind (run row27641Orientation.signs 10 0x719397a886918091a841403181934391a0919031) = box27641_15_gram31_run0 :=
  box27641_15_gram31_run0_eq

private def box27641_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram31_run0 0 0 5 9 (-76792385187172) false).map Grid.toRows)
private def box27641_15_gram31_left : Option (Grid 12) := box27641_15_gram31_leftRows.map Grid.ofRows
private theorem box27641_15_gram31_left_eq : splitChild? row27641Orientation.signs box27641_15_gram31_run0 0 0 5 9 (-76792385187172) false = box27641_15_gram31_left := by decide +kernel

private def box27641_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram31_run0 0 0 5 9 (-76792385187172) true).map Grid.toRows)
private def box27641_15_gram31_right : Option (Grid 12) := box27641_15_gram31_rightRows.map Grid.ofRows
private theorem box27641_15_gram31_right_eq : splitChild? row27641Orientation.signs box27641_15_gram31_run0 0 0 5 9 (-76792385187172) true = box27641_15_gram31_right := by decide +kernel

private theorem box27641_15_gram32_run : box27641_15_gram31_left.bind (run row27641Orientation.signs 0 0x0) = box27641_15_gram31_left :=
  run_from_zero row27641Orientation.signs 0 box27641_15_gram31_left

private def box27641_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram31_left 0 0 1 9 (102621834104337) false).map Grid.toRows)
private def box27641_15_gram32_left : Option (Grid 12) := box27641_15_gram32_leftRows.map Grid.ofRows
private theorem box27641_15_gram32_left_eq : splitChild? row27641Orientation.signs box27641_15_gram31_left 0 0 1 9 (102621834104337) false = box27641_15_gram32_left := by decide +kernel

private def box27641_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram31_left 0 0 1 9 (102621834104337) true).map Grid.toRows)
private def box27641_15_gram32_right : Option (Grid 12) := box27641_15_gram32_rightRows.map Grid.ofRows
private theorem box27641_15_gram32_right_eq : splitChild? row27641Orientation.signs box27641_15_gram31_left 0 0 1 9 (102621834104337) true = box27641_15_gram32_right := by decide +kernel

private def box27641_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram32_left.bind (run row27641Orientation.signs 21 0xa08770627681612071a5609496548654a054869154918091a84140315490759885918491439150919031))).map Grid.toRows)
private def box27641_15_gram33_run0 : Option (Grid 12) := box27641_15_gram33_run0Rows.map Grid.ofRows
private theorem box27641_15_gram33_run0_eq : (box27641_15_gram32_left.bind (run row27641Orientation.signs 21 0xa08770627681612071a5609496548654a054869154918091a84140315490759885918491439150919031)) = box27641_15_gram33_run0 := by decide +kernel

private theorem box27641_15_gram33_run : box27641_15_gram32_left.bind (run row27641Orientation.signs 21 0xa08770627681612071a5609496548654a054869154918091a84140315490759885918491439150919031) = box27641_15_gram33_run0 :=
  box27641_15_gram33_run0_eq

def box27641_15_gram33 : Tree 12 := .close 21 0xa08770627681612071a5609496548654a054869154918091a84140315490759885918491439150919031
private theorem box27641_15_gram33_checked : box27641_15_gram33.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box27641_15_gram33_run (by decide +kernel)

private def box27641_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram32_right.bind (run row27641Orientation.signs 17 0x7062768186718641612071a970a997a8a9876094a8414031a1958493819396b14391))).map Grid.toRows)
private def box27641_15_gram34_run0 : Option (Grid 12) := box27641_15_gram34_run0Rows.map Grid.ofRows
private theorem box27641_15_gram34_run0_eq : (box27641_15_gram32_right.bind (run row27641Orientation.signs 17 0x7062768186718641612071a970a997a8a9876094a8414031a1958493819396b14391)) = box27641_15_gram34_run0 := by decide +kernel

private theorem box27641_15_gram34_run : box27641_15_gram32_right.bind (run row27641Orientation.signs 17 0x7062768186718641612071a970a997a8a9876094a8414031a1958493819396b14391) = box27641_15_gram34_run0 :=
  box27641_15_gram34_run0_eq

def box27641_15_gram34 : Tree 12 := .close 17 0x7062768186718641612071a970a997a8a9876094a8414031a1958493819396b14391
private theorem box27641_15_gram34_checked : box27641_15_gram34.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box27641_15_gram34_run (by decide +kernel)

def box27641_15_gram32 : Tree 12 := .split 0 0x0 1 9 (102621834104337) box27641_15_gram33 box27641_15_gram34
private theorem box27641_15_gram32_checked : box27641_15_gram32.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box27641_15_gram32_run box27641_15_gram32_left_eq box27641_15_gram32_right_eq box27641_15_gram33_checked box27641_15_gram34_checked

private def box27641_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram31_right.bind (run row27641Orientation.signs 32 0xa870a83070a997a880a7a897a087a395a095706297817681a841a1907180a94086b9a087b895a09585937062869176815341612086b971a5609496545491a841a34154907598b895a195859385915091))).map Grid.toRows)
private def box27641_15_gram35_run0 : Option (Grid 12) := box27641_15_gram35_run0Rows.map Grid.ofRows
private theorem box27641_15_gram35_run0_eq : (box27641_15_gram31_right.bind (run row27641Orientation.signs 32 0xa870a83070a997a880a7a897a087a395a095706297817681a841a1907180a94086b9a087b895a09585937062869176815341612086b971a5609496545491a841a34154907598b895a195859385915091)) = box27641_15_gram35_run0 := by decide +kernel

private def box27641_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram35_run0.bind (run row27641Orientation.signs 8 0xa870a83070a997a880a7a897a087a395))).map Grid.toRows)
private def box27641_15_gram35_run32 : Option (Grid 12) := box27641_15_gram35_run32Rows.map Grid.ofRows
private theorem box27641_15_gram35_run32_eq : (box27641_15_gram35_run0.bind (run row27641Orientation.signs 8 0xa870a83070a997a880a7a897a087a395)) = box27641_15_gram35_run32 := by decide +kernel

private theorem box27641_15_gram35_run : box27641_15_gram31_right.bind (run row27641Orientation.signs 40 0xa870a83070a997a880a7a897a087a395a095706297817681a841a1907180a94086b9a087b895a09585937062869176815341612086b971a5609496545491a841a34154907598b895a195859385915091) = box27641_15_gram35_run32 :=
  run_from_eq row27641Orientation.signs 32 8 0xa870a83070a997a880a7a897a087a395a095706297817681a841a1907180a94086b9a087b895a09585937062869176815341612086b971a5609496545491a841a34154907598b895a195859385915091 box27641_15_gram35_run0_eq (box27641_15_gram35_run32_eq)

def box27641_15_gram35 : Tree 12 := .close 40 0xa870a83070a997a880a7a897a087a395a095706297817681a841a1907180a94086b9a087b895a09585937062869176815341612086b971a5609496545491a841a34154907598b895a195859385915091
private theorem box27641_15_gram35_checked : box27641_15_gram35.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box27641_15_gram35_run (by decide +kernel)

def box27641_15_gram31 : Tree 12 := .split 10 0x719397a886918091a841403181934391a0919031 5 9 (-76792385187172) box27641_15_gram32 box27641_15_gram35
private theorem box27641_15_gram31_checked : box27641_15_gram31.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box27641_15_gram31_run box27641_15_gram31_left_eq box27641_15_gram31_right_eq box27641_15_gram32_checked box27641_15_gram35_checked

private def box27641_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram30_right.bind (run row27641Orientation.signs 32 0x706276818671713071a970a997a87398a89770628691978176818671a9407620612071bab7a970a997a8a897a087ba956094719370628691768196418641612071bab7a997a8a987609486918091a84140316120b195a195609484938193719396b14391a09140919031))).map Grid.toRows)
private def box27641_15_gram36_run0 : Option (Grid 12) := box27641_15_gram36_run0Rows.map Grid.ofRows
private theorem box27641_15_gram36_run0_eq : (box27641_15_gram30_right.bind (run row27641Orientation.signs 32 0x706276818671713071a970a997a87398a89770628691978176818671a9407620612071bab7a970a997a8a897a087ba956094719370628691768196418641612071bab7a997a8a987609486918091a84140316120b195a195609484938193719396b14391a09140919031)) = box27641_15_gram36_run0 := by decide +kernel

private def box27641_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram36_run0.bind (run row27641Orientation.signs 21 0x706276818671713071a970a997a87398a89770628691978176818671a9407620612071bab7a970a997a8))).map Grid.toRows)
private def box27641_15_gram36_run32 : Option (Grid 12) := box27641_15_gram36_run32Rows.map Grid.ofRows
private theorem box27641_15_gram36_run32_eq : (box27641_15_gram36_run0.bind (run row27641Orientation.signs 21 0x706276818671713071a970a997a87398a89770628691978176818671a9407620612071bab7a970a997a8)) = box27641_15_gram36_run32 := by decide +kernel

private theorem box27641_15_gram36_run : box27641_15_gram30_right.bind (run row27641Orientation.signs 53 0x706276818671713071a970a997a87398a89770628691978176818671a9407620612071bab7a970a997a8a897a087ba956094719370628691768196418641612071bab7a997a8a987609486918091a84140316120b195a195609484938193719396b14391a09140919031) = box27641_15_gram36_run32 :=
  run_from_eq row27641Orientation.signs 32 21 0x706276818671713071a970a997a87398a89770628691978176818671a9407620612071bab7a970a997a8a897a087ba956094719370628691768196418641612071bab7a997a8a987609486918091a84140316120b195a195609484938193719396b14391a09140919031 box27641_15_gram36_run0_eq (box27641_15_gram36_run32_eq)

def box27641_15_gram36 : Tree 12 := .close 53 0x706276818671713071a970a997a87398a89770628691978176818671a9407620612071bab7a970a997a8a897a087ba956094719370628691768196418641612071bab7a997a8a987609486918091a84140316120b195a195609484938193719396b14391a09140919031
private theorem box27641_15_gram36_checked : box27641_15_gram36.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box27641_15_gram36_run (by decide +kernel)

def box27641_15_gram30 : Tree 12 := .split 8 0x7398a89797a8a89786b9ba95b8958593 1 9 (111548204751174) box27641_15_gram31 box27641_15_gram36
private theorem box27641_15_gram30_checked : box27641_15_gram30.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box27641_15_gram30_run box27641_15_gram30_left_eq box27641_15_gram30_right_eq box27641_15_gram31_checked box27641_15_gram36_checked

def box27641_15_gram24 : Tree 12 := .split 9 0x7183739897a8a051a84171a5a195819396b1 5 9 (-86175587833886) box27641_15_gram25 box27641_15_gram30
private theorem box27641_15_gram24_checked : box27641_15_gram24.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box27641_15_gram24_run box27641_15_gram24_left_eq box27641_15_gram24_right_eq box27641_15_gram25_checked box27641_15_gram30_checked

def box27641_15_gram10 : Tree 12 := .split 1 0x75a9 1 9 (93695463457501) box27641_15_gram11 box27641_15_gram24
theorem box27641_15_gram10_checked : box27641_15_gram10.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box27641_15_gram10_run box27641_15_gram10_left_eq box27641_15_gram10_right_eq box27641_15_gram11_checked box27641_15_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
