module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram823_right.bind (run row27686Orientation.signs 7 0x9230a0813270a0738073a3717031))).map Grid.toRows)
private def box27686_15_gram833_run0 : Option (Grid 12) := box27686_15_gram833_run0Rows.map Grid.ofRows
private theorem box27686_15_gram833_run0_eq : (box27686_15_gram823_right.bind (run row27686Orientation.signs 7 0x9230a0813270a0738073a3717031)) = box27686_15_gram833_run0 := by decide +kernel

private theorem box27686_15_gram833_run : box27686_15_gram823_right.bind (run row27686Orientation.signs 7 0x9230a0813270a0738073a3717031) = box27686_15_gram833_run0 :=
  box27686_15_gram833_run0_eq

private def box27686_15_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram833_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram833_left : Option (Grid 12) := box27686_15_gram833_leftRows.map Grid.ofRows
private theorem box27686_15_gram833_left_eq : splitChild? row27686Orientation.signs box27686_15_gram833_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram833_left := by decide +kernel

private def box27686_15_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram833_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram833_right : Option (Grid 12) := box27686_15_gram833_rightRows.map Grid.ofRows
private theorem box27686_15_gram833_right_eq : splitChild? row27686Orientation.signs box27686_15_gram833_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram833_right := by decide +kernel

private def box27686_15_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram833_left.bind (run row27686Orientation.signs 32 0x80b990b88073b07287a1b781b28170819031984082a7b297b19791748193978391838273817387a1b781973187319031b197917481939783b1839183817387a1b781408184718741973192a08490a980b398a9749174b1938193b7839783b18391838173807387a1a0814081847187319840b39891748193978387a184a1a2714031849098409174849397838173217380739843914387a184a14081437184a084903270983084a743a7a2738173a073807387a1a471a3717031))).map Grid.toRows)
private def box27686_15_gram834_run0 : Option (Grid 12) := box27686_15_gram834_run0Rows.map Grid.ofRows
private theorem box27686_15_gram834_run0_eq : (box27686_15_gram833_left.bind (run row27686Orientation.signs 32 0x80b990b88073b07287a1b781b28170819031984082a7b297b19791748193978391838273817387a1b781973187319031b197917481939783b1839183817387a1b781408184718741973192a08490a980b398a9749174b1938193b7839783b18391838173807387a1a0814081847187319840b39891748193978387a184a1a2714031849098409174849397838173217380739843914387a184a14081437184a084903270983084a743a7a2738173a073807387a1a471a3717031)) = box27686_15_gram834_run0 := by decide +kernel

private def box27686_15_gram834_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram834_run0.bind (run row27686Orientation.signs 32 0x80b990b88073b07287a1b781b28170819031984082a7b297b19791748193978391838273817387a1b781973187319031b197917481939783b1839183817387a1b781408184718741973192a08490a980b398a9749174b1938193b7839783b18391838173807387a1a0814081847187319840b398917481939783))).map Grid.toRows)
private def box27686_15_gram834_run32 : Option (Grid 12) := box27686_15_gram834_run32Rows.map Grid.ofRows
private theorem box27686_15_gram834_run32_eq : (box27686_15_gram834_run0.bind (run row27686Orientation.signs 32 0x80b990b88073b07287a1b781b28170819031984082a7b297b19791748193978391838273817387a1b781973187319031b197917481939783b1839183817387a1b781408184718741973192a08490a980b398a9749174b1938193b7839783b18391838173807387a1a0814081847187319840b398917481939783)) = box27686_15_gram834_run32 := by decide +kernel

private def box27686_15_gram834_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram834_run32.bind (run row27686Orientation.signs 29 0x80b990b88073b07287a1b781b28170819031984082a7b297b19791748193978391838273817387a1b781973187319031b197917481939783b183))).map Grid.toRows)
private def box27686_15_gram834_run64 : Option (Grid 12) := box27686_15_gram834_run64Rows.map Grid.ofRows
private theorem box27686_15_gram834_run64_eq : (box27686_15_gram834_run32.bind (run row27686Orientation.signs 29 0x80b990b88073b07287a1b781b28170819031984082a7b297b19791748193978391838273817387a1b781973187319031b197917481939783b183)) = box27686_15_gram834_run64 := by decide +kernel

private theorem box27686_15_gram834_run : box27686_15_gram833_left.bind (run row27686Orientation.signs 93 0x80b990b88073b07287a1b781b28170819031984082a7b297b19791748193978391838273817387a1b781973187319031b197917481939783b1839183817387a1b781408184718741973192a08490a980b398a9749174b1938193b7839783b18391838173807387a1a0814081847187319840b39891748193978387a184a1a2714031849098409174849397838173217380739843914387a184a14081437184a084903270983084a743a7a2738173a073807387a1a471a3717031) = box27686_15_gram834_run64 :=
  run_from_eq row27686Orientation.signs 32 61 0x80b990b88073b07287a1b781b28170819031984082a7b297b19791748193978391838273817387a1b781973187319031b197917481939783b1839183817387a1b781408184718741973192a08490a980b398a9749174b1938193b7839783b18391838173807387a1a0814081847187319840b39891748193978387a184a1a2714031849098409174849397838173217380739843914387a184a14081437184a084903270983084a743a7a2738173a073807387a1a471a3717031 box27686_15_gram834_run0_eq (run_from_eq row27686Orientation.signs 32 29 0x80b990b88073b07287a1b781b28170819031984082a7b297b19791748193978391838273817387a1b781973187319031b197917481939783b1839183817387a1b781408184718741973192a08490a980b398a9749174b1938193b7839783b18391838173807387a1a0814081847187319840b398917481939783 box27686_15_gram834_run32_eq (box27686_15_gram834_run64_eq))

def box27686_15_gram834 : Tree 12 := .close 93 0x80b990b88073b07287a1b781b28170819031984082a7b297b19791748193978391838273817387a1b781973187319031b197917481939783b1839183817387a1b781408184718741973192a08490a980b398a9749174b1938193b7839783b18391838173807387a1a0814081847187319840b39891748193978387a184a1a2714031849098409174849397838173217380739843914387a184a14081437184a084903270983084a743a7a2738173a073807387a1a471a3717031
private theorem box27686_15_gram834_checked : box27686_15_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram833_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram834_run (by decide +kernel)

private def box27686_15_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram833_right.bind (run row27686Orientation.signs 7 0x6320327091436072637143717031))).map Grid.toRows)
private def box27686_15_gram835_run0 : Option (Grid 12) := box27686_15_gram835_run0Rows.map Grid.ofRows
private theorem box27686_15_gram835_run0_eq : (box27686_15_gram833_right.bind (run row27686Orientation.signs 7 0x6320327091436072637143717031)) = box27686_15_gram835_run0 := by decide +kernel

private theorem box27686_15_gram835_run : box27686_15_gram833_right.bind (run row27686Orientation.signs 7 0x6320327091436072637143717031) = box27686_15_gram835_run0 :=
  box27686_15_gram835_run0_eq

private def box27686_15_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram835_run0 0 0 1 10 (79518198899637) false).map Grid.toRows)
private def box27686_15_gram835_left : Option (Grid 12) := box27686_15_gram835_leftRows.map Grid.ofRows
private theorem box27686_15_gram835_left_eq : splitChild? row27686Orientation.signs box27686_15_gram835_run0 0 0 1 10 (79518198899637) false = box27686_15_gram835_left := by decide +kernel

private def box27686_15_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram835_run0 0 0 1 10 (79518198899637) true).map Grid.toRows)
private def box27686_15_gram835_right : Option (Grid 12) := box27686_15_gram835_rightRows.map Grid.ofRows
private theorem box27686_15_gram835_right_eq : splitChild? row27686Orientation.signs box27686_15_gram835_run0 0 0 1 10 (79518198899637) true = box27686_15_gram835_right := by decide +kernel

private def box27686_15_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram835_left.bind (run row27686Orientation.signs 10 0x983084a7765387a154715371817387a175a1a471))).map Grid.toRows)
private def box27686_15_gram836_run0 : Option (Grid 12) := box27686_15_gram836_run0Rows.map Grid.ofRows
private theorem box27686_15_gram836_run0_eq : (box27686_15_gram835_left.bind (run row27686Orientation.signs 10 0x983084a7765387a154715371817387a175a1a471)) = box27686_15_gram836_run0 := by decide +kernel

private theorem box27686_15_gram836_run : box27686_15_gram835_left.bind (run row27686Orientation.signs 10 0x983084a7765387a154715371817387a175a1a471) = box27686_15_gram836_run0 :=
  box27686_15_gram836_run0_eq

private def box27686_15_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram836_run0 0 0 3 7 (105154215565219) false).map Grid.toRows)
private def box27686_15_gram836_left : Option (Grid 12) := box27686_15_gram836_leftRows.map Grid.ofRows
private theorem box27686_15_gram836_left_eq : splitChild? row27686Orientation.signs box27686_15_gram836_run0 0 0 3 7 (105154215565219) false = box27686_15_gram836_left := by decide +kernel

private def box27686_15_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram836_run0 0 0 3 7 (105154215565219) true).map Grid.toRows)
private def box27686_15_gram836_right : Option (Grid 12) := box27686_15_gram836_rightRows.map Grid.ofRows
private theorem box27686_15_gram836_right_eq : splitChild? row27686Orientation.signs box27686_15_gram836_run0 0 0 3 7 (105154215565219) true = box27686_15_gram836_right := by decide +kernel

private def box27686_15_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram836_left.bind (run row27686Orientation.signs 32 0x96b8864097837653645364726072635284a198318490439063709183527342738173217376534051503163703270983063208073507376536072537170313270))).map Grid.toRows)
private def box27686_15_gram837_run0 : Option (Grid 12) := box27686_15_gram837_run0Rows.map Grid.ofRows
private theorem box27686_15_gram837_run0_eq : (box27686_15_gram836_left.bind (run row27686Orientation.signs 32 0x96b8864097837653645364726072635284a198318490439063709183527342738173217376534051503163703270983063208073507376536072537170313270)) = box27686_15_gram837_run0 := by decide +kernel

private theorem box27686_15_gram837_run : box27686_15_gram836_left.bind (run row27686Orientation.signs 32 0x96b8864097837653645364726072635284a198318490439063709183527342738173217376534051503163703270983063208073507376536072537170313270) = box27686_15_gram837_run0 :=
  box27686_15_gram837_run0_eq

private def box27686_15_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram837_run0 0 0 1 7 (-27471537833772) false).map Grid.toRows)
private def box27686_15_gram837_left : Option (Grid 12) := box27686_15_gram837_leftRows.map Grid.ofRows
private theorem box27686_15_gram837_left_eq : splitChild? row27686Orientation.signs box27686_15_gram837_run0 0 0 1 7 (-27471537833772) false = box27686_15_gram837_left := by decide +kernel

private def box27686_15_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram837_run0 0 0 1 7 (-27471537833772) true).map Grid.toRows)
private def box27686_15_gram837_right : Option (Grid 12) := box27686_15_gram837_rightRows.map Grid.ofRows
private theorem box27686_15_gram837_right_eq : splitChild? row27686Orientation.signs box27686_15_gram837_run0 0 0 1 7 (-27471537833772) true = box27686_15_gram837_right := by decide +kernel

private def box27686_15_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram837_left.bind (run row27686Orientation.signs 32 0x409898b696758675849397839753763287a184a185716371537143714051954185419031637032709840762043a7617560849174918381738073645364726072635287a175a184a142a1a4715471637153714371a2717031))).map Grid.toRows)
private def box27686_15_gram838_run0 : Option (Grid 12) := box27686_15_gram838_run0Rows.map Grid.ofRows
private theorem box27686_15_gram838_run0_eq : (box27686_15_gram837_left.bind (run row27686Orientation.signs 32 0x409898b696758675849397839753763287a184a185716371537143714051954185419031637032709840762043a7617560849174918381738073645364726072635287a175a184a142a1a4715471637153714371a2717031)) = box27686_15_gram838_run0 := by decide +kernel

private def box27686_15_gram838_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram838_run0.bind (run row27686Orientation.signs 12 0x409898b696758675849397839753763287a184a185716371))).map Grid.toRows)
private def box27686_15_gram838_run32 : Option (Grid 12) := box27686_15_gram838_run32Rows.map Grid.ofRows
private theorem box27686_15_gram838_run32_eq : (box27686_15_gram838_run0.bind (run row27686Orientation.signs 12 0x409898b696758675849397839753763287a184a185716371)) = box27686_15_gram838_run32 := by decide +kernel

private theorem box27686_15_gram838_run : box27686_15_gram837_left.bind (run row27686Orientation.signs 44 0x409898b696758675849397839753763287a184a185716371537143714051954185419031637032709840762043a7617560849174918381738073645364726072635287a175a184a142a1a4715471637153714371a2717031) = box27686_15_gram838_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x409898b696758675849397839753763287a184a185716371537143714051954185419031637032709840762043a7617560849174918381738073645364726072635287a175a184a142a1a4715471637153714371a2717031 box27686_15_gram838_run0_eq (box27686_15_gram838_run32_eq)

def box27686_15_gram838 : Tree 12 := .close 44 0x409898b696758675849397839753763287a184a185716371537143714051954185419031637032709840762043a7617560849174918381738073645364726072635287a175a184a142a1a4715471637153714371a2717031
private theorem box27686_15_gram838_checked : box27686_15_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram837_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram838_run (by decide +kernel)

private def box27686_15_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram837_right.bind (run row27686Orientation.signs 32 0x21866175827381738671762186b996b8617521739672762192a021a032708640983064a561a56175a974a98397832173a0738073a6536453a0726072635287a175a184a1a4715471a37153714371a27140717031))).map Grid.toRows)
private def box27686_15_gram839_run0 : Option (Grid 12) := box27686_15_gram839_run0Rows.map Grid.ofRows
private theorem box27686_15_gram839_run0_eq : (box27686_15_gram837_right.bind (run row27686Orientation.signs 32 0x21866175827381738671762186b996b8617521739672762192a021a032708640983064a561a56175a974a98397832173a0738073a6536453a0726072635287a175a184a1a4715471a37153714371a27140717031)) = box27686_15_gram839_run0 := by decide +kernel

private def box27686_15_gram839_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram839_run0.bind (run row27686Orientation.signs 10 0x21866175827381738671762186b996b861752173))).map Grid.toRows)
private def box27686_15_gram839_run32 : Option (Grid 12) := box27686_15_gram839_run32Rows.map Grid.ofRows
private theorem box27686_15_gram839_run32_eq : (box27686_15_gram839_run0.bind (run row27686Orientation.signs 10 0x21866175827381738671762186b996b861752173)) = box27686_15_gram839_run32 := by decide +kernel

private theorem box27686_15_gram839_run : box27686_15_gram837_right.bind (run row27686Orientation.signs 42 0x21866175827381738671762186b996b8617521739672762192a021a032708640983064a561a56175a974a98397832173a0738073a6536453a0726072635287a175a184a1a4715471a37153714371a27140717031) = box27686_15_gram839_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x21866175827381738671762186b996b8617521739672762192a021a032708640983064a561a56175a974a98397832173a0738073a6536453a0726072635287a175a184a1a4715471a37153714371a27140717031 box27686_15_gram839_run0_eq (box27686_15_gram839_run32_eq)

def box27686_15_gram839 : Tree 12 := .close 42 0x21866175827381738671762186b996b8617521739672762192a021a032708640983064a561a56175a974a98397832173a0738073a6536453a0726072635287a175a184a1a4715471a37153714371a27140717031
private theorem box27686_15_gram839_checked : box27686_15_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram837_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram839_run (by decide +kernel)

def box27686_15_gram837 : Tree 12 := .split 32 0x96b8864097837653645364726072635284a198318490439063709183527342738173217376534051503163703270983063208073507376536072537170313270 1 7 (-27471537833772) box27686_15_gram838 box27686_15_gram839
private theorem box27686_15_gram837_checked : box27686_15_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram836_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram837_run box27686_15_gram837_left_eq box27686_15_gram837_right_eq box27686_15_gram838_checked box27686_15_gram839_checked

private def box27686_15_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram836_right.bind (run row27686Orientation.signs 32 0xb297b197b792b7816370864096b8b297b1976453b79276929672b78192a06370864096b8b19784a1b781a081a971a271983190314390b180b7408640b09897839183817321738073765364536472b06287a1405198319031503184906370327098306320b0a8b193a983918342738173a073807350736072a37163715371437170313270))).map Grid.toRows)
private def box27686_15_gram840_run0 : Option (Grid 12) := box27686_15_gram840_run0Rows.map Grid.ofRows
private theorem box27686_15_gram840_run0_eq : (box27686_15_gram836_right.bind (run row27686Orientation.signs 32 0xb297b197b792b7816370864096b8b297b1976453b79276929672b78192a06370864096b8b19784a1b781a081a971a271983190314390b180b7408640b09897839183817321738073765364536472b06287a1405198319031503184906370327098306320b0a8b193a983918342738173a073807350736072a37163715371437170313270)) = box27686_15_gram840_run0 := by decide +kernel

private def box27686_15_gram840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram840_run0.bind (run row27686Orientation.signs 32 0xb297b197b792b7816370864096b8b297b1976453b79276929672b78192a06370864096b8b19784a1b781a081a971a271983190314390b180b7408640b098978391838173))).map Grid.toRows)
private def box27686_15_gram840_run32 : Option (Grid 12) := box27686_15_gram840_run32Rows.map Grid.ofRows
private theorem box27686_15_gram840_run32_eq : (box27686_15_gram840_run0.bind (run row27686Orientation.signs 32 0xb297b197b792b7816370864096b8b297b1976453b79276929672b78192a06370864096b8b19784a1b781a081a971a271983190314390b180b7408640b098978391838173)) = box27686_15_gram840_run32 := by decide +kernel

private def box27686_15_gram840_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram840_run32.bind (run row27686Orientation.signs 2 0xb297b197))).map Grid.toRows)
private def box27686_15_gram840_run64 : Option (Grid 12) := box27686_15_gram840_run64Rows.map Grid.ofRows
private theorem box27686_15_gram840_run64_eq : (box27686_15_gram840_run32.bind (run row27686Orientation.signs 2 0xb297b197)) = box27686_15_gram840_run64 := by decide +kernel

private theorem box27686_15_gram840_run : box27686_15_gram836_right.bind (run row27686Orientation.signs 66 0xb297b197b792b7816370864096b8b297b1976453b79276929672b78192a06370864096b8b19784a1b781a081a971a271983190314390b180b7408640b09897839183817321738073765364536472b06287a1405198319031503184906370327098306320b0a8b193a983918342738173a073807350736072a37163715371437170313270) = box27686_15_gram840_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb297b197b792b7816370864096b8b297b1976453b79276929672b78192a06370864096b8b19784a1b781a081a971a271983190314390b180b7408640b09897839183817321738073765364536472b06287a1405198319031503184906370327098306320b0a8b193a983918342738173a073807350736072a37163715371437170313270 box27686_15_gram840_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb297b197b792b7816370864096b8b297b1976453b79276929672b78192a06370864096b8b19784a1b781a081a971a271983190314390b180b7408640b098978391838173 box27686_15_gram840_run32_eq (box27686_15_gram840_run64_eq))

private def box27686_15_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram840_run64 0 0 1 7 (-27471537833772) false).map Grid.toRows)
private def box27686_15_gram840_left : Option (Grid 12) := box27686_15_gram840_leftRows.map Grid.ofRows
private theorem box27686_15_gram840_left_eq : splitChild? row27686Orientation.signs box27686_15_gram840_run64 0 0 1 7 (-27471537833772) false = box27686_15_gram840_left := by decide +kernel

private def box27686_15_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram840_run64 0 0 1 7 (-27471537833772) true).map Grid.toRows)
private def box27686_15_gram840_right : Option (Grid 12) := box27686_15_gram840_rightRows.map Grid.ofRows
private theorem box27686_15_gram840_right_eq : splitChild? row27686Orientation.signs box27686_15_gram840_run64 0 0 1 7 (-27471537833772) true = box27686_15_gram840_right := by decide +kernel

private def box27686_15_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram840_left.bind (run row27686Orientation.signs 32 0x98b696759783867398437632847163714371954163703270762086b943a7617560848073645396726472607287a175a184a142a1a47154716371437197317031))).map Grid.toRows)
private def box27686_15_gram841_run0 : Option (Grid 12) := box27686_15_gram841_run0Rows.map Grid.ofRows
private theorem box27686_15_gram841_run0_eq : (box27686_15_gram840_left.bind (run row27686Orientation.signs 32 0x98b696759783867398437632847163714371954163703270762086b943a7617560848073645396726472607287a175a184a142a1a47154716371437197317031)) = box27686_15_gram841_run0 := by decide +kernel

private theorem box27686_15_gram841_run : box27686_15_gram840_left.bind (run row27686Orientation.signs 32 0x98b696759783867398437632847163714371954163703270762086b943a7617560848073645396726472607287a175a184a142a1a47154716371437197317031) = box27686_15_gram841_run0 :=
  box27686_15_gram841_run0_eq

def box27686_15_gram841 : Tree 12 := .close 32 0x98b696759783867398437632847163714371954163703270762086b943a7617560848073645396726472607287a175a184a142a1a47154716371437197317031
private theorem box27686_15_gram841_checked : box27686_15_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram840_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram841_run (by decide +kernel)

private def box27686_15_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram840_right.bind (run row27686Orientation.signs 32 0x7680762086b996b860b8b09898b66084807390439672b072607287a1b781b28182719831973192a021a084904390b1808640b098b19782b664a5a685a98397838173a0738073a653645391439043b79276929672a0726072b06287a184a1b781a9718571a4715471a371637153714371a271407197317031))).map Grid.toRows)
private def box27686_15_gram842_run0 : Option (Grid 12) := box27686_15_gram842_run0Rows.map Grid.ofRows
private theorem box27686_15_gram842_run0_eq : (box27686_15_gram840_right.bind (run row27686Orientation.signs 32 0x7680762086b996b860b8b09898b66084807390439672b072607287a1b781b28182719831973192a021a084904390b1808640b098b19782b664a5a685a98397838173a0738073a653645391439043b79276929672a0726072b06287a184a1b781a9718571a4715471a371637153714371a271407197317031)) = box27686_15_gram842_run0 := by decide +kernel

private def box27686_15_gram842_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram842_run0.bind (run row27686Orientation.signs 28 0x7680762086b996b860b8b09898b66084807390439672b072607287a1b781b28182719831973192a021a084904390b1808640b098b19782b6))).map Grid.toRows)
private def box27686_15_gram842_run32 : Option (Grid 12) := box27686_15_gram842_run32Rows.map Grid.ofRows
private theorem box27686_15_gram842_run32_eq : (box27686_15_gram842_run0.bind (run row27686Orientation.signs 28 0x7680762086b996b860b8b09898b66084807390439672b072607287a1b781b28182719831973192a021a084904390b1808640b098b19782b6)) = box27686_15_gram842_run32 := by decide +kernel

private theorem box27686_15_gram842_run : box27686_15_gram840_right.bind (run row27686Orientation.signs 60 0x7680762086b996b860b8b09898b66084807390439672b072607287a1b781b28182719831973192a021a084904390b1808640b098b19782b664a5a685a98397838173a0738073a653645391439043b79276929672a0726072b06287a184a1b781a9718571a4715471a371637153714371a271407197317031) = box27686_15_gram842_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x7680762086b996b860b8b09898b66084807390439672b072607287a1b781b28182719831973192a021a084904390b1808640b098b19782b664a5a685a98397838173a0738073a653645391439043b79276929672a0726072b06287a184a1b781a9718571a4715471a371637153714371a271407197317031 box27686_15_gram842_run0_eq (box27686_15_gram842_run32_eq)

def box27686_15_gram842 : Tree 12 := .close 60 0x7680762086b996b860b8b09898b66084807390439672b072607287a1b781b28182719831973192a021a084904390b1808640b098b19782b664a5a685a98397838173a0738073a653645391439043b79276929672a0726072b06287a184a1b781a9718571a4715471a371637153714371a271407197317031
private theorem box27686_15_gram842_checked : box27686_15_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram840_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram842_run (by decide +kernel)

def box27686_15_gram840 : Tree 12 := .split 66 0xb297b197b792b7816370864096b8b297b1976453b79276929672b78192a06370864096b8b19784a1b781a081a971a271983190314390b180b7408640b09897839183817321738073765364536472b06287a1405198319031503184906370327098306320b0a8b193a983918342738173a073807350736072a37163715371437170313270 1 7 (-27471537833772) box27686_15_gram841 box27686_15_gram842
private theorem box27686_15_gram840_checked : box27686_15_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram836_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram840_run box27686_15_gram840_left_eq box27686_15_gram840_right_eq box27686_15_gram841_checked box27686_15_gram842_checked

def box27686_15_gram836 : Tree 12 := .split 10 0x983084a7765387a154715371817387a175a1a471 3 7 (105154215565219) box27686_15_gram837 box27686_15_gram840
private theorem box27686_15_gram836_checked : box27686_15_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram835_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram836_run box27686_15_gram836_left_eq box27686_15_gram836_right_eq box27686_15_gram837_checked box27686_15_gram840_checked

private def box27686_15_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram835_right.bind (run row27686Orientation.signs 7 0x547140519830507375a154a1a471))).map Grid.toRows)
private def box27686_15_gram843_run0 : Option (Grid 12) := box27686_15_gram843_run0Rows.map Grid.ofRows
private theorem box27686_15_gram843_run0_eq : (box27686_15_gram835_right.bind (run row27686Orientation.signs 7 0x547140519830507375a154a1a471)) = box27686_15_gram843_run0 := by decide +kernel

private theorem box27686_15_gram843_run : box27686_15_gram835_right.bind (run row27686Orientation.signs 7 0x547140519830507375a154a1a471) = box27686_15_gram843_run0 :=
  box27686_15_gram843_run0_eq

private def box27686_15_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram843_run0 0 0 3 7 (105154215565219) false).map Grid.toRows)
private def box27686_15_gram843_left : Option (Grid 12) := box27686_15_gram843_leftRows.map Grid.ofRows
private theorem box27686_15_gram843_left_eq : splitChild? row27686Orientation.signs box27686_15_gram843_run0 0 0 3 7 (105154215565219) false = box27686_15_gram843_left := by decide +kernel

private def box27686_15_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram843_run0 0 0 3 7 (105154215565219) true).map Grid.toRows)
private def box27686_15_gram843_right : Option (Grid 12) := box27686_15_gram843_rightRows.map Grid.ofRows
private theorem box27686_15_gram843_right_eq : splitChild? row27686Orientation.signs box27686_15_gram843_run0 0 0 3 7 (105154215565219) true = box27686_15_gram843_right := by decide +kernel

private def box27686_15_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram843_left.bind (run row27686Orientation.signs 20 0x7653849098306320817321738073607287a14051503184a084903270a07350737653a37153717031))).map Grid.toRows)
private def box27686_15_gram844_run0 : Option (Grid 12) := box27686_15_gram844_run0Rows.map Grid.ofRows
private theorem box27686_15_gram844_run0_eq : (box27686_15_gram843_left.bind (run row27686Orientation.signs 20 0x7653849098306320817321738073607287a14051503184a084903270a07350737653a37153717031)) = box27686_15_gram844_run0 := by decide +kernel

private theorem box27686_15_gram844_run : box27686_15_gram843_left.bind (run row27686Orientation.signs 20 0x7653849098306320817321738073607287a14051503184a084903270a07350737653a37153717031) = box27686_15_gram844_run0 :=
  box27686_15_gram844_run0_eq

private def box27686_15_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram844_run0 0 0 1 7 (-27471537833772) false).map Grid.toRows)
private def box27686_15_gram844_left : Option (Grid 12) := box27686_15_gram844_leftRows.map Grid.ofRows
private theorem box27686_15_gram844_left_eq : splitChild? row27686Orientation.signs box27686_15_gram844_run0 0 0 1 7 (-27471537833772) false = box27686_15_gram844_left := by decide +kernel

private def box27686_15_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram844_run0 0 0 1 7 (-27471537833772) true).map Grid.toRows)
private def box27686_15_gram844_right : Option (Grid 12) := box27686_15_gram844_rightRows.map Grid.ofRows
private theorem box27686_15_gram844_right_eq : splitChild? row27686Orientation.signs box27686_15_gram844_run0 0 0 1 7 (-27471537833772) true = box27686_15_gram844_right := by decide +kernel

private def box27686_15_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram844_left.bind (run row27686Orientation.signs 32 0x64909680648086b960a996b8a685a974807397539843904396726472607287a18571537143714051954185419731503184a092a042a0a940864043a764a59174a98397838173a0738073a65376536453a072607287a175a184a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_15_gram845_run0 : Option (Grid 12) := box27686_15_gram845_run0Rows.map Grid.ofRows
private theorem box27686_15_gram845_run0_eq : (box27686_15_gram844_left.bind (run row27686Orientation.signs 32 0x64909680648086b960a996b8a685a974807397539843904396726472607287a18571537143714051954185419731503184a092a042a0a940864043a764a59174a98397838173a0738073a65376536453a072607287a175a184a1a4715471a371637153714371a2717031)) = box27686_15_gram845_run0 := by decide +kernel

private def box27686_15_gram845_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram845_run0.bind (run row27686Orientation.signs 21 0x64909680648086b960a996b8a685a974807397539843904396726472607287a185715371437140519541))).map Grid.toRows)
private def box27686_15_gram845_run32 : Option (Grid 12) := box27686_15_gram845_run32Rows.map Grid.ofRows
private theorem box27686_15_gram845_run32_eq : (box27686_15_gram845_run0.bind (run row27686Orientation.signs 21 0x64909680648086b960a996b8a685a974807397539843904396726472607287a185715371437140519541)) = box27686_15_gram845_run32 := by decide +kernel

private theorem box27686_15_gram845_run : box27686_15_gram844_left.bind (run row27686Orientation.signs 53 0x64909680648086b960a996b8a685a974807397539843904396726472607287a18571537143714051954185419731503184a092a042a0a940864043a764a59174a98397838173a0738073a65376536453a072607287a175a184a1a4715471a371637153714371a2717031) = box27686_15_gram845_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x64909680648086b960a996b8a685a974807397539843904396726472607287a18571537143714051954185419731503184a092a042a0a940864043a764a59174a98397838173a0738073a65376536453a072607287a175a184a1a4715471a371637153714371a2717031 box27686_15_gram845_run0_eq (box27686_15_gram845_run32_eq)

def box27686_15_gram845 : Tree 12 := .close 53 0x64909680648086b960a996b8a685a974807397539843904396726472607287a18571537143714051954185419731503184a092a042a0a940864043a764a59174a98397838173a0738073a65376536453a072607287a175a184a1a4715471a371637153714371a2717031
private theorem box27686_15_gram845_checked : box27686_15_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram844_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram845_run (by decide +kernel)

private def box27686_15_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram844_right.bind (run row27686Orientation.signs 31 0x819798b696758675978387a19541762196b886a561a5857381732173a6539143635287a1547153713270983052738173807387a175a1a371537143717031))).map Grid.toRows)
private def box27686_15_gram846_run0 : Option (Grid 12) := box27686_15_gram846_run0Rows.map Grid.ofRows
private theorem box27686_15_gram846_run0_eq : (box27686_15_gram844_right.bind (run row27686Orientation.signs 31 0x819798b696758675978387a19541762196b886a561a5857381732173a6539143635287a1547153713270983052738173807387a175a1a371537143717031)) = box27686_15_gram846_run0 := by decide +kernel

private theorem box27686_15_gram846_run : box27686_15_gram844_right.bind (run row27686Orientation.signs 31 0x819798b696758675978387a19541762196b886a561a5857381732173a6539143635287a1547153713270983052738173807387a175a1a371537143717031) = box27686_15_gram846_run0 :=
  box27686_15_gram846_run0_eq

def box27686_15_gram846 : Tree 12 := .close 31 0x819798b696758675978387a19541762196b886a561a5857381732173a6539143635287a1547153713270983052738173807387a175a1a371537143717031
private theorem box27686_15_gram846_checked : box27686_15_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram844_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram846_run (by decide +kernel)

def box27686_15_gram844 : Tree 12 := .split 20 0x7653849098306320817321738073607287a14051503184a084903270a07350737653a37153717031 1 7 (-27471537833772) box27686_15_gram845 box27686_15_gram846
private theorem box27686_15_gram844_checked : box27686_15_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram843_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram844_run box27686_15_gram844_left_eq box27686_15_gram844_right_eq box27686_15_gram845_checked box27686_15_gram846_checked

private def box27686_15_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram843_right.bind (run row27686Orientation.signs 17 0x405184908173217380737653647250a184a084903270a9834273a073a072a3717031))).map Grid.toRows)
private def box27686_15_gram847_run0 : Option (Grid 12) := box27686_15_gram847_run0Rows.map Grid.ofRows
private theorem box27686_15_gram847_run0_eq : (box27686_15_gram843_right.bind (run row27686Orientation.signs 17 0x405184908173217380737653647250a184a084903270a9834273a073a072a3717031)) = box27686_15_gram847_run0 := by decide +kernel

private theorem box27686_15_gram847_run : box27686_15_gram843_right.bind (run row27686Orientation.signs 17 0x405184908173217380737653647250a184a084903270a9834273a073a072a3717031) = box27686_15_gram847_run0 :=
  box27686_15_gram847_run0_eq

private def box27686_15_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram847_run0 0 0 1 7 (-27471537833772) false).map Grid.toRows)
private def box27686_15_gram847_left : Option (Grid 12) := box27686_15_gram847_leftRows.map Grid.ofRows
private theorem box27686_15_gram847_left_eq : splitChild? row27686Orientation.signs box27686_15_gram847_run0 0 0 1 7 (-27471537833772) false = box27686_15_gram847_left := by decide +kernel

private def box27686_15_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram847_run0 0 0 1 7 (-27471537833772) true).map Grid.toRows)
private def box27686_15_gram847_right : Option (Grid 12) := box27686_15_gram847_rightRows.map Grid.ofRows
private theorem box27686_15_gram847_right_eq : splitChild? row27686Orientation.signs box27686_15_gram847_run0 0 0 1 7 (-27471537833772) true = box27686_15_gram847_right := by decide +kernel

private def box27686_15_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram847_left.bind (run row27686Orientation.signs 32 0x96809840864086b960a996b8a6858073645398439672635287a1857154715371437140518541973184a092a0849063703270a940864043a7a98352738173a07380735073765364536472a072607287a175a184a142a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_15_gram848_run0 : Option (Grid 12) := box27686_15_gram848_run0Rows.map Grid.ofRows
private theorem box27686_15_gram848_run0_eq : (box27686_15_gram847_left.bind (run row27686Orientation.signs 32 0x96809840864086b960a996b8a6858073645398439672635287a1857154715371437140518541973184a092a0849063703270a940864043a7a98352738173a07380735073765364536472a072607287a175a184a142a1a4715471a371637153714371a2717031)) = box27686_15_gram848_run0 := by decide +kernel

private def box27686_15_gram848_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram848_run0.bind (run row27686Orientation.signs 19 0x96809840864086b960a996b8a6858073645398439672635287a1857154715371437140518541))).map Grid.toRows)
private def box27686_15_gram848_run32 : Option (Grid 12) := box27686_15_gram848_run32Rows.map Grid.ofRows
private theorem box27686_15_gram848_run32_eq : (box27686_15_gram848_run0.bind (run row27686Orientation.signs 19 0x96809840864086b960a996b8a6858073645398439672635287a1857154715371437140518541)) = box27686_15_gram848_run32 := by decide +kernel

private theorem box27686_15_gram848_run : box27686_15_gram847_left.bind (run row27686Orientation.signs 51 0x96809840864086b960a996b8a6858073645398439672635287a1857154715371437140518541973184a092a0849063703270a940864043a7a98352738173a07380735073765364536472a072607287a175a184a142a1a4715471a371637153714371a2717031) = box27686_15_gram848_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x96809840864086b960a996b8a6858073645398439672635287a1857154715371437140518541973184a092a0849063703270a940864043a7a98352738173a07380735073765364536472a072607287a175a184a142a1a4715471a371637153714371a2717031 box27686_15_gram848_run0_eq (box27686_15_gram848_run32_eq)

def box27686_15_gram848 : Tree 12 := .close 51 0x96809840864086b960a996b8a6858073645398439672635287a1857154715371437140518541973184a092a0849063703270a940864043a7a98352738173a07380735073765364536472a072607287a175a184a142a1a4715471a371637153714371a2717031
private theorem box27686_15_gram848_checked : box27686_15_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram847_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram848_run (by decide +kernel)

private def box27686_15_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram847_right.bind (run row27686Orientation.signs 32 0x218661a5a68586756175826585738571762182a086b996b821a761a5a653967263525371a27192a021a0327086406340983021a7a98397835273a073807364539043a072607287a175a184a1a971a4715471a371637153714371a27197317031))).map Grid.toRows)
private def box27686_15_gram849_run0 : Option (Grid 12) := box27686_15_gram849_run0Rows.map Grid.ofRows
private theorem box27686_15_gram849_run0_eq : (box27686_15_gram847_right.bind (run row27686Orientation.signs 32 0x218661a5a68586756175826585738571762182a086b996b821a761a5a653967263525371a27192a021a0327086406340983021a7a98397835273a073807364539043a072607287a175a184a1a971a4715471a371637153714371a27197317031)) = box27686_15_gram849_run0 := by decide +kernel

private def box27686_15_gram849_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram849_run0.bind (run row27686Orientation.signs 16 0x218661a5a68586756175826585738571762182a086b996b821a761a5a6539672))).map Grid.toRows)
private def box27686_15_gram849_run32 : Option (Grid 12) := box27686_15_gram849_run32Rows.map Grid.ofRows
private theorem box27686_15_gram849_run32_eq : (box27686_15_gram849_run0.bind (run row27686Orientation.signs 16 0x218661a5a68586756175826585738571762182a086b996b821a761a5a6539672)) = box27686_15_gram849_run32 := by decide +kernel

private theorem box27686_15_gram849_run : box27686_15_gram847_right.bind (run row27686Orientation.signs 48 0x218661a5a68586756175826585738571762182a086b996b821a761a5a653967263525371a27192a021a0327086406340983021a7a98397835273a073807364539043a072607287a175a184a1a971a4715471a371637153714371a27197317031) = box27686_15_gram849_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x218661a5a68586756175826585738571762182a086b996b821a761a5a653967263525371a27192a021a0327086406340983021a7a98397835273a073807364539043a072607287a175a184a1a971a4715471a371637153714371a27197317031 box27686_15_gram849_run0_eq (box27686_15_gram849_run32_eq)

def box27686_15_gram849 : Tree 12 := .close 48 0x218661a5a68586756175826585738571762182a086b996b821a761a5a653967263525371a27192a021a0327086406340983021a7a98397835273a073807364539043a072607287a175a184a1a971a4715471a371637153714371a27197317031
private theorem box27686_15_gram849_checked : box27686_15_gram849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram847_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram849_run (by decide +kernel)

def box27686_15_gram847 : Tree 12 := .split 17 0x405184908173217380737653647250a184a084903270a9834273a073a072a3717031 1 7 (-27471537833772) box27686_15_gram848 box27686_15_gram849
private theorem box27686_15_gram847_checked : box27686_15_gram847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram843_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram847_run box27686_15_gram847_left_eq box27686_15_gram847_right_eq box27686_15_gram848_checked box27686_15_gram849_checked

def box27686_15_gram843 : Tree 12 := .split 7 0x547140519830507375a154a1a471 3 7 (105154215565219) box27686_15_gram844 box27686_15_gram847
private theorem box27686_15_gram843_checked : box27686_15_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram835_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram843_run box27686_15_gram843_left_eq box27686_15_gram843_right_eq box27686_15_gram844_checked box27686_15_gram847_checked

def box27686_15_gram835 : Tree 12 := .split 7 0x6320327091436072637143717031 1 10 (79518198899637) box27686_15_gram836 box27686_15_gram843
private theorem box27686_15_gram835_checked : box27686_15_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram833_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram835_run box27686_15_gram835_left_eq box27686_15_gram835_right_eq box27686_15_gram836_checked box27686_15_gram843_checked

def box27686_15_gram833 : Tree 12 := .split 7 0x9230a0813270a0738073a3717031 1 7 (-33254500174424) box27686_15_gram834 box27686_15_gram835
theorem box27686_15_gram833_checked : box27686_15_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram823_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram833_run box27686_15_gram833_left_eq box27686_15_gram833_right_eq box27686_15_gram834_checked box27686_15_gram835_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
