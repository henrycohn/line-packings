module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram491_run : box17503_11_gram490_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram490_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram490_left

private def box17503_11_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram490_left 0 0 8 10 (-74612961007905) false).map Grid.toRows)
private def box17503_11_gram491_left : Option (Grid 11) := box17503_11_gram491_leftRows.map Grid.ofRows
private theorem box17503_11_gram491_left_eq : splitChild? row17503Orientation.signs box17503_11_gram490_left 0 0 8 10 (-74612961007905) false = box17503_11_gram491_left := by decide +kernel

private def box17503_11_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram490_left 0 0 8 10 (-74612961007905) true).map Grid.toRows)
private def box17503_11_gram491_right : Option (Grid 11) := box17503_11_gram491_rightRows.map Grid.ofRows
private theorem box17503_11_gram491_right_eq : splitChild? row17503Orientation.signs box17503_11_gram490_left 0 0 8 10 (-74612961007905) true = box17503_11_gram491_right := by decide +kernel

private theorem box17503_11_gram492_run : box17503_11_gram491_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram491_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram491_left

private def box17503_11_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram491_left 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram492_left : Option (Grid 11) := box17503_11_gram492_leftRows.map Grid.ofRows
private theorem box17503_11_gram492_left_eq : splitChild? row17503Orientation.signs box17503_11_gram491_left 0 0 1 8 (175158244879040) false = box17503_11_gram492_left := by decide +kernel

private def box17503_11_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram491_left 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram492_right : Option (Grid 11) := box17503_11_gram492_rightRows.map Grid.ofRows
private theorem box17503_11_gram492_right_eq : splitChild? row17503Orientation.signs box17503_11_gram491_left 0 0 1 8 (175158244879040) true = box17503_11_gram492_right := by decide +kernel

private def box17503_11_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram492_left.bind (run row17503Orientation.signs 8 0xa19491a2a92121a0a9809276a2857285978182a0a087a285918387a182a0a08787a575a1a251904151a870a85183a081403153a887a3a083a381938143818031))).map Grid.toRows)
private def box17503_11_gram493_run0 : Option (Grid 11) := box17503_11_gram493_run0Rows.map Grid.ofRows
private theorem box17503_11_gram493_run0_eq : (box17503_11_gram492_left.bind (run row17503Orientation.signs 8 0xa19491a2a92121a0a9809276a2857285978182a0a087a285918387a182a0a08787a575a1a251904151a870a85183a081403153a887a3a083a381938143818031)) = box17503_11_gram493_run0 := by decide +kernel

private def box17503_11_gram493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram493_run0.bind (run row17503Orientation.signs 8 0xa19491a2a92121a0a9809276a2857285978182a0a087a285918387a182a0a08787a575a1a251904151a870a85183a081))).map Grid.toRows)
private def box17503_11_gram493_run8 : Option (Grid 11) := box17503_11_gram493_run8Rows.map Grid.ofRows
private theorem box17503_11_gram493_run8_eq : (box17503_11_gram493_run0.bind (run row17503Orientation.signs 8 0xa19491a2a92121a0a9809276a2857285978182a0a087a285918387a182a0a08787a575a1a251904151a870a85183a081)) = box17503_11_gram493_run8 := by decide +kernel

private def box17503_11_gram493_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram493_run8.bind (run row17503Orientation.signs 8 0xa19491a2a92121a0a9809276a2857285978182a0a087a285918387a182a0a087))).map Grid.toRows)
private def box17503_11_gram493_run16 : Option (Grid 11) := box17503_11_gram493_run16Rows.map Grid.ofRows
private theorem box17503_11_gram493_run16_eq : (box17503_11_gram493_run8.bind (run row17503Orientation.signs 8 0xa19491a2a92121a0a9809276a2857285978182a0a087a285918387a182a0a087)) = box17503_11_gram493_run16 := by decide +kernel

private def box17503_11_gram493_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram493_run16.bind (run row17503Orientation.signs 8 0xa19491a2a92121a0a9809276a2857285))).map Grid.toRows)
private def box17503_11_gram493_run24 : Option (Grid 11) := box17503_11_gram493_run24Rows.map Grid.ofRows
private theorem box17503_11_gram493_run24_eq : (box17503_11_gram493_run16.bind (run row17503Orientation.signs 8 0xa19491a2a92121a0a9809276a2857285)) = box17503_11_gram493_run24 := by decide +kernel

private theorem box17503_11_gram493_run : box17503_11_gram492_left.bind (run row17503Orientation.signs 32 0xa19491a2a92121a0a9809276a2857285978182a0a087a285918387a182a0a08787a575a1a251904151a870a85183a081403153a887a3a083a381938143818031) = box17503_11_gram493_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa19491a2a92121a0a9809276a2857285978182a0a087a285918387a182a0a08787a575a1a251904151a870a85183a081403153a887a3a083a381938143818031 box17503_11_gram493_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa19491a2a92121a0a9809276a2857285978182a0a087a285918387a182a0a08787a575a1a251904151a870a85183a081 box17503_11_gram493_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa19491a2a92121a0a9809276a2857285978182a0a087a285918387a182a0a087 box17503_11_gram493_run16_eq (box17503_11_gram493_run24_eq)))

def box17503_11_gram493 : Tree 11 := .close 32 0xa19491a2a92121a0a9809276a2857285978182a0a087a285918387a182a0a08787a575a1a251904151a870a85183a081403153a887a3a083a381938143818031
private theorem box17503_11_gram493_checked : box17503_11_gram493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram492_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram493_run (by decide +kernel)

private def box17503_11_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram492_right.bind (run row17503Orientation.signs 5 0x4031438184a184318031))).map Grid.toRows)
private def box17503_11_gram494_run0 : Option (Grid 11) := box17503_11_gram494_run0Rows.map Grid.ofRows
private theorem box17503_11_gram494_run0_eq : (box17503_11_gram492_right.bind (run row17503Orientation.signs 5 0x4031438184a184318031)) = box17503_11_gram494_run0 := by decide +kernel

private theorem box17503_11_gram494_run : box17503_11_gram492_right.bind (run row17503Orientation.signs 5 0x4031438184a184318031) = box17503_11_gram494_run0 :=
  box17503_11_gram494_run0_eq

private def box17503_11_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram494_run0 0 0 1 10 (62136645636465) false).map Grid.toRows)
private def box17503_11_gram494_left : Option (Grid 11) := box17503_11_gram494_leftRows.map Grid.ofRows
private theorem box17503_11_gram494_left_eq : splitChild? row17503Orientation.signs box17503_11_gram494_run0 0 0 1 10 (62136645636465) false = box17503_11_gram494_left := by decide +kernel

private def box17503_11_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram494_run0 0 0 1 10 (62136645636465) true).map Grid.toRows)
private def box17503_11_gram494_right : Option (Grid 11) := box17503_11_gram494_rightRows.map Grid.ofRows
private theorem box17503_11_gram494_right_eq : splitChild? row17503Orientation.signs box17503_11_gram494_run0 0 0 1 10 (62136645636465) true = box17503_11_gram494_right := by decide +kernel

private def box17503_11_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram494_left.bind (run row17503Orientation.signs 7 0x5183438153a884a1a381a371a041))).map Grid.toRows)
private def box17503_11_gram495_run0 : Option (Grid 11) := box17503_11_gram495_run0Rows.map Grid.ofRows
private theorem box17503_11_gram495_run0_eq : (box17503_11_gram494_left.bind (run row17503Orientation.signs 7 0x5183438153a884a1a381a371a041)) = box17503_11_gram495_run0 := by decide +kernel

private theorem box17503_11_gram495_run : box17503_11_gram494_left.bind (run row17503Orientation.signs 7 0x5183438153a884a1a381a371a041) = box17503_11_gram495_run0 :=
  box17503_11_gram495_run0_eq

private def box17503_11_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram495_run0 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram495_left : Option (Grid 11) := box17503_11_gram495_leftRows.map Grid.ofRows
private theorem box17503_11_gram495_left_eq : splitChild? row17503Orientation.signs box17503_11_gram495_run0 0 0 8 10 (-87089276379344) false = box17503_11_gram495_left := by decide +kernel

private def box17503_11_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram495_run0 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram495_right : Option (Grid 11) := box17503_11_gram495_rightRows.map Grid.ofRows
private theorem box17503_11_gram495_right_eq : splitChild? row17503Orientation.signs box17503_11_gram495_run0 0 0 8 10 (-87089276379344) true = box17503_11_gram495_right := by decide +kernel

private def box17503_11_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram495_left.bind (run row17503Orientation.signs 8 0xa28591a282a021a0a28582a09276a285725182a021a0a28582a0a28582a0a285425182a021a0a25121a05187a0879384708387a175a154a14381a25151a8a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_11_gram496_run0 : Option (Grid 11) := box17503_11_gram496_run0Rows.map Grid.ofRows
private theorem box17503_11_gram496_run0_eq : (box17503_11_gram495_left.bind (run row17503Orientation.signs 8 0xa28591a282a021a0a28582a09276a285725182a021a0a28582a0a28582a0a285425182a021a0a25121a05187a0879384708387a175a154a14381a25151a8a984918487a384a1a381a081)) = box17503_11_gram496_run0 := by decide +kernel

private def box17503_11_gram496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram496_run0.bind (run row17503Orientation.signs 8 0xa28591a282a021a0a28582a09276a285725182a021a0a28582a0a28582a0a285425182a021a0a25121a05187a0879384708387a175a154a14381))).map Grid.toRows)
private def box17503_11_gram496_run8 : Option (Grid 11) := box17503_11_gram496_run8Rows.map Grid.ofRows
private theorem box17503_11_gram496_run8_eq : (box17503_11_gram496_run0.bind (run row17503Orientation.signs 8 0xa28591a282a021a0a28582a09276a285725182a021a0a28582a0a28582a0a285425182a021a0a25121a05187a0879384708387a175a154a14381)) = box17503_11_gram496_run8 := by decide +kernel

private def box17503_11_gram496_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram496_run8.bind (run row17503Orientation.signs 8 0xa28591a282a021a0a28582a09276a285725182a021a0a28582a0a28582a0a285425182a021a0a25121a0))).map Grid.toRows)
private def box17503_11_gram496_run16 : Option (Grid 11) := box17503_11_gram496_run16Rows.map Grid.ofRows
private theorem box17503_11_gram496_run16_eq : (box17503_11_gram496_run8.bind (run row17503Orientation.signs 8 0xa28591a282a021a0a28582a09276a285725182a021a0a28582a0a28582a0a285425182a021a0a25121a0)) = box17503_11_gram496_run16 := by decide +kernel

private def box17503_11_gram496_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram496_run16.bind (run row17503Orientation.signs 8 0xa28591a282a021a0a28582a09276a285725182a021a0a28582a0))).map Grid.toRows)
private def box17503_11_gram496_run24 : Option (Grid 11) := box17503_11_gram496_run24Rows.map Grid.ofRows
private theorem box17503_11_gram496_run24_eq : (box17503_11_gram496_run16.bind (run row17503Orientation.signs 8 0xa28591a282a021a0a28582a09276a285725182a021a0a28582a0)) = box17503_11_gram496_run24 := by decide +kernel

private def box17503_11_gram496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram496_run24.bind (run row17503Orientation.signs 5 0xa28591a282a021a0a285))).map Grid.toRows)
private def box17503_11_gram496_run32 : Option (Grid 11) := box17503_11_gram496_run32Rows.map Grid.ofRows
private theorem box17503_11_gram496_run32_eq : (box17503_11_gram496_run24.bind (run row17503Orientation.signs 5 0xa28591a282a021a0a285)) = box17503_11_gram496_run32 := by decide +kernel

private theorem box17503_11_gram496_run : box17503_11_gram495_left.bind (run row17503Orientation.signs 37 0xa28591a282a021a0a28582a09276a285725182a021a0a28582a0a28582a0a285425182a021a0a25121a05187a0879384708387a175a154a14381a25151a8a984918487a384a1a381a081) = box17503_11_gram496_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa28591a282a021a0a28582a09276a285725182a021a0a28582a0a28582a0a285425182a021a0a25121a05187a0879384708387a175a154a14381a25151a8a984918487a384a1a381a081 box17503_11_gram496_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa28591a282a021a0a28582a09276a285725182a021a0a28582a0a28582a0a285425182a021a0a25121a05187a0879384708387a175a154a14381 box17503_11_gram496_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa28591a282a021a0a28582a09276a285725182a021a0a28582a0a28582a0a285425182a021a0a25121a0 box17503_11_gram496_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa28591a282a021a0a28582a09276a285725182a021a0a28582a0 box17503_11_gram496_run24_eq (box17503_11_gram496_run32_eq))))

private def box17503_11_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram496_run32 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram496_left : Option (Grid 11) := box17503_11_gram496_leftRows.map Grid.ofRows
private theorem box17503_11_gram496_left_eq : splitChild? row17503Orientation.signs box17503_11_gram496_run32 0 0 1 8 (187267179800668) false = box17503_11_gram496_left := by decide +kernel

private def box17503_11_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram496_run32 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram496_right : Option (Grid 11) := box17503_11_gram496_rightRows.map Grid.ofRows
private theorem box17503_11_gram496_right_eq : splitChild? row17503Orientation.signs box17503_11_gram496_run32 0 0 1 8 (187267179800668) true = box17503_11_gram496_right := by decide +kernel

private def box17503_11_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram496_left.bind (run row17503Orientation.signs 8 0x321021a99276a2853294a98493849184924384a192a182a142a1a981978143813210))).map Grid.toRows)
private def box17503_11_gram497_run0 : Option (Grid 11) := box17503_11_gram497_run0Rows.map Grid.ofRows
private theorem box17503_11_gram497_run0_eq : (box17503_11_gram496_left.bind (run row17503Orientation.signs 8 0x321021a99276a2853294a98493849184924384a192a182a142a1a981978143813210)) = box17503_11_gram497_run0 := by decide +kernel

private def box17503_11_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram497_run0.bind (run row17503Orientation.signs 8 0x321021a99276a2853294a984938491849243))).map Grid.toRows)
private def box17503_11_gram497_run8 : Option (Grid 11) := box17503_11_gram497_run8Rows.map Grid.ofRows
private theorem box17503_11_gram497_run8_eq : (box17503_11_gram497_run0.bind (run row17503Orientation.signs 8 0x321021a99276a2853294a984938491849243)) = box17503_11_gram497_run8 := by decide +kernel

private def box17503_11_gram497_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram497_run8.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_11_gram497_run16 : Option (Grid 11) := box17503_11_gram497_run16Rows.map Grid.ofRows
private theorem box17503_11_gram497_run16_eq : (box17503_11_gram497_run8.bind (run row17503Orientation.signs 1 0x3210)) = box17503_11_gram497_run16 := by decide +kernel

private theorem box17503_11_gram497_run : box17503_11_gram496_left.bind (run row17503Orientation.signs 17 0x321021a99276a2853294a98493849184924384a192a182a142a1a981978143813210) = box17503_11_gram497_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x321021a99276a2853294a98493849184924384a192a182a142a1a981978143813210 box17503_11_gram497_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a99276a2853294a984938491849243 box17503_11_gram497_run8_eq (box17503_11_gram497_run16_eq))

def box17503_11_gram497 : Tree 11 := .close 17 0x321021a99276a2853294a98493849184924384a192a182a142a1a981978143813210
private theorem box17503_11_gram497_checked : box17503_11_gram497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram496_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram497_run (by decide +kernel)

private def box17503_11_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram496_right.bind (run row17503Orientation.signs 7 0x927697a192a1a9819781918484a1))).map Grid.toRows)
private def box17503_11_gram498_run0 : Option (Grid 11) := box17503_11_gram498_run0Rows.map Grid.ofRows
private theorem box17503_11_gram498_run0_eq : (box17503_11_gram496_right.bind (run row17503Orientation.signs 7 0x927697a192a1a9819781918484a1)) = box17503_11_gram498_run0 := by decide +kernel

private theorem box17503_11_gram498_run : box17503_11_gram496_right.bind (run row17503Orientation.signs 7 0x927697a192a1a9819781918484a1) = box17503_11_gram498_run0 :=
  box17503_11_gram498_run0_eq

def box17503_11_gram498 : Tree 11 := .close 7 0x927697a192a1a9819781918484a1
private theorem box17503_11_gram498_checked : box17503_11_gram498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram496_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram498_run (by decide +kernel)

def box17503_11_gram496 : Tree 11 := .split 37 0xa28591a282a021a0a28582a09276a285725182a021a0a28582a0a28582a0a285425182a021a0a25121a05187a0879384708387a175a154a14381a25151a8a984918487a384a1a381a081 1 8 (187267179800668) box17503_11_gram497 box17503_11_gram498
private theorem box17503_11_gram496_checked : box17503_11_gram496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram495_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram496_run box17503_11_gram496_left_eq box17503_11_gram496_right_eq box17503_11_gram497_checked box17503_11_gram498_checked

private def box17503_11_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram495_right.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97475a174a197817451a251725121a071a85187a087918387a175a154a1a25151a89384918487a384a1a381a081))).map Grid.toRows)
private def box17503_11_gram499_run0 : Option (Grid 11) := box17503_11_gram499_run0Rows.map Grid.ofRows
private theorem box17503_11_gram499_run0_eq : (box17503_11_gram495_right.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97475a174a197817451a251725121a071a85187a087918387a175a154a1a25151a89384918487a384a1a381a081)) = box17503_11_gram499_run0 := by decide +kernel

private def box17503_11_gram499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram499_run0.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97475a174a197817451a251725121a071a85187a087918387a175a154a1))).map Grid.toRows)
private def box17503_11_gram499_run8 : Option (Grid 11) := box17503_11_gram499_run8Rows.map Grid.ofRows
private theorem box17503_11_gram499_run8_eq : (box17503_11_gram499_run0.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97475a174a197817451a251725121a071a85187a087918387a175a154a1)) = box17503_11_gram499_run8 := by decide +kernel

private def box17503_11_gram499_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram499_run8.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97475a174a197817451a2517251))).map Grid.toRows)
private def box17503_11_gram499_run16 : Option (Grid 11) := box17503_11_gram499_run16Rows.map Grid.ofRows
private theorem box17503_11_gram499_run16_eq : (box17503_11_gram499_run8.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97475a174a197817451a2517251)) = box17503_11_gram499_run16 := by decide +kernel

private def box17503_11_gram499_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram499_run16.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a25172514251a92121a0))).map Grid.toRows)
private def box17503_11_gram499_run24 : Option (Grid 11) := box17503_11_gram499_run24Rows.map Grid.ofRows
private theorem box17503_11_gram499_run24_eq : (box17503_11_gram499_run16.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a25172514251a92121a0)) = box17503_11_gram499_run24 := by decide +kernel

private def box17503_11_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram499_run24.bind (run row17503Orientation.signs 4 0x927697a492a4a974))).map Grid.toRows)
private def box17503_11_gram499_run32 : Option (Grid 11) := box17503_11_gram499_run32Rows.map Grid.ofRows
private theorem box17503_11_gram499_run32_eq : (box17503_11_gram499_run24.bind (run row17503Orientation.signs 4 0x927697a492a4a974)) = box17503_11_gram499_run32 := by decide +kernel

private theorem box17503_11_gram499_run : box17503_11_gram495_right.bind (run row17503Orientation.signs 36 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97475a174a197817451a251725121a071a85187a087918387a175a154a1a25151a89384918487a384a1a381a081) = box17503_11_gram499_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97475a174a197817451a251725121a071a85187a087918387a175a154a1a25151a89384918487a384a1a381a081 box17503_11_gram499_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97475a174a197817451a251725121a071a85187a087918387a175a154a1 box17503_11_gram499_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97475a174a197817451a2517251 box17503_11_gram499_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x927697a492a4a974976292a142a1a25172514251a92121a0 box17503_11_gram499_run24_eq (box17503_11_gram499_run32_eq))))

def box17503_11_gram499 : Tree 11 := .close 36 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97475a174a197817451a251725121a071a85187a087918387a175a154a1a25151a89384918487a384a1a381a081
private theorem box17503_11_gram499_checked : box17503_11_gram499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram495_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram499_run (by decide +kernel)

def box17503_11_gram495 : Tree 11 := .split 7 0x5183438153a884a1a381a371a041 8 10 (-87089276379344) box17503_11_gram496 box17503_11_gram499
private theorem box17503_11_gram495_checked : box17503_11_gram495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram494_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram495_run box17503_11_gram495_left_eq box17503_11_gram495_right_eq box17503_11_gram496_checked box17503_11_gram499_checked

private def box17503_11_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram494_right.bind (run row17503Orientation.signs 3 0xa083a381a371))).map Grid.toRows)
private def box17503_11_gram500_run0 : Option (Grid 11) := box17503_11_gram500_run0Rows.map Grid.ofRows
private theorem box17503_11_gram500_run0_eq : (box17503_11_gram494_right.bind (run row17503Orientation.signs 3 0xa083a381a371)) = box17503_11_gram500_run0 := by decide +kernel

private theorem box17503_11_gram500_run : box17503_11_gram494_right.bind (run row17503Orientation.signs 3 0xa083a381a371) = box17503_11_gram500_run0 :=
  box17503_11_gram500_run0_eq

private def box17503_11_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram500_run0 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram500_left : Option (Grid 11) := box17503_11_gram500_leftRows.map Grid.ofRows
private theorem box17503_11_gram500_left_eq : splitChild? row17503Orientation.signs box17503_11_gram500_run0 0 0 8 10 (-87089276379344) false = box17503_11_gram500_left := by decide +kernel

private def box17503_11_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram500_run0 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram500_right : Option (Grid 11) := box17503_11_gram500_rightRows.map Grid.ofRows
private theorem box17503_11_gram500_right_eq : splitChild? row17503Orientation.signs box17503_11_gram500_run0 0 0 8 10 (-87089276379344) true = box17503_11_gram500_right := by decide +kernel

private def box17503_11_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram500_left.bind (run row17503Orientation.signs 8 0x87a174a1745187a575a154a1a25151a8518353a884a1))).map Grid.toRows)
private def box17503_11_gram501_run0 : Option (Grid 11) := box17503_11_gram501_run0Rows.map Grid.ofRows
private theorem box17503_11_gram501_run0_eq : (box17503_11_gram500_left.bind (run row17503Orientation.signs 8 0x87a174a1745187a575a154a1a25151a8518353a884a1)) = box17503_11_gram501_run0 := by decide +kernel

private def box17503_11_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram501_run0.bind (run row17503Orientation.signs 3 0x87a174a17451))).map Grid.toRows)
private def box17503_11_gram501_run8 : Option (Grid 11) := box17503_11_gram501_run8Rows.map Grid.ofRows
private theorem box17503_11_gram501_run8_eq : (box17503_11_gram501_run0.bind (run row17503Orientation.signs 3 0x87a174a17451)) = box17503_11_gram501_run8 := by decide +kernel

private theorem box17503_11_gram501_run : box17503_11_gram500_left.bind (run row17503Orientation.signs 11 0x87a174a1745187a575a154a1a25151a8518353a884a1) = box17503_11_gram501_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x87a174a1745187a575a154a1a25151a8518353a884a1 box17503_11_gram501_run0_eq (box17503_11_gram501_run8_eq)

private def box17503_11_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram501_run8 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram501_left : Option (Grid 11) := box17503_11_gram501_leftRows.map Grid.ofRows
private theorem box17503_11_gram501_left_eq : splitChild? row17503Orientation.signs box17503_11_gram501_run8 0 0 1 8 (187267179800668) false = box17503_11_gram501_left := by decide +kernel

private def box17503_11_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram501_run8 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram501_right : Option (Grid 11) := box17503_11_gram501_rightRows.map Grid.ofRows
private theorem box17503_11_gram501_right_eq : splitChild? row17503Orientation.signs box17503_11_gram501_run8 0 0 1 8 (187267179800668) true = box17503_11_gram501_right := by decide +kernel

private def box17503_11_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram501_left.bind (run row17503Orientation.signs 8 0x512021a99276a28597a1a981725182a051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_11_gram502_run0 : Option (Grid 11) := box17503_11_gram502_run0Rows.map Grid.ofRows
private theorem box17503_11_gram502_run0_eq : (box17503_11_gram501_left.bind (run row17503Orientation.signs 8 0x512021a99276a28597a1a981725182a051a850a8918484a1a0818031)) = box17503_11_gram502_run0 := by decide +kernel

private def box17503_11_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram502_run0.bind (run row17503Orientation.signs 6 0x512021a99276a28597a1a981))).map Grid.toRows)
private def box17503_11_gram502_run8 : Option (Grid 11) := box17503_11_gram502_run8Rows.map Grid.ofRows
private theorem box17503_11_gram502_run8_eq : (box17503_11_gram502_run0.bind (run row17503Orientation.signs 6 0x512021a99276a28597a1a981)) = box17503_11_gram502_run8 := by decide +kernel

private theorem box17503_11_gram502_run : box17503_11_gram501_left.bind (run row17503Orientation.signs 14 0x512021a99276a28597a1a981725182a051a850a8918484a1a0818031) = box17503_11_gram502_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x512021a99276a28597a1a981725182a051a850a8918484a1a0818031 box17503_11_gram502_run0_eq (box17503_11_gram502_run8_eq)

def box17503_11_gram502 : Tree 11 := .close 14 0x512021a99276a28597a1a981725182a051a850a8918484a1a0818031
private theorem box17503_11_gram502_checked : box17503_11_gram502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram501_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram502_run (by decide +kernel)

private def box17503_11_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram501_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a285a9749243976297a192a142a1a2517251425182a021a0a98032109785a285938490849543904375a154a14381903182a021a053a891a851a89384918484a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_11_gram503_run0 : Option (Grid 11) := box17503_11_gram503_run0Rows.map Grid.ofRows
private theorem box17503_11_gram503_run0_eq : (box17503_11_gram501_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a285a9749243976297a192a142a1a2517251425182a021a0a98032109785a285938490849543904375a154a14381903182a021a053a891a851a89384918484a140a1a3814381a0818031)) = box17503_11_gram503_run0 := by decide +kernel

private def box17503_11_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram503_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285a9749243976297a192a142a1a2517251425182a021a0a98032109785a285938490849543904375a154a14381903182a021a053a891a851a8))).map Grid.toRows)
private def box17503_11_gram503_run8 : Option (Grid 11) := box17503_11_gram503_run8Rows.map Grid.ofRows
private theorem box17503_11_gram503_run8_eq : (box17503_11_gram503_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285a9749243976297a192a142a1a2517251425182a021a0a98032109785a285938490849543904375a154a14381903182a021a053a891a851a8)) = box17503_11_gram503_run8 := by decide +kernel

private def box17503_11_gram503_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram503_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285a9749243976297a192a142a1a2517251425182a021a0a98032109785a285938490849543904375a1))).map Grid.toRows)
private def box17503_11_gram503_run16 : Option (Grid 11) := box17503_11_gram503_run16Rows.map Grid.ofRows
private theorem box17503_11_gram503_run16_eq : (box17503_11_gram503_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285a9749243976297a192a142a1a2517251425182a021a0a98032109785a285938490849543904375a1)) = box17503_11_gram503_run16 := by decide +kernel

private def box17503_11_gram503_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram503_run16.bind (run row17503Orientation.signs 8 0x21a921a772969276a285a9749243976297a192a142a1a2517251425182a021a0a980))).map Grid.toRows)
private def box17503_11_gram503_run24 : Option (Grid 11) := box17503_11_gram503_run24Rows.map Grid.ofRows
private theorem box17503_11_gram503_run24_eq : (box17503_11_gram503_run16.bind (run row17503Orientation.signs 8 0x21a921a772969276a285a9749243976297a192a142a1a2517251425182a021a0a980)) = box17503_11_gram503_run24 := by decide +kernel

private def box17503_11_gram503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram503_run24.bind (run row17503Orientation.signs 8 0x21a921a772969276a285a9749243976297a1))).map Grid.toRows)
private def box17503_11_gram503_run32 : Option (Grid 11) := box17503_11_gram503_run32Rows.map Grid.ofRows
private theorem box17503_11_gram503_run32_eq : (box17503_11_gram503_run24.bind (run row17503Orientation.signs 8 0x21a921a772969276a285a9749243976297a1)) = box17503_11_gram503_run32 := by decide +kernel

private def box17503_11_gram503_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram503_run32.bind (run row17503Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box17503_11_gram503_run40 : Option (Grid 11) := box17503_11_gram503_run40Rows.map Grid.ofRows
private theorem box17503_11_gram503_run40_eq : (box17503_11_gram503_run32.bind (run row17503Orientation.signs 1 0x21a9)) = box17503_11_gram503_run40 := by decide +kernel

private theorem box17503_11_gram503_run : box17503_11_gram501_right.bind (run row17503Orientation.signs 41 0x21a921a772969276a285a9749243976297a192a142a1a2517251425182a021a0a98032109785a285938490849543904375a154a14381903182a021a053a891a851a89384918484a140a1a3814381a0818031) = box17503_11_gram503_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x21a921a772969276a285a9749243976297a192a142a1a2517251425182a021a0a98032109785a285938490849543904375a154a14381903182a021a053a891a851a89384918484a140a1a3814381a0818031 box17503_11_gram503_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x21a921a772969276a285a9749243976297a192a142a1a2517251425182a021a0a98032109785a285938490849543904375a154a14381903182a021a053a891a851a8 box17503_11_gram503_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x21a921a772969276a285a9749243976297a192a142a1a2517251425182a021a0a98032109785a285938490849543904375a1 box17503_11_gram503_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x21a921a772969276a285a9749243976297a192a142a1a2517251425182a021a0a980 box17503_11_gram503_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x21a921a772969276a285a9749243976297a1 box17503_11_gram503_run32_eq (box17503_11_gram503_run40_eq)))))

def box17503_11_gram503 : Tree 11 := .close 41 0x21a921a772969276a285a9749243976297a192a142a1a2517251425182a021a0a98032109785a285938490849543904375a154a14381903182a021a053a891a851a89384918484a140a1a3814381a0818031
private theorem box17503_11_gram503_checked : box17503_11_gram503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram501_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram503_run (by decide +kernel)

def box17503_11_gram501 : Tree 11 := .split 11 0x87a174a1745187a575a154a1a25151a8518353a884a1 1 8 (187267179800668) box17503_11_gram502 box17503_11_gram503
private theorem box17503_11_gram501_checked : box17503_11_gram501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram500_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram501_run box17503_11_gram501_left_eq box17503_11_gram501_right_eq box17503_11_gram502_checked box17503_11_gram503_checked

private def box17503_11_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram500_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25121a0a25121a0a25121a0a25121a0a087708387a187a5918375a1a25151a893845183438153a884a1a081))).map Grid.toRows)
private def box17503_11_gram504_run0 : Option (Grid 11) := box17503_11_gram504_run0Rows.map Grid.ofRows
private theorem box17503_11_gram504_run0_eq : (box17503_11_gram500_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25121a0a25121a0a25121a0a25121a0a087708387a187a5918375a1a25151a893845183438153a884a1a081)) = box17503_11_gram504_run0 := by decide +kernel

private def box17503_11_gram504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram504_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25121a0a25121a0a25121a0a25121a0a087708387a187a5918375a1))).map Grid.toRows)
private def box17503_11_gram504_run8 : Option (Grid 11) := box17503_11_gram504_run8Rows.map Grid.ofRows
private theorem box17503_11_gram504_run8_eq : (box17503_11_gram504_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25121a0a25121a0a25121a0a25121a0a087708387a187a5918375a1)) = box17503_11_gram504_run8 := by decide +kernel

private def box17503_11_gram504_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram504_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25121a0a25121a0a25121a0))).map Grid.toRows)
private def box17503_11_gram504_run16 : Option (Grid 11) := box17503_11_gram504_run16Rows.map Grid.ofRows
private theorem box17503_11_gram504_run16_eq : (box17503_11_gram504_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25121a0a25121a0a25121a0)) = box17503_11_gram504_run16 := by decide +kernel

private def box17503_11_gram504_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram504_run16.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram504_run24 : Option (Grid 11) := box17503_11_gram504_run24Rows.map Grid.ofRows
private theorem box17503_11_gram504_run24_eq : (box17503_11_gram504_run16.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_11_gram504_run24 := by decide +kernel

private theorem box17503_11_gram504_run : box17503_11_gram500_right.bind (run row17503Orientation.signs 30 0xa28582a0a28582a0a28582a0a28582a0a25121a0a25121a0a25121a0a25121a0a087708387a187a5918375a1a25151a893845183438153a884a1a081) = box17503_11_gram504_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa28582a0a28582a0a28582a0a28582a0a25121a0a25121a0a25121a0a25121a0a087708387a187a5918375a1a25151a893845183438153a884a1a081 box17503_11_gram504_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28582a0a28582a0a28582a0a25121a0a25121a0a25121a0a25121a0a087708387a187a5918375a1 box17503_11_gram504_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a25121a0a25121a0a25121a0 box17503_11_gram504_run16_eq (box17503_11_gram504_run24_eq)))

private def box17503_11_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram504_run24 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram504_left : Option (Grid 11) := box17503_11_gram504_leftRows.map Grid.ofRows
private theorem box17503_11_gram504_left_eq : splitChild? row17503Orientation.signs box17503_11_gram504_run24 0 0 1 8 (187267179800668) false = box17503_11_gram504_left := by decide +kernel

private def box17503_11_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram504_run24 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram504_right : Option (Grid 11) := box17503_11_gram504_rightRows.map Grid.ofRows
private theorem box17503_11_gram504_right_eq : splitChild? row17503Orientation.signs box17503_11_gram504_run24 0 0 1 8 (187267179800668) true = box17503_11_gram504_right := by decide +kernel

private def box17503_11_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram504_left.bind (run row17503Orientation.signs 8 0x976297a192a1a981a2517251a92121a05187a0879276a285918487a184a19781a0817251803182a021a0))).map Grid.toRows)
private def box17503_11_gram505_run0 : Option (Grid 11) := box17503_11_gram505_run0Rows.map Grid.ofRows
private theorem box17503_11_gram505_run0_eq : (box17503_11_gram504_left.bind (run row17503Orientation.signs 8 0x976297a192a1a981a2517251a92121a05187a0879276a285918487a184a19781a0817251803182a021a0)) = box17503_11_gram505_run0 := by decide +kernel

private def box17503_11_gram505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram505_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a981a2517251a92121a05187a0879276a2859184))).map Grid.toRows)
private def box17503_11_gram505_run8 : Option (Grid 11) := box17503_11_gram505_run8Rows.map Grid.ofRows
private theorem box17503_11_gram505_run8_eq : (box17503_11_gram505_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a981a2517251a92121a05187a0879276a2859184)) = box17503_11_gram505_run8 := by decide +kernel

private def box17503_11_gram505_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram505_run8.bind (run row17503Orientation.signs 5 0x976297a192a1a981a251))).map Grid.toRows)
private def box17503_11_gram505_run16 : Option (Grid 11) := box17503_11_gram505_run16Rows.map Grid.ofRows
private theorem box17503_11_gram505_run16_eq : (box17503_11_gram505_run8.bind (run row17503Orientation.signs 5 0x976297a192a1a981a251)) = box17503_11_gram505_run16 := by decide +kernel

private theorem box17503_11_gram505_run : box17503_11_gram504_left.bind (run row17503Orientation.signs 21 0x976297a192a1a981a2517251a92121a05187a0879276a285918487a184a19781a0817251803182a021a0) = box17503_11_gram505_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x976297a192a1a981a2517251a92121a05187a0879276a285918487a184a19781a0817251803182a021a0 box17503_11_gram505_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x976297a192a1a981a2517251a92121a05187a0879276a2859184 box17503_11_gram505_run8_eq (box17503_11_gram505_run16_eq))

def box17503_11_gram505 : Tree 11 := .close 21 0x976297a192a1a981a2517251a92121a05187a0879276a285918487a184a19781a0817251803182a021a0
private theorem box17503_11_gram505_checked : box17503_11_gram505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram504_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram505_run (by decide +kernel)

private def box17503_11_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram504_right.bind (run row17503Orientation.signs 8 0x21a921a7729692769785a2859285954375a154a1a9814381725182a021a053a851a8a2859384918484a1a3814381a081803182a0))).map Grid.toRows)
private def box17503_11_gram506_run0 : Option (Grid 11) := box17503_11_gram506_run0Rows.map Grid.ofRows
private theorem box17503_11_gram506_run0_eq : (box17503_11_gram504_right.bind (run row17503Orientation.signs 8 0x21a921a7729692769785a2859285954375a154a1a9814381725182a021a053a851a8a2859384918484a1a3814381a081803182a0)) = box17503_11_gram506_run0 := by decide +kernel

private def box17503_11_gram506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram506_run0.bind (run row17503Orientation.signs 8 0x21a921a7729692769785a2859285954375a154a1a9814381725182a021a053a851a8a285))).map Grid.toRows)
private def box17503_11_gram506_run8 : Option (Grid 11) := box17503_11_gram506_run8Rows.map Grid.ofRows
private theorem box17503_11_gram506_run8_eq : (box17503_11_gram506_run0.bind (run row17503Orientation.signs 8 0x21a921a7729692769785a2859285954375a154a1a9814381725182a021a053a851a8a285)) = box17503_11_gram506_run8 := by decide +kernel

private def box17503_11_gram506_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram506_run8.bind (run row17503Orientation.signs 8 0x21a921a7729692769785a2859285954375a154a1))).map Grid.toRows)
private def box17503_11_gram506_run16 : Option (Grid 11) := box17503_11_gram506_run16Rows.map Grid.ofRows
private theorem box17503_11_gram506_run16_eq : (box17503_11_gram506_run8.bind (run row17503Orientation.signs 8 0x21a921a7729692769785a2859285954375a154a1)) = box17503_11_gram506_run16 := by decide +kernel

private def box17503_11_gram506_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram506_run16.bind (run row17503Orientation.signs 2 0x21a921a7))).map Grid.toRows)
private def box17503_11_gram506_run24 : Option (Grid 11) := box17503_11_gram506_run24Rows.map Grid.ofRows
private theorem box17503_11_gram506_run24_eq : (box17503_11_gram506_run16.bind (run row17503Orientation.signs 2 0x21a921a7)) = box17503_11_gram506_run24 := by decide +kernel

private theorem box17503_11_gram506_run : box17503_11_gram504_right.bind (run row17503Orientation.signs 26 0x21a921a7729692769785a2859285954375a154a1a9814381725182a021a053a851a8a2859384918484a1a3814381a081803182a0) = box17503_11_gram506_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a921a7729692769785a2859285954375a154a1a9814381725182a021a053a851a8a2859384918484a1a3814381a081803182a0 box17503_11_gram506_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a921a7729692769785a2859285954375a154a1a9814381725182a021a053a851a8a285 box17503_11_gram506_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a921a7729692769785a2859285954375a154a1 box17503_11_gram506_run16_eq (box17503_11_gram506_run24_eq)))

def box17503_11_gram506 : Tree 11 := .close 26 0x21a921a7729692769785a2859285954375a154a1a9814381725182a021a053a851a8a2859384918484a1a3814381a081803182a0
private theorem box17503_11_gram506_checked : box17503_11_gram506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram504_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram506_run (by decide +kernel)

def box17503_11_gram504 : Tree 11 := .split 30 0xa28582a0a28582a0a28582a0a28582a0a25121a0a25121a0a25121a0a25121a0a087708387a187a5918375a1a25151a893845183438153a884a1a081 1 8 (187267179800668) box17503_11_gram505 box17503_11_gram506
private theorem box17503_11_gram504_checked : box17503_11_gram504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram500_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram504_run box17503_11_gram504_left_eq box17503_11_gram504_right_eq box17503_11_gram505_checked box17503_11_gram506_checked

def box17503_11_gram500 : Tree 11 := .split 3 0xa083a381a371 8 10 (-87089276379344) box17503_11_gram501 box17503_11_gram504
private theorem box17503_11_gram500_checked : box17503_11_gram500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram494_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram500_run box17503_11_gram500_left_eq box17503_11_gram500_right_eq box17503_11_gram501_checked box17503_11_gram504_checked

def box17503_11_gram494 : Tree 11 := .split 5 0x4031438184a184318031 1 10 (62136645636465) box17503_11_gram495 box17503_11_gram500
private theorem box17503_11_gram494_checked : box17503_11_gram494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram492_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram494_run box17503_11_gram494_left_eq box17503_11_gram494_right_eq box17503_11_gram495_checked box17503_11_gram500_checked

def box17503_11_gram492 : Tree 11 := .split 0 0x0 1 8 (175158244879040) box17503_11_gram493 box17503_11_gram494
private theorem box17503_11_gram492_checked : box17503_11_gram492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram491_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram492_run box17503_11_gram492_left_eq box17503_11_gram492_right_eq box17503_11_gram493_checked box17503_11_gram494_checked

private def box17503_11_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram491_right.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_11_gram507_run0 : Option (Grid 11) := box17503_11_gram507_run0Rows.map Grid.ofRows
private theorem box17503_11_gram507_run0_eq : (box17503_11_gram491_right.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_11_gram507_run0 := by decide +kernel

private theorem box17503_11_gram507_run : box17503_11_gram491_right.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_11_gram507_run0 :=
  box17503_11_gram507_run0_eq

private def box17503_11_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram507_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram507_left : Option (Grid 11) := box17503_11_gram507_leftRows.map Grid.ofRows
private theorem box17503_11_gram507_left_eq : splitChild? row17503Orientation.signs box17503_11_gram507_run0 0 0 1 8 (175158244879040) false = box17503_11_gram507_left := by decide +kernel

private def box17503_11_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram507_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram507_right : Option (Grid 11) := box17503_11_gram507_rightRows.map Grid.ofRows
private theorem box17503_11_gram507_right_eq : splitChild? row17503Orientation.signs box17503_11_gram507_run0 0 0 1 8 (175158244879040) true = box17503_11_gram507_right := by decide +kernel

private def box17503_11_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram507_left.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a19781748182a075a871a8a1875187a08771837083817387a175a1a081a25151a887a35183a083a3818031))).map Grid.toRows)
private def box17503_11_gram508_run0 : Option (Grid 11) := box17503_11_gram508_run0Rows.map Grid.ofRows
private theorem box17503_11_gram508_run0_eq : (box17503_11_gram507_left.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a19781748182a075a871a8a1875187a08771837083817387a175a1a081a25151a887a35183a083a3818031)) = box17503_11_gram508_run0 := by decide +kernel

private def box17503_11_gram508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram508_run0.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a19781748182a075a871a8a1875187a08771837083817387a175a1))).map Grid.toRows)
private def box17503_11_gram508_run8 : Option (Grid 11) := box17503_11_gram508_run8Rows.map Grid.ofRows
private theorem box17503_11_gram508_run8_eq : (box17503_11_gram508_run0.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a19781748182a075a871a8a1875187a08771837083817387a175a1)) = box17503_11_gram508_run8 := by decide +kernel

private def box17503_11_gram508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram508_run8.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a19781748182a075a871a8))).map Grid.toRows)
private def box17503_11_gram508_run16 : Option (Grid 11) := box17503_11_gram508_run16Rows.map Grid.ofRows
private theorem box17503_11_gram508_run16_eq : (box17503_11_gram508_run8.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a19781748182a075a871a8)) = box17503_11_gram508_run16 := by decide +kernel

private def box17503_11_gram508_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram508_run16.bind (run row17503Orientation.signs 5 0x92769785928572859574))).map Grid.toRows)
private def box17503_11_gram508_run24 : Option (Grid 11) := box17503_11_gram508_run24Rows.map Grid.ofRows
private theorem box17503_11_gram508_run24_eq : (box17503_11_gram508_run16.bind (run row17503Orientation.signs 5 0x92769785928572859574)) = box17503_11_gram508_run24 := by decide +kernel

private theorem box17503_11_gram508_run : box17503_11_gram507_left.bind (run row17503Orientation.signs 29 0x9276978592857285957475a174a154a19781748182a075a871a8a1875187a08771837083817387a175a1a081a25151a887a35183a083a3818031) = box17503_11_gram508_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9276978592857285957475a174a154a19781748182a075a871a8a1875187a08771837083817387a175a1a081a25151a887a35183a083a3818031 box17503_11_gram508_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9276978592857285957475a174a154a19781748182a075a871a8a1875187a08771837083817387a175a1 box17503_11_gram508_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9276978592857285957475a174a154a19781748182a075a871a8 box17503_11_gram508_run16_eq (box17503_11_gram508_run24_eq)))

def box17503_11_gram508 : Tree 11 := .close 29 0x9276978592857285957475a174a154a19781748182a075a871a8a1875187a08771837083817387a175a1a081a25151a887a35183a083a3818031
private theorem box17503_11_gram508_checked : box17503_11_gram508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram507_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram508_run (by decide +kernel)

private def box17503_11_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram507_right.bind (run row17503Orientation.signs 7 0x518353a8a083a381438184318031))).map Grid.toRows)
private def box17503_11_gram509_run0 : Option (Grid 11) := box17503_11_gram509_run0Rows.map Grid.ofRows
private theorem box17503_11_gram509_run0_eq : (box17503_11_gram507_right.bind (run row17503Orientation.signs 7 0x518353a8a083a381438184318031)) = box17503_11_gram509_run0 := by decide +kernel

private theorem box17503_11_gram509_run : box17503_11_gram507_right.bind (run row17503Orientation.signs 7 0x518353a8a083a381438184318031) = box17503_11_gram509_run0 :=
  box17503_11_gram509_run0_eq

private def box17503_11_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram509_run0 0 0 1 10 (62136645636465) false).map Grid.toRows)
private def box17503_11_gram509_left : Option (Grid 11) := box17503_11_gram509_leftRows.map Grid.ofRows
private theorem box17503_11_gram509_left_eq : splitChild? row17503Orientation.signs box17503_11_gram509_run0 0 0 1 10 (62136645636465) false = box17503_11_gram509_left := by decide +kernel

private def box17503_11_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram509_run0 0 0 1 10 (62136645636465) true).map Grid.toRows)
private def box17503_11_gram509_right : Option (Grid 11) := box17503_11_gram509_rightRows.map Grid.ofRows
private theorem box17503_11_gram509_right_eq : splitChild? row17503Orientation.signs box17503_11_gram509_run0 0 0 1 10 (62136645636465) true = box17503_11_gram509_right := by decide +kernel

private def box17503_11_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram509_left.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187927672859184a974a07375a184a174a19781a871a3717451a251703182a021a071a881a75187a0879183708387a175a154a1a25171a851a89384918487a384a1a381))).map Grid.toRows)
private def box17503_11_gram510_run0 : Option (Grid 11) := box17503_11_gram510_run0Rows.map Grid.ofRows
private theorem box17503_11_gram510_run0_eq : (box17503_11_gram509_left.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187927672859184a974a07375a184a174a19781a871a3717451a251703182a021a071a881a75187a0879183708387a175a154a1a25171a851a89384918487a384a1a381)) = box17503_11_gram510_run0 := by decide +kernel

private def box17503_11_gram510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram510_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187927672859184a974a07375a184a174a19781a871a3717451a251703182a021a071a881a75187a0879183708387a175a154a1))).map Grid.toRows)
private def box17503_11_gram510_run8 : Option (Grid 11) := box17503_11_gram510_run8Rows.map Grid.ofRows
private theorem box17503_11_gram510_run8_eq : (box17503_11_gram510_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187927672859184a974a07375a184a174a19781a871a3717451a251703182a021a071a881a75187a0879183708387a175a154a1)) = box17503_11_gram510_run8 := by decide +kernel

private def box17503_11_gram510_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram510_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187927672859184a974a07375a184a174a19781a871a3717451a251703182a021a071a8))).map Grid.toRows)
private def box17503_11_gram510_run16 : Option (Grid 11) := box17503_11_gram510_run16Rows.map Grid.ofRows
private theorem box17503_11_gram510_run16_eq : (box17503_11_gram510_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187927672859184a974a07375a184a174a19781a871a3717451a251703182a021a071a8)) = box17503_11_gram510_run16 := by decide +kernel

private def box17503_11_gram510_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram510_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187927672859184a974a07375a184a174a19781))).map Grid.toRows)
private def box17503_11_gram510_run24 : Option (Grid 11) := box17503_11_gram510_run24Rows.map Grid.ofRows
private theorem box17503_11_gram510_run24_eq : (box17503_11_gram510_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187927672859184a974a07375a184a174a19781)) = box17503_11_gram510_run24 := by decide +kernel

private def box17503_11_gram510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram510_run24.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a051879276))).map Grid.toRows)
private def box17503_11_gram510_run32 : Option (Grid 11) := box17503_11_gram510_run32Rows.map Grid.ofRows
private theorem box17503_11_gram510_run32_eq : (box17503_11_gram510_run24.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a051879276)) = box17503_11_gram510_run32 := by decide +kernel

private def box17503_11_gram510_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram510_run32.bind (run row17503Orientation.signs 1 0x9762))).map Grid.toRows)
private def box17503_11_gram510_run40 : Option (Grid 11) := box17503_11_gram510_run40Rows.map Grid.ofRows
private theorem box17503_11_gram510_run40_eq : (box17503_11_gram510_run32.bind (run row17503Orientation.signs 1 0x9762)) = box17503_11_gram510_run40 := by decide +kernel

private theorem box17503_11_gram510_run : box17503_11_gram509_left.bind (run row17503Orientation.signs 41 0x976297a192a1a2517251a92121a05187927672859184a974a07375a184a174a19781a871a3717451a251703182a021a071a881a75187a0879183708387a175a154a1a25171a851a89384918487a384a1a381) = box17503_11_gram510_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x976297a192a1a2517251a92121a05187927672859184a974a07375a184a174a19781a871a3717451a251703182a021a071a881a75187a0879183708387a175a154a1a25171a851a89384918487a384a1a381 box17503_11_gram510_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x976297a192a1a2517251a92121a05187927672859184a974a07375a184a174a19781a871a3717451a251703182a021a071a881a75187a0879183708387a175a154a1 box17503_11_gram510_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x976297a192a1a2517251a92121a05187927672859184a974a07375a184a174a19781a871a3717451a251703182a021a071a8 box17503_11_gram510_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x976297a192a1a2517251a92121a05187927672859184a974a07375a184a174a19781 box17503_11_gram510_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x976297a192a1a2517251a92121a051879276 box17503_11_gram510_run32_eq (box17503_11_gram510_run40_eq)))))

def box17503_11_gram510 : Tree 11 := .close 41 0x976297a192a1a2517251a92121a05187927672859184a974a07375a184a174a19781a871a3717451a251703182a021a071a881a75187a0879183708387a175a154a1a25171a851a89384918487a384a1a381
private theorem box17503_11_gram510_checked : box17503_11_gram510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram509_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram510_run (by decide +kernel)

private def box17503_11_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram509_right.bind (run row17503Orientation.signs 8 0x91839384438187a384a1a381a081a371))).map Grid.toRows)
private def box17503_11_gram511_run0 : Option (Grid 11) := box17503_11_gram511_run0Rows.map Grid.ofRows
private theorem box17503_11_gram511_run0_eq : (box17503_11_gram509_right.bind (run row17503Orientation.signs 8 0x91839384438187a384a1a381a081a371)) = box17503_11_gram511_run0 := by decide +kernel

private theorem box17503_11_gram511_run : box17503_11_gram509_right.bind (run row17503Orientation.signs 8 0x91839384438187a384a1a381a081a371) = box17503_11_gram511_run0 :=
  box17503_11_gram511_run0_eq

private def box17503_11_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram511_run0 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram511_left : Option (Grid 11) := box17503_11_gram511_leftRows.map Grid.ofRows
private theorem box17503_11_gram511_left_eq : splitChild? row17503Orientation.signs box17503_11_gram511_run0 0 0 8 10 (-62136645636466) false = box17503_11_gram511_left := by decide +kernel

private def box17503_11_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram511_run0 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram511_right : Option (Grid 11) := box17503_11_gram511_rightRows.map Grid.ofRows
private theorem box17503_11_gram511_right_eq : splitChild? row17503Orientation.signs box17503_11_gram511_run0 0 0 8 10 (-62136645636466) true = box17503_11_gram511_right := by decide +kernel

private def box17503_11_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram511_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a92121a09276a285728582a0a2859781a94182a0a285918382a0938475a174a174814381a25175a871a851a8a087918487a184a1))).map Grid.toRows)
private def box17503_11_gram512_run0 : Option (Grid 11) := box17503_11_gram512_run0Rows.map Grid.ofRows
private theorem box17503_11_gram512_run0_eq : (box17503_11_gram511_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a92121a09276a285728582a0a2859781a94182a0a285918382a0938475a174a174814381a25175a871a851a8a087918487a184a1)) = box17503_11_gram512_run0 := by decide +kernel

private def box17503_11_gram512_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram512_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a92121a09276a285728582a0a2859781a94182a0a285918382a0938475a174a174814381))).map Grid.toRows)
private def box17503_11_gram512_run8 : Option (Grid 11) := box17503_11_gram512_run8Rows.map Grid.ofRows
private theorem box17503_11_gram512_run8_eq : (box17503_11_gram512_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a92121a09276a285728582a0a2859781a94182a0a285918382a0938475a174a174814381)) = box17503_11_gram512_run8 := by decide +kernel

private def box17503_11_gram512_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram512_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a92121a09276a285728582a0a2859781a94182a0))).map Grid.toRows)
private def box17503_11_gram512_run16 : Option (Grid 11) := box17503_11_gram512_run16Rows.map Grid.ofRows
private theorem box17503_11_gram512_run16_eq : (box17503_11_gram512_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a92121a09276a285728582a0a2859781a94182a0)) = box17503_11_gram512_run16 := by decide +kernel

private def box17503_11_gram512_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram512_run16.bind (run row17503Orientation.signs 7 0xa21021a9927697a491a4a92121a0))).map Grid.toRows)
private def box17503_11_gram512_run24 : Option (Grid 11) := box17503_11_gram512_run24Rows.map Grid.ofRows
private theorem box17503_11_gram512_run24_eq : (box17503_11_gram512_run16.bind (run row17503Orientation.signs 7 0xa21021a9927697a491a4a92121a0)) = box17503_11_gram512_run24 := by decide +kernel

private theorem box17503_11_gram512_run : box17503_11_gram511_left.bind (run row17503Orientation.signs 31 0xa21021a9927697a491a4a92121a09276a285728582a0a2859781a94182a0a285918382a0938475a174a174814381a25175a871a851a8a087918487a184a1) = box17503_11_gram512_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa21021a9927697a491a4a92121a09276a285728582a0a2859781a94182a0a285918382a0938475a174a174814381a25175a871a851a8a087918487a184a1 box17503_11_gram512_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa21021a9927697a491a4a92121a09276a285728582a0a2859781a94182a0a285918382a0938475a174a174814381 box17503_11_gram512_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a9927697a491a4a92121a09276a285728582a0a2859781a94182a0 box17503_11_gram512_run16_eq (box17503_11_gram512_run24_eq)))

def box17503_11_gram512 : Tree 11 := .close 31 0xa21021a9927697a491a4a92121a09276a285728582a0a2859781a94182a0a285918382a0938475a174a174814381a25175a871a851a8a087918487a184a1
private theorem box17503_11_gram512_checked : box17503_11_gram512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram511_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram512_run (by decide +kernel)

private def box17503_11_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram511_right.bind (run row17503Orientation.signs 8 0x721021a97296927672859184a974976297a175a192a1a251725182a021a084a75187927672859184a9749183a08375a174a1978174819381a371a2517251215075a871a851a850a884a7a0879184708387a184a1a081))).map Grid.toRows)
private def box17503_11_gram513_run0 : Option (Grid 11) := box17503_11_gram513_run0Rows.map Grid.ofRows
private theorem box17503_11_gram513_run0_eq : (box17503_11_gram511_right.bind (run row17503Orientation.signs 8 0x721021a97296927672859184a974976297a175a192a1a251725182a021a084a75187927672859184a9749183a08375a174a1978174819381a371a2517251215075a871a851a850a884a7a0879184708387a184a1a081)) = box17503_11_gram513_run0 := by decide +kernel

private def box17503_11_gram513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram513_run0.bind (run row17503Orientation.signs 8 0x721021a97296927672859184a974976297a175a192a1a251725182a021a084a75187927672859184a9749183a08375a174a1978174819381a371a2517251215075a871a851a8))).map Grid.toRows)
private def box17503_11_gram513_run8 : Option (Grid 11) := box17503_11_gram513_run8Rows.map Grid.ofRows
private theorem box17503_11_gram513_run8_eq : (box17503_11_gram513_run0.bind (run row17503Orientation.signs 8 0x721021a97296927672859184a974976297a175a192a1a251725182a021a084a75187927672859184a9749183a08375a174a1978174819381a371a2517251215075a871a851a8)) = box17503_11_gram513_run8 := by decide +kernel

private def box17503_11_gram513_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram513_run8.bind (run row17503Orientation.signs 8 0x721021a97296927672859184a974976297a175a192a1a251725182a021a084a75187927672859184a9749183a08375a174a197817481))).map Grid.toRows)
private def box17503_11_gram513_run16 : Option (Grid 11) := box17503_11_gram513_run16Rows.map Grid.ofRows
private theorem box17503_11_gram513_run16_eq : (box17503_11_gram513_run8.bind (run row17503Orientation.signs 8 0x721021a97296927672859184a974976297a175a192a1a251725182a021a084a75187927672859184a9749183a08375a174a197817481)) = box17503_11_gram513_run16 := by decide +kernel

private def box17503_11_gram513_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram513_run16.bind (run row17503Orientation.signs 8 0x721021a97296927672859184a974976297a175a192a1a251725182a021a084a7518792767285))).map Grid.toRows)
private def box17503_11_gram513_run24 : Option (Grid 11) := box17503_11_gram513_run24Rows.map Grid.ofRows
private theorem box17503_11_gram513_run24_eq : (box17503_11_gram513_run16.bind (run row17503Orientation.signs 8 0x721021a97296927672859184a974976297a175a192a1a251725182a021a084a7518792767285)) = box17503_11_gram513_run24 := by decide +kernel

private def box17503_11_gram513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram513_run24.bind (run row17503Orientation.signs 8 0x721021a97296927672859184a974976297a175a192a1))).map Grid.toRows)
private def box17503_11_gram513_run32 : Option (Grid 11) := box17503_11_gram513_run32Rows.map Grid.ofRows
private theorem box17503_11_gram513_run32_eq : (box17503_11_gram513_run24.bind (run row17503Orientation.signs 8 0x721021a97296927672859184a974976297a175a192a1)) = box17503_11_gram513_run32 := by decide +kernel

private def box17503_11_gram513_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram513_run32.bind (run row17503Orientation.signs 3 0x721021a97296))).map Grid.toRows)
private def box17503_11_gram513_run40 : Option (Grid 11) := box17503_11_gram513_run40Rows.map Grid.ofRows
private theorem box17503_11_gram513_run40_eq : (box17503_11_gram513_run32.bind (run row17503Orientation.signs 3 0x721021a97296)) = box17503_11_gram513_run40 := by decide +kernel

private theorem box17503_11_gram513_run : box17503_11_gram511_right.bind (run row17503Orientation.signs 43 0x721021a97296927672859184a974976297a175a192a1a251725182a021a084a75187927672859184a9749183a08375a174a1978174819381a371a2517251215075a871a851a850a884a7a0879184708387a184a1a081) = box17503_11_gram513_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x721021a97296927672859184a974976297a175a192a1a251725182a021a084a75187927672859184a9749183a08375a174a1978174819381a371a2517251215075a871a851a850a884a7a0879184708387a184a1a081 box17503_11_gram513_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x721021a97296927672859184a974976297a175a192a1a251725182a021a084a75187927672859184a9749183a08375a174a1978174819381a371a2517251215075a871a851a8 box17503_11_gram513_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x721021a97296927672859184a974976297a175a192a1a251725182a021a084a75187927672859184a9749183a08375a174a197817481 box17503_11_gram513_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x721021a97296927672859184a974976297a175a192a1a251725182a021a084a7518792767285 box17503_11_gram513_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x721021a97296927672859184a974976297a175a192a1 box17503_11_gram513_run32_eq (box17503_11_gram513_run40_eq)))))

def box17503_11_gram513 : Tree 11 := .close 43 0x721021a97296927672859184a974976297a175a192a1a251725182a021a084a75187927672859184a9749183a08375a174a1978174819381a371a2517251215075a871a851a850a884a7a0879184708387a184a1a081
private theorem box17503_11_gram513_checked : box17503_11_gram513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram511_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram513_run (by decide +kernel)

def box17503_11_gram511 : Tree 11 := .split 8 0x91839384438187a384a1a381a081a371 8 10 (-62136645636466) box17503_11_gram512 box17503_11_gram513
private theorem box17503_11_gram511_checked : box17503_11_gram511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram509_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram511_run box17503_11_gram511_left_eq box17503_11_gram511_right_eq box17503_11_gram512_checked box17503_11_gram513_checked

def box17503_11_gram509 : Tree 11 := .split 7 0x518353a8a083a381438184318031 1 10 (62136645636465) box17503_11_gram510 box17503_11_gram511
private theorem box17503_11_gram509_checked : box17503_11_gram509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram507_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram509_run box17503_11_gram509_left_eq box17503_11_gram509_right_eq box17503_11_gram510_checked box17503_11_gram511_checked

def box17503_11_gram507 : Tree 11 := .split 2 0x53a8a381 1 8 (175158244879040) box17503_11_gram508 box17503_11_gram509
private theorem box17503_11_gram507_checked : box17503_11_gram507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram491_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram507_run box17503_11_gram507_left_eq box17503_11_gram507_right_eq box17503_11_gram508_checked box17503_11_gram509_checked

def box17503_11_gram491 : Tree 11 := .split 0 0x0 8 10 (-74612961007905) box17503_11_gram492 box17503_11_gram507
theorem box17503_11_gram491_checked : box17503_11_gram491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram490_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram491_run box17503_11_gram491_left_eq box17503_11_gram491_right_eq box17503_11_gram492_checked box17503_11_gram507_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
