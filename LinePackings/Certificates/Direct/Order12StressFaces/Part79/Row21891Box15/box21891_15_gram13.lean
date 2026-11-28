module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box15.Bounds

/-! # Gram checks for row 21891 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram12_left.bind (run row21891Orientation.signs 3 0xa240a051a142))).map Grid.toRows)
private def box21891_15_gram13_run0 : Option (Grid 12) := box21891_15_gram13_run0Rows.map Grid.ofRows
private theorem box21891_15_gram13_run0_eq : (box21891_15_gram12_left.bind (run row21891Orientation.signs 3 0xa240a051a142)) = box21891_15_gram13_run0 := by decide +kernel

private theorem box21891_15_gram13_run : box21891_15_gram12_left.bind (run row21891Orientation.signs 3 0xa240a051a142) = box21891_15_gram13_run0 :=
  box21891_15_gram13_run0_eq

private def box21891_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram13_run0 0 0 1 2 (73438564056865) false).map Grid.toRows)
private def box21891_15_gram13_left : Option (Grid 12) := box21891_15_gram13_leftRows.map Grid.ofRows
private theorem box21891_15_gram13_left_eq : splitChild? row21891Orientation.signs box21891_15_gram13_run0 0 0 1 2 (73438564056865) false = box21891_15_gram13_left := by decide +kernel

private def box21891_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram13_run0 0 0 1 2 (73438564056865) true).map Grid.toRows)
private def box21891_15_gram13_right : Option (Grid 12) := box21891_15_gram13_rightRows.map Grid.ofRows
private theorem box21891_15_gram13_right_eq : splitChild? row21891Orientation.signs box21891_15_gram13_run0 0 0 1 2 (73438564056865) true = box21891_15_gram13_right := by decide +kernel

private def box21891_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram13_left.bind (run row21891Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21891_15_gram14_run0 : Option (Grid 12) := box21891_15_gram14_run0Rows.map Grid.ofRows
private theorem box21891_15_gram14_run0_eq : (box21891_15_gram13_left.bind (run row21891Orientation.signs 2 0x10323251)) = box21891_15_gram14_run0 := by decide +kernel

private theorem box21891_15_gram14_run : box21891_15_gram13_left.bind (run row21891Orientation.signs 2 0x10323251) = box21891_15_gram14_run0 :=
  box21891_15_gram14_run0_eq

def box21891_15_gram14 : Tree 12 := .close 2 0x10323251
private theorem box21891_15_gram14_checked : box21891_15_gram14.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box21891_15_gram14_run (by decide +kernel)

private def box21891_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram13_right.bind (run row21891Orientation.signs 5 0xa1425431732143213210))).map Grid.toRows)
private def box21891_15_gram15_run0 : Option (Grid 12) := box21891_15_gram15_run0Rows.map Grid.ofRows
private theorem box21891_15_gram15_run0_eq : (box21891_15_gram13_right.bind (run row21891Orientation.signs 5 0xa1425431732143213210)) = box21891_15_gram15_run0 := by decide +kernel

private theorem box21891_15_gram15_run : box21891_15_gram13_right.bind (run row21891Orientation.signs 5 0xa1425431732143213210) = box21891_15_gram15_run0 :=
  box21891_15_gram15_run0_eq

private def box21891_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram15_run0 0 0 2 4 (-96306991688262) false).map Grid.toRows)
private def box21891_15_gram15_left : Option (Grid 12) := box21891_15_gram15_leftRows.map Grid.ofRows
private theorem box21891_15_gram15_left_eq : splitChild? row21891Orientation.signs box21891_15_gram15_run0 0 0 2 4 (-96306991688262) false = box21891_15_gram15_left := by decide +kernel

private def box21891_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram15_run0 0 0 2 4 (-96306991688262) true).map Grid.toRows)
private def box21891_15_gram15_right : Option (Grid 12) := box21891_15_gram15_rightRows.map Grid.ofRows
private theorem box21891_15_gram15_right_eq : splitChild? row21891Orientation.signs box21891_15_gram15_run0 0 0 2 4 (-96306991688262) true = box21891_15_gram15_right := by decide +kernel

private def box21891_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram15_left.bind (run row21891Orientation.signs 22 0xb6a9a960a674a732a321a253a051a3219460a253617260727642a342a1427142a04270424031a3214321a240))).map Grid.toRows)
private def box21891_15_gram16_run0 : Option (Grid 12) := box21891_15_gram16_run0Rows.map Grid.ofRows
private theorem box21891_15_gram16_run0_eq : (box21891_15_gram15_left.bind (run row21891Orientation.signs 22 0xb6a9a960a674a732a321a253a051a3219460a253617260727642a342a1427142a04270424031a3214321a240)) = box21891_15_gram16_run0 := by decide +kernel

private theorem box21891_15_gram16_run : box21891_15_gram15_left.bind (run row21891Orientation.signs 22 0xb6a9a960a674a732a321a253a051a3219460a253617260727642a342a1427142a04270424031a3214321a240) = box21891_15_gram16_run0 :=
  box21891_15_gram16_run0_eq

private def box21891_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram16_run0 0 0 1 2 (81032679906177) false).map Grid.toRows)
private def box21891_15_gram16_left : Option (Grid 12) := box21891_15_gram16_leftRows.map Grid.ofRows
private theorem box21891_15_gram16_left_eq : splitChild? row21891Orientation.signs box21891_15_gram16_run0 0 0 1 2 (81032679906177) false = box21891_15_gram16_left := by decide +kernel

private def box21891_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram16_run0 0 0 1 2 (81032679906177) true).map Grid.toRows)
private def box21891_15_gram16_right : Option (Grid 12) := box21891_15_gram16_rightRows.map Grid.ofRows
private theorem box21891_15_gram16_right_eq : splitChild? row21891Orientation.signs box21891_15_gram16_run0 0 0 1 2 (81032679906177) true = box21891_15_gram16_right := by decide +kernel

private def box21891_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram16_left.bind (run row21891Orientation.signs 32 0x21a8a8b68675a67485a3a753a253a382b690a8b6b0a6b086b690b0a6b086b083a253b3a2867286718271a821b690b2a6b0a6b690b0a6b086a6748672a7328532813280328271b6a981328271a321a960a6747164a754a253904365726072654273426142704275325421a32173215321432140213210))).map Grid.toRows)
private def box21891_15_gram17_run0 : Option (Grid 12) := box21891_15_gram17_run0Rows.map Grid.ofRows
private theorem box21891_15_gram17_run0_eq : (box21891_15_gram16_left.bind (run row21891Orientation.signs 32 0x21a8a8b68675a67485a3a753a253a382b690a8b6b0a6b086b690b0a6b086b083a253b3a2867286718271a821b690b2a6b0a6b690b0a6b086a6748672a7328532813280328271b6a981328271a321a960a6747164a754a253904365726072654273426142704275325421a32173215321432140213210)) = box21891_15_gram17_run0 := by decide +kernel

private def box21891_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram17_run0.bind (run row21891Orientation.signs 27 0x21a8a8b68675a67485a3a753a253a382b690a8b6b0a6b086b690b0a6b086b083a253b3a2867286718271a821b690b2a6b0a6b690b0a6))).map Grid.toRows)
private def box21891_15_gram17_run32 : Option (Grid 12) := box21891_15_gram17_run32Rows.map Grid.ofRows
private theorem box21891_15_gram17_run32_eq : (box21891_15_gram17_run0.bind (run row21891Orientation.signs 27 0x21a8a8b68675a67485a3a753a253a382b690a8b6b0a6b086b690b0a6b086b083a253b3a2867286718271a821b690b2a6b0a6b690b0a6)) = box21891_15_gram17_run32 := by decide +kernel

private theorem box21891_15_gram17_run : box21891_15_gram16_left.bind (run row21891Orientation.signs 59 0x21a8a8b68675a67485a3a753a253a382b690a8b6b0a6b086b690b0a6b086b083a253b3a2867286718271a821b690b2a6b0a6b690b0a6b086a6748672a7328532813280328271b6a981328271a321a960a6747164a754a253904365726072654273426142704275325421a32173215321432140213210) = box21891_15_gram17_run32 :=
  run_from_eq row21891Orientation.signs 32 27 0x21a8a8b68675a67485a3a753a253a382b690a8b6b0a6b086b690b0a6b086b083a253b3a2867286718271a821b690b2a6b0a6b690b0a6b086a6748672a7328532813280328271b6a981328271a321a960a6747164a754a253904365726072654273426142704275325421a32173215321432140213210 box21891_15_gram17_run0_eq (box21891_15_gram17_run32_eq)

def box21891_15_gram17 : Tree 12 := .close 59 0x21a8a8b68675a67485a3a753a253a382b690a8b6b0a6b086b690b0a6b086b083a253b3a2867286718271a821b690b2a6b0a6b690b0a6b086a6748672a7328532813280328271b6a981328271a321a960a6747164a754a253904365726072654273426142704275325421a32173215321432140213210
private theorem box21891_15_gram17_checked : box21891_15_gram17.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box21891_15_gram17_run (by decide +kernel)

private def box21891_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram16_right.bind (run row21891Orientation.signs 32 0x867286b082b0b69082baa8b6b2a6b0a680a6b086b2839083a253b3a2a3828672b2818271b321b690a860986098ba86baa8b6b2a6b1a6b0a6b186b086b1a2867281328271a821b690b2a6b0a6b186b086a6748672a73281328271b690a960b0a6a674b083a253b3a2a73281328271a051a321b2a6a674a754a2536072a342a14261427042a7327532813280328271a341823140315421a32173215321432150213210))).map Grid.toRows)
private def box21891_15_gram18_run0 : Option (Grid 12) := box21891_15_gram18_run0Rows.map Grid.ofRows
private theorem box21891_15_gram18_run0_eq : (box21891_15_gram16_right.bind (run row21891Orientation.signs 32 0x867286b082b0b69082baa8b6b2a6b0a680a6b086b2839083a253b3a2a3828672b2818271b321b690a860986098ba86baa8b6b2a6b1a6b0a6b186b086b1a2867281328271a821b690b2a6b0a6b186b086a6748672a73281328271b690a960b0a6a674b083a253b3a2a73281328271a051a321b2a6a674a754a2536072a342a14261427042a7327532813280328271a341823140315421a32173215321432150213210)) = box21891_15_gram18_run0 := by decide +kernel

private def box21891_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram18_run0.bind (run row21891Orientation.signs 32 0x867286b082b0b69082baa8b6b2a6b0a680a6b086b2839083a253b3a2a3828672b2818271b321b690a860986098ba86baa8b6b2a6b1a6b0a6b186b086b1a2867281328271a821b690b2a6b0a6b186b086a6748672a73281328271b690a960b0a6a674))).map Grid.toRows)
private def box21891_15_gram18_run32 : Option (Grid 12) := box21891_15_gram18_run32Rows.map Grid.ofRows
private theorem box21891_15_gram18_run32_eq : (box21891_15_gram18_run0.bind (run row21891Orientation.signs 32 0x867286b082b0b69082baa8b6b2a6b0a680a6b086b2839083a253b3a2a3828672b2818271b321b690a860986098ba86baa8b6b2a6b1a6b0a6b186b086b1a2867281328271a821b690b2a6b0a6b186b086a6748672a73281328271b690a960b0a6a674)) = box21891_15_gram18_run32 := by decide +kernel

private def box21891_15_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram18_run32.bind (run row21891Orientation.signs 17 0x867286b082b0b69082baa8b6b2a6b0a680a6b086b2839083a253b3a2a3828672b281))).map Grid.toRows)
private def box21891_15_gram18_run64 : Option (Grid 12) := box21891_15_gram18_run64Rows.map Grid.ofRows
private theorem box21891_15_gram18_run64_eq : (box21891_15_gram18_run32.bind (run row21891Orientation.signs 17 0x867286b082b0b69082baa8b6b2a6b0a680a6b086b2839083a253b3a2a3828672b281)) = box21891_15_gram18_run64 := by decide +kernel

private theorem box21891_15_gram18_run : box21891_15_gram16_right.bind (run row21891Orientation.signs 81 0x867286b082b0b69082baa8b6b2a6b0a680a6b086b2839083a253b3a2a3828672b2818271b321b690a860986098ba86baa8b6b2a6b1a6b0a6b186b086b1a2867281328271a821b690b2a6b0a6b186b086a6748672a73281328271b690a960b0a6a674b083a253b3a2a73281328271a051a321b2a6a674a754a2536072a342a14261427042a7327532813280328271a341823140315421a32173215321432150213210) = box21891_15_gram18_run64 :=
  run_from_eq row21891Orientation.signs 32 49 0x867286b082b0b69082baa8b6b2a6b0a680a6b086b2839083a253b3a2a3828672b2818271b321b690a860986098ba86baa8b6b2a6b1a6b0a6b186b086b1a2867281328271a821b690b2a6b0a6b186b086a6748672a73281328271b690a960b0a6a674b083a253b3a2a73281328271a051a321b2a6a674a754a2536072a342a14261427042a7327532813280328271a341823140315421a32173215321432150213210 box21891_15_gram18_run0_eq (run_from_eq row21891Orientation.signs 32 17 0x867286b082b0b69082baa8b6b2a6b0a680a6b086b2839083a253b3a2a3828672b2818271b321b690a860986098ba86baa8b6b2a6b1a6b0a6b186b086b1a2867281328271a821b690b2a6b0a6b186b086a6748672a73281328271b690a960b0a6a674 box21891_15_gram18_run32_eq (box21891_15_gram18_run64_eq))

def box21891_15_gram18 : Tree 12 := .close 81 0x867286b082b0b69082baa8b6b2a6b0a680a6b086b2839083a253b3a2a3828672b2818271b321b690a860986098ba86baa8b6b2a6b1a6b0a6b186b086b1a2867281328271a821b690b2a6b0a6b186b086a6748672a73281328271b690a960b0a6a674b083a253b3a2a73281328271a051a321b2a6a674a754a2536072a342a14261427042a7327532813280328271a341823140315421a32173215321432150213210
private theorem box21891_15_gram18_checked : box21891_15_gram18.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box21891_15_gram18_run (by decide +kernel)

def box21891_15_gram16 : Tree 12 := .split 22 0xb6a9a960a674a732a321a253a051a3219460a253617260727642a342a1427142a04270424031a3214321a240 1 2 (81032679906177) box21891_15_gram17 box21891_15_gram18
private theorem box21891_15_gram16_checked : box21891_15_gram16.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box21891_15_gram16_run box21891_15_gram16_left_eq box21891_15_gram16_right_eq box21891_15_gram17_checked box21891_15_gram18_checked

private def box21891_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram15_right.bind (run row21891Orientation.signs 7 0x9460617260727642a04270424021))).map Grid.toRows)
private def box21891_15_gram19_run0 : Option (Grid 12) := box21891_15_gram19_run0Rows.map Grid.ofRows
private theorem box21891_15_gram19_run0_eq : (box21891_15_gram15_right.bind (run row21891Orientation.signs 7 0x9460617260727642a04270424021)) = box21891_15_gram19_run0 := by decide +kernel

private theorem box21891_15_gram19_run : box21891_15_gram15_right.bind (run row21891Orientation.signs 7 0x9460617260727642a04270424021) = box21891_15_gram19_run0 :=
  box21891_15_gram19_run0_eq

private def box21891_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram19_run0 0 0 1 2 (81032679906177) false).map Grid.toRows)
private def box21891_15_gram19_left : Option (Grid 12) := box21891_15_gram19_leftRows.map Grid.ofRows
private theorem box21891_15_gram19_left_eq : splitChild? row21891Orientation.signs box21891_15_gram19_run0 0 0 1 2 (81032679906177) false = box21891_15_gram19_left := by decide +kernel

private def box21891_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram19_run0 0 0 1 2 (81032679906177) true).map Grid.toRows)
private def box21891_15_gram19_right : Option (Grid 12) := box21891_15_gram19_rightRows.map Grid.ofRows
private theorem box21891_15_gram19_right_eq : splitChild? row21891Orientation.signs box21891_15_gram19_run0 0 0 1 2 (81032679906177) true = box21891_15_gram19_right := by decide +kernel

private def box21891_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram19_left.bind (run row21891Orientation.signs 32 0xb083b3a2b283b3a2813280328271b283b3a28132b283b3a28271a321b6a9b283a253a73281328271a321a940b5a6b2a69460a640a240a354a154a0549043657260727142704275325421a321732153214321502140213210))).map Grid.toRows)
private def box21891_15_gram20_run0 : Option (Grid 12) := box21891_15_gram20_run0Rows.map Grid.ofRows
private theorem box21891_15_gram20_run0_eq : (box21891_15_gram19_left.bind (run row21891Orientation.signs 32 0xb083b3a2b283b3a2813280328271b283b3a28132b283b3a28271a321b6a9b283a253a73281328271a321a940b5a6b2a69460a640a240a354a154a0549043657260727142704275325421a321732153214321502140213210)) = box21891_15_gram20_run0 := by decide +kernel

private def box21891_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram20_run0.bind (run row21891Orientation.signs 12 0xb083b3a2b283b3a2813280328271b283b3a28132b283b3a2))).map Grid.toRows)
private def box21891_15_gram20_run32 : Option (Grid 12) := box21891_15_gram20_run32Rows.map Grid.ofRows
private theorem box21891_15_gram20_run32_eq : (box21891_15_gram20_run0.bind (run row21891Orientation.signs 12 0xb083b3a2b283b3a2813280328271b283b3a28132b283b3a2)) = box21891_15_gram20_run32 := by decide +kernel

private theorem box21891_15_gram20_run : box21891_15_gram19_left.bind (run row21891Orientation.signs 44 0xb083b3a2b283b3a2813280328271b283b3a28132b283b3a28271a321b6a9b283a253a73281328271a321a940b5a6b2a69460a640a240a354a154a0549043657260727142704275325421a321732153214321502140213210) = box21891_15_gram20_run32 :=
  run_from_eq row21891Orientation.signs 32 12 0xb083b3a2b283b3a2813280328271b283b3a28132b283b3a28271a321b6a9b283a253a73281328271a321a940b5a6b2a69460a640a240a354a154a0549043657260727142704275325421a321732153214321502140213210 box21891_15_gram20_run0_eq (box21891_15_gram20_run32_eq)

private def box21891_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram20_run32 0 0 2 4 (-91561947421501) false).map Grid.toRows)
private def box21891_15_gram20_left : Option (Grid 12) := box21891_15_gram20_leftRows.map Grid.ofRows
private theorem box21891_15_gram20_left_eq : splitChild? row21891Orientation.signs box21891_15_gram20_run32 0 0 2 4 (-91561947421501) false = box21891_15_gram20_left := by decide +kernel

private def box21891_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram20_run32 0 0 2 4 (-91561947421501) true).map Grid.toRows)
private def box21891_15_gram20_right : Option (Grid 12) := box21891_15_gram20_rightRows.map Grid.ofRows
private theorem box21891_15_gram20_right_eq : splitChild? row21891Orientation.signs box21891_15_gram20_run32 0 0 2 4 (-91561947421501) true = box21891_15_gram20_right := by decide +kernel

private def box21891_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram20_left.bind (run row21891Orientation.signs 32 0x85b4b5a4b584849385328432b4a0b49098baa8b9a0b9a9b6b0a6b086a674a832a732987186718271b690a96097609460b0a6a67497647164a754a354a054b08391439043b3a286726072a7427642a3426142a0427042542143214021a240))).map Grid.toRows)
private def box21891_15_gram21_run0 : Option (Grid 12) := box21891_15_gram21_run0Rows.map Grid.ofRows
private theorem box21891_15_gram21_run0_eq : (box21891_15_gram20_left.bind (run row21891Orientation.signs 32 0x85b4b5a4b584849385328432b4a0b49098baa8b9a0b9a9b6b0a6b086a674a832a732987186718271b690a96097609460b0a6a67497647164a754a354a054b08391439043b3a286726072a7427642a3426142a0427042542143214021a240)) = box21891_15_gram21_run0 := by decide +kernel

private def box21891_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram21_run0.bind (run row21891Orientation.signs 15 0x85b4b5a4b584849385328432b4a0b49098baa8b9a0b9a9b6b0a6b086a674))).map Grid.toRows)
private def box21891_15_gram21_run32 : Option (Grid 12) := box21891_15_gram21_run32Rows.map Grid.ofRows
private theorem box21891_15_gram21_run32_eq : (box21891_15_gram21_run0.bind (run row21891Orientation.signs 15 0x85b4b5a4b584849385328432b4a0b49098baa8b9a0b9a9b6b0a6b086a674)) = box21891_15_gram21_run32 := by decide +kernel

private theorem box21891_15_gram21_run : box21891_15_gram20_left.bind (run row21891Orientation.signs 47 0x85b4b5a4b584849385328432b4a0b49098baa8b9a0b9a9b6b0a6b086a674a832a732987186718271b690a96097609460b0a6a67497647164a754a354a054b08391439043b3a286726072a7427642a3426142a0427042542143214021a240) = box21891_15_gram21_run32 :=
  run_from_eq row21891Orientation.signs 32 15 0x85b4b5a4b584849385328432b4a0b49098baa8b9a0b9a9b6b0a6b086a674a832a732987186718271b690a96097609460b0a6a67497647164a754a354a054b08391439043b3a286726072a7427642a3426142a0427042542143214021a240 box21891_15_gram21_run0_eq (box21891_15_gram21_run32_eq)

def box21891_15_gram21 : Tree 12 := .close 47 0x85b4b5a4b584849385328432b4a0b49098baa8b9a0b9a9b6b0a6b086a674a832a732987186718271b690a96097609460b0a6a67497647164a754a354a054b08391439043b3a286726072a7427642a3426142a0427042542143214021a240
private theorem box21891_15_gram21_checked : box21891_15_gram21.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box21891_15_gram21_run (by decide +kernel)

private def box21891_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram20_right.bind (run row21891Orientation.signs 32 0xb185817585b4b5a4b1a4b58484938532843298718271b4a0b490946098baa8b9a0b9a9b6b0a6b186b08691439043a832753298718671b69097609460a940a640a240b0a6b1a5b065a6749764a754a05491439043867265726072a74276426542734271426142a0427042542143214021))).map Grid.toRows)
private def box21891_15_gram22_run0 : Option (Grid 12) := box21891_15_gram22_run0Rows.map Grid.ofRows
private theorem box21891_15_gram22_run0_eq : (box21891_15_gram20_right.bind (run row21891Orientation.signs 32 0xb185817585b4b5a4b1a4b58484938532843298718271b4a0b490946098baa8b9a0b9a9b6b0a6b186b08691439043a832753298718671b69097609460a940a640a240b0a6b1a5b065a6749764a754a05491439043867265726072a74276426542734271426142a0427042542143214021)) = box21891_15_gram22_run0 := by decide +kernel

private def box21891_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram22_run0.bind (run row21891Orientation.signs 24 0xb185817585b4b5a4b1a4b58484938532843298718271b4a0b490946098baa8b9a0b9a9b6b0a6b186b08691439043a832))).map Grid.toRows)
private def box21891_15_gram22_run32 : Option (Grid 12) := box21891_15_gram22_run32Rows.map Grid.ofRows
private theorem box21891_15_gram22_run32_eq : (box21891_15_gram22_run0.bind (run row21891Orientation.signs 24 0xb185817585b4b5a4b1a4b58484938532843298718271b4a0b490946098baa8b9a0b9a9b6b0a6b186b08691439043a832)) = box21891_15_gram22_run32 := by decide +kernel

private theorem box21891_15_gram22_run : box21891_15_gram20_right.bind (run row21891Orientation.signs 56 0xb185817585b4b5a4b1a4b58484938532843298718271b4a0b490946098baa8b9a0b9a9b6b0a6b186b08691439043a832753298718671b69097609460a940a640a240b0a6b1a5b065a6749764a754a05491439043867265726072a74276426542734271426142a0427042542143214021) = box21891_15_gram22_run32 :=
  run_from_eq row21891Orientation.signs 32 24 0xb185817585b4b5a4b1a4b58484938532843298718271b4a0b490946098baa8b9a0b9a9b6b0a6b186b08691439043a832753298718671b69097609460a940a640a240b0a6b1a5b065a6749764a754a05491439043867265726072a74276426542734271426142a0427042542143214021 box21891_15_gram22_run0_eq (box21891_15_gram22_run32_eq)

def box21891_15_gram22 : Tree 12 := .close 56 0xb185817585b4b5a4b1a4b58484938532843298718271b4a0b490946098baa8b9a0b9a9b6b0a6b186b08691439043a832753298718671b69097609460a940a640a240b0a6b1a5b065a6749764a754a05491439043867265726072a74276426542734271426142a0427042542143214021
private theorem box21891_15_gram22_checked : box21891_15_gram22.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box21891_15_gram22_run (by decide +kernel)

def box21891_15_gram20 : Tree 12 := .split 44 0xb083b3a2b283b3a2813280328271b283b3a28132b283b3a28271a321b6a9b283a253a73281328271a321a940b5a6b2a69460a640a240a354a154a0549043657260727142704275325421a321732153214321502140213210 2 4 (-91561947421501) box21891_15_gram21 box21891_15_gram22
private theorem box21891_15_gram20_checked : box21891_15_gram20.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box21891_15_gram20_run box21891_15_gram20_left_eq box21891_15_gram20_right_eq box21891_15_gram21_checked box21891_15_gram22_checked

private def box21891_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram19_right.bind (run row21891Orientation.signs 32 0xb283b3a281328271b283b3a281328271b283b3a2b6a9b2a6a674a73281328271a940b283a25381328271a9609460a754a354a054a75390436072a3427042753281328271a34182314031542173215321432150213210))).map Grid.toRows)
private def box21891_15_gram23_run0 : Option (Grid 12) := box21891_15_gram23_run0Rows.map Grid.ofRows
private theorem box21891_15_gram23_run0_eq : (box21891_15_gram19_right.bind (run row21891Orientation.signs 32 0xb283b3a281328271b283b3a281328271b283b3a2b6a9b2a6a674a73281328271a940b283a25381328271a9609460a754a354a054a75390436072a3427042753281328271a34182314031542173215321432150213210)) = box21891_15_gram23_run0 := by decide +kernel

private def box21891_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram23_run0.bind (run row21891Orientation.signs 11 0xb283b3a281328271b283b3a281328271b283b3a2b6a9))).map Grid.toRows)
private def box21891_15_gram23_run32 : Option (Grid 12) := box21891_15_gram23_run32Rows.map Grid.ofRows
private theorem box21891_15_gram23_run32_eq : (box21891_15_gram23_run0.bind (run row21891Orientation.signs 11 0xb283b3a281328271b283b3a281328271b283b3a2b6a9)) = box21891_15_gram23_run32 := by decide +kernel

private theorem box21891_15_gram23_run : box21891_15_gram19_right.bind (run row21891Orientation.signs 43 0xb283b3a281328271b283b3a281328271b283b3a2b6a9b2a6a674a73281328271a940b283a25381328271a9609460a754a354a054a75390436072a3427042753281328271a34182314031542173215321432150213210) = box21891_15_gram23_run32 :=
  run_from_eq row21891Orientation.signs 32 11 0xb283b3a281328271b283b3a281328271b283b3a2b6a9b2a6a674a73281328271a940b283a25381328271a9609460a754a354a054a75390436072a3427042753281328271a34182314031542173215321432150213210 box21891_15_gram23_run0_eq (box21891_15_gram23_run32_eq)

private def box21891_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram23_run32 0 0 2 4 (-91561947421501) false).map Grid.toRows)
private def box21891_15_gram23_left : Option (Grid 12) := box21891_15_gram23_leftRows.map Grid.ofRows
private theorem box21891_15_gram23_left_eq : splitChild? row21891Orientation.signs box21891_15_gram23_run32 0 0 2 4 (-91561947421501) false = box21891_15_gram23_left := by decide +kernel

private def box21891_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram23_run32 0 0 2 4 (-91561947421501) true).map Grid.toRows)
private def box21891_15_gram23_right : Option (Grid 12) := box21891_15_gram23_rightRows.map Grid.ofRows
private theorem box21891_15_gram23_right_eq : splitChild? row21891Orientation.signs box21891_15_gram23_run32 0 0 2 4 (-91561947421501) true = box21891_15_gram23_right := by decide +kernel

private def box21891_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram23_left.bind (run row21891Orientation.signs 31 0x21a8a8b6b690b0a6b086a674a253a73286718271b690b0a6a674a754a354a154a054b0839043b3a2867260727642a3427142614270428032403154214321))).map Grid.toRows)
private def box21891_15_gram24_run0 : Option (Grid 12) := box21891_15_gram24_run0Rows.map Grid.ofRows
private theorem box21891_15_gram24_run0_eq : (box21891_15_gram23_left.bind (run row21891Orientation.signs 31 0x21a8a8b6b690b0a6b086a674a253a73286718271b690b0a6a674a754a354a154a054b0839043b3a2867260727642a3427142614270428032403154214321)) = box21891_15_gram24_run0 := by decide +kernel

private theorem box21891_15_gram24_run : box21891_15_gram23_left.bind (run row21891Orientation.signs 31 0x21a8a8b6b690b0a6b086a674a253a73286718271b690b0a6a674a754a354a154a054b0839043b3a2867260727642a3427142614270428032403154214321) = box21891_15_gram24_run0 :=
  box21891_15_gram24_run0_eq

def box21891_15_gram24 : Tree 12 := .close 31 0x21a8a8b6b690b0a6b086a674a253a73286718271b690b0a6a674a754a354a154a054b0839043b3a2867260727642a3427142614270428032403154214321
private theorem box21891_15_gram24_checked : box21891_15_gram24.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box21891_15_gram24_run (by decide +kernel)

private def box21891_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram23_right.bind (run row21891Orientation.signs 32 0x4286827686b5b68585b4b5a48493b583b3a28532843286718271b4a0b690b490946098baa8b9a9b6b2a6b0a6b086a674b283a2539043b3a26572a732753281329871867185718271a821b690a96097609460b0a6b086a6749764a754a354a154a054b0839163a2539043b3a286726372607276426542a34273427142614270428032542143214021))).map Grid.toRows)
private def box21891_15_gram25_run0 : Option (Grid 12) := box21891_15_gram25_run0Rows.map Grid.ofRows
private theorem box21891_15_gram25_run0_eq : (box21891_15_gram23_right.bind (run row21891Orientation.signs 32 0x4286827686b5b68585b4b5a48493b583b3a28532843286718271b4a0b690b490946098baa8b9a9b6b2a6b0a6b086a674b283a2539043b3a26572a732753281329871867185718271a821b690a96097609460b0a6b086a6749764a754a354a154a054b0839163a2539043b3a286726372607276426542a34273427142614270428032542143214021)) = box21891_15_gram25_run0 := by decide +kernel

private def box21891_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram25_run0.bind (run row21891Orientation.signs 32 0x4286827686b5b68585b4b5a48493b583b3a28532843286718271b4a0b690b490946098baa8b9a9b6b2a6b0a6b086a674b283a2539043b3a26572a732753281329871867185718271))).map Grid.toRows)
private def box21891_15_gram25_run32 : Option (Grid 12) := box21891_15_gram25_run32Rows.map Grid.ofRows
private theorem box21891_15_gram25_run32_eq : (box21891_15_gram25_run0.bind (run row21891Orientation.signs 32 0x4286827686b5b68585b4b5a48493b583b3a28532843286718271b4a0b690b490946098baa8b9a9b6b2a6b0a6b086a674b283a2539043b3a26572a732753281329871867185718271)) = box21891_15_gram25_run32 := by decide +kernel

private def box21891_15_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram25_run32.bind (run row21891Orientation.signs 4 0x4286827686b5b685))).map Grid.toRows)
private def box21891_15_gram25_run64 : Option (Grid 12) := box21891_15_gram25_run64Rows.map Grid.ofRows
private theorem box21891_15_gram25_run64_eq : (box21891_15_gram25_run32.bind (run row21891Orientation.signs 4 0x4286827686b5b685)) = box21891_15_gram25_run64 := by decide +kernel

private theorem box21891_15_gram25_run : box21891_15_gram23_right.bind (run row21891Orientation.signs 68 0x4286827686b5b68585b4b5a48493b583b3a28532843286718271b4a0b690b490946098baa8b9a9b6b2a6b0a6b086a674b283a2539043b3a26572a732753281329871867185718271a821b690a96097609460b0a6b086a6749764a754a354a154a054b0839163a2539043b3a286726372607276426542a34273427142614270428032542143214021) = box21891_15_gram25_run64 :=
  run_from_eq row21891Orientation.signs 32 36 0x4286827686b5b68585b4b5a48493b583b3a28532843286718271b4a0b690b490946098baa8b9a9b6b2a6b0a6b086a674b283a2539043b3a26572a732753281329871867185718271a821b690a96097609460b0a6b086a6749764a754a354a154a054b0839163a2539043b3a286726372607276426542a34273427142614270428032542143214021 box21891_15_gram25_run0_eq (run_from_eq row21891Orientation.signs 32 4 0x4286827686b5b68585b4b5a48493b583b3a28532843286718271b4a0b690b490946098baa8b9a9b6b2a6b0a6b086a674b283a2539043b3a26572a732753281329871867185718271 box21891_15_gram25_run32_eq (box21891_15_gram25_run64_eq))

def box21891_15_gram25 : Tree 12 := .close 68 0x4286827686b5b68585b4b5a48493b583b3a28532843286718271b4a0b690b490946098baa8b9a9b6b2a6b0a6b086a674b283a2539043b3a26572a732753281329871867185718271a821b690a96097609460b0a6b086a6749764a754a354a154a054b0839163a2539043b3a286726372607276426542a34273427142614270428032542143214021
private theorem box21891_15_gram25_checked : box21891_15_gram25.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box21891_15_gram25_run (by decide +kernel)

def box21891_15_gram23 : Tree 12 := .split 43 0xb283b3a281328271b283b3a281328271b283b3a2b6a9b2a6a674a73281328271a940b283a25381328271a9609460a754a354a054a75390436072a3427042753281328271a34182314031542173215321432150213210 2 4 (-91561947421501) box21891_15_gram24 box21891_15_gram25
private theorem box21891_15_gram23_checked : box21891_15_gram23.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box21891_15_gram23_run box21891_15_gram23_left_eq box21891_15_gram23_right_eq box21891_15_gram24_checked box21891_15_gram25_checked

def box21891_15_gram19 : Tree 12 := .split 7 0x9460617260727642a04270424021 1 2 (81032679906177) box21891_15_gram20 box21891_15_gram23
private theorem box21891_15_gram19_checked : box21891_15_gram19.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box21891_15_gram19_run box21891_15_gram19_left_eq box21891_15_gram19_right_eq box21891_15_gram20_checked box21891_15_gram23_checked

def box21891_15_gram15 : Tree 12 := .split 5 0xa1425431732143213210 2 4 (-96306991688262) box21891_15_gram16 box21891_15_gram19
private theorem box21891_15_gram15_checked : box21891_15_gram15.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box21891_15_gram15_run box21891_15_gram15_left_eq box21891_15_gram15_right_eq box21891_15_gram16_checked box21891_15_gram19_checked

def box21891_15_gram13 : Tree 12 := .split 3 0xa240a051a142 1 2 (73438564056865) box21891_15_gram14 box21891_15_gram15
theorem box21891_15_gram13_checked : box21891_15_gram13.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box21891_15_gram13_run box21891_15_gram13_left_eq box21891_15_gram13_right_eq box21891_15_gram14_checked box21891_15_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
