module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram479_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_8_gram487_run0 : Option (Grid 12) := box27686_8_gram487_run0Rows.map Grid.ofRows
private theorem box27686_8_gram487_run0_eq : (box27686_8_gram479_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_8_gram487_run0 := by decide +kernel

private theorem box27686_8_gram487_run : box27686_8_gram479_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_8_gram487_run0 :=
  box27686_8_gram487_run0_eq

private def box27686_8_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram487_run0 0 0 1 7 (-41348115526886) false).map Grid.toRows)
private def box27686_8_gram487_left : Option (Grid 12) := box27686_8_gram487_leftRows.map Grid.ofRows
private theorem box27686_8_gram487_left_eq : splitChild? row27686Orientation.signs box27686_8_gram487_run0 0 0 1 7 (-41348115526886) false = box27686_8_gram487_left := by decide +kernel

private def box27686_8_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram487_run0 0 0 1 7 (-41348115526886) true).map Grid.toRows)
private def box27686_8_gram487_right : Option (Grid 12) := box27686_8_gram487_rightRows.map Grid.ofRows
private theorem box27686_8_gram487_right_eq : splitChild? row27686Orientation.signs box27686_8_gram487_run0 0 0 1 7 (-41348115526886) true = box27686_8_gram487_right := by decide +kernel

private def box27686_8_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram487_left.bind (run row27686Orientation.signs 3 0x847143717031))).map Grid.toRows)
private def box27686_8_gram488_run0 : Option (Grid 12) := box27686_8_gram488_run0Rows.map Grid.ofRows
private theorem box27686_8_gram488_run0_eq : (box27686_8_gram487_left.bind (run row27686Orientation.signs 3 0x847143717031)) = box27686_8_gram488_run0 := by decide +kernel

private theorem box27686_8_gram488_run : box27686_8_gram487_left.bind (run row27686Orientation.signs 3 0x847143717031) = box27686_8_gram488_run0 :=
  box27686_8_gram488_run0_eq

private def box27686_8_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram488_run0 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram488_left : Option (Grid 12) := box27686_8_gram488_leftRows.map Grid.ofRows
private theorem box27686_8_gram488_left_eq : splitChild? row27686Orientation.signs box27686_8_gram488_run0 0 0 1 10 (88234466724835) false = box27686_8_gram488_left := by decide +kernel

private def box27686_8_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram488_run0 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram488_right : Option (Grid 12) := box27686_8_gram488_rightRows.map Grid.ofRows
private theorem box27686_8_gram488_right_eq : splitChild? row27686Orientation.signs box27686_8_gram488_run0 0 0 1 10 (88234466724835) true = box27686_8_gram488_right := by decide +kernel

private def box27686_8_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram488_left.bind (run row27686Orientation.signs 32 0x983191a881a7a1877184a97498749174817487a1a9819781a481a471847187419731849098107184a9749174819397839173807387a184a1809198719731903140318490917481939783917387a1809143719031403191809810917497838173807387a14391809191809810917497838173807387a1984084a78173807387a1a471))).map Grid.toRows)
private def box27686_8_gram489_run0 : Option (Grid 12) := box27686_8_gram489_run0Rows.map Grid.ofRows
private theorem box27686_8_gram489_run0_eq : (box27686_8_gram488_left.bind (run row27686Orientation.signs 32 0x983191a881a7a1877184a97498749174817487a1a9819781a481a471847187419731849098107184a9749174819397839173807387a184a1809198719731903140318490917481939783917387a1809143719031403191809810917497838173807387a14391809191809810917497838173807387a1984084a78173807387a1a471)) = box27686_8_gram489_run0 := by decide +kernel

private def box27686_8_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram489_run0.bind (run row27686Orientation.signs 32 0x983191a881a7a1877184a97498749174817487a1a9819781a481a471847187419731849098107184a9749174819397839173807387a184a180919871973190314031))).map Grid.toRows)
private def box27686_8_gram489_run32 : Option (Grid 12) := box27686_8_gram489_run32Rows.map Grid.ofRows
private theorem box27686_8_gram489_run32_eq : (box27686_8_gram489_run0.bind (run row27686Orientation.signs 32 0x983191a881a7a1877184a97498749174817487a1a9819781a481a471847187419731849098107184a9749174819397839173807387a184a180919871973190314031)) = box27686_8_gram489_run32 := by decide +kernel

private def box27686_8_gram489_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram489_run32.bind (run row27686Orientation.signs 1 0x9831))).map Grid.toRows)
private def box27686_8_gram489_run64 : Option (Grid 12) := box27686_8_gram489_run64Rows.map Grid.ofRows
private theorem box27686_8_gram489_run64_eq : (box27686_8_gram489_run32.bind (run row27686Orientation.signs 1 0x9831)) = box27686_8_gram489_run64 := by decide +kernel

private theorem box27686_8_gram489_run : box27686_8_gram488_left.bind (run row27686Orientation.signs 65 0x983191a881a7a1877184a97498749174817487a1a9819781a481a471847187419731849098107184a9749174819397839173807387a184a1809198719731903140318490917481939783917387a1809143719031403191809810917497838173807387a14391809191809810917497838173807387a1984084a78173807387a1a471) = box27686_8_gram489_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x983191a881a7a1877184a97498749174817487a1a9819781a481a471847187419731849098107184a9749174819397839173807387a184a1809198719731903140318490917481939783917387a1809143719031403191809810917497838173807387a14391809191809810917497838173807387a1984084a78173807387a1a471 box27686_8_gram489_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x983191a881a7a1877184a97498749174817487a1a9819781a481a471847187419731849098107184a9749174819397839173807387a184a180919871973190314031 box27686_8_gram489_run32_eq (box27686_8_gram489_run64_eq))

def box27686_8_gram489 : Tree 12 := .close 65 0x983191a881a7a1877184a97498749174817487a1a9819781a481a471847187419731849098107184a9749174819397839173807387a184a1809198719731903140318490917481939783917387a1809143719031403191809810917497838173807387a14391809191809810917497838173807387a1984084a78173807387a1a471
private theorem box27686_8_gram489_checked : box27686_8_gram489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram488_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram489_run (by decide +kernel)

private def box27686_8_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram488_right.bind (run row27686Orientation.signs 8 0x9830807387a143a787a375a1a471a371))).map Grid.toRows)
private def box27686_8_gram490_run0 : Option (Grid 12) := box27686_8_gram490_run0Rows.map Grid.ofRows
private theorem box27686_8_gram490_run0_eq : (box27686_8_gram488_right.bind (run row27686Orientation.signs 8 0x9830807387a143a787a375a1a471a371)) = box27686_8_gram490_run0 := by decide +kernel

private theorem box27686_8_gram490_run : box27686_8_gram488_right.bind (run row27686Orientation.signs 8 0x9830807387a143a787a375a1a471a371) = box27686_8_gram490_run0 :=
  box27686_8_gram490_run0_eq

private def box27686_8_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram490_run0 0 0 3 7 (48810529857805) false).map Grid.toRows)
private def box27686_8_gram490_left : Option (Grid 12) := box27686_8_gram490_leftRows.map Grid.ofRows
private theorem box27686_8_gram490_left_eq : splitChild? row27686Orientation.signs box27686_8_gram490_run0 0 0 3 7 (48810529857805) false = box27686_8_gram490_left := by decide +kernel

private def box27686_8_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram490_run0 0 0 3 7 (48810529857805) true).map Grid.toRows)
private def box27686_8_gram490_right : Option (Grid 12) := box27686_8_gram490_rightRows.map Grid.ofRows
private theorem box27686_8_gram490_right_eq : splitChild? row27686Orientation.signs box27686_8_gram490_run0 0 0 3 7 (48810529857805) true = box27686_8_gram490_right := by decide +kernel

private def box27686_8_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram490_left.bind (run row27686Orientation.signs 32 0x2130321091749783847391738173217387a1213098103210917497838173217387a1981032109174978381732173807387a140319840849384738173807343717031))).map Grid.toRows)
private def box27686_8_gram491_run0 : Option (Grid 12) := box27686_8_gram491_run0Rows.map Grid.ofRows
private theorem box27686_8_gram491_run0_eq : (box27686_8_gram490_left.bind (run row27686Orientation.signs 32 0x2130321091749783847391738173217387a1213098103210917497838173217387a1981032109174978381732173807387a140319840849384738173807343717031)) = box27686_8_gram491_run0 := by decide +kernel

private def box27686_8_gram491_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram491_run0.bind (run row27686Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27686_8_gram491_run32 : Option (Grid 12) := box27686_8_gram491_run32Rows.map Grid.ofRows
private theorem box27686_8_gram491_run32_eq : (box27686_8_gram491_run0.bind (run row27686Orientation.signs 1 0x2130)) = box27686_8_gram491_run32 := by decide +kernel

private theorem box27686_8_gram491_run : box27686_8_gram490_left.bind (run row27686Orientation.signs 33 0x2130321091749783847391738173217387a1213098103210917497838173217387a1981032109174978381732173807387a140319840849384738173807343717031) = box27686_8_gram491_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x2130321091749783847391738173217387a1213098103210917497838173217387a1981032109174978381732173807387a140319840849384738173807343717031 box27686_8_gram491_run0_eq (box27686_8_gram491_run32_eq)

private def box27686_8_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram491_run32 0 0 1 7 (-53069703326374) false).map Grid.toRows)
private def box27686_8_gram491_left : Option (Grid 12) := box27686_8_gram491_leftRows.map Grid.ofRows
private theorem box27686_8_gram491_left_eq : splitChild? row27686Orientation.signs box27686_8_gram491_run32 0 0 1 7 (-53069703326374) false = box27686_8_gram491_left := by decide +kernel

private def box27686_8_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram491_run32 0 0 1 7 (-53069703326374) true).map Grid.toRows)
private def box27686_8_gram491_right : Option (Grid 12) := box27686_8_gram491_rightRows.map Grid.ofRows
private theorem box27686_8_gram491_right_eq : splitChild? row27686Orientation.signs box27686_8_gram491_run32 0 0 1 7 (-53069703326374) true = box27686_8_gram491_right := by decide +kernel

private def box27686_8_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram491_left.bind (run row27686Orientation.signs 20 0xa1848174849387a14391a481847181909174849397839173807387a1a47143718741903170318490))).map Grid.toRows)
private def box27686_8_gram492_run0 : Option (Grid 12) := box27686_8_gram492_run0Rows.map Grid.ofRows
private theorem box27686_8_gram492_run0_eq : (box27686_8_gram491_left.bind (run row27686Orientation.signs 20 0xa1848174849387a14391a481847181909174849397839173807387a1a47143718741903170318490)) = box27686_8_gram492_run0 := by decide +kernel

private theorem box27686_8_gram492_run : box27686_8_gram491_left.bind (run row27686Orientation.signs 20 0xa1848174849387a14391a481847181909174849397839173807387a1a47143718741903170318490) = box27686_8_gram492_run0 :=
  box27686_8_gram492_run0_eq

def box27686_8_gram492 : Tree 12 := .close 20 0xa1848174849387a14391a481847181909174849397839173807387a1a47143718741903170318490
private theorem box27686_8_gram492_checked : box27686_8_gram492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram491_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram492_run (by decide +kernel)

private def box27686_8_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram491_right.bind (run row27686Orientation.signs 32 0x71966175917497839173763287a196a1321063b996b8b39886a561a5a685a97491749783857381732173a65386537653635287a185715371874197319840213032108493a98385735273817321738073637287a175a184a18091a471a371537143719031703121303210))).map Grid.toRows)
private def box27686_8_gram493_run0 : Option (Grid 12) := box27686_8_gram493_run0Rows.map Grid.ofRows
private theorem box27686_8_gram493_run0_eq : (box27686_8_gram491_right.bind (run row27686Orientation.signs 32 0x71966175917497839173763287a196a1321063b996b8b39886a561a5a685a97491749783857381732173a65386537653635287a185715371874197319840213032108493a98385735273817321738073637287a175a184a18091a471a371537143719031703121303210)) = box27686_8_gram493_run0 := by decide +kernel

private def box27686_8_gram493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram493_run0.bind (run row27686Orientation.signs 21 0x71966175917497839173763287a196a1321063b996b8b39886a561a5a685a97491749783857381732173))).map Grid.toRows)
private def box27686_8_gram493_run32 : Option (Grid 12) := box27686_8_gram493_run32Rows.map Grid.ofRows
private theorem box27686_8_gram493_run32_eq : (box27686_8_gram493_run0.bind (run row27686Orientation.signs 21 0x71966175917497839173763287a196a1321063b996b8b39886a561a5a685a97491749783857381732173)) = box27686_8_gram493_run32 := by decide +kernel

private theorem box27686_8_gram493_run : box27686_8_gram491_right.bind (run row27686Orientation.signs 53 0x71966175917497839173763287a196a1321063b996b8b39886a561a5a685a97491749783857381732173a65386537653635287a185715371874197319840213032108493a98385735273817321738073637287a175a184a18091a471a371537143719031703121303210) = box27686_8_gram493_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x71966175917497839173763287a196a1321063b996b8b39886a561a5a685a97491749783857381732173a65386537653635287a185715371874197319840213032108493a98385735273817321738073637287a175a184a18091a471a371537143719031703121303210 box27686_8_gram493_run0_eq (box27686_8_gram493_run32_eq)

def box27686_8_gram493 : Tree 12 := .close 53 0x71966175917497839173763287a196a1321063b996b8b39886a561a5a685a97491749783857381732173a65386537653635287a185715371874197319840213032108493a98385735273817321738073637287a175a184a18091a471a371537143719031703121303210
private theorem box27686_8_gram493_checked : box27686_8_gram493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram491_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram493_run (by decide +kernel)

def box27686_8_gram491 : Tree 12 := .split 33 0x2130321091749783847391738173217387a1213098103210917497838173217387a1981032109174978381732173807387a140319840849384738173807343717031 1 7 (-53069703326374) box27686_8_gram492 box27686_8_gram493
private theorem box27686_8_gram491_checked : box27686_8_gram491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram490_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram491_run box27686_8_gram491_left_eq box27686_8_gram491_right_eq box27686_8_gram492_checked box27686_8_gram493_checked

private def box27686_8_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram490_right.bind (run row27686Orientation.signs 18 0x91749783817398109174978398109174978387a140319840849384738173807343717031))).map Grid.toRows)
private def box27686_8_gram494_run0 : Option (Grid 12) := box27686_8_gram494_run0Rows.map Grid.ofRows
private theorem box27686_8_gram494_run0_eq : (box27686_8_gram490_right.bind (run row27686Orientation.signs 18 0x91749783817398109174978398109174978387a140319840849384738173807343717031)) = box27686_8_gram494_run0 := by decide +kernel

private theorem box27686_8_gram494_run : box27686_8_gram490_right.bind (run row27686Orientation.signs 18 0x91749783817398109174978398109174978387a140319840849384738173807343717031) = box27686_8_gram494_run0 :=
  box27686_8_gram494_run0_eq

private def box27686_8_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram494_run0 0 0 1 7 (-53069703326374) false).map Grid.toRows)
private def box27686_8_gram494_left : Option (Grid 12) := box27686_8_gram494_leftRows.map Grid.ofRows
private theorem box27686_8_gram494_left_eq : splitChild? row27686Orientation.signs box27686_8_gram494_run0 0 0 1 7 (-53069703326374) false = box27686_8_gram494_left := by decide +kernel

private def box27686_8_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram494_run0 0 0 1 7 (-53069703326374) true).map Grid.toRows)
private def box27686_8_gram494_right : Option (Grid 12) := box27686_8_gram494_rightRows.map Grid.ofRows
private theorem box27686_8_gram494_right_eq : splitChild? row27686Orientation.signs box27686_8_gram494_run0 0 0 1 7 (-53069703326374) true = box27686_8_gram494_right := by decide +kernel

private def box27686_8_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram494_left.bind (run row27686Orientation.signs 25 0x80a780a4a084807387a1a0918091a48184718741403184a091748493a983978391738173a07387a1a471a371437170319810))).map Grid.toRows)
private def box27686_8_gram495_run0 : Option (Grid 12) := box27686_8_gram495_run0Rows.map Grid.ofRows
private theorem box27686_8_gram495_run0_eq : (box27686_8_gram494_left.bind (run row27686Orientation.signs 25 0x80a780a4a084807387a1a0918091a48184718741403184a091748493a983978391738173a07387a1a471a371437170319810)) = box27686_8_gram495_run0 := by decide +kernel

private theorem box27686_8_gram495_run : box27686_8_gram494_left.bind (run row27686Orientation.signs 25 0x80a780a4a084807387a1a0918091a48184718741403184a091748493a983978391738173a07387a1a471a371437170319810) = box27686_8_gram495_run0 :=
  box27686_8_gram495_run0_eq

def box27686_8_gram495 : Tree 12 := .close 25 0x80a780a4a084807387a1a0918091a48184718741403184a091748493a983978391738173a07387a1a471a371437170319810
private theorem box27686_8_gram495_checked : box27686_8_gram495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram494_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram495_run (by decide +kernel)

private def box27686_8_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram494_right.bind (run row27686Orientation.signs 32 0x61a996b8a68586756175a97491749783a673867385736352763287a1a481857187419840321063b996b8b39886a585735273817321738073a65376536352615287a1857184718741984063203210527381732173807387a18471537187419731403184a0327091748493a98397838173a0738073607287a175a19871a471a371437197317031))).map Grid.toRows)
private def box27686_8_gram496_run0 : Option (Grid 12) := box27686_8_gram496_run0Rows.map Grid.ofRows
private theorem box27686_8_gram496_run0_eq : (box27686_8_gram494_right.bind (run row27686Orientation.signs 32 0x61a996b8a68586756175a97491749783a673867385736352763287a1a481857187419840321063b996b8b39886a585735273817321738073a65376536352615287a1857184718741984063203210527381732173807387a18471537187419731403184a0327091748493a98397838173a0738073607287a175a19871a471a371437197317031)) = box27686_8_gram496_run0 := by decide +kernel

private def box27686_8_gram496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram496_run0.bind (run row27686Orientation.signs 32 0x61a996b8a68586756175a97491749783a673867385736352763287a1a481857187419840321063b996b8b39886a585735273817321738073a65376536352615287a185718471))).map Grid.toRows)
private def box27686_8_gram496_run32 : Option (Grid 12) := box27686_8_gram496_run32Rows.map Grid.ofRows
private theorem box27686_8_gram496_run32_eq : (box27686_8_gram496_run0.bind (run row27686Orientation.signs 32 0x61a996b8a68586756175a97491749783a673867385736352763287a1a481857187419840321063b996b8b39886a585735273817321738073a65376536352615287a185718471)) = box27686_8_gram496_run32 := by decide +kernel

private def box27686_8_gram496_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram496_run32.bind (run row27686Orientation.signs 3 0x61a996b8a685))).map Grid.toRows)
private def box27686_8_gram496_run64 : Option (Grid 12) := box27686_8_gram496_run64Rows.map Grid.ofRows
private theorem box27686_8_gram496_run64_eq : (box27686_8_gram496_run32.bind (run row27686Orientation.signs 3 0x61a996b8a685)) = box27686_8_gram496_run64 := by decide +kernel

private theorem box27686_8_gram496_run : box27686_8_gram494_right.bind (run row27686Orientation.signs 67 0x61a996b8a68586756175a97491749783a673867385736352763287a1a481857187419840321063b996b8b39886a585735273817321738073a65376536352615287a1857184718741984063203210527381732173807387a18471537187419731403184a0327091748493a98397838173a0738073607287a175a19871a471a371437197317031) = box27686_8_gram496_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x61a996b8a68586756175a97491749783a673867385736352763287a1a481857187419840321063b996b8b39886a585735273817321738073a65376536352615287a1857184718741984063203210527381732173807387a18471537187419731403184a0327091748493a98397838173a0738073607287a175a19871a471a371437197317031 box27686_8_gram496_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x61a996b8a68586756175a97491749783a673867385736352763287a1a481857187419840321063b996b8b39886a585735273817321738073a65376536352615287a185718471 box27686_8_gram496_run32_eq (box27686_8_gram496_run64_eq))

def box27686_8_gram496 : Tree 12 := .close 67 0x61a996b8a68586756175a97491749783a673867385736352763287a1a481857187419840321063b996b8b39886a585735273817321738073a65376536352615287a1857184718741984063203210527381732173807387a18471537187419731403184a0327091748493a98397838173a0738073607287a175a19871a471a371437197317031
private theorem box27686_8_gram496_checked : box27686_8_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram494_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram496_run (by decide +kernel)

def box27686_8_gram494 : Tree 12 := .split 18 0x91749783817398109174978398109174978387a140319840849384738173807343717031 1 7 (-53069703326374) box27686_8_gram495 box27686_8_gram496
private theorem box27686_8_gram494_checked : box27686_8_gram494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram490_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram494_run box27686_8_gram494_left_eq box27686_8_gram494_right_eq box27686_8_gram495_checked box27686_8_gram496_checked

def box27686_8_gram490 : Tree 12 := .split 8 0x9830807387a143a787a375a1a471a371 3 7 (48810529857805) box27686_8_gram491 box27686_8_gram494
private theorem box27686_8_gram490_checked : box27686_8_gram490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram488_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram490_run box27686_8_gram490_left_eq box27686_8_gram490_right_eq box27686_8_gram491_checked box27686_8_gram494_checked

def box27686_8_gram488 : Tree 12 := .split 3 0x847143717031 1 10 (88234466724835) box27686_8_gram489 box27686_8_gram490
private theorem box27686_8_gram488_checked : box27686_8_gram488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram487_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram488_run box27686_8_gram488_left_eq box27686_8_gram488_right_eq box27686_8_gram489_checked box27686_8_gram490_checked

private def box27686_8_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram487_right.bind (run row27686Orientation.signs 16 0x21303210213032102130321021736372213032102173537121303210217375a1))).map Grid.toRows)
private def box27686_8_gram497_run0 : Option (Grid 12) := box27686_8_gram497_run0Rows.map Grid.ofRows
private theorem box27686_8_gram497_run0_eq : (box27686_8_gram487_right.bind (run row27686Orientation.signs 16 0x21303210213032102130321021736372213032102173537121303210217375a1)) = box27686_8_gram497_run0 := by decide +kernel

private theorem box27686_8_gram497_run : box27686_8_gram487_right.bind (run row27686Orientation.signs 16 0x21303210213032102130321021736372213032102173537121303210217375a1) = box27686_8_gram497_run0 :=
  box27686_8_gram497_run0_eq

private def box27686_8_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram497_run0 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram497_left : Option (Grid 12) := box27686_8_gram497_leftRows.map Grid.ofRows
private theorem box27686_8_gram497_left_eq : splitChild? row27686Orientation.signs box27686_8_gram497_run0 0 0 1 10 (88234466724835) false = box27686_8_gram497_left := by decide +kernel

private def box27686_8_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram497_run0 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram497_right : Option (Grid 12) := box27686_8_gram497_rightRows.map Grid.ofRows
private theorem box27686_8_gram497_right_eq : splitChild? row27686Orientation.signs box27686_8_gram497_run0 0 0 1 10 (88234466724835) true = box27686_8_gram497_right := by decide +kernel

private def box27686_8_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram497_left.bind (run row27686Orientation.signs 7 0x87a152738173637287a1537175a1))).map Grid.toRows)
private def box27686_8_gram498_run0 : Option (Grid 12) := box27686_8_gram498_run0Rows.map Grid.ofRows
private theorem box27686_8_gram498_run0_eq : (box27686_8_gram497_left.bind (run row27686Orientation.signs 7 0x87a152738173637287a1537175a1)) = box27686_8_gram498_run0 := by decide +kernel

private theorem box27686_8_gram498_run : box27686_8_gram497_left.bind (run row27686Orientation.signs 7 0x87a152738173637287a1537175a1) = box27686_8_gram498_run0 :=
  box27686_8_gram498_run0_eq

private def box27686_8_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram498_run0 0 0 3 7 (48810529857805) false).map Grid.toRows)
private def box27686_8_gram498_left : Option (Grid 12) := box27686_8_gram498_leftRows.map Grid.ofRows
private theorem box27686_8_gram498_left_eq : splitChild? row27686Orientation.signs box27686_8_gram498_run0 0 0 3 7 (48810529857805) false = box27686_8_gram498_left := by decide +kernel

private def box27686_8_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram498_run0 0 0 3 7 (48810529857805) true).map Grid.toRows)
private def box27686_8_gram498_right : Option (Grid 12) := box27686_8_gram498_rightRows.map Grid.ofRows
private theorem box27686_8_gram498_right_eq : splitChild? row27686Orientation.signs box27686_8_gram498_run0 0 0 3 7 (48810529857805) true = box27686_8_gram498_right := by decide +kernel

private def box27686_8_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram498_left.bind (run row27686Orientation.signs 29 0x2186867561758273817361827632321063a8a685857382737653635287a1a62186212130321061a5a2738273527381732173a6536352a3715371))).map Grid.toRows)
private def box27686_8_gram499_run0 : Option (Grid 12) := box27686_8_gram499_run0Rows.map Grid.ofRows
private theorem box27686_8_gram499_run0_eq : (box27686_8_gram498_left.bind (run row27686Orientation.signs 29 0x2186867561758273817361827632321063a8a685857382737653635287a1a62186212130321061a5a2738273527381732173a6536352a3715371)) = box27686_8_gram499_run0 := by decide +kernel

private theorem box27686_8_gram499_run : box27686_8_gram498_left.bind (run row27686Orientation.signs 29 0x2186867561758273817361827632321063a8a685857382737653635287a1a62186212130321061a5a2738273527381732173a6536352a3715371) = box27686_8_gram499_run0 :=
  box27686_8_gram499_run0_eq

def box27686_8_gram499 : Tree 12 := .close 29 0x2186867561758273817361827632321063a8a685857382737653635287a1a62186212130321061a5a2738273527381732173a6536352a3715371
private theorem box27686_8_gram499_checked : box27686_8_gram499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram498_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram499_run (by decide +kernel)

private def box27686_8_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram498_right.bind (run row27686Orientation.signs 32 0x8562867182615261762121303210618761758673763263a8a6858573827387a18571a621862161a5a27382738173a6537653635287a121303210527381732173a371))).map Grid.toRows)
private def box27686_8_gram500_run0 : Option (Grid 12) := box27686_8_gram500_run0Rows.map Grid.ofRows
private theorem box27686_8_gram500_run0_eq : (box27686_8_gram498_right.bind (run row27686Orientation.signs 32 0x8562867182615261762121303210618761758673763263a8a6858573827387a18571a621862161a5a27382738173a6537653635287a121303210527381732173a371)) = box27686_8_gram500_run0 := by decide +kernel

private def box27686_8_gram500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram500_run0.bind (run row27686Orientation.signs 1 0x8562))).map Grid.toRows)
private def box27686_8_gram500_run32 : Option (Grid 12) := box27686_8_gram500_run32Rows.map Grid.ofRows
private theorem box27686_8_gram500_run32_eq : (box27686_8_gram500_run0.bind (run row27686Orientation.signs 1 0x8562)) = box27686_8_gram500_run32 := by decide +kernel

private theorem box27686_8_gram500_run : box27686_8_gram498_right.bind (run row27686Orientation.signs 33 0x8562867182615261762121303210618761758673763263a8a6858573827387a18571a621862161a5a27382738173a6537653635287a121303210527381732173a371) = box27686_8_gram500_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x8562867182615261762121303210618761758673763263a8a6858573827387a18571a621862161a5a27382738173a6537653635287a121303210527381732173a371 box27686_8_gram500_run0_eq (box27686_8_gram500_run32_eq)

def box27686_8_gram500 : Tree 12 := .close 33 0x8562867182615261762121303210618761758673763263a8a6858573827387a18571a621862161a5a27382738173a6537653635287a121303210527381732173a371
private theorem box27686_8_gram500_checked : box27686_8_gram500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram498_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram500_run (by decide +kernel)

def box27686_8_gram498 : Tree 12 := .split 7 0x87a152738173637287a1537175a1 3 7 (48810529857805) box27686_8_gram499 box27686_8_gram500
private theorem box27686_8_gram498_checked : box27686_8_gram498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram497_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram498_run box27686_8_gram498_left_eq box27686_8_gram498_right_eq box27686_8_gram499_checked box27686_8_gram500_checked

private def box27686_8_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram497_right.bind (run row27686Orientation.signs 32 0x61a5a2738173a382873287a1a671826161a5a27382738173a382873287a1a671826161a5a27382738173a382873287a1a671826161a5a273817387a18173a382873287a1a671826161a582738173873287a1a67182616175817387a176216175817387a18671762161a5817387a1a62161a5a62161a5a653765363525371a27382735273817387a175a1a371))).map Grid.toRows)
private def box27686_8_gram501_run0 : Option (Grid 12) := box27686_8_gram501_run0Rows.map Grid.ofRows
private theorem box27686_8_gram501_run0_eq : (box27686_8_gram497_right.bind (run row27686Orientation.signs 32 0x61a5a2738173a382873287a1a671826161a5a27382738173a382873287a1a671826161a5a27382738173a382873287a1a671826161a5a273817387a18173a382873287a1a671826161a582738173873287a1a67182616175817387a176216175817387a18671762161a5817387a1a62161a5a62161a5a653765363525371a27382735273817387a175a1a371)) = box27686_8_gram501_run0 := by decide +kernel

private def box27686_8_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram501_run0.bind (run row27686Orientation.signs 32 0x61a5a2738173a382873287a1a671826161a5a27382738173a382873287a1a671826161a5a27382738173a382873287a1a671826161a5a273817387a18173a382873287a1a671826161a58273))).map Grid.toRows)
private def box27686_8_gram501_run32 : Option (Grid 12) := box27686_8_gram501_run32Rows.map Grid.ofRows
private theorem box27686_8_gram501_run32_eq : (box27686_8_gram501_run0.bind (run row27686Orientation.signs 32 0x61a5a2738173a382873287a1a671826161a5a27382738173a382873287a1a671826161a5a27382738173a382873287a1a671826161a5a273817387a18173a382873287a1a671826161a58273)) = box27686_8_gram501_run32 := by decide +kernel

private def box27686_8_gram501_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram501_run32.bind (run row27686Orientation.signs 6 0x61a5a2738173a382873287a1))).map Grid.toRows)
private def box27686_8_gram501_run64 : Option (Grid 12) := box27686_8_gram501_run64Rows.map Grid.ofRows
private theorem box27686_8_gram501_run64_eq : (box27686_8_gram501_run32.bind (run row27686Orientation.signs 6 0x61a5a2738173a382873287a1)) = box27686_8_gram501_run64 := by decide +kernel

private theorem box27686_8_gram501_run : box27686_8_gram497_right.bind (run row27686Orientation.signs 70 0x61a5a2738173a382873287a1a671826161a5a27382738173a382873287a1a671826161a5a27382738173a382873287a1a671826161a5a273817387a18173a382873287a1a671826161a582738173873287a1a67182616175817387a176216175817387a18671762161a5817387a1a62161a5a62161a5a653765363525371a27382735273817387a175a1a371) = box27686_8_gram501_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x61a5a2738173a382873287a1a671826161a5a27382738173a382873287a1a671826161a5a27382738173a382873287a1a671826161a5a273817387a18173a382873287a1a671826161a582738173873287a1a67182616175817387a176216175817387a18671762161a5817387a1a62161a5a62161a5a653765363525371a27382735273817387a175a1a371 box27686_8_gram501_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x61a5a2738173a382873287a1a671826161a5a27382738173a382873287a1a671826161a5a27382738173a382873287a1a671826161a5a273817387a18173a382873287a1a671826161a58273 box27686_8_gram501_run32_eq (box27686_8_gram501_run64_eq))

private def box27686_8_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram501_run64 0 0 3 7 (48810529857805) false).map Grid.toRows)
private def box27686_8_gram501_left : Option (Grid 12) := box27686_8_gram501_leftRows.map Grid.ofRows
private theorem box27686_8_gram501_left_eq : splitChild? row27686Orientation.signs box27686_8_gram501_run64 0 0 3 7 (48810529857805) false = box27686_8_gram501_left := by decide +kernel

private def box27686_8_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram501_run64 0 0 3 7 (48810529857805) true).map Grid.toRows)
private def box27686_8_gram501_right : Option (Grid 12) := box27686_8_gram501_rightRows.map Grid.ofRows
private theorem box27686_8_gram501_right_eq : splitChild? row27686Orientation.signs box27686_8_gram501_run64 0 0 3 7 (48810529857805) true = box27686_8_gram501_right := by decide +kernel

private def box27686_8_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram501_left.bind (run row27686Orientation.signs 32 0x3120218661a5617575a382738173a3828732763287a1a68186718261762163212130321063a8a6858573a273827381732173a382873287a18671a37153718261))).map Grid.toRows)
private def box27686_8_gram502_run0 : Option (Grid 12) := box27686_8_gram502_run0Rows.map Grid.ofRows
private theorem box27686_8_gram502_run0_eq : (box27686_8_gram501_left.bind (run row27686Orientation.signs 32 0x3120218661a5617575a382738173a3828732763287a1a68186718261762163212130321063a8a6858573a273827381732173a382873287a18671a37153718261)) = box27686_8_gram502_run0 := by decide +kernel

private theorem box27686_8_gram502_run : box27686_8_gram501_left.bind (run row27686Orientation.signs 32 0x3120218661a5617575a382738173a3828732763287a1a68186718261762163212130321063a8a6858573a273827381732173a382873287a18671a37153718261) = box27686_8_gram502_run0 :=
  box27686_8_gram502_run0_eq

def box27686_8_gram502 : Tree 12 := .close 32 0x3120218661a5617575a382738173a3828732763287a1a68186718261762163212130321063a8a6858573a273827381732173a382873287a18671a37153718261
private theorem box27686_8_gram502_checked : box27686_8_gram502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram501_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram502_run (by decide +kernel)

private def box27686_8_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram501_right.bind (run row27686Orientation.signs 20 0x81628132826121303210218661a582738173873287a186718261a621a27381732173a382873287a1))).map Grid.toRows)
private def box27686_8_gram503_run0 : Option (Grid 12) := box27686_8_gram503_run0Rows.map Grid.ofRows
private theorem box27686_8_gram503_run0_eq : (box27686_8_gram501_right.bind (run row27686Orientation.signs 20 0x81628132826121303210218661a582738173873287a186718261a621a27381732173a382873287a1)) = box27686_8_gram503_run0 := by decide +kernel

private theorem box27686_8_gram503_run : box27686_8_gram501_right.bind (run row27686Orientation.signs 20 0x81628132826121303210218661a582738173873287a186718261a621a27381732173a382873287a1) = box27686_8_gram503_run0 :=
  box27686_8_gram503_run0_eq

def box27686_8_gram503 : Tree 12 := .close 20 0x81628132826121303210218661a582738173873287a186718261a621a27381732173a382873287a1
private theorem box27686_8_gram503_checked : box27686_8_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram501_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram503_run (by decide +kernel)

def box27686_8_gram501 : Tree 12 := .split 70 0x61a5a2738173a382873287a1a671826161a5a27382738173a382873287a1a671826161a5a27382738173a382873287a1a671826161a5a273817387a18173a382873287a1a671826161a582738173873287a1a67182616175817387a176216175817387a18671762161a5817387a1a62161a5a62161a5a653765363525371a27382735273817387a175a1a371 3 7 (48810529857805) box27686_8_gram502 box27686_8_gram503
private theorem box27686_8_gram501_checked : box27686_8_gram501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram497_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram501_run box27686_8_gram501_left_eq box27686_8_gram501_right_eq box27686_8_gram502_checked box27686_8_gram503_checked

def box27686_8_gram497 : Tree 12 := .split 16 0x21303210213032102130321021736372213032102173537121303210217375a1 1 10 (88234466724835) box27686_8_gram498 box27686_8_gram501
private theorem box27686_8_gram497_checked : box27686_8_gram497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram487_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram497_run box27686_8_gram497_left_eq box27686_8_gram497_right_eq box27686_8_gram498_checked box27686_8_gram501_checked

def box27686_8_gram487 : Tree 12 := .split 2 0x32707031 1 7 (-41348115526886) box27686_8_gram488 box27686_8_gram497
theorem box27686_8_gram487_checked : box27686_8_gram487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram479_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram487_run box27686_8_gram487_left_eq box27686_8_gram487_right_eq box27686_8_gram488_checked box27686_8_gram497_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
