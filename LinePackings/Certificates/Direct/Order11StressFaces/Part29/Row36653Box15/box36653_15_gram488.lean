module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_15_gram488_run : box36653_15_gram466_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram466_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram466_right

private def box36653_15_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram466_right 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram488_left : Option (Grid 11) := box36653_15_gram488_leftRows.map Grid.ofRows
private theorem box36653_15_gram488_left_eq : splitChild? row36653Orientation.signs box36653_15_gram466_right 0 0 5 8 (-78309170554478) false = box36653_15_gram488_left := by decide +kernel

private def box36653_15_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram466_right 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram488_right : Option (Grid 11) := box36653_15_gram488_rightRows.map Grid.ofRows
private theorem box36653_15_gram488_right_eq : splitChild? row36653Orientation.signs box36653_15_gram466_right 0 0 5 8 (-78309170554478) true = box36653_15_gram488_right := by decide +kernel

private theorem box36653_15_gram489_run : box36653_15_gram488_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram488_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram488_left

private def box36653_15_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram488_left 0 0 0 5 (188816934543098) false).map Grid.toRows)
private def box36653_15_gram489_left : Option (Grid 11) := box36653_15_gram489_leftRows.map Grid.ofRows
private theorem box36653_15_gram489_left_eq : splitChild? row36653Orientation.signs box36653_15_gram488_left 0 0 0 5 (188816934543098) false = box36653_15_gram489_left := by decide +kernel

private def box36653_15_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram488_left 0 0 0 5 (188816934543098) true).map Grid.toRows)
private def box36653_15_gram489_right : Option (Grid 11) := box36653_15_gram489_rightRows.map Grid.ofRows
private theorem box36653_15_gram489_right_eq : splitChild? row36653Orientation.signs box36653_15_gram488_left 0 0 0 5 (188816934543098) true = box36653_15_gram489_right := by decide +kernel

private def box36653_15_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram489_left.bind (run row36653Orientation.signs 4 0x4051612042512150))).map Grid.toRows)
private def box36653_15_gram490_run0 : Option (Grid 11) := box36653_15_gram490_run0Rows.map Grid.ofRows
private theorem box36653_15_gram490_run0_eq : (box36653_15_gram489_left.bind (run row36653Orientation.signs 4 0x4051612042512150)) = box36653_15_gram490_run0 := by decide +kernel

private theorem box36653_15_gram490_run : box36653_15_gram489_left.bind (run row36653Orientation.signs 4 0x4051612042512150) = box36653_15_gram490_run0 :=
  box36653_15_gram490_run0_eq

private def box36653_15_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram490_run0 0 0 0 8 (90587810997658) false).map Grid.toRows)
private def box36653_15_gram490_left : Option (Grid 11) := box36653_15_gram490_leftRows.map Grid.ofRows
private theorem box36653_15_gram490_left_eq : splitChild? row36653Orientation.signs box36653_15_gram490_run0 0 0 0 8 (90587810997658) false = box36653_15_gram490_left := by decide +kernel

private def box36653_15_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram490_run0 0 0 0 8 (90587810997658) true).map Grid.toRows)
private def box36653_15_gram490_right : Option (Grid 11) := box36653_15_gram490_rightRows.map Grid.ofRows
private theorem box36653_15_gram490_right_eq : splitChild? row36653Orientation.signs box36653_15_gram490_run0 0 0 0 8 (90587810997658) true = box36653_15_gram490_right := by decide +kernel

private def box36653_15_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram490_left.bind (run row36653Orientation.signs 5 0x43805310408131808150))).map Grid.toRows)
private def box36653_15_gram491_run0 : Option (Grid 11) := box36653_15_gram491_run0Rows.map Grid.ofRows
private theorem box36653_15_gram491_run0_eq : (box36653_15_gram490_left.bind (run row36653Orientation.signs 5 0x43805310408131808150)) = box36653_15_gram491_run0 := by decide +kernel

private theorem box36653_15_gram491_run : box36653_15_gram490_left.bind (run row36653Orientation.signs 5 0x43805310408131808150) = box36653_15_gram491_run0 :=
  box36653_15_gram491_run0_eq

private def box36653_15_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram491_run0 0 0 5 8 (-90587810997658) false).map Grid.toRows)
private def box36653_15_gram491_left : Option (Grid 11) := box36653_15_gram491_leftRows.map Grid.ofRows
private theorem box36653_15_gram491_left_eq : splitChild? row36653Orientation.signs box36653_15_gram491_run0 0 0 5 8 (-90587810997658) false = box36653_15_gram491_left := by decide +kernel

private def box36653_15_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram491_run0 0 0 5 8 (-90587810997658) true).map Grid.toRows)
private def box36653_15_gram491_right : Option (Grid 11) := box36653_15_gram491_rightRows.map Grid.ofRows
private theorem box36653_15_gram491_right_eq : splitChild? row36653Orientation.signs box36653_15_gram491_run0 0 0 5 8 (-90587810997658) true = box36653_15_gram491_right := by decide +kernel

private def box36653_15_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram491_left.bind (run row36653Orientation.signs 8 0x418381438162316261523142824165314231432143803260321060a84286a685a0856184645361536582408154315380318082508150))).map Grid.toRows)
private def box36653_15_gram492_run0 : Option (Grid 11) := box36653_15_gram492_run0Rows.map Grid.ofRows
private theorem box36653_15_gram492_run0_eq : (box36653_15_gram491_left.bind (run row36653Orientation.signs 8 0x418381438162316261523142824165314231432143803260321060a84286a685a0856184645361536582408154315380318082508150)) = box36653_15_gram492_run0 := by decide +kernel

private def box36653_15_gram492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram492_run0.bind (run row36653Orientation.signs 8 0x418381438162316261523142824165314231432143803260321060a84286a685a08561846453))).map Grid.toRows)
private def box36653_15_gram492_run8 : Option (Grid 11) := box36653_15_gram492_run8Rows.map Grid.ofRows
private theorem box36653_15_gram492_run8_eq : (box36653_15_gram492_run0.bind (run row36653Orientation.signs 8 0x418381438162316261523142824165314231432143803260321060a84286a685a08561846453)) = box36653_15_gram492_run8 := by decide +kernel

private def box36653_15_gram492_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram492_run8.bind (run row36653Orientation.signs 8 0x41838143816231626152314282416531423143214380))).map Grid.toRows)
private def box36653_15_gram492_run16 : Option (Grid 11) := box36653_15_gram492_run16Rows.map Grid.ofRows
private theorem box36653_15_gram492_run16_eq : (box36653_15_gram492_run8.bind (run row36653Orientation.signs 8 0x41838143816231626152314282416531423143214380)) = box36653_15_gram492_run16 := by decide +kernel

private def box36653_15_gram492_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram492_run16.bind (run row36653Orientation.signs 3 0x418381438162))).map Grid.toRows)
private def box36653_15_gram492_run24 : Option (Grid 11) := box36653_15_gram492_run24Rows.map Grid.ofRows
private theorem box36653_15_gram492_run24_eq : (box36653_15_gram492_run16.bind (run row36653Orientation.signs 3 0x418381438162)) = box36653_15_gram492_run24 := by decide +kernel

private theorem box36653_15_gram492_run : box36653_15_gram491_left.bind (run row36653Orientation.signs 27 0x418381438162316261523142824165314231432143803260321060a84286a685a0856184645361536582408154315380318082508150) = box36653_15_gram492_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x418381438162316261523142824165314231432143803260321060a84286a685a0856184645361536582408154315380318082508150 box36653_15_gram492_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x418381438162316261523142824165314231432143803260321060a84286a685a08561846453 box36653_15_gram492_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x41838143816231626152314282416531423143214380 box36653_15_gram492_run16_eq (box36653_15_gram492_run24_eq)))

def box36653_15_gram492 : Tree 11 := .close 27 0x418381438162316261523142824165314231432143803260321060a84286a685a0856184645361536582408154315380318082508150
private theorem box36653_15_gram492_checked : box36653_15_gram492.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram491_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram492_run (by decide +kernel)

private def box36653_15_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram491_right.bind (run row36653Orientation.signs 8 0x5042405154314231432143805420321042866453658240814231538082508150))).map Grid.toRows)
private def box36653_15_gram493_run0 : Option (Grid 11) := box36653_15_gram493_run0Rows.map Grid.ofRows
private theorem box36653_15_gram493_run0_eq : (box36653_15_gram491_right.bind (run row36653Orientation.signs 8 0x5042405154314231432143805420321042866453658240814231538082508150)) = box36653_15_gram493_run0 := by decide +kernel

private def box36653_15_gram493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram493_run0.bind (run row36653Orientation.signs 8 0x50424051543142314321438054203210))).map Grid.toRows)
private def box36653_15_gram493_run8 : Option (Grid 11) := box36653_15_gram493_run8Rows.map Grid.ofRows
private theorem box36653_15_gram493_run8_eq : (box36653_15_gram493_run0.bind (run row36653Orientation.signs 8 0x50424051543142314321438054203210)) = box36653_15_gram493_run8 := by decide +kernel

private theorem box36653_15_gram493_run : box36653_15_gram491_right.bind (run row36653Orientation.signs 16 0x5042405154314231432143805420321042866453658240814231538082508150) = box36653_15_gram493_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x5042405154314231432143805420321042866453658240814231538082508150 box36653_15_gram493_run0_eq (box36653_15_gram493_run8_eq)

def box36653_15_gram493 : Tree 11 := .close 16 0x5042405154314231432143805420321042866453658240814231538082508150
private theorem box36653_15_gram493_checked : box36653_15_gram493.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram491_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram493_run (by decide +kernel)

def box36653_15_gram491 : Tree 11 := .split 5 0x43805310408131808150 5 8 (-90587810997658) box36653_15_gram492 box36653_15_gram493
private theorem box36653_15_gram491_checked : box36653_15_gram491.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram490_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram491_run box36653_15_gram491_left_eq box36653_15_gram491_right_eq box36653_15_gram492_checked box36653_15_gram493_checked

private def box36653_15_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram490_right.bind (run row36653Orientation.signs 8 0x408660846052405240516431432143806520612065105410421042866184408360524051653164315431432132606520612042866184605232616531643143214380652061204286618460324051643154314231538043805310321061846483405154804380318082508150))).map Grid.toRows)
private def box36653_15_gram494_run0 : Option (Grid 11) := box36653_15_gram494_run0Rows.map Grid.ofRows
private theorem box36653_15_gram494_run0_eq : (box36653_15_gram490_right.bind (run row36653Orientation.signs 8 0x408660846052405240516431432143806520612065105410421042866184408360524051653164315431432132606520612042866184605232616531643143214380652061204286618460324051643154314231538043805310321061846483405154804380318082508150)) = box36653_15_gram494_run0 := by decide +kernel

private def box36653_15_gram494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram494_run0.bind (run row36653Orientation.signs 8 0x4086608460524052405164314321438065206120651054104210428661844083605240516531643154314321326065206120428661846052326165316431432143806520612042866184603240516431543142315380438053103210))).map Grid.toRows)
private def box36653_15_gram494_run8 : Option (Grid 11) := box36653_15_gram494_run8Rows.map Grid.ofRows
private theorem box36653_15_gram494_run8_eq : (box36653_15_gram494_run0.bind (run row36653Orientation.signs 8 0x4086608460524052405164314321438065206120651054104210428661844083605240516531643154314321326065206120428661846052326165316431432143806520612042866184603240516431543142315380438053103210)) = box36653_15_gram494_run8 := by decide +kernel

private def box36653_15_gram494_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram494_run8.bind (run row36653Orientation.signs 8 0x40866084605240524051643143214380652061206510541042104286618440836052405165316431543143213260652061204286618460523261653164314321438065206120428661846032))).map Grid.toRows)
private def box36653_15_gram494_run16 : Option (Grid 11) := box36653_15_gram494_run16Rows.map Grid.ofRows
private theorem box36653_15_gram494_run16_eq : (box36653_15_gram494_run8.bind (run row36653Orientation.signs 8 0x40866084605240524051643143214380652061206510541042104286618440836052405165316431543143213260652061204286618460523261653164314321438065206120428661846032)) = box36653_15_gram494_run16 := by decide +kernel

private def box36653_15_gram494_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram494_run16.bind (run row36653Orientation.signs 8 0x408660846052405240516431432143806520612065105410421042866184408360524051653164315431432132606520612042866184605232616531))).map Grid.toRows)
private def box36653_15_gram494_run24 : Option (Grid 11) := box36653_15_gram494_run24Rows.map Grid.ofRows
private theorem box36653_15_gram494_run24_eq : (box36653_15_gram494_run16.bind (run row36653Orientation.signs 8 0x408660846052405240516431432143806520612065105410421042866184408360524051653164315431432132606520612042866184605232616531)) = box36653_15_gram494_run24 := by decide +kernel

private def box36653_15_gram494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram494_run24.bind (run row36653Orientation.signs 8 0x4086608460524052405164314321438065206120651054104210428661844083605240516531643154314321))).map Grid.toRows)
private def box36653_15_gram494_run32 : Option (Grid 11) := box36653_15_gram494_run32Rows.map Grid.ofRows
private theorem box36653_15_gram494_run32_eq : (box36653_15_gram494_run24.bind (run row36653Orientation.signs 8 0x4086608460524052405164314321438065206120651054104210428661844083605240516531643154314321)) = box36653_15_gram494_run32 := by decide +kernel

private def box36653_15_gram494_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram494_run32.bind (run row36653Orientation.signs 8 0x40866084605240524051643143214380652061206510541042104286))).map Grid.toRows)
private def box36653_15_gram494_run40 : Option (Grid 11) := box36653_15_gram494_run40Rows.map Grid.ofRows
private theorem box36653_15_gram494_run40_eq : (box36653_15_gram494_run32.bind (run row36653Orientation.signs 8 0x40866084605240524051643143214380652061206510541042104286)) = box36653_15_gram494_run40 := by decide +kernel

private def box36653_15_gram494_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram494_run40.bind (run row36653Orientation.signs 6 0x408660846052405240516431))).map Grid.toRows)
private def box36653_15_gram494_run48 : Option (Grid 11) := box36653_15_gram494_run48Rows.map Grid.ofRows
private theorem box36653_15_gram494_run48_eq : (box36653_15_gram494_run40.bind (run row36653Orientation.signs 6 0x408660846052405240516431)) = box36653_15_gram494_run48 := by decide +kernel

private theorem box36653_15_gram494_run : box36653_15_gram490_right.bind (run row36653Orientation.signs 54 0x408660846052405240516431432143806520612065105410421042866184408360524051653164315431432132606520612042866184605232616531643143214380652061204286618460324051643154314231538043805310321061846483405154804380318082508150) = box36653_15_gram494_run48 :=
  run_from_eq row36653Orientation.signs 8 46 0x408660846052405240516431432143806520612065105410421042866184408360524051653164315431432132606520612042866184605232616531643143214380652061204286618460324051643154314231538043805310321061846483405154804380318082508150 box36653_15_gram494_run0_eq (run_from_eq row36653Orientation.signs 8 38 0x4086608460524052405164314321438065206120651054104210428661844083605240516531643154314321326065206120428661846052326165316431432143806520612042866184603240516431543142315380438053103210 box36653_15_gram494_run8_eq (run_from_eq row36653Orientation.signs 8 30 0x40866084605240524051643143214380652061206510541042104286618440836052405165316431543143213260652061204286618460523261653164314321438065206120428661846032 box36653_15_gram494_run16_eq (run_from_eq row36653Orientation.signs 8 22 0x408660846052405240516431432143806520612065105410421042866184408360524051653164315431432132606520612042866184605232616531 box36653_15_gram494_run24_eq (run_from_eq row36653Orientation.signs 8 14 0x4086608460524052405164314321438065206120651054104210428661844083605240516531643154314321 box36653_15_gram494_run32_eq (run_from_eq row36653Orientation.signs 8 6 0x40866084605240524051643143214380652061206510541042104286 box36653_15_gram494_run40_eq (box36653_15_gram494_run48_eq))))))

def box36653_15_gram494 : Tree 11 := .close 54 0x408660846052405240516431432143806520612065105410421042866184408360524051653164315431432132606520612042866184605232616531643143214380652061204286618460324051643154314231538043805310321061846483405154804380318082508150
private theorem box36653_15_gram494_checked : box36653_15_gram494.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram490_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram494_run (by decide +kernel)

def box36653_15_gram490 : Tree 11 := .split 4 0x4051612042512150 0 8 (90587810997658) box36653_15_gram491 box36653_15_gram494
private theorem box36653_15_gram490_checked : box36653_15_gram490.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram489_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram490_run box36653_15_gram490_left_eq box36653_15_gram490_right_eq box36653_15_gram491_checked box36653_15_gram494_checked

private def box36653_15_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram489_right.bind (run row36653Orientation.signs 8 0x40515480532031203210425140513180815021506520))).map Grid.toRows)
private def box36653_15_gram495_run0 : Option (Grid 11) := box36653_15_gram495_run0Rows.map Grid.ofRows
private theorem box36653_15_gram495_run0_eq : (box36653_15_gram489_right.bind (run row36653Orientation.signs 8 0x40515480532031203210425140513180815021506520)) = box36653_15_gram495_run0 := by decide +kernel

private def box36653_15_gram495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram495_run0.bind (run row36653Orientation.signs 3 0x405154805320))).map Grid.toRows)
private def box36653_15_gram495_run8 : Option (Grid 11) := box36653_15_gram495_run8Rows.map Grid.ofRows
private theorem box36653_15_gram495_run8_eq : (box36653_15_gram495_run0.bind (run row36653Orientation.signs 3 0x405154805320)) = box36653_15_gram495_run8 := by decide +kernel

private theorem box36653_15_gram495_run : box36653_15_gram489_right.bind (run row36653Orientation.signs 11 0x40515480532031203210425140513180815021506520) = box36653_15_gram495_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x40515480532031203210425140513180815021506520 box36653_15_gram495_run0_eq (box36653_15_gram495_run8_eq)

private def box36653_15_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram495_run8 0 0 0 8 (90587810997658) false).map Grid.toRows)
private def box36653_15_gram495_left : Option (Grid 11) := box36653_15_gram495_leftRows.map Grid.ofRows
private theorem box36653_15_gram495_left_eq : splitChild? row36653Orientation.signs box36653_15_gram495_run8 0 0 0 8 (90587810997658) false = box36653_15_gram495_left := by decide +kernel

private def box36653_15_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram495_run8 0 0 0 8 (90587810997658) true).map Grid.toRows)
private def box36653_15_gram495_right : Option (Grid 11) := box36653_15_gram495_rightRows.map Grid.ofRows
private theorem box36653_15_gram495_right_eq : splitChild? row36653Orientation.signs box36653_15_gram495_run8 0 0 0 8 (90587810997658) true = box36653_15_gram495_right := by decide +kernel

private def box36653_15_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram495_left.bind (run row36653Orientation.signs 8 0x61846453543143804051543143806520612060324051543153804380531032104051548031808150))).map Grid.toRows)
private def box36653_15_gram496_run0 : Option (Grid 11) := box36653_15_gram496_run0Rows.map Grid.ofRows
private theorem box36653_15_gram496_run0_eq : (box36653_15_gram495_left.bind (run row36653Orientation.signs 8 0x61846453543143804051543143806520612060324051543153804380531032104051548031808150)) = box36653_15_gram496_run0 := by decide +kernel

private def box36653_15_gram496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram496_run0.bind (run row36653Orientation.signs 8 0x618464535431438040515431438065206120603240515431))).map Grid.toRows)
private def box36653_15_gram496_run8 : Option (Grid 11) := box36653_15_gram496_run8Rows.map Grid.ofRows
private theorem box36653_15_gram496_run8_eq : (box36653_15_gram496_run0.bind (run row36653Orientation.signs 8 0x618464535431438040515431438065206120603240515431)) = box36653_15_gram496_run8 := by decide +kernel

private def box36653_15_gram496_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram496_run8.bind (run row36653Orientation.signs 4 0x6184645354314380))).map Grid.toRows)
private def box36653_15_gram496_run16 : Option (Grid 11) := box36653_15_gram496_run16Rows.map Grid.ofRows
private theorem box36653_15_gram496_run16_eq : (box36653_15_gram496_run8.bind (run row36653Orientation.signs 4 0x6184645354314380)) = box36653_15_gram496_run16 := by decide +kernel

private theorem box36653_15_gram496_run : box36653_15_gram495_left.bind (run row36653Orientation.signs 20 0x61846453543143804051543143806520612060324051543153804380531032104051548031808150) = box36653_15_gram496_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x61846453543143804051543143806520612060324051543153804380531032104051548031808150 box36653_15_gram496_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x618464535431438040515431438065206120603240515431 box36653_15_gram496_run8_eq (box36653_15_gram496_run16_eq))

private def box36653_15_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram496_run16 0 0 5 8 (-90587810997658) false).map Grid.toRows)
private def box36653_15_gram496_left : Option (Grid 11) := box36653_15_gram496_leftRows.map Grid.ofRows
private theorem box36653_15_gram496_left_eq : splitChild? row36653Orientation.signs box36653_15_gram496_run16 0 0 5 8 (-90587810997658) false = box36653_15_gram496_left := by decide +kernel

private def box36653_15_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram496_run16 0 0 5 8 (-90587810997658) true).map Grid.toRows)
private def box36653_15_gram496_right : Option (Grid 11) := box36653_15_gram496_rightRows.map Grid.ofRows
private theorem box36653_15_gram496_right_eq : splitChild? row36653Orientation.signs box36653_15_gram496_run16 0 0 5 8 (-90587810997658) true = box36653_15_gram496_right := by decide +kernel

private def box36653_15_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram496_left.bind (run row36653Orientation.signs 8 0x61206184608440636453605240516531543143214380652053a8428640856184a3546052405164315431423165805380318082508150))).map Grid.toRows)
private def box36653_15_gram497_run0 : Option (Grid 11) := box36653_15_gram497_run0Rows.map Grid.ofRows
private theorem box36653_15_gram497_run0_eq : (box36653_15_gram496_left.bind (run row36653Orientation.signs 8 0x61206184608440636453605240516531543143214380652053a8428640856184a3546052405164315431423165805380318082508150)) = box36653_15_gram497_run0 := by decide +kernel

private def box36653_15_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram497_run0.bind (run row36653Orientation.signs 8 0x61206184608440636453605240516531543143214380652053a8428640856184a35460524051))).map Grid.toRows)
private def box36653_15_gram497_run8 : Option (Grid 11) := box36653_15_gram497_run8Rows.map Grid.ofRows
private theorem box36653_15_gram497_run8_eq : (box36653_15_gram497_run0.bind (run row36653Orientation.signs 8 0x61206184608440636453605240516531543143214380652053a8428640856184a35460524051)) = box36653_15_gram497_run8 := by decide +kernel

private def box36653_15_gram497_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram497_run8.bind (run row36653Orientation.signs 8 0x61206184608440636453605240516531543143214380))).map Grid.toRows)
private def box36653_15_gram497_run16 : Option (Grid 11) := box36653_15_gram497_run16Rows.map Grid.ofRows
private theorem box36653_15_gram497_run16_eq : (box36653_15_gram497_run8.bind (run row36653Orientation.signs 8 0x61206184608440636453605240516531543143214380)) = box36653_15_gram497_run16 := by decide +kernel

private def box36653_15_gram497_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram497_run16.bind (run row36653Orientation.signs 3 0x612061846084))).map Grid.toRows)
private def box36653_15_gram497_run24 : Option (Grid 11) := box36653_15_gram497_run24Rows.map Grid.ofRows
private theorem box36653_15_gram497_run24_eq : (box36653_15_gram497_run16.bind (run row36653Orientation.signs 3 0x612061846084)) = box36653_15_gram497_run24 := by decide +kernel

private theorem box36653_15_gram497_run : box36653_15_gram496_left.bind (run row36653Orientation.signs 27 0x61206184608440636453605240516531543143214380652053a8428640856184a3546052405164315431423165805380318082508150) = box36653_15_gram497_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x61206184608440636453605240516531543143214380652053a8428640856184a3546052405164315431423165805380318082508150 box36653_15_gram497_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x61206184608440636453605240516531543143214380652053a8428640856184a35460524051 box36653_15_gram497_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x61206184608440636453605240516531543143214380 box36653_15_gram497_run16_eq (box36653_15_gram497_run24_eq)))

def box36653_15_gram497 : Tree 11 := .close 27 0x61206184608440636453605240516531543143214380652053a8428640856184a3546052405164315431423165805380318082508150
private theorem box36653_15_gram497_checked : box36653_15_gram497.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram496_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram497_run (by decide +kernel)

private def box36653_15_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram496_right.bind (run row36653Orientation.signs 8 0x8164645361538143658281626152314232618241653154314321438042866184645365824081543142315380318082508150))).map Grid.toRows)
private def box36653_15_gram498_run0 : Option (Grid 11) := box36653_15_gram498_run0Rows.map Grid.ofRows
private theorem box36653_15_gram498_run0_eq : (box36653_15_gram496_right.bind (run row36653Orientation.signs 8 0x8164645361538143658281626152314232618241653154314321438042866184645365824081543142315380318082508150)) = box36653_15_gram498_run0 := by decide +kernel

private def box36653_15_gram498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram498_run0.bind (run row36653Orientation.signs 8 0x81646453615381436582816261523142326182416531543143214380428661846453))).map Grid.toRows)
private def box36653_15_gram498_run8 : Option (Grid 11) := box36653_15_gram498_run8Rows.map Grid.ofRows
private theorem box36653_15_gram498_run8_eq : (box36653_15_gram498_run0.bind (run row36653Orientation.signs 8 0x81646453615381436582816261523142326182416531543143214380428661846453)) = box36653_15_gram498_run8 := by decide +kernel

private def box36653_15_gram498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram498_run8.bind (run row36653Orientation.signs 8 0x816464536153814365828162615231423261))).map Grid.toRows)
private def box36653_15_gram498_run16 : Option (Grid 11) := box36653_15_gram498_run16Rows.map Grid.ofRows
private theorem box36653_15_gram498_run16_eq : (box36653_15_gram498_run8.bind (run row36653Orientation.signs 8 0x816464536153814365828162615231423261)) = box36653_15_gram498_run16 := by decide +kernel

private def box36653_15_gram498_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram498_run16.bind (run row36653Orientation.signs 1 0x8164))).map Grid.toRows)
private def box36653_15_gram498_run24 : Option (Grid 11) := box36653_15_gram498_run24Rows.map Grid.ofRows
private theorem box36653_15_gram498_run24_eq : (box36653_15_gram498_run16.bind (run row36653Orientation.signs 1 0x8164)) = box36653_15_gram498_run24 := by decide +kernel

private theorem box36653_15_gram498_run : box36653_15_gram496_right.bind (run row36653Orientation.signs 25 0x8164645361538143658281626152314232618241653154314321438042866184645365824081543142315380318082508150) = box36653_15_gram498_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x8164645361538143658281626152314232618241653154314321438042866184645365824081543142315380318082508150 box36653_15_gram498_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x81646453615381436582816261523142326182416531543143214380428661846453 box36653_15_gram498_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x816464536153814365828162615231423261 box36653_15_gram498_run16_eq (box36653_15_gram498_run24_eq)))

def box36653_15_gram498 : Tree 11 := .close 25 0x8164645361538143658281626152314232618241653154314321438042866184645365824081543142315380318082508150
private theorem box36653_15_gram498_checked : box36653_15_gram498.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram496_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram498_run (by decide +kernel)

def box36653_15_gram496 : Tree 11 := .split 20 0x61846453543143804051543143806520612060324051543153804380531032104051548031808150 5 8 (-90587810997658) box36653_15_gram497 box36653_15_gram498
private theorem box36653_15_gram496_checked : box36653_15_gram496.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram495_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram496_run box36653_15_gram496_left_eq box36653_15_gram496_right_eq box36653_15_gram497_checked box36653_15_gram498_checked

private def box36653_15_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram495_right.bind (run row36653Orientation.signs 8 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a354605232616531643154314231538043803260823065205320612031206184605232614051653164315431438032606520612031206184605240516431543143803260652061205310408561846483605240515431658053804380318082508150))).map Grid.toRows)
private def box36653_15_gram499_run0 : Option (Grid 11) := box36653_15_gram499_run0Rows.map Grid.ofRows
private theorem box36653_15_gram499_run0_eq : (box36653_15_gram495_right.bind (run row36653Orientation.signs 8 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a354605232616531643154314231538043803260823065205320612031206184605232614051653164315431438032606520612031206184605240516431543143803260652061205310408561846483605240515431658053804380318082508150)) = box36653_15_gram499_run0 := by decide +kernel

private def box36653_15_gram499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram499_run0.bind (run row36653Orientation.signs 8 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a3546052326165316431543142315380438032608230652053206120312061846052326140516531643154314380326065206120312061846052405164315431438032606520612053104085618464836052))).map Grid.toRows)
private def box36653_15_gram499_run8 : Option (Grid 11) := box36653_15_gram499_run8Rows.map Grid.ofRows
private theorem box36653_15_gram499_run8_eq : (box36653_15_gram499_run0.bind (run row36653Orientation.signs 8 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a3546052326165316431543142315380438032608230652053206120312061846052326140516531643154314380326065206120312061846052405164315431438032606520612053104085618464836052)) = box36653_15_gram499_run8 := by decide +kernel

private def box36653_15_gram499_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram499_run8.bind (run row36653Orientation.signs 8 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a35460523261653164315431423153804380326082306520532061203120618460523261405165316431543143803260652061203120618460524051643154314380))).map Grid.toRows)
private def box36653_15_gram499_run16 : Option (Grid 11) := box36653_15_gram499_run16Rows.map Grid.ofRows
private theorem box36653_15_gram499_run16_eq : (box36653_15_gram499_run8.bind (run row36653Orientation.signs 8 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a35460523261653164315431423153804380326082306520532061203120618460523261405165316431543143803260652061203120618460524051643154314380)) = box36653_15_gram499_run16 := by decide +kernel

private def box36653_15_gram499_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram499_run16.bind (run row36653Orientation.signs 8 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a354605232616531643154314231538043803260823065205320612031206184605232614051653164315431438032606520))).map Grid.toRows)
private def box36653_15_gram499_run24 : Option (Grid 11) := box36653_15_gram499_run24Rows.map Grid.ofRows
private theorem box36653_15_gram499_run24_eq : (box36653_15_gram499_run16.bind (run row36653Orientation.signs 8 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a354605232616531643154314231538043803260823065205320612031206184605232614051653164315431438032606520)) = box36653_15_gram499_run24 := by decide +kernel

private def box36653_15_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram499_run24.bind (run row36653Orientation.signs 8 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a3546052326165316431543142315380438032608230652053206120312061846052))).map Grid.toRows)
private def box36653_15_gram499_run32 : Option (Grid 11) := box36653_15_gram499_run32Rows.map Grid.ofRows
private theorem box36653_15_gram499_run32_eq : (box36653_15_gram499_run24.bind (run row36653Orientation.signs 8 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a3546052326165316431543142315380438032608230652053206120312061846052)) = box36653_15_gram499_run32 := by decide +kernel

private def box36653_15_gram499_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram499_run32.bind (run row36653Orientation.signs 8 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a35460523261653164315431423153804380))).map Grid.toRows)
private def box36653_15_gram499_run40 : Option (Grid 11) := box36653_15_gram499_run40Rows.map Grid.ofRows
private theorem box36653_15_gram499_run40_eq : (box36653_15_gram499_run32.bind (run row36653Orientation.signs 8 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a35460523261653164315431423153804380)) = box36653_15_gram499_run40 := by decide +kernel

private def box36653_15_gram499_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram499_run40.bind (run row36653Orientation.signs 8 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a354))).map Grid.toRows)
private def box36653_15_gram499_run48 : Option (Grid 11) := box36653_15_gram499_run48Rows.map Grid.ofRows
private theorem box36653_15_gram499_run48_eq : (box36653_15_gram499_run40.bind (run row36653Orientation.signs 8 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a354)) = box36653_15_gram499_run48 := by decide +kernel

private def box36653_15_gram499_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram499_run48.bind (run row36653Orientation.signs 8 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230))).map Grid.toRows)
private def box36653_15_gram499_run56 : Option (Grid 11) := box36653_15_gram499_run56Rows.map Grid.ofRows
private theorem box36653_15_gram499_run56_eq : (box36653_15_gram499_run48.bind (run row36653Orientation.signs 8 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230)) = box36653_15_gram499_run56 := by decide +kernel

private def box36653_15_gram499_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram499_run56.bind (run row36653Orientation.signs 8 0x40866084406360524051543143216480438032606520651053a842866184a3544063))).map Grid.toRows)
private def box36653_15_gram499_run64 : Option (Grid 11) := box36653_15_gram499_run64Rows.map Grid.ofRows
private theorem box36653_15_gram499_run64_eq : (box36653_15_gram499_run56.bind (run row36653Orientation.signs 8 0x40866084406360524051543143216480438032606520651053a842866184a3544063)) = box36653_15_gram499_run64 := by decide +kernel

private def box36653_15_gram499_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram499_run64.bind (run row36653Orientation.signs 8 0x408660844063605240515431432164804380))).map Grid.toRows)
private def box36653_15_gram499_run72 : Option (Grid 11) := box36653_15_gram499_run72Rows.map Grid.ofRows
private theorem box36653_15_gram499_run72_eq : (box36653_15_gram499_run64.bind (run row36653Orientation.signs 8 0x408660844063605240515431432164804380)) = box36653_15_gram499_run72 := by decide +kernel

private def box36653_15_gram499_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram499_run72.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_15_gram499_run80 : Option (Grid 11) := box36653_15_gram499_run80Rows.map Grid.ofRows
private theorem box36653_15_gram499_run80_eq : (box36653_15_gram499_run72.bind (run row36653Orientation.signs 1 0x4086)) = box36653_15_gram499_run80 := by decide +kernel

private theorem box36653_15_gram499_run : box36653_15_gram495_right.bind (run row36653Orientation.signs 81 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a354605232616531643154314231538043803260823065205320612031206184605232614051653164315431438032606520612031206184605240516431543143803260652061205310408561846483605240515431658053804380318082508150) = box36653_15_gram499_run80 :=
  run_from_eq row36653Orientation.signs 8 73 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a354605232616531643154314231538043803260823065205320612031206184605232614051653164315431438032606520612031206184605240516431543143803260652061205310408561846483605240515431658053804380318082508150 box36653_15_gram499_run0_eq (run_from_eq row36653Orientation.signs 8 65 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a3546052326165316431543142315380438032608230652053206120312061846052326140516531643154314380326065206120312061846052405164315431438032606520612053104085618464836052 box36653_15_gram499_run8_eq (run_from_eq row36653Orientation.signs 8 57 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a35460523261653164315431423153804380326082306520532061203120618460523261405165316431543143803260652061203120618460524051643154314380 box36653_15_gram499_run16_eq (run_from_eq row36653Orientation.signs 8 49 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a354605232616531643154314231538043803260823065205320612031206184605232614051653164315431438032606520 box36653_15_gram499_run24_eq (run_from_eq row36653Orientation.signs 8 41 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a3546052326165316431543142315380438032608230652053206120312061846052 box36653_15_gram499_run32_eq (run_from_eq row36653Orientation.signs 8 33 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a35460523261653164315431423153804380 box36653_15_gram499_run40_eq (run_from_eq row36653Orientation.signs 8 25 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a354 box36653_15_gram499_run48_eq (run_from_eq row36653Orientation.signs 8 17 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230 box36653_15_gram499_run56_eq (run_from_eq row36653Orientation.signs 8 9 0x40866084406360524051543143216480438032606520651053a842866184a3544063 box36653_15_gram499_run64_eq (run_from_eq row36653Orientation.signs 8 1 0x408660844063605240515431432164804380 box36653_15_gram499_run72_eq (box36653_15_gram499_run80_eq))))))))))

def box36653_15_gram499 : Tree 11 := .close 81 0x40866084406360524051543143216480438032606520651053a842866184a354406360523261405165316431543143218230652053206120312053a842866184a354605232616531643154314231538043803260823065205320612031206184605232614051653164315431438032606520612031206184605240516431543143803260652061205310408561846483605240515431658053804380318082508150
private theorem box36653_15_gram499_checked : box36653_15_gram499.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram495_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram499_run (by decide +kernel)

def box36653_15_gram495 : Tree 11 := .split 11 0x40515480532031203210425140513180815021506520 0 8 (90587810997658) box36653_15_gram496 box36653_15_gram499
private theorem box36653_15_gram495_checked : box36653_15_gram495.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram489_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram495_run box36653_15_gram495_left_eq box36653_15_gram495_right_eq box36653_15_gram496_checked box36653_15_gram499_checked

def box36653_15_gram489 : Tree 11 := .split 0 0x0 0 5 (188816934543098) box36653_15_gram490 box36653_15_gram495
private theorem box36653_15_gram489_checked : box36653_15_gram489.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram488_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram489_run box36653_15_gram489_left_eq box36653_15_gram489_right_eq box36653_15_gram490_checked box36653_15_gram495_checked

private theorem box36653_15_gram500_run : box36653_15_gram488_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram488_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram488_right

private def box36653_15_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram488_right 0 0 0 5 (188816934543098) false).map Grid.toRows)
private def box36653_15_gram500_left : Option (Grid 11) := box36653_15_gram500_leftRows.map Grid.ofRows
private theorem box36653_15_gram500_left_eq : splitChild? row36653Orientation.signs box36653_15_gram488_right 0 0 0 5 (188816934543098) false = box36653_15_gram500_left := by decide +kernel

private def box36653_15_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram488_right 0 0 0 5 (188816934543098) true).map Grid.toRows)
private def box36653_15_gram500_right : Option (Grid 11) := box36653_15_gram500_rightRows.map Grid.ofRows
private theorem box36653_15_gram500_right_eq : splitChild? row36653Orientation.signs box36653_15_gram488_right 0 0 0 5 (188816934543098) true = box36653_15_gram500_right := by decide +kernel

private def box36653_15_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram500_left.bind (run row36653Orientation.signs 8 0x4251405154a161205310a185318081502150))).map Grid.toRows)
private def box36653_15_gram501_run0 : Option (Grid 11) := box36653_15_gram501_run0Rows.map Grid.ofRows
private theorem box36653_15_gram501_run0_eq : (box36653_15_gram500_left.bind (run row36653Orientation.signs 8 0x4251405154a161205310a185318081502150)) = box36653_15_gram501_run0 := by decide +kernel

private def box36653_15_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram501_run0.bind (run row36653Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36653_15_gram501_run8 : Option (Grid 11) := box36653_15_gram501_run8Rows.map Grid.ofRows
private theorem box36653_15_gram501_run8_eq : (box36653_15_gram501_run0.bind (run row36653Orientation.signs 1 0x4251)) = box36653_15_gram501_run8 := by decide +kernel

private theorem box36653_15_gram501_run : box36653_15_gram500_left.bind (run row36653Orientation.signs 9 0x4251405154a161205310a185318081502150) = box36653_15_gram501_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x4251405154a161205310a185318081502150 box36653_15_gram501_run0_eq (box36653_15_gram501_run8_eq)

private def box36653_15_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram501_run8 0 0 0 8 (90587810997658) false).map Grid.toRows)
private def box36653_15_gram501_left : Option (Grid 11) := box36653_15_gram501_leftRows.map Grid.ofRows
private theorem box36653_15_gram501_left_eq : splitChild? row36653Orientation.signs box36653_15_gram501_run8 0 0 0 8 (90587810997658) false = box36653_15_gram501_left := by decide +kernel

private def box36653_15_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram501_run8 0 0 0 8 (90587810997658) true).map Grid.toRows)
private def box36653_15_gram501_right : Option (Grid 11) := box36653_15_gram501_rightRows.map Grid.ofRows
private theorem box36653_15_gram501_right_eq : splitChild? row36653Orientation.signs box36653_15_gram501_run8 0 0 0 8 (90587810997658) true = box36653_15_gram501_right := by decide +kernel

private def box36653_15_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram501_left.bind (run row36653Orientation.signs 8 0x4320431040a6a685a0836582314260324051824132414231a3404286a08554636453a052326143803210a285618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_15_gram502_run0 : Option (Grid 11) := box36653_15_gram502_run0Rows.map Grid.ofRows
private theorem box36653_15_gram502_run0_eq : (box36653_15_gram501_left.bind (run row36653Orientation.signs 8 0x4320431040a6a685a0836582314260324051824132414231a3404286a08554636453a052326143803210a285618464536582408153804380318082508150)) = box36653_15_gram502_run0 := by decide +kernel

private def box36653_15_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram502_run0.bind (run row36653Orientation.signs 8 0x4320431040a6a685a0836582314260324051824132414231a3404286a08554636453a052326143803210a2856184))).map Grid.toRows)
private def box36653_15_gram502_run8 : Option (Grid 11) := box36653_15_gram502_run8Rows.map Grid.ofRows
private theorem box36653_15_gram502_run8_eq : (box36653_15_gram502_run0.bind (run row36653Orientation.signs 8 0x4320431040a6a685a0836582314260324051824132414231a3404286a08554636453a052326143803210a2856184)) = box36653_15_gram502_run8 := by decide +kernel

private def box36653_15_gram502_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram502_run8.bind (run row36653Orientation.signs 8 0x4320431040a6a685a0836582314260324051824132414231a3404286a085))).map Grid.toRows)
private def box36653_15_gram502_run16 : Option (Grid 11) := box36653_15_gram502_run16Rows.map Grid.ofRows
private theorem box36653_15_gram502_run16_eq : (box36653_15_gram502_run8.bind (run row36653Orientation.signs 8 0x4320431040a6a685a0836582314260324051824132414231a3404286a085)) = box36653_15_gram502_run16 := by decide +kernel

private def box36653_15_gram502_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram502_run16.bind (run row36653Orientation.signs 7 0x4320431040a6a685a08365823142))).map Grid.toRows)
private def box36653_15_gram502_run24 : Option (Grid 11) := box36653_15_gram502_run24Rows.map Grid.ofRows
private theorem box36653_15_gram502_run24_eq : (box36653_15_gram502_run16.bind (run row36653Orientation.signs 7 0x4320431040a6a685a08365823142)) = box36653_15_gram502_run24 := by decide +kernel

private theorem box36653_15_gram502_run : box36653_15_gram501_left.bind (run row36653Orientation.signs 31 0x4320431040a6a685a0836582314260324051824132414231a3404286a08554636453a052326143803210a285618464536582408153804380318082508150) = box36653_15_gram502_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x4320431040a6a685a0836582314260324051824132414231a3404286a08554636453a052326143803210a285618464536582408153804380318082508150 box36653_15_gram502_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x4320431040a6a685a0836582314260324051824132414231a3404286a08554636453a052326143803210a2856184 box36653_15_gram502_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x4320431040a6a685a0836582314260324051824132414231a3404286a085 box36653_15_gram502_run16_eq (box36653_15_gram502_run24_eq)))

def box36653_15_gram502 : Tree 11 := .close 31 0x4320431040a6a685a0836582314260324051824132414231a3404286a08554636453a052326143803210a285618464536582408153804380318082508150
private theorem box36653_15_gram502_checked : box36653_15_gram502.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram501_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram502_run (by decide +kernel)

private def box36653_15_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram501_right.bind (run row36653Orientation.signs 8 0x615361436582314282414321428661846453658282413241423143803210428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_15_gram503_run0 : Option (Grid 11) := box36653_15_gram503_run0Rows.map Grid.ofRows
private theorem box36653_15_gram503_run0_eq : (box36653_15_gram501_right.bind (run row36653Orientation.signs 8 0x615361436582314282414321428661846453658282413241423143803210428664536582408153804380318082508150)) = box36653_15_gram503_run0 := by decide +kernel

private def box36653_15_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram503_run0.bind (run row36653Orientation.signs 8 0x6153614365823142824143214286618464536582824132414231438032104286))).map Grid.toRows)
private def box36653_15_gram503_run8 : Option (Grid 11) := box36653_15_gram503_run8Rows.map Grid.ofRows
private theorem box36653_15_gram503_run8_eq : (box36653_15_gram503_run0.bind (run row36653Orientation.signs 8 0x6153614365823142824143214286618464536582824132414231438032104286)) = box36653_15_gram503_run8 := by decide +kernel

private def box36653_15_gram503_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram503_run8.bind (run row36653Orientation.signs 8 0x61536143658231428241432142866184))).map Grid.toRows)
private def box36653_15_gram503_run16 : Option (Grid 11) := box36653_15_gram503_run16Rows.map Grid.ofRows
private theorem box36653_15_gram503_run16_eq : (box36653_15_gram503_run8.bind (run row36653Orientation.signs 8 0x61536143658231428241432142866184)) = box36653_15_gram503_run16 := by decide +kernel

private theorem box36653_15_gram503_run : box36653_15_gram501_right.bind (run row36653Orientation.signs 24 0x615361436582314282414321428661846453658282413241423143803210428664536582408153804380318082508150) = box36653_15_gram503_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x615361436582314282414321428661846453658282413241423143803210428664536582408153804380318082508150 box36653_15_gram503_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x6153614365823142824143214286618464536582824132414231438032104286 box36653_15_gram503_run8_eq (box36653_15_gram503_run16_eq))

def box36653_15_gram503 : Tree 11 := .close 24 0x615361436582314282414321428661846453658282413241423143803210428664536582408153804380318082508150
private theorem box36653_15_gram503_checked : box36653_15_gram503.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram501_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram503_run (by decide +kernel)

def box36653_15_gram501 : Tree 11 := .split 9 0x4251405154a161205310a185318081502150 0 8 (90587810997658) box36653_15_gram502 box36653_15_gram503
private theorem box36653_15_gram501_checked : box36653_15_gram501.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram500_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram501_run box36653_15_gram501_left_eq box36653_15_gram501_right_eq box36653_15_gram502_checked box36653_15_gram503_checked

private def box36653_15_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram500_right.bind (run row36653Orientation.signs 5 0x42515310318081502150))).map Grid.toRows)
private def box36653_15_gram504_run0 : Option (Grid 11) := box36653_15_gram504_run0Rows.map Grid.ofRows
private theorem box36653_15_gram504_run0_eq : (box36653_15_gram500_right.bind (run row36653Orientation.signs 5 0x42515310318081502150)) = box36653_15_gram504_run0 := by decide +kernel

private theorem box36653_15_gram504_run : box36653_15_gram500_right.bind (run row36653Orientation.signs 5 0x42515310318081502150) = box36653_15_gram504_run0 :=
  box36653_15_gram504_run0_eq

private def box36653_15_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram504_run0 0 0 0 8 (90587810997658) false).map Grid.toRows)
private def box36653_15_gram504_left : Option (Grid 11) := box36653_15_gram504_leftRows.map Grid.ofRows
private theorem box36653_15_gram504_left_eq : splitChild? row36653Orientation.signs box36653_15_gram504_run0 0 0 0 8 (90587810997658) false = box36653_15_gram504_left := by decide +kernel

private def box36653_15_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram504_run0 0 0 0 8 (90587810997658) true).map Grid.toRows)
private def box36653_15_gram504_right : Option (Grid 11) := box36653_15_gram504_rightRows.map Grid.ofRows
private theorem box36653_15_gram504_right_eq : splitChild? row36653Orientation.signs box36653_15_gram504_run0 0 0 0 8 (90587810997658) true = box36653_15_gram504_right := by decide +kernel

private def box36653_15_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram504_left.bind (run row36653Orientation.signs 4 0x6120438040818150))).map Grid.toRows)
private def box36653_15_gram505_run0 : Option (Grid 11) := box36653_15_gram505_run0Rows.map Grid.ofRows
private theorem box36653_15_gram505_run0_eq : (box36653_15_gram504_left.bind (run row36653Orientation.signs 4 0x6120438040818150)) = box36653_15_gram505_run0 := by decide +kernel

private theorem box36653_15_gram505_run : box36653_15_gram504_left.bind (run row36653Orientation.signs 4 0x6120438040818150) = box36653_15_gram505_run0 :=
  box36653_15_gram505_run0_eq

private def box36653_15_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram505_run0 0 0 5 8 (-66030530111298) false).map Grid.toRows)
private def box36653_15_gram505_left : Option (Grid 11) := box36653_15_gram505_leftRows.map Grid.ofRows
private theorem box36653_15_gram505_left_eq : splitChild? row36653Orientation.signs box36653_15_gram505_run0 0 0 5 8 (-66030530111298) false = box36653_15_gram505_left := by decide +kernel

private def box36653_15_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram505_run0 0 0 5 8 (-66030530111298) true).map Grid.toRows)
private def box36653_15_gram505_right : Option (Grid 11) := box36653_15_gram505_rightRows.map Grid.ofRows
private theorem box36653_15_gram505_right_eq : splitChild? row36653Orientation.signs box36653_15_gram505_run0 0 0 5 8 (-66030530111298) true = box36653_15_gram505_right := by decide +kernel

private def box36653_15_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram505_left.bind (run row36653Orientation.signs 8 0x10656184608464536582816261526052824165314231548043804286618464536153658240815380318082508150))).map Grid.toRows)
private def box36653_15_gram506_run0 : Option (Grid 11) := box36653_15_gram506_run0Rows.map Grid.ofRows
private theorem box36653_15_gram506_run0_eq : (box36653_15_gram505_left.bind (run row36653Orientation.signs 8 0x10656184608464536582816261526052824165314231548043804286618464536153658240815380318082508150)) = box36653_15_gram506_run0 := by decide +kernel

private def box36653_15_gram506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram506_run0.bind (run row36653Orientation.signs 8 0x106561846084645365828162615260528241653142315480438042866184))).map Grid.toRows)
private def box36653_15_gram506_run8 : Option (Grid 11) := box36653_15_gram506_run8Rows.map Grid.ofRows
private theorem box36653_15_gram506_run8_eq : (box36653_15_gram506_run0.bind (run row36653Orientation.signs 8 0x106561846084645365828162615260528241653142315480438042866184)) = box36653_15_gram506_run8 := by decide +kernel

private def box36653_15_gram506_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram506_run8.bind (run row36653Orientation.signs 7 0x1065618460846453658281626152))).map Grid.toRows)
private def box36653_15_gram506_run16 : Option (Grid 11) := box36653_15_gram506_run16Rows.map Grid.ofRows
private theorem box36653_15_gram506_run16_eq : (box36653_15_gram506_run8.bind (run row36653Orientation.signs 7 0x1065618460846453658281626152)) = box36653_15_gram506_run16 := by decide +kernel

private theorem box36653_15_gram506_run : box36653_15_gram505_left.bind (run row36653Orientation.signs 23 0x10656184608464536582816261526052824165314231548043804286618464536153658240815380318082508150) = box36653_15_gram506_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x10656184608464536582816261526052824165314231548043804286618464536153658240815380318082508150 box36653_15_gram506_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x106561846084645365828162615260528241653142315480438042866184 box36653_15_gram506_run8_eq (box36653_15_gram506_run16_eq))

def box36653_15_gram506 : Tree 11 := .close 23 0x10656184608464536582816261526052824165314231548043804286618464536153658240815380318082508150
private theorem box36653_15_gram506_checked : box36653_15_gram506.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram505_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram506_run (by decide +kernel)

private def box36653_15_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram505_right.bind (run row36653Orientation.signs 8 0x108440834382814242a14051a2418241324142314380542032104286a285a1856453658240815380318082508150))).map Grid.toRows)
private def box36653_15_gram507_run0 : Option (Grid 11) := box36653_15_gram507_run0Rows.map Grid.ofRows
private theorem box36653_15_gram507_run0_eq : (box36653_15_gram505_right.bind (run row36653Orientation.signs 8 0x108440834382814242a14051a2418241324142314380542032104286a285a1856453658240815380318082508150)) = box36653_15_gram507_run0 := by decide +kernel

private def box36653_15_gram507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram507_run0.bind (run row36653Orientation.signs 8 0x108440834382814242a14051a2418241324142314380542032104286a285))).map Grid.toRows)
private def box36653_15_gram507_run8 : Option (Grid 11) := box36653_15_gram507_run8Rows.map Grid.ofRows
private theorem box36653_15_gram507_run8_eq : (box36653_15_gram507_run0.bind (run row36653Orientation.signs 8 0x108440834382814242a14051a2418241324142314380542032104286a285)) = box36653_15_gram507_run8 := by decide +kernel

private def box36653_15_gram507_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram507_run8.bind (run row36653Orientation.signs 7 0x108440834382814242a14051a241))).map Grid.toRows)
private def box36653_15_gram507_run16 : Option (Grid 11) := box36653_15_gram507_run16Rows.map Grid.ofRows
private theorem box36653_15_gram507_run16_eq : (box36653_15_gram507_run8.bind (run row36653Orientation.signs 7 0x108440834382814242a14051a241)) = box36653_15_gram507_run16 := by decide +kernel

private theorem box36653_15_gram507_run : box36653_15_gram505_right.bind (run row36653Orientation.signs 23 0x108440834382814242a14051a2418241324142314380542032104286a285a1856453658240815380318082508150) = box36653_15_gram507_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x108440834382814242a14051a2418241324142314380542032104286a285a1856453658240815380318082508150 box36653_15_gram507_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x108440834382814242a14051a2418241324142314380542032104286a285 box36653_15_gram507_run8_eq (box36653_15_gram507_run16_eq))

def box36653_15_gram507 : Tree 11 := .close 23 0x108440834382814242a14051a2418241324142314380542032104286a285a1856453658240815380318082508150
private theorem box36653_15_gram507_checked : box36653_15_gram507.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram505_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram507_run (by decide +kernel)

def box36653_15_gram505 : Tree 11 := .split 4 0x6120438040818150 5 8 (-66030530111298) box36653_15_gram506 box36653_15_gram507
private theorem box36653_15_gram505_checked : box36653_15_gram505.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram504_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram505_run box36653_15_gram505_left_eq box36653_15_gram505_right_eq box36653_15_gram506_checked box36653_15_gram507_checked

private def box36653_15_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram504_right.bind (run row36653Orientation.signs 4 0x4380405132103180))).map Grid.toRows)
private def box36653_15_gram508_run0 : Option (Grid 11) := box36653_15_gram508_run0Rows.map Grid.ofRows
private theorem box36653_15_gram508_run0_eq : (box36653_15_gram504_right.bind (run row36653Orientation.signs 4 0x4380405132103180)) = box36653_15_gram508_run0 := by decide +kernel

private theorem box36653_15_gram508_run : box36653_15_gram504_right.bind (run row36653Orientation.signs 4 0x4380405132103180) = box36653_15_gram508_run0 :=
  box36653_15_gram508_run0_eq

private def box36653_15_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram508_run0 0 0 5 8 (-66030530111298) false).map Grid.toRows)
private def box36653_15_gram508_left : Option (Grid 11) := box36653_15_gram508_leftRows.map Grid.ofRows
private theorem box36653_15_gram508_left_eq : splitChild? row36653Orientation.signs box36653_15_gram508_run0 0 0 5 8 (-66030530111298) false = box36653_15_gram508_left := by decide +kernel

private def box36653_15_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram508_run0 0 0 5 8 (-66030530111298) true).map Grid.toRows)
private def box36653_15_gram508_right : Option (Grid 11) := box36653_15_gram508_rightRows.map Grid.ofRows
private theorem box36653_15_gram508_right_eq : splitChild? row36653Orientation.signs box36653_15_gram508_run0 0 0 5 8 (-66030530111298) true = box36653_15_gram508_right := by decide +kernel

private def box36653_15_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram508_left.bind (run row36653Orientation.signs 8 0x6153658261523142824143214286618464536582543142315380318082508150))).map Grid.toRows)
private def box36653_15_gram509_run0 : Option (Grid 11) := box36653_15_gram509_run0Rows.map Grid.ofRows
private theorem box36653_15_gram509_run0_eq : (box36653_15_gram508_left.bind (run row36653Orientation.signs 8 0x6153658261523142824143214286618464536582543142315380318082508150)) = box36653_15_gram509_run0 := by decide +kernel

private def box36653_15_gram509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram509_run0.bind (run row36653Orientation.signs 8 0x61536582615231428241432142866184))).map Grid.toRows)
private def box36653_15_gram509_run8 : Option (Grid 11) := box36653_15_gram509_run8Rows.map Grid.ofRows
private theorem box36653_15_gram509_run8_eq : (box36653_15_gram509_run0.bind (run row36653Orientation.signs 8 0x61536582615231428241432142866184)) = box36653_15_gram509_run8 := by decide +kernel

private theorem box36653_15_gram509_run : box36653_15_gram508_left.bind (run row36653Orientation.signs 16 0x6153658261523142824143214286618464536582543142315380318082508150) = box36653_15_gram509_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x6153658261523142824143214286618464536582543142315380318082508150 box36653_15_gram509_run0_eq (box36653_15_gram509_run8_eq)

def box36653_15_gram509 : Tree 11 := .close 16 0x6153658261523142824143214286618464536582543142315380318082508150
private theorem box36653_15_gram509_checked : box36653_15_gram509.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram508_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram509_run (by decide +kernel)

private def box36653_15_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram508_right.bind (run row36653Orientation.signs 8 0x4032405132414321438054204286645365824081543142315380318082508150))).map Grid.toRows)
private def box36653_15_gram510_run0 : Option (Grid 11) := box36653_15_gram510_run0Rows.map Grid.ofRows
private theorem box36653_15_gram510_run0_eq : (box36653_15_gram508_right.bind (run row36653Orientation.signs 8 0x4032405132414321438054204286645365824081543142315380318082508150)) = box36653_15_gram510_run0 := by decide +kernel

private def box36653_15_gram510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram510_run0.bind (run row36653Orientation.signs 8 0x40324051324143214380542042866453))).map Grid.toRows)
private def box36653_15_gram510_run8 : Option (Grid 11) := box36653_15_gram510_run8Rows.map Grid.ofRows
private theorem box36653_15_gram510_run8_eq : (box36653_15_gram510_run0.bind (run row36653Orientation.signs 8 0x40324051324143214380542042866453)) = box36653_15_gram510_run8 := by decide +kernel

private theorem box36653_15_gram510_run : box36653_15_gram508_right.bind (run row36653Orientation.signs 16 0x4032405132414321438054204286645365824081543142315380318082508150) = box36653_15_gram510_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x4032405132414321438054204286645365824081543142315380318082508150 box36653_15_gram510_run0_eq (box36653_15_gram510_run8_eq)

def box36653_15_gram510 : Tree 11 := .close 16 0x4032405132414321438054204286645365824081543142315380318082508150
private theorem box36653_15_gram510_checked : box36653_15_gram510.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram508_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram510_run (by decide +kernel)

def box36653_15_gram508 : Tree 11 := .split 4 0x4380405132103180 5 8 (-66030530111298) box36653_15_gram509 box36653_15_gram510
private theorem box36653_15_gram508_checked : box36653_15_gram508.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram504_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram508_run box36653_15_gram508_left_eq box36653_15_gram508_right_eq box36653_15_gram509_checked box36653_15_gram510_checked

def box36653_15_gram504 : Tree 11 := .split 5 0x42515310318081502150 0 8 (90587810997658) box36653_15_gram505 box36653_15_gram508
private theorem box36653_15_gram504_checked : box36653_15_gram504.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram500_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram504_run box36653_15_gram504_left_eq box36653_15_gram504_right_eq box36653_15_gram505_checked box36653_15_gram508_checked

def box36653_15_gram500 : Tree 11 := .split 0 0x0 0 5 (188816934543098) box36653_15_gram501 box36653_15_gram504
private theorem box36653_15_gram500_checked : box36653_15_gram500.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram488_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram500_run box36653_15_gram500_left_eq box36653_15_gram500_right_eq box36653_15_gram501_checked box36653_15_gram504_checked

def box36653_15_gram488 : Tree 11 := .split 0 0x0 5 8 (-78309170554478) box36653_15_gram489 box36653_15_gram500
theorem box36653_15_gram488_checked : box36653_15_gram488.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram466_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram488_run box36653_15_gram488_left_eq box36653_15_gram488_right_eq box36653_15_gram489_checked box36653_15_gram500_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
