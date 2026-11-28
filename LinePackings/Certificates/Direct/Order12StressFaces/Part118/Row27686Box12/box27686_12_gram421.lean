module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram297_right.bind (run row27686Orientation.signs 7 0x2130321021733270a173a3717031))).map Grid.toRows)
private def box27686_12_gram421_run0 : Option (Grid 12) := box27686_12_gram421_run0Rows.map Grid.ofRows
private theorem box27686_12_gram421_run0_eq : (box27686_12_gram297_right.bind (run row27686Orientation.signs 7 0x2130321021733270a173a3717031)) = box27686_12_gram421_run0 := by decide +kernel

private theorem box27686_12_gram421_run : box27686_12_gram297_right.bind (run row27686Orientation.signs 7 0x2130321021733270a173a3717031) = box27686_12_gram421_run0 :=
  box27686_12_gram421_run0_eq

private def box27686_12_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram421_run0 0 0 1 10 (145276282750776) false).map Grid.toRows)
private def box27686_12_gram421_left : Option (Grid 12) := box27686_12_gram421_leftRows.map Grid.ofRows
private theorem box27686_12_gram421_left_eq : splitChild? row27686Orientation.signs box27686_12_gram421_run0 0 0 1 10 (145276282750776) false = box27686_12_gram421_left := by decide +kernel

private def box27686_12_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram421_run0 0 0 1 10 (145276282750776) true).map Grid.toRows)
private def box27686_12_gram421_right : Option (Grid 12) := box27686_12_gram421_rightRows.map Grid.ofRows
private theorem box27686_12_gram421_right_eq : splitChild? row27686Orientation.signs box27686_12_gram421_run0 0 0 1 10 (145276282750776) true = box27686_12_gram421_right := by decide +kernel

private def box27686_12_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram421_left.bind (run row27686Orientation.signs 15 0x2173713275a1213032102173213032102173213032102173213032102173))).map Grid.toRows)
private def box27686_12_gram422_run0 : Option (Grid 12) := box27686_12_gram422_run0Rows.map Grid.ofRows
private theorem box27686_12_gram422_run0_eq : (box27686_12_gram421_left.bind (run row27686Orientation.signs 15 0x2173713275a1213032102173213032102173213032102173213032102173)) = box27686_12_gram422_run0 := by decide +kernel

private theorem box27686_12_gram422_run : box27686_12_gram421_left.bind (run row27686Orientation.signs 15 0x2173713275a1213032102173213032102173213032102173213032102173) = box27686_12_gram422_run0 :=
  box27686_12_gram422_run0_eq

private def box27686_12_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram422_run0 0 0 3 7 (-8525892732720) false).map Grid.toRows)
private def box27686_12_gram422_left : Option (Grid 12) := box27686_12_gram422_leftRows.map Grid.ofRows
private theorem box27686_12_gram422_left_eq : splitChild? row27686Orientation.signs box27686_12_gram422_run0 0 0 3 7 (-8525892732720) false = box27686_12_gram422_left := by decide +kernel

private def box27686_12_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram422_run0 0 0 3 7 (-8525892732720) true).map Grid.toRows)
private def box27686_12_gram422_right : Option (Grid 12) := box27686_12_gram422_rightRows.map Grid.ofRows
private theorem box27686_12_gram422_right_eq : splitChild? row27686Orientation.signs box27686_12_gram422_run0 0 0 3 7 (-8525892732720) true = box27686_12_gram422_right := by decide +kernel

private def box27686_12_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram422_left.bind (run row27686Orientation.signs 32 0x7653637276915371976197317621732163219140213096103210617575a321739143607276327132a371537143717031403176217321632121303210617575a32173615276327132a37153714371732163212130321052732173765363726152713275a1732163212130321043a752732173713275a1a4715371732121303210))).map Grid.toRows)
private def box27686_12_gram423_run0 : Option (Grid 12) := box27686_12_gram423_run0Rows.map Grid.ofRows
private theorem box27686_12_gram423_run0_eq : (box27686_12_gram422_left.bind (run row27686Orientation.signs 32 0x7653637276915371976197317621732163219140213096103210617575a321739143607276327132a371537143717031403176217321632121303210617575a32173615276327132a37153714371732163212130321052732173765363726152713275a1732163212130321043a752732173713275a1a4715371732121303210)) = box27686_12_gram423_run0 := by decide +kernel

private def box27686_12_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram423_run0.bind (run row27686Orientation.signs 32 0x7653637276915371976197317621732163219140213096103210617575a321739143607276327132a371537143717031403176217321632121303210617575a3))).map Grid.toRows)
private def box27686_12_gram423_run32 : Option (Grid 12) := box27686_12_gram423_run32Rows.map Grid.ofRows
private theorem box27686_12_gram423_run32_eq : (box27686_12_gram423_run0.bind (run row27686Orientation.signs 32 0x7653637276915371976197317621732163219140213096103210617575a321739143607276327132a371537143717031403176217321632121303210617575a3)) = box27686_12_gram423_run32 := by decide +kernel

private theorem box27686_12_gram423_run : box27686_12_gram422_left.bind (run row27686Orientation.signs 64 0x7653637276915371976197317621732163219140213096103210617575a321739143607276327132a371537143717031403176217321632121303210617575a32173615276327132a37153714371732163212130321052732173765363726152713275a1732163212130321043a752732173713275a1a4715371732121303210) = box27686_12_gram423_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x7653637276915371976197317621732163219140213096103210617575a321739143607276327132a371537143717031403176217321632121303210617575a32173615276327132a37153714371732163212130321052732173765363726152713275a1732163212130321043a752732173713275a1a4715371732121303210 box27686_12_gram423_run0_eq (box27686_12_gram423_run32_eq)

def box27686_12_gram423 : Tree 12 := .close 64 0x7653637276915371976197317621732163219140213096103210617575a321739143607276327132a371537143717031403176217321632121303210617575a32173615276327132a37153714371732163212130321052732173765363726152713275a1732163212130321043a752732173713275a1a4715371732121303210
private theorem box27686_12_gram423_checked : box27686_12_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram422_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram423_run (by decide +kernel)

private def box27686_12_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram422_right.bind (run row27686Orientation.signs 32 0x2130321061a587a371327032a6212130321061a5a9742173a62121303210a273217343726152973142312130321043a7527321737653637275a1a471a3715371))).map Grid.toRows)
private def box27686_12_gram424_run0 : Option (Grid 12) := box27686_12_gram424_run0Rows.map Grid.ofRows
private theorem box27686_12_gram424_run0_eq : (box27686_12_gram422_right.bind (run row27686Orientation.signs 32 0x2130321061a587a371327032a6212130321061a5a9742173a62121303210a273217343726152973142312130321043a7527321737653637275a1a471a3715371)) = box27686_12_gram424_run0 := by decide +kernel

private theorem box27686_12_gram424_run : box27686_12_gram422_right.bind (run row27686Orientation.signs 32 0x2130321061a587a371327032a6212130321061a5a9742173a62121303210a273217343726152973142312130321043a7527321737653637275a1a471a3715371) = box27686_12_gram424_run0 :=
  box27686_12_gram424_run0_eq

private def box27686_12_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram424_run0 0 0 1 10 (129201472530276) false).map Grid.toRows)
private def box27686_12_gram424_left : Option (Grid 12) := box27686_12_gram424_leftRows.map Grid.ofRows
private theorem box27686_12_gram424_left_eq : splitChild? row27686Orientation.signs box27686_12_gram424_run0 0 0 1 10 (129201472530276) false = box27686_12_gram424_left := by decide +kernel

private def box27686_12_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram424_run0 0 0 1 10 (129201472530276) true).map Grid.toRows)
private def box27686_12_gram424_right : Option (Grid 12) := box27686_12_gram424_rightRows.map Grid.ofRows
private theorem box27686_12_gram424_right_eq : splitChild? row27686Orientation.signs box27686_12_gram424_run0 0 0 1 10 (129201472530276) true = box27686_12_gram424_right := by decide +kernel

private def box27686_12_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram424_left.bind (run row27686Orientation.signs 2 0x61a5a621))).map Grid.toRows)
private def box27686_12_gram425_run0 : Option (Grid 12) := box27686_12_gram425_run0Rows.map Grid.ofRows
private theorem box27686_12_gram425_run0_eq : (box27686_12_gram424_left.bind (run row27686Orientation.signs 2 0x61a5a621)) = box27686_12_gram425_run0 := by decide +kernel

private theorem box27686_12_gram425_run : box27686_12_gram424_left.bind (run row27686Orientation.signs 2 0x61a5a621) = box27686_12_gram425_run0 :=
  box27686_12_gram425_run0_eq

private def box27686_12_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram425_run0 0 0 1 7 (-52077265374052) false).map Grid.toRows)
private def box27686_12_gram425_left : Option (Grid 12) := box27686_12_gram425_leftRows.map Grid.ofRows
private theorem box27686_12_gram425_left_eq : splitChild? row27686Orientation.signs box27686_12_gram425_run0 0 0 1 7 (-52077265374052) false = box27686_12_gram425_left := by decide +kernel

private def box27686_12_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram425_run0 0 0 1 7 (-52077265374052) true).map Grid.toRows)
private def box27686_12_gram425_right : Option (Grid 12) := box27686_12_gram425_rightRows.map Grid.ofRows
private theorem box27686_12_gram425_right_eq : splitChild? row27686Orientation.signs box27686_12_gram425_run0 0 0 1 7 (-52077265374052) true = box27686_12_gram425_right := by decide +kernel

private def box27686_12_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram425_left.bind (run row27686Orientation.signs 15 0x914061a595748573547153714031a62175a3a27387a175a1a471a3714371))).map Grid.toRows)
private def box27686_12_gram426_run0 : Option (Grid 12) := box27686_12_gram426_run0Rows.map Grid.ofRows
private theorem box27686_12_gram426_run0_eq : (box27686_12_gram425_left.bind (run row27686Orientation.signs 15 0x914061a595748573547153714031a62175a3a27387a175a1a471a3714371)) = box27686_12_gram426_run0 := by decide +kernel

private theorem box27686_12_gram426_run : box27686_12_gram425_left.bind (run row27686Orientation.signs 15 0x914061a595748573547153714031a62175a3a27387a175a1a471a3714371) = box27686_12_gram426_run0 :=
  box27686_12_gram426_run0_eq

private def box27686_12_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram426_run0 0 0 3 7 (2880687337507) false).map Grid.toRows)
private def box27686_12_gram426_left : Option (Grid 12) := box27686_12_gram426_leftRows.map Grid.ofRows
private theorem box27686_12_gram426_left_eq : splitChild? row27686Orientation.signs box27686_12_gram426_run0 0 0 3 7 (2880687337507) false = box27686_12_gram426_left := by decide +kernel

private def box27686_12_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram426_run0 0 0 3 7 (2880687337507) true).map Grid.toRows)
private def box27686_12_gram426_right : Option (Grid 12) := box27686_12_gram426_rightRows.map Grid.ofRows
private theorem box27686_12_gram426_right_eq : splitChild? row27686Orientation.signs box27686_12_gram426_run0 0 0 3 7 (2880687337507) true = box27686_12_gram426_right := by decide +kernel

private def box27686_12_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram426_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686216321984021309610321061a5849382738173217380739853954360728432703242314031a621762160212130321087a3a273827321739143a3714371))).map Grid.toRows)
private def box27686_12_gram427_run0 : Option (Grid 12) := box27686_12_gram427_run0Rows.map Grid.ofRows
private theorem box27686_12_gram427_run0_eq : (box27686_12_gram426_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686216321984021309610321061a5849382738173217380739853954360728432703242314031a621762160212130321087a3a273827321739143a3714371)) = box27686_12_gram427_run0 := by decide +kernel

private def box27686_12_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram427_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398))).map Grid.toRows)
private def box27686_12_gram427_run32 : Option (Grid 12) := box27686_12_gram427_run32Rows.map Grid.ofRows
private theorem box27686_12_gram427_run32_eq : (box27686_12_gram427_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398)) = box27686_12_gram427_run32 := by decide +kernel

private theorem box27686_12_gram427_run : box27686_12_gram426_left.bind (run row27686Orientation.signs 35 0x63b996b8b39898b686216321984021309610321061a5849382738173217380739853954360728432703242314031a621762160212130321087a3a273827321739143a3714371) = box27686_12_gram427_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x63b996b8b39898b686216321984021309610321061a5849382738173217380739853954360728432703242314031a621762160212130321087a3a273827321739143a3714371 box27686_12_gram427_run0_eq (box27686_12_gram427_run32_eq)

def box27686_12_gram427 : Tree 12 := .close 35 0x63b996b8b39898b686216321984021309610321061a5849382738173217380739853954360728432703242314031a621762160212130321087a3a273827321739143a3714371
private theorem box27686_12_gram427_checked : box27686_12_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram426_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram427_run (by decide +kernel)

private def box27686_12_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram426_right.bind (run row27686Orientation.signs 32 0x86a5a6959675a9657694957497a396a395a385a375a3a693a983a653a382967164715471826176216321a94098402130321086b963b996b8b39898b686a564a561a5849385738473a273827381732173807396718571537197314031a6217621a021984097402130321084a787a375a380a38493a2732173a0738073985395439143a37143717031))).map Grid.toRows)
private def box27686_12_gram428_run0 : Option (Grid 12) := box27686_12_gram428_run0Rows.map Grid.ofRows
private theorem box27686_12_gram428_run0_eq : (box27686_12_gram426_right.bind (run row27686Orientation.signs 32 0x86a5a6959675a9657694957497a396a395a385a375a3a693a983a653a382967164715471826176216321a94098402130321086b963b996b8b39898b686a564a561a5849385738473a273827381732173807396718571537197314031a6217621a021984097402130321084a787a375a380a38493a2732173a0738073985395439143a37143717031)) = box27686_12_gram428_run0 := by decide +kernel

private def box27686_12_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram428_run0.bind (run row27686Orientation.signs 32 0x86a5a6959675a9657694957497a396a395a385a375a3a693a983a653a382967164715471826176216321a94098402130321086b963b996b8b39898b686a564a561a5849385738473))).map Grid.toRows)
private def box27686_12_gram428_run32 : Option (Grid 12) := box27686_12_gram428_run32Rows.map Grid.ofRows
private theorem box27686_12_gram428_run32_eq : (box27686_12_gram428_run0.bind (run row27686Orientation.signs 32 0x86a5a6959675a9657694957497a396a395a385a375a3a693a983a653a382967164715471826176216321a94098402130321086b963b996b8b39898b686a564a561a5849385738473)) = box27686_12_gram428_run32 := by decide +kernel

private def box27686_12_gram428_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram428_run32.bind (run row27686Orientation.signs 4 0x86a5a6959675a965))).map Grid.toRows)
private def box27686_12_gram428_run64 : Option (Grid 12) := box27686_12_gram428_run64Rows.map Grid.ofRows
private theorem box27686_12_gram428_run64_eq : (box27686_12_gram428_run32.bind (run row27686Orientation.signs 4 0x86a5a6959675a965)) = box27686_12_gram428_run64 := by decide +kernel

private theorem box27686_12_gram428_run : box27686_12_gram426_right.bind (run row27686Orientation.signs 68 0x86a5a6959675a9657694957497a396a395a385a375a3a693a983a653a382967164715471826176216321a94098402130321086b963b996b8b39898b686a564a561a5849385738473a273827381732173807396718571537197314031a6217621a021984097402130321084a787a375a380a38493a2732173a0738073985395439143a37143717031) = box27686_12_gram428_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x86a5a6959675a9657694957497a396a395a385a375a3a693a983a653a382967164715471826176216321a94098402130321086b963b996b8b39898b686a564a561a5849385738473a273827381732173807396718571537197314031a6217621a021984097402130321084a787a375a380a38493a2732173a0738073985395439143a37143717031 box27686_12_gram428_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x86a5a6959675a9657694957497a396a395a385a375a3a693a983a653a382967164715471826176216321a94098402130321086b963b996b8b39898b686a564a561a5849385738473 box27686_12_gram428_run32_eq (box27686_12_gram428_run64_eq))

def box27686_12_gram428 : Tree 12 := .close 68 0x86a5a6959675a9657694957497a396a395a385a375a3a693a983a653a382967164715471826176216321a94098402130321086b963b996b8b39898b686a564a561a5849385738473a273827381732173807396718571537197314031a6217621a021984097402130321084a787a375a380a38493a2732173a0738073985395439143a37143717031
private theorem box27686_12_gram428_checked : box27686_12_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram426_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram428_run (by decide +kernel)

def box27686_12_gram426 : Tree 12 := .split 15 0x914061a595748573547153714031a62175a3a27387a175a1a471a3714371 3 7 (2880687337507) box27686_12_gram427 box27686_12_gram428
private theorem box27686_12_gram426_checked : box27686_12_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram425_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram426_run box27686_12_gram426_left_eq box27686_12_gram426_right_eq box27686_12_gram427_checked box27686_12_gram428_checked

private def box27686_12_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram425_right.bind (run row27686Orientation.signs 29 0x639464936471437176216321213096103210647561752173914364726072763271325471437142714231703176217321632121303210217375a1))).map Grid.toRows)
private def box27686_12_gram429_run0 : Option (Grid 12) := box27686_12_gram429_run0Rows.map Grid.ofRows
private theorem box27686_12_gram429_run0_eq : (box27686_12_gram425_right.bind (run row27686Orientation.signs 29 0x639464936471437176216321213096103210647561752173914364726072763271325471437142714231703176217321632121303210217375a1)) = box27686_12_gram429_run0 := by decide +kernel

private theorem box27686_12_gram429_run : box27686_12_gram425_right.bind (run row27686Orientation.signs 29 0x639464936471437176216321213096103210647561752173914364726072763271325471437142714231703176217321632121303210217375a1) = box27686_12_gram429_run0 :=
  box27686_12_gram429_run0_eq

def box27686_12_gram429 : Tree 12 := .close 29 0x639464936471437176216321213096103210647561752173914364726072763271325471437142714231703176217321632121303210217375a1
private theorem box27686_12_gram429_checked : box27686_12_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram425_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram429_run (by decide +kernel)

def box27686_12_gram425 : Tree 12 := .split 2 0x61a5a621 1 7 (-52077265374052) box27686_12_gram426 box27686_12_gram429
private theorem box27686_12_gram425_checked : box27686_12_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram424_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram425_run box27686_12_gram425_left_eq box27686_12_gram425_right_eq box27686_12_gram426_checked box27686_12_gram429_checked

private def box27686_12_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram424_right.bind (run row27686Orientation.signs 11 0x6451a62161a5a62161a5a27387a175a154a1a371a621))).map Grid.toRows)
private def box27686_12_gram430_run0 : Option (Grid 12) := box27686_12_gram430_run0Rows.map Grid.ofRows
private theorem box27686_12_gram430_run0_eq : (box27686_12_gram424_right.bind (run row27686Orientation.signs 11 0x6451a62161a5a62161a5a27387a175a154a1a371a621)) = box27686_12_gram430_run0 := by decide +kernel

private theorem box27686_12_gram430_run : box27686_12_gram424_right.bind (run row27686Orientation.signs 11 0x6451a62161a5a62161a5a27387a175a154a1a371a621) = box27686_12_gram430_run0 :=
  box27686_12_gram430_run0_eq

private def box27686_12_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram430_run0 0 0 1 7 (-52077265374052) false).map Grid.toRows)
private def box27686_12_gram430_left : Option (Grid 12) := box27686_12_gram430_leftRows.map Grid.ofRows
private theorem box27686_12_gram430_left_eq : splitChild? row27686Orientation.signs box27686_12_gram430_run0 0 0 1 7 (-52077265374052) false = box27686_12_gram430_left := by decide +kernel

private def box27686_12_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram430_run0 0 0 1 7 (-52077265374052) true).map Grid.toRows)
private def box27686_12_gram430_right : Option (Grid 12) := box27686_12_gram430_rightRows.map Grid.ofRows
private theorem box27686_12_gram430_right_eq : splitChild? row27686Orientation.signs box27686_12_gram430_run0 0 0 1 7 (-52077265374052) true = box27686_12_gram430_right := by decide +kernel

private def box27686_12_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram430_left.bind (run row27686Orientation.signs 16 0x607282618621602161a582735031a62187a3a27364a1a4715471a37153717621))).map Grid.toRows)
private def box27686_12_gram431_run0 : Option (Grid 12) := box27686_12_gram431_run0Rows.map Grid.ofRows
private theorem box27686_12_gram431_run0_eq : (box27686_12_gram430_left.bind (run row27686Orientation.signs 16 0x607282618621602161a582735031a62187a3a27364a1a4715471a37153717621)) = box27686_12_gram431_run0 := by decide +kernel

private theorem box27686_12_gram431_run : box27686_12_gram430_left.bind (run row27686Orientation.signs 16 0x607282618621602161a582735031a62187a3a27364a1a4715471a37153717621) = box27686_12_gram431_run0 :=
  box27686_12_gram431_run0_eq

private def box27686_12_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram431_run0 0 0 3 7 (2880687337507) false).map Grid.toRows)
private def box27686_12_gram431_left : Option (Grid 12) := box27686_12_gram431_leftRows.map Grid.ofRows
private theorem box27686_12_gram431_left_eq : splitChild? row27686Orientation.signs box27686_12_gram431_run0 0 0 3 7 (2880687337507) false = box27686_12_gram431_left := by decide +kernel

private def box27686_12_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram431_run0 0 0 3 7 (2880687337507) true).map Grid.toRows)
private def box27686_12_gram431_right : Option (Grid 12) := box27686_12_gram431_rightRows.map Grid.ofRows
private theorem box27686_12_gram431_right_eq : splitChild? row27686Orientation.signs box27686_12_gram431_run0 0 0 3 7 (2880687337507) true = box27686_12_gram431_right := by decide +kernel

private def box27686_12_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram431_left.bind (run row27686Orientation.signs 19 0x32656394649352736471762163219610321061a5a621602121303210a27321739143a3714371))).map Grid.toRows)
private def box27686_12_gram432_run0 : Option (Grid 12) := box27686_12_gram432_run0Rows.map Grid.ofRows
private theorem box27686_12_gram432_run0_eq : (box27686_12_gram431_left.bind (run row27686Orientation.signs 19 0x32656394649352736471762163219610321061a5a621602121303210a27321739143a3714371)) = box27686_12_gram432_run0 := by decide +kernel

private theorem box27686_12_gram432_run : box27686_12_gram431_left.bind (run row27686Orientation.signs 19 0x32656394649352736471762163219610321061a5a621602121303210a27321739143a3714371) = box27686_12_gram432_run0 :=
  box27686_12_gram432_run0_eq

def box27686_12_gram432 : Tree 12 := .close 19 0x32656394649352736471762163219610321061a5a621602121303210a27321739143a3714371
private theorem box27686_12_gram432_checked : box27686_12_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram431_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram432_run (by decide +kernel)

private def box27686_12_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram431_right.bind (run row27686Orientation.signs 32 0x536263b996b8b39898b6527398538621954021309610321086b998b661a590a3a98382732173985360728261a051a621862176216021a94021309610321098b661a58573a273827321735073954354714031a62186216021213096103210957487a375a3a27382732173a0739143a37143717031))).map Grid.toRows)
private def box27686_12_gram433_run0 : Option (Grid 12) := box27686_12_gram433_run0Rows.map Grid.ofRows
private theorem box27686_12_gram433_run0_eq : (box27686_12_gram431_right.bind (run row27686Orientation.signs 32 0x536263b996b8b39898b6527398538621954021309610321086b998b661a590a3a98382732173985360728261a051a621862176216021a94021309610321098b661a58573a273827321735073954354714031a62186216021213096103210957487a375a3a27382732173a0739143a37143717031)) = box27686_12_gram433_run0 := by decide +kernel

private def box27686_12_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram433_run0.bind (run row27686Orientation.signs 26 0x536263b996b8b39898b6527398538621954021309610321086b998b661a590a3a98382732173985360728261a051a62186217621))).map Grid.toRows)
private def box27686_12_gram433_run32 : Option (Grid 12) := box27686_12_gram433_run32Rows.map Grid.ofRows
private theorem box27686_12_gram433_run32_eq : (box27686_12_gram433_run0.bind (run row27686Orientation.signs 26 0x536263b996b8b39898b6527398538621954021309610321086b998b661a590a3a98382732173985360728261a051a62186217621)) = box27686_12_gram433_run32 := by decide +kernel

private theorem box27686_12_gram433_run : box27686_12_gram431_right.bind (run row27686Orientation.signs 58 0x536263b996b8b39898b6527398538621954021309610321086b998b661a590a3a98382732173985360728261a051a621862176216021a94021309610321098b661a58573a273827321735073954354714031a62186216021213096103210957487a375a3a27382732173a0739143a37143717031) = box27686_12_gram433_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x536263b996b8b39898b6527398538621954021309610321086b998b661a590a3a98382732173985360728261a051a621862176216021a94021309610321098b661a58573a273827321735073954354714031a62186216021213096103210957487a375a3a27382732173a0739143a37143717031 box27686_12_gram433_run0_eq (box27686_12_gram433_run32_eq)

def box27686_12_gram433 : Tree 12 := .close 58 0x536263b996b8b39898b6527398538621954021309610321086b998b661a590a3a98382732173985360728261a051a621862176216021a94021309610321098b661a58573a273827321735073954354714031a62186216021213096103210957487a375a3a27382732173a0739143a37143717031
private theorem box27686_12_gram433_checked : box27686_12_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram431_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram433_run (by decide +kernel)

def box27686_12_gram431 : Tree 12 := .split 16 0x607282618621602161a582735031a62187a3a27364a1a4715471a37153717621 3 7 (2880687337507) box27686_12_gram432 box27686_12_gram433
private theorem box27686_12_gram431_checked : box27686_12_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram430_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram431_run box27686_12_gram431_left_eq box27686_12_gram431_right_eq box27686_12_gram432_checked box27686_12_gram433_checked

private def box27686_12_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram430_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39843a798b66375617575a390a3a9639853954363726072763271328671857164715471a3716371537143714031a62176217321a0216021a9409540213071209610321043a76175a974957487a375a3a2732173a07350739143607276327132a4715471a371637153714371703176217321))).map Grid.toRows)
private def box27686_12_gram434_run0 : Option (Grid 12) := box27686_12_gram434_run0Rows.map Grid.ofRows
private theorem box27686_12_gram434_run0_eq : (box27686_12_gram430_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39843a798b66375617575a390a3a9639853954363726072763271328671857164715471a3716371537143714031a62176217321a0216021a9409540213071209610321043a76175a974957487a375a3a2732173a07350739143607276327132a4715471a371637153714371703176217321)) = box27686_12_gram434_run0 := by decide +kernel

private def box27686_12_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram434_run0.bind (run row27686Orientation.signs 29 0x6431649063b996b8b39843a798b66375617575a390a3a9639853954363726072763271328671857164715471a3716371537143714031a6217621))).map Grid.toRows)
private def box27686_12_gram434_run32 : Option (Grid 12) := box27686_12_gram434_run32Rows.map Grid.ofRows
private theorem box27686_12_gram434_run32_eq : (box27686_12_gram434_run0.bind (run row27686Orientation.signs 29 0x6431649063b996b8b39843a798b66375617575a390a3a9639853954363726072763271328671857164715471a3716371537143714031a6217621)) = box27686_12_gram434_run32 := by decide +kernel

private theorem box27686_12_gram434_run : box27686_12_gram430_right.bind (run row27686Orientation.signs 61 0x6431649063b996b8b39843a798b66375617575a390a3a9639853954363726072763271328671857164715471a3716371537143714031a62176217321a0216021a9409540213071209610321043a76175a974957487a375a3a2732173a07350739143607276327132a4715471a371637153714371703176217321) = box27686_12_gram434_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x6431649063b996b8b39843a798b66375617575a390a3a9639853954363726072763271328671857164715471a3716371537143714031a62176217321a0216021a9409540213071209610321043a76175a974957487a375a3a2732173a07350739143607276327132a4715471a371637153714371703176217321 box27686_12_gram434_run0_eq (box27686_12_gram434_run32_eq)

def box27686_12_gram434 : Tree 12 := .close 61 0x6431649063b996b8b39843a798b66375617575a390a3a9639853954363726072763271328671857164715471a3716371537143714031a62176217321a0216021a9409540213071209610321043a76175a974957487a375a3a2732173a07350739143607276327132a4715471a371637153714371703176217321
private theorem box27686_12_gram434_checked : box27686_12_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram430_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram434_run (by decide +kernel)

def box27686_12_gram430 : Tree 12 := .split 11 0x6451a62161a5a62161a5a27387a175a154a1a371a621 1 7 (-52077265374052) box27686_12_gram431 box27686_12_gram434
private theorem box27686_12_gram430_checked : box27686_12_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram424_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram430_run box27686_12_gram430_left_eq box27686_12_gram430_right_eq box27686_12_gram431_checked box27686_12_gram434_checked

def box27686_12_gram424 : Tree 12 := .split 32 0x2130321061a587a371327032a6212130321061a5a9742173a62121303210a273217343726152973142312130321043a7527321737653637275a1a471a3715371 1 10 (129201472530276) box27686_12_gram425 box27686_12_gram430
private theorem box27686_12_gram424_checked : box27686_12_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram422_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram424_run box27686_12_gram424_left_eq box27686_12_gram424_right_eq box27686_12_gram425_checked box27686_12_gram430_checked

def box27686_12_gram422 : Tree 12 := .split 15 0x2173713275a1213032102173213032102173213032102173213032102173 3 7 (-8525892732720) box27686_12_gram423 box27686_12_gram424
private theorem box27686_12_gram422_checked : box27686_12_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram421_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram422_run box27686_12_gram422_left_eq box27686_12_gram422_right_eq box27686_12_gram423_checked box27686_12_gram424_checked

private def box27686_12_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram421_right.bind (run row27686Orientation.signs 32 0x2130321061a52173a653635254a173a1a471213063203210a2735273217360525371a031503121303210a97475a352a371a350a3a2735273a1732173a07373a1a471a371537195419731a03192302130321075a371a3a173217354a173a1a37121303210))).map Grid.toRows)
private def box27686_12_gram435_run0 : Option (Grid 12) := box27686_12_gram435_run0Rows.map Grid.ofRows
private theorem box27686_12_gram435_run0_eq : (box27686_12_gram421_right.bind (run row27686Orientation.signs 32 0x2130321061a52173a653635254a173a1a471213063203210a2735273217360525371a031503121303210a97475a352a371a350a3a2735273a1732173a07373a1a471a371537195419731a03192302130321075a371a3a173217354a173a1a37121303210)) = box27686_12_gram435_run0 := by decide +kernel

private def box27686_12_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram435_run0.bind (run row27686Orientation.signs 18 0x2130321061a52173a653635254a173a1a471213063203210a2735273217360525371a031))).map Grid.toRows)
private def box27686_12_gram435_run32 : Option (Grid 12) := box27686_12_gram435_run32Rows.map Grid.ofRows
private theorem box27686_12_gram435_run32_eq : (box27686_12_gram435_run0.bind (run row27686Orientation.signs 18 0x2130321061a52173a653635254a173a1a471213063203210a2735273217360525371a031)) = box27686_12_gram435_run32 := by decide +kernel

private theorem box27686_12_gram435_run : box27686_12_gram421_right.bind (run row27686Orientation.signs 50 0x2130321061a52173a653635254a173a1a471213063203210a2735273217360525371a031503121303210a97475a352a371a350a3a2735273a1732173a07373a1a471a371537195419731a03192302130321075a371a3a173217354a173a1a37121303210) = box27686_12_gram435_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x2130321061a52173a653635254a173a1a471213063203210a2735273217360525371a031503121303210a97475a352a371a350a3a2735273a1732173a07373a1a471a371537195419731a03192302130321075a371a3a173217354a173a1a37121303210 box27686_12_gram435_run0_eq (box27686_12_gram435_run32_eq)

private def box27686_12_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram435_run32 0 0 3 7 (-7435173453451) false).map Grid.toRows)
private def box27686_12_gram435_left : Option (Grid 12) := box27686_12_gram435_leftRows.map Grid.ofRows
private theorem box27686_12_gram435_left_eq : splitChild? row27686Orientation.signs box27686_12_gram435_run32 0 0 3 7 (-7435173453451) false = box27686_12_gram435_left := by decide +kernel

private def box27686_12_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram435_run32 0 0 3 7 (-7435173453451) true).map Grid.toRows)
private def box27686_12_gram435_right : Option (Grid 12) := box27686_12_gram435_rightRows.map Grid.ofRows
private theorem box27686_12_gram435_right_eq : splitChild? row27686Orientation.signs box27686_12_gram435_run32 0 0 3 7 (-7435173453451) true = box27686_12_gram435_right := by decide +kernel

private def box27686_12_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram435_left.bind (run row27686Orientation.signs 32 0x5493956396539543637295627691967154715371437197619741762192a09160a94021309610321061a56375607575a392a352a390a3a673a2735273a1732173a0735073a95395439143637260726352763271327032a4715471a37153714371a03170314031762173216321a9402130321061a5437575a352a371a3a273a1732173a073a65376a27132a37153717031632121303210))).map Grid.toRows)
private def box27686_12_gram436_run0 : Option (Grid 12) := box27686_12_gram436_run0Rows.map Grid.ofRows
private theorem box27686_12_gram436_run0_eq : (box27686_12_gram435_left.bind (run row27686Orientation.signs 32 0x5493956396539543637295627691967154715371437197619741762192a09160a94021309610321061a56375607575a392a352a390a3a673a2735273a1732173a0735073a95395439143637260726352763271327032a4715471a37153714371a03170314031762173216321a9402130321061a5437575a352a371a3a273a1732173a073a65376a27132a37153717031632121303210)) = box27686_12_gram436_run0 := by decide +kernel

private def box27686_12_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram436_run0.bind (run row27686Orientation.signs 32 0x5493956396539543637295627691967154715371437197619741762192a09160a94021309610321061a56375607575a392a352a390a3a673a2735273a1732173a0735073a95395439143637260726352763271327032))).map Grid.toRows)
private def box27686_12_gram436_run32 : Option (Grid 12) := box27686_12_gram436_run32Rows.map Grid.ofRows
private theorem box27686_12_gram436_run32_eq : (box27686_12_gram436_run0.bind (run row27686Orientation.signs 32 0x5493956396539543637295627691967154715371437197619741762192a09160a94021309610321061a56375607575a392a352a390a3a673a2735273a1732173a0735073a95395439143637260726352763271327032)) = box27686_12_gram436_run32 := by decide +kernel

private def box27686_12_gram436_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram436_run32.bind (run row27686Orientation.signs 11 0x54939563965395436372956276919671547153714371))).map Grid.toRows)
private def box27686_12_gram436_run64 : Option (Grid 12) := box27686_12_gram436_run64Rows.map Grid.ofRows
private theorem box27686_12_gram436_run64_eq : (box27686_12_gram436_run32.bind (run row27686Orientation.signs 11 0x54939563965395436372956276919671547153714371)) = box27686_12_gram436_run64 := by decide +kernel

private theorem box27686_12_gram436_run : box27686_12_gram435_left.bind (run row27686Orientation.signs 75 0x5493956396539543637295627691967154715371437197619741762192a09160a94021309610321061a56375607575a392a352a390a3a673a2735273a1732173a0735073a95395439143637260726352763271327032a4715471a37153714371a03170314031762173216321a9402130321061a5437575a352a371a3a273a1732173a073a65376a27132a37153717031632121303210) = box27686_12_gram436_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x5493956396539543637295627691967154715371437197619741762192a09160a94021309610321061a56375607575a392a352a390a3a673a2735273a1732173a0735073a95395439143637260726352763271327032a4715471a37153714371a03170314031762173216321a9402130321061a5437575a352a371a3a273a1732173a073a65376a27132a37153717031632121303210 box27686_12_gram436_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x5493956396539543637295627691967154715371437197619741762192a09160a94021309610321061a56375607575a392a352a390a3a673a2735273a1732173a0735073a95395439143637260726352763271327032 box27686_12_gram436_run32_eq (box27686_12_gram436_run64_eq))

def box27686_12_gram436 : Tree 12 := .close 75 0x5493956396539543637295627691967154715371437197619741762192a09160a94021309610321061a56375607575a392a352a390a3a673a2735273a1732173a0735073a95395439143637260726352763271327032a4715471a37153714371a03170314031762173216321a9402130321061a5437575a352a371a3a273a1732173a073a65376a27132a37153717031632121303210
private theorem box27686_12_gram436_checked : box27686_12_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram435_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram436_run (by decide +kernel)

private def box27686_12_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram435_right.bind (run row27686Orientation.signs 32 0x43a72173a471a37143712130321043a761a52173a132713270322130321087a375a3a2732173a62121303210217321303210217321303210a2732173765321303210))).map Grid.toRows)
private def box27686_12_gram437_run0 : Option (Grid 12) := box27686_12_gram437_run0Rows.map Grid.ofRows
private theorem box27686_12_gram437_run0_eq : (box27686_12_gram435_right.bind (run row27686Orientation.signs 32 0x43a72173a471a37143712130321043a761a52173a132713270322130321087a375a3a2732173a62121303210217321303210217321303210a2732173765321303210)) = box27686_12_gram437_run0 := by decide +kernel

private def box27686_12_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram437_run0.bind (run row27686Orientation.signs 1 0x43a7))).map Grid.toRows)
private def box27686_12_gram437_run32 : Option (Grid 12) := box27686_12_gram437_run32Rows.map Grid.ofRows
private theorem box27686_12_gram437_run32_eq : (box27686_12_gram437_run0.bind (run row27686Orientation.signs 1 0x43a7)) = box27686_12_gram437_run32 := by decide +kernel

private theorem box27686_12_gram437_run : box27686_12_gram435_right.bind (run row27686Orientation.signs 33 0x43a72173a471a37143712130321043a761a52173a132713270322130321087a375a3a2732173a62121303210217321303210217321303210a2732173765321303210) = box27686_12_gram437_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x43a72173a471a37143712130321043a761a52173a132713270322130321087a375a3a2732173a62121303210217321303210217321303210a2732173765321303210 box27686_12_gram437_run0_eq (box27686_12_gram437_run32_eq)

private def box27686_12_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram437_run32 0 0 1 7 (-52180714654433) false).map Grid.toRows)
private def box27686_12_gram437_left : Option (Grid 12) := box27686_12_gram437_leftRows.map Grid.ofRows
private theorem box27686_12_gram437_left_eq : splitChild? row27686Orientation.signs box27686_12_gram437_run32 0 0 1 7 (-52180714654433) false = box27686_12_gram437_left := by decide +kernel

private def box27686_12_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram437_run32 0 0 1 7 (-52180714654433) true).map Grid.toRows)
private def box27686_12_gram437_right : Option (Grid 12) := box27686_12_gram437_rightRows.map Grid.ofRows
private theorem box27686_12_gram437_right_eq : splitChild? row27686Orientation.signs box27686_12_gram437_run32 0 0 1 7 (-52180714654433) true = box27686_12_gram437_right := by decide +kernel

private def box27686_12_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram437_left.bind (run row27686Orientation.signs 32 0x63b9b39898b696a3a653862186b963b9b39898b682618621964086b998b6649282618621964086b998b692a3a98364928261964086b998b692a390a3a9836492964086b998b692a3a98398536492a9409540961086b998b692a390a3a983985360526471a9409540961086b998b690a3527398536052547150315021a9409540961086b998b675a390a398536052a9409540961090a3857352739143607260527632547153715031403186215021a94043a761a5637575a390a38273527387a182a1a47153716451a0314031a621a94043a7617587a375a3a273a173a073a4715471a3715371437142714231a031703140317621))).map Grid.toRows)
private def box27686_12_gram438_run0 : Option (Grid 12) := box27686_12_gram438_run0Rows.map Grid.ofRows
private theorem box27686_12_gram438_run0_eq : (box27686_12_gram437_left.bind (run row27686Orientation.signs 32 0x63b9b39898b696a3a653862186b963b9b39898b682618621964086b998b6649282618621964086b998b692a3a98364928261964086b998b692a390a3a9836492964086b998b692a3a98398536492a9409540961086b998b692a390a3a983985360526471a9409540961086b998b690a3527398536052547150315021a9409540961086b998b675a390a398536052a9409540961090a3857352739143607260527632547153715031403186215021a94043a761a5637575a390a38273527387a182a1a47153716451a0314031a621a94043a7617587a375a3a273a173a073a4715471a3715371437142714231a031703140317621)) = box27686_12_gram438_run0 := by decide +kernel

private def box27686_12_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram438_run0.bind (run row27686Orientation.signs 32 0x63b9b39898b696a3a653862186b963b9b39898b682618621964086b998b6649282618621964086b998b692a3a98364928261964086b998b692a390a3a9836492964086b998b692a3a98398536492a9409540961086b998b692a390a3a983985360526471a9409540961086b998b690a3527398536052547150315021a9409540961086b998b675a390a398536052a9409540961090a3857352739143607260527632547153715031403186215021a94043a761a5))).map Grid.toRows)
private def box27686_12_gram438_run32 : Option (Grid 12) := box27686_12_gram438_run32Rows.map Grid.ofRows
private theorem box27686_12_gram438_run32_eq : (box27686_12_gram438_run0.bind (run row27686Orientation.signs 32 0x63b9b39898b696a3a653862186b963b9b39898b682618621964086b998b6649282618621964086b998b692a3a98364928261964086b998b692a390a3a9836492964086b998b692a3a98398536492a9409540961086b998b692a390a3a983985360526471a9409540961086b998b690a3527398536052547150315021a9409540961086b998b675a390a398536052a9409540961090a3857352739143607260527632547153715031403186215021a94043a761a5)) = box27686_12_gram438_run32 := by decide +kernel

private def box27686_12_gram438_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram438_run32.bind (run row27686Orientation.signs 32 0x63b9b39898b696a3a653862186b963b9b39898b682618621964086b998b6649282618621964086b998b692a3a98364928261964086b998b692a390a3a9836492964086b998b692a3a98398536492a9409540961086b998b692a390a3a983985360526471a9409540961086b998b690a352739853))).map Grid.toRows)
private def box27686_12_gram438_run64 : Option (Grid 12) := box27686_12_gram438_run64Rows.map Grid.ofRows
private theorem box27686_12_gram438_run64_eq : (box27686_12_gram438_run32.bind (run row27686Orientation.signs 32 0x63b9b39898b696a3a653862186b963b9b39898b682618621964086b998b6649282618621964086b998b692a3a98364928261964086b998b692a390a3a9836492964086b998b692a3a98398536492a9409540961086b998b692a390a3a983985360526471a9409540961086b998b690a352739853)) = box27686_12_gram438_run64 := by decide +kernel

private def box27686_12_gram438_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram438_run64.bind (run row27686Orientation.signs 26 0x63b9b39898b696a3a653862186b963b9b39898b682618621964086b998b6649282618621964086b998b692a3a983649282619640))).map Grid.toRows)
private def box27686_12_gram438_run96 : Option (Grid 12) := box27686_12_gram438_run96Rows.map Grid.ofRows
private theorem box27686_12_gram438_run96_eq : (box27686_12_gram438_run64.bind (run row27686Orientation.signs 26 0x63b9b39898b696a3a653862186b963b9b39898b682618621964086b998b6649282618621964086b998b692a3a983649282619640)) = box27686_12_gram438_run96 := by decide +kernel

private theorem box27686_12_gram438_run : box27686_12_gram437_left.bind (run row27686Orientation.signs 122 0x63b9b39898b696a3a653862186b963b9b39898b682618621964086b998b6649282618621964086b998b692a3a98364928261964086b998b692a390a3a9836492964086b998b692a3a98398536492a9409540961086b998b692a390a3a983985360526471a9409540961086b998b690a3527398536052547150315021a9409540961086b998b675a390a398536052a9409540961090a3857352739143607260527632547153715031403186215021a94043a761a5637575a390a38273527387a182a1a47153716451a0314031a621a94043a7617587a375a3a273a173a073a4715471a3715371437142714231a031703140317621) = box27686_12_gram438_run96 :=
  run_from_eq row27686Orientation.signs 32 90 0x63b9b39898b696a3a653862186b963b9b39898b682618621964086b998b6649282618621964086b998b692a3a98364928261964086b998b692a390a3a9836492964086b998b692a3a98398536492a9409540961086b998b692a390a3a983985360526471a9409540961086b998b690a3527398536052547150315021a9409540961086b998b675a390a398536052a9409540961090a3857352739143607260527632547153715031403186215021a94043a761a5637575a390a38273527387a182a1a47153716451a0314031a621a94043a7617587a375a3a273a173a073a4715471a3715371437142714231a031703140317621 box27686_12_gram438_run0_eq (run_from_eq row27686Orientation.signs 32 58 0x63b9b39898b696a3a653862186b963b9b39898b682618621964086b998b6649282618621964086b998b692a3a98364928261964086b998b692a390a3a9836492964086b998b692a3a98398536492a9409540961086b998b692a390a3a983985360526471a9409540961086b998b690a3527398536052547150315021a9409540961086b998b675a390a398536052a9409540961090a3857352739143607260527632547153715031403186215021a94043a761a5 box27686_12_gram438_run32_eq (run_from_eq row27686Orientation.signs 32 26 0x63b9b39898b696a3a653862186b963b9b39898b682618621964086b998b6649282618621964086b998b692a3a98364928261964086b998b692a390a3a9836492964086b998b692a3a98398536492a9409540961086b998b692a390a3a983985360526471a9409540961086b998b690a352739853 box27686_12_gram438_run64_eq (box27686_12_gram438_run96_eq)))

private def box27686_12_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram438_run96 0 0 1 10 (157240590105677) false).map Grid.toRows)
private def box27686_12_gram438_left : Option (Grid 12) := box27686_12_gram438_leftRows.map Grid.ofRows
private theorem box27686_12_gram438_left_eq : splitChild? row27686Orientation.signs box27686_12_gram438_run96 0 0 1 10 (157240590105677) false = box27686_12_gram438_left := by decide +kernel

private def box27686_12_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram438_run96 0 0 1 10 (157240590105677) true).map Grid.toRows)
private def box27686_12_gram438_right : Option (Grid 12) := box27686_12_gram438_rightRows.map Grid.ofRows
private theorem box27686_12_gram438_right_eq : splitChild? row27686Orientation.signs box27686_12_gram438_run96 0 0 1 10 (157240590105677) true = box27686_12_gram438_right := by decide +kernel

private def box27686_12_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram438_left.bind (run row27686Orientation.signs 1 0x5263))).map Grid.toRows)
private def box27686_12_gram439_run0 : Option (Grid 12) := box27686_12_gram439_run0Rows.map Grid.ofRows
private theorem box27686_12_gram439_run0_eq : (box27686_12_gram438_left.bind (run row27686Orientation.signs 1 0x5263)) = box27686_12_gram439_run0 := by decide +kernel

private theorem box27686_12_gram439_run : box27686_12_gram438_left.bind (run row27686Orientation.signs 1 0x5263) = box27686_12_gram439_run0 :=
  box27686_12_gram439_run0_eq

def box27686_12_gram439 : Tree 12 := .close 1 0x5263
private theorem box27686_12_gram439_checked : box27686_12_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram438_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram439_run (by decide +kernel)

private def box27686_12_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram438_right.bind (run row27686Orientation.signs 5 0x76535362763275a173a1))).map Grid.toRows)
private def box27686_12_gram440_run0 : Option (Grid 12) := box27686_12_gram440_run0Rows.map Grid.ofRows
private theorem box27686_12_gram440_run0_eq : (box27686_12_gram438_right.bind (run row27686Orientation.signs 5 0x76535362763275a173a1)) = box27686_12_gram440_run0 := by decide +kernel

private theorem box27686_12_gram440_run : box27686_12_gram438_right.bind (run row27686Orientation.signs 5 0x76535362763275a173a1) = box27686_12_gram440_run0 :=
  box27686_12_gram440_run0_eq

def box27686_12_gram440 : Tree 12 := .close 5 0x76535362763275a173a1
private theorem box27686_12_gram440_checked : box27686_12_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram438_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram440_run (by decide +kernel)

def box27686_12_gram438 : Tree 12 := .split 122 0x63b9b39898b696a3a653862186b963b9b39898b682618621964086b998b6649282618621964086b998b692a3a98364928261964086b998b692a390a3a9836492964086b998b692a3a98398536492a9409540961086b998b692a390a3a983985360526471a9409540961086b998b690a3527398536052547150315021a9409540961086b998b675a390a398536052a9409540961090a3857352739143607260527632547153715031403186215021a94043a761a5637575a390a38273527387a182a1a47153716451a0314031a621a94043a7617587a375a3a273a173a073a4715471a3715371437142714231a031703140317621 1 10 (157240590105677) box27686_12_gram439 box27686_12_gram440
private theorem box27686_12_gram438_checked : box27686_12_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram437_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram438_run box27686_12_gram438_left_eq box27686_12_gram438_right_eq box27686_12_gram439_checked box27686_12_gram440_checked

private def box27686_12_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram437_right.bind (run row27686Orientation.signs 32 0x765464937653964364715471961063b843a76475b37563756175b79475a3b7839143607276326432713287a18671a4715471a371637153714371423176217321))).map Grid.toRows)
private def box27686_12_gram441_run0 : Option (Grid 12) := box27686_12_gram441_run0Rows.map Grid.ofRows
private theorem box27686_12_gram441_run0_eq : (box27686_12_gram437_right.bind (run row27686Orientation.signs 32 0x765464937653964364715471961063b843a76475b37563756175b79475a3b7839143607276326432713287a18671a4715471a371637153714371423176217321)) = box27686_12_gram441_run0 := by decide +kernel

private theorem box27686_12_gram441_run : box27686_12_gram437_right.bind (run row27686Orientation.signs 32 0x765464937653964364715471961063b843a76475b37563756175b79475a3b7839143607276326432713287a18671a4715471a371637153714371423176217321) = box27686_12_gram441_run0 :=
  box27686_12_gram441_run0_eq

def box27686_12_gram441 : Tree 12 := .close 32 0x765464937653964364715471961063b843a76475b37563756175b79475a3b7839143607276326432713287a18671a4715471a371637153714371423176217321
private theorem box27686_12_gram441_checked : box27686_12_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram437_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram441_run (by decide +kernel)

def box27686_12_gram437 : Tree 12 := .split 33 0x43a72173a471a37143712130321043a761a52173a132713270322130321087a375a3a2732173a62121303210217321303210217321303210a2732173765321303210 1 7 (-52180714654433) box27686_12_gram438 box27686_12_gram441
private theorem box27686_12_gram437_checked : box27686_12_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram435_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram437_run box27686_12_gram437_left_eq box27686_12_gram437_right_eq box27686_12_gram438_checked box27686_12_gram441_checked

def box27686_12_gram435 : Tree 12 := .split 50 0x2130321061a52173a653635254a173a1a471213063203210a2735273217360525371a031503121303210a97475a352a371a350a3a2735273a1732173a07373a1a471a371537195419731a03192302130321075a371a3a173217354a173a1a37121303210 3 7 (-7435173453451) box27686_12_gram436 box27686_12_gram437
private theorem box27686_12_gram435_checked : box27686_12_gram435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram421_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram435_run box27686_12_gram435_left_eq box27686_12_gram435_right_eq box27686_12_gram436_checked box27686_12_gram437_checked

def box27686_12_gram421 : Tree 12 := .split 7 0x2130321021733270a173a3717031 1 10 (145276282750776) box27686_12_gram422 box27686_12_gram435
theorem box27686_12_gram421_checked : box27686_12_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram297_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram421_run box27686_12_gram421_left_eq box27686_12_gram421_right_eq box27686_12_gram422_checked box27686_12_gram435_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
