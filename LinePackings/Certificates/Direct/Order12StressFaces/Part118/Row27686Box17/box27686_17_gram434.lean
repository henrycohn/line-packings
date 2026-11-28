module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram433_left.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
private def box27686_17_gram434_run0 : Option (Grid 12) := box27686_17_gram434_run0Rows.map Grid.ofRows
private theorem box27686_17_gram434_run0_eq : (box27686_17_gram433_left.bind (run row27686Orientation.signs 1 0xa941)) = box27686_17_gram434_run0 := by decide +kernel

private theorem box27686_17_gram434_run : box27686_17_gram433_left.bind (run row27686Orientation.signs 1 0xa941) = box27686_17_gram434_run0 :=
  box27686_17_gram434_run0_eq

private def box27686_17_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram434_run0 0 0 3 7 (4418503317507) false).map Grid.toRows)
private def box27686_17_gram434_left : Option (Grid 12) := box27686_17_gram434_leftRows.map Grid.ofRows
private theorem box27686_17_gram434_left_eq : splitChild? row27686Orientation.signs box27686_17_gram434_run0 0 0 3 7 (4418503317507) false = box27686_17_gram434_left := by decide +kernel

private def box27686_17_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram434_run0 0 0 3 7 (4418503317507) true).map Grid.toRows)
private def box27686_17_gram434_right : Option (Grid 12) := box27686_17_gram434_rightRows.map Grid.ofRows
private theorem box27686_17_gram434_right_eq : splitChild? row27686Orientation.signs box27686_17_gram434_run0 0 0 3 7 (4418503317507) true = box27686_17_gram434_right := by decide +kernel

private def box27686_17_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram434_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_17_gram435_run0 : Option (Grid 12) := box27686_17_gram435_run0Rows.map Grid.ofRows
private theorem box27686_17_gram435_run0_eq : (box27686_17_gram434_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_17_gram435_run0 := by decide +kernel

private theorem box27686_17_gram435_run : box27686_17_gram434_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_17_gram435_run0 :=
  box27686_17_gram435_run0_eq

private def box27686_17_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram435_run0 0 0 1 7 (-80379861973071) false).map Grid.toRows)
private def box27686_17_gram435_left : Option (Grid 12) := box27686_17_gram435_leftRows.map Grid.ofRows
private theorem box27686_17_gram435_left_eq : splitChild? row27686Orientation.signs box27686_17_gram435_run0 0 0 1 7 (-80379861973071) false = box27686_17_gram435_left := by decide +kernel

private def box27686_17_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram435_run0 0 0 1 7 (-80379861973071) true).map Grid.toRows)
private def box27686_17_gram435_right : Option (Grid 12) := box27686_17_gram435_rightRows.map Grid.ofRows
private theorem box27686_17_gram435_right_eq : splitChild? row27686Orientation.signs box27686_17_gram435_run0 0 0 1 7 (-80379861973071) true = box27686_17_gram435_right := by decide +kernel

private def box27686_17_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram435_left.bind (run row27686Orientation.signs 15 0x63206052503152732173537198314031327075a3914375a1a37143717031))).map Grid.toRows)
private def box27686_17_gram436_run0 : Option (Grid 12) := box27686_17_gram436_run0Rows.map Grid.ofRows
private theorem box27686_17_gram436_run0_eq : (box27686_17_gram435_left.bind (run row27686Orientation.signs 15 0x63206052503152732173537198314031327075a3914375a1a37143717031)) = box27686_17_gram436_run0 := by decide +kernel

private theorem box27686_17_gram436_run : box27686_17_gram435_left.bind (run row27686Orientation.signs 15 0x63206052503152732173537198314031327075a3914375a1a37143717031) = box27686_17_gram436_run0 :=
  box27686_17_gram436_run0_eq

private def box27686_17_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram436_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram436_left : Option (Grid 12) := box27686_17_gram436_leftRows.map Grid.ofRows
private theorem box27686_17_gram436_left_eq : splitChild? row27686Orientation.signs box27686_17_gram436_run0 0 0 1 10 (126464569001375) false = box27686_17_gram436_left := by decide +kernel

private def box27686_17_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram436_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram436_right : Option (Grid 12) := box27686_17_gram436_rightRows.map Grid.ofRows
private theorem box27686_17_gram436_right_eq : splitChild? row27686Orientation.signs box27686_17_gram436_run0 0 0 1 10 (126464569001375) true = box27686_17_gram436_right := by decide +kernel

private def box27686_17_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram436_left.bind (run row27686Orientation.signs 32 0xa961a651a6906190961060a996b861a5917498a390a3a9839783a6536352605296a1a091503186213270a9409140981061a5917487a390a3a98397838273527381738073a653635253717051a341a041a9409810a67587a380a35273a0738073507387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram437_run0 : Option (Grid 12) := box27686_17_gram437_run0Rows.map Grid.ofRows
private theorem box27686_17_gram437_run0_eq : (box27686_17_gram436_left.bind (run row27686Orientation.signs 32 0xa961a651a6906190961060a996b861a5917498a390a3a9839783a6536352605296a1a091503186213270a9409140981061a5917487a390a3a98397838273527381738073a653635253717051a341a041a9409810a67587a380a35273a0738073507387a175a1a471a371)) = box27686_17_gram437_run0 := by decide +kernel

private def box27686_17_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram437_run0.bind (run row27686Orientation.signs 21 0xa961a651a6906190961060a996b861a5917498a390a3a9839783a6536352605296a1a091503186213270))).map Grid.toRows)
private def box27686_17_gram437_run32 : Option (Grid 12) := box27686_17_gram437_run32Rows.map Grid.ofRows
private theorem box27686_17_gram437_run32_eq : (box27686_17_gram437_run0.bind (run row27686Orientation.signs 21 0xa961a651a6906190961060a996b861a5917498a390a3a9839783a6536352605296a1a091503186213270)) = box27686_17_gram437_run32 := by decide +kernel

private theorem box27686_17_gram437_run : box27686_17_gram436_left.bind (run row27686Orientation.signs 53 0xa961a651a6906190961060a996b861a5917498a390a3a9839783a6536352605296a1a091503186213270a9409140981061a5917487a390a3a98397838273527381738073a653635253717051a341a041a9409810a67587a380a35273a0738073507387a175a1a471a371) = box27686_17_gram437_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xa961a651a6906190961060a996b861a5917498a390a3a9839783a6536352605296a1a091503186213270a9409140981061a5917487a390a3a98397838273527381738073a653635253717051a341a041a9409810a67587a380a35273a0738073507387a175a1a471a371 box27686_17_gram437_run0_eq (box27686_17_gram437_run32_eq)

def box27686_17_gram437 : Tree 12 := .close 53 0xa961a651a6906190961060a996b861a5917498a390a3a9839783a6536352605296a1a091503186213270a9409140981061a5917487a390a3a98397838273527381738073a653635253717051a341a041a9409810a67587a380a35273a0738073507387a175a1a471a371
private theorem box27686_17_gram437_checked : box27686_17_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram436_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram437_run (by decide +kernel)

private def box27686_17_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram436_right.bind (run row27686Orientation.signs 19 0xa9408493a0515031984087a3527381738073507384715371a34184a787a387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram438_run0 : Option (Grid 12) := box27686_17_gram438_run0Rows.map Grid.ofRows
private theorem box27686_17_gram438_run0_eq : (box27686_17_gram436_right.bind (run row27686Orientation.signs 19 0xa9408493a0515031984087a3527381738073507384715371a34184a787a387a175a1a471a371)) = box27686_17_gram438_run0 := by decide +kernel

private theorem box27686_17_gram438_run : box27686_17_gram436_right.bind (run row27686Orientation.signs 19 0xa9408493a0515031984087a3527381738073507384715371a34184a787a387a175a1a471a371) = box27686_17_gram438_run0 :=
  box27686_17_gram438_run0_eq

private def box27686_17_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram438_run0 0 0 3 7 (-1543093829064) false).map Grid.toRows)
private def box27686_17_gram438_left : Option (Grid 12) := box27686_17_gram438_leftRows.map Grid.ofRows
private theorem box27686_17_gram438_left_eq : splitChild? row27686Orientation.signs box27686_17_gram438_run0 0 0 3 7 (-1543093829064) false = box27686_17_gram438_left := by decide +kernel

private def box27686_17_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram438_run0 0 0 3 7 (-1543093829064) true).map Grid.toRows)
private def box27686_17_gram438_right : Option (Grid 12) := box27686_17_gram438_rightRows.map Grid.ofRows
private theorem box27686_17_gram438_right_eq : splitChild? row27686Orientation.signs box27686_17_gram438_run0 0 0 3 7 (-1543093829064) true = box27686_17_gram438_right := by decide +kernel

private def box27686_17_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram438_left.bind (run row27686Orientation.signs 32 0x76937692967263727691968186b963b996b8b39861a5917492a3978398739173763296a1a62186213270974061a5a675917497a387a390a3a983a273827381732173a6536352a3715371874170313270))).map Grid.toRows)
private def box27686_17_gram439_run0 : Option (Grid 12) := box27686_17_gram439_run0Rows.map Grid.ofRows
private theorem box27686_17_gram439_run0_eq : (box27686_17_gram438_left.bind (run row27686Orientation.signs 32 0x76937692967263727691968186b963b996b8b39861a5917492a3978398739173763296a1a62186213270974061a5a675917497a387a390a3a983a273827381732173a6536352a3715371874170313270)) = box27686_17_gram439_run0 := by decide +kernel

private def box27686_17_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram439_run0.bind (run row27686Orientation.signs 8 0x76937692967263727691968186b963b9))).map Grid.toRows)
private def box27686_17_gram439_run32 : Option (Grid 12) := box27686_17_gram439_run32Rows.map Grid.ofRows
private theorem box27686_17_gram439_run32_eq : (box27686_17_gram439_run0.bind (run row27686Orientation.signs 8 0x76937692967263727691968186b963b9)) = box27686_17_gram439_run32 := by decide +kernel

private theorem box27686_17_gram439_run : box27686_17_gram438_left.bind (run row27686Orientation.signs 40 0x76937692967263727691968186b963b996b8b39861a5917492a3978398739173763296a1a62186213270974061a5a675917497a387a390a3a983a273827381732173a6536352a3715371874170313270) = box27686_17_gram439_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x76937692967263727691968186b963b996b8b39861a5917492a3978398739173763296a1a62186213270974061a5a675917497a387a390a3a983a273827381732173a6536352a3715371874170313270 box27686_17_gram439_run0_eq (box27686_17_gram439_run32_eq)

def box27686_17_gram439 : Tree 12 := .close 40 0x76937692967263727691968186b963b996b8b39861a5917492a3978398739173763296a1a62186213270974061a5a675917497a387a390a3a983a273827381732173a6536352a3715371874170313270
private theorem box27686_17_gram439_checked : box27686_17_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram438_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram439_run (by decide +kernel)

private def box27686_17_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram438_right.bind (run row27686Orientation.signs 32 0xa651a6906190a940961060a996b861a5a675917475a390a3a98397839873605296a1a3414031a6218621a940974061a5a675917497a387a382a390a3a983a2738273527381732173a073a6536352a371537143718741703132709840))).map Grid.toRows)
private def box27686_17_gram440_run0 : Option (Grid 12) := box27686_17_gram440_run0Rows.map Grid.ofRows
private theorem box27686_17_gram440_run0_eq : (box27686_17_gram438_right.bind (run row27686Orientation.signs 32 0xa651a6906190a940961060a996b861a5a675917475a390a3a98397839873605296a1a3414031a6218621a940974061a5a675917497a387a382a390a3a983a2738273527381732173a073a6536352a371537143718741703132709840)) = box27686_17_gram440_run0 := by decide +kernel

private def box27686_17_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram440_run0.bind (run row27686Orientation.signs 14 0xa651a6906190a940961060a996b861a5a675917475a390a3a9839783))).map Grid.toRows)
private def box27686_17_gram440_run32 : Option (Grid 12) := box27686_17_gram440_run32Rows.map Grid.ofRows
private theorem box27686_17_gram440_run32_eq : (box27686_17_gram440_run0.bind (run row27686Orientation.signs 14 0xa651a6906190a940961060a996b861a5a675917475a390a3a9839783)) = box27686_17_gram440_run32 := by decide +kernel

private theorem box27686_17_gram440_run : box27686_17_gram438_right.bind (run row27686Orientation.signs 46 0xa651a6906190a940961060a996b861a5a675917475a390a3a98397839873605296a1a3414031a6218621a940974061a5a675917497a387a382a390a3a983a2738273527381732173a073a6536352a371537143718741703132709840) = box27686_17_gram440_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xa651a6906190a940961060a996b861a5a675917475a390a3a98397839873605296a1a3414031a6218621a940974061a5a675917497a387a382a390a3a983a2738273527381732173a073a6536352a371537143718741703132709840 box27686_17_gram440_run0_eq (box27686_17_gram440_run32_eq)

def box27686_17_gram440 : Tree 12 := .close 46 0xa651a6906190a940961060a996b861a5a675917475a390a3a98397839873605296a1a3414031a6218621a940974061a5a675917497a387a382a390a3a983a2738273527381732173a073a6536352a371537143718741703132709840
private theorem box27686_17_gram440_checked : box27686_17_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram438_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram440_run (by decide +kernel)

def box27686_17_gram438 : Tree 12 := .split 19 0xa9408493a0515031984087a3527381738073507384715371a34184a787a387a175a1a471a371 3 7 (-1543093829064) box27686_17_gram439 box27686_17_gram440
private theorem box27686_17_gram438_checked : box27686_17_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram436_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram438_run box27686_17_gram438_left_eq box27686_17_gram438_right_eq box27686_17_gram439_checked box27686_17_gram440_checked

def box27686_17_gram436 : Tree 12 := .split 15 0x63206052503152732173537198314031327075a3914375a1a37143717031 1 10 (126464569001375) box27686_17_gram437 box27686_17_gram438
private theorem box27686_17_gram436_checked : box27686_17_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram435_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram436_run box27686_17_gram436_left_eq box27686_17_gram436_right_eq box27686_17_gram437_checked box27686_17_gram438_checked

private def box27686_17_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram435_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a6212130321061a5a2732173a6212130321061a5a2732173a6212130321061a5a2732130321085732173a653635253712130321075a3527321735371a94021306320321075a3217340312130321087a32173a0739143607287a175a1a471a3715371437170312130))).map Grid.toRows)
private def box27686_17_gram441_run0 : Option (Grid 12) := box27686_17_gram441_run0Rows.map Grid.ofRows
private theorem box27686_17_gram441_run0_eq : (box27686_17_gram435_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a6212130321061a5a2732173a6212130321061a5a2732173a6212130321061a5a2732130321085732173a653635253712130321075a3527321735371a94021306320321075a3217340312130321087a32173a0739143607287a175a1a471a3715371437170312130)) = box27686_17_gram441_run0 := by decide +kernel

private def box27686_17_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram441_run0.bind (run row27686Orientation.signs 23 0x61a5a2732173a6212130321061a5a2732173a6212130321061a5a2732173a6212130321061a5a273213032108573))).map Grid.toRows)
private def box27686_17_gram441_run32 : Option (Grid 12) := box27686_17_gram441_run32Rows.map Grid.ofRows
private theorem box27686_17_gram441_run32_eq : (box27686_17_gram441_run0.bind (run row27686Orientation.signs 23 0x61a5a2732173a6212130321061a5a2732173a6212130321061a5a2732173a6212130321061a5a273213032108573)) = box27686_17_gram441_run32 := by decide +kernel

private theorem box27686_17_gram441_run : box27686_17_gram435_right.bind (run row27686Orientation.signs 55 0x61a5a2732173a6212130321061a5a2732173a6212130321061a5a2732173a6212130321061a5a2732130321085732173a653635253712130321075a3527321735371a94021306320321075a3217340312130321087a32173a0739143607287a175a1a471a3715371437170312130) = box27686_17_gram441_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x61a5a2732173a6212130321061a5a2732173a6212130321061a5a2732173a6212130321061a5a2732130321085732173a653635253712130321075a3527321735371a94021306320321075a3217340312130321087a32173a0739143607287a175a1a471a3715371437170312130 box27686_17_gram441_run0_eq (box27686_17_gram441_run32_eq)

private def box27686_17_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram441_run32 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram441_left : Option (Grid 12) := box27686_17_gram441_leftRows.map Grid.ofRows
private theorem box27686_17_gram441_left_eq : splitChild? row27686Orientation.signs box27686_17_gram441_run32 0 0 1 10 (126464569001375) false = box27686_17_gram441_left := by decide +kernel

private def box27686_17_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram441_run32 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram441_right : Option (Grid 12) := box27686_17_gram441_rightRows.map Grid.ofRows
private theorem box27686_17_gram441_right_eq : splitChild? row27686Orientation.signs box27686_17_gram441_run32 0 0 1 10 (126464569001375) true = box27686_17_gram441_right := by decide +kernel

private def box27686_17_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram441_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663529671974186217621984091402130321061a5917482a390a38493a9839783a2738273527381732173807376536352763284715371a051a6216321a94098402130321084a761a587a390a380a38493a983a27352732173a073807350739853954387a175a154a1a471a371a62121303210))).map Grid.toRows)
private def box27686_17_gram442_run0 : Option (Grid 12) := box27686_17_gram442_run0Rows.map Grid.ofRows
private theorem box27686_17_gram442_run0_eq : (box27686_17_gram441_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663529671974186217621984091402130321061a5917482a390a38493a9839783a2738273527381732173807376536352763284715371a051a6216321a94098402130321084a761a587a390a380a38493a983a27352732173a073807350739853954387a175a154a1a471a371a62121303210)) = box27686_17_gram442_run0 := by decide +kernel

private def box27686_17_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram442_run0.bind (run row27686Orientation.signs 29 0x63b996b8b39898b663529671974186217621984091402130321061a5917482a390a38493a9839783a27382735273817321738073765363527632))).map Grid.toRows)
private def box27686_17_gram442_run32 : Option (Grid 12) := box27686_17_gram442_run32Rows.map Grid.ofRows
private theorem box27686_17_gram442_run32_eq : (box27686_17_gram442_run0.bind (run row27686Orientation.signs 29 0x63b996b8b39898b663529671974186217621984091402130321061a5917482a390a38493a9839783a27382735273817321738073765363527632)) = box27686_17_gram442_run32 := by decide +kernel

private theorem box27686_17_gram442_run : box27686_17_gram441_left.bind (run row27686Orientation.signs 61 0x63b996b8b39898b663529671974186217621984091402130321061a5917482a390a38493a9839783a2738273527381732173807376536352763284715371a051a6216321a94098402130321084a761a587a390a380a38493a983a27352732173a073807350739853954387a175a154a1a471a371a62121303210) = box27686_17_gram442_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x63b996b8b39898b663529671974186217621984091402130321061a5917482a390a38493a9839783a2738273527381732173807376536352763284715371a051a6216321a94098402130321084a761a587a390a380a38493a983a27352732173a073807350739853954387a175a154a1a471a371a62121303210 box27686_17_gram442_run0_eq (box27686_17_gram442_run32_eq)

def box27686_17_gram442 : Tree 12 := .close 61 0x63b996b8b39898b663529671974186217621984091402130321061a5917482a390a38493a9839783a2738273527381732173807376536352763284715371a051a6216321a94098402130321084a761a587a390a380a38493a983a27352732173a073807350739853954387a175a154a1a471a371a62121303210
private theorem box27686_17_gram442_checked : box27686_17_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram441_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram442_run (by decide +kernel)

private def box27686_17_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram441_right.bind (run row27686Orientation.signs 32 0x763286b99840961061a590a38493a98380736072635260525371a05170515031a62176219840321061a575a390a38493a983a273527321738073507376a284715371a051a62198402130321084a761a587a375a390a38493a983a273a073807350739853954387a175a154a1a471a371))).map Grid.toRows)
private def box27686_17_gram443_run0 : Option (Grid 12) := box27686_17_gram443_run0Rows.map Grid.ofRows
private theorem box27686_17_gram443_run0_eq : (box27686_17_gram441_right.bind (run row27686Orientation.signs 32 0x763286b99840961061a590a38493a98380736072635260525371a05170515031a62176219840321061a575a390a38493a983a273527321738073507376a284715371a051a62198402130321084a761a587a375a390a38493a983a273a073807350739853954387a175a154a1a471a371)) = box27686_17_gram443_run0 := by decide +kernel

private def box27686_17_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram443_run0.bind (run row27686Orientation.signs 24 0x763286b99840961061a590a38493a98380736072635260525371a05170515031a62176219840321061a575a390a38493))).map Grid.toRows)
private def box27686_17_gram443_run32 : Option (Grid 12) := box27686_17_gram443_run32Rows.map Grid.ofRows
private theorem box27686_17_gram443_run32_eq : (box27686_17_gram443_run0.bind (run row27686Orientation.signs 24 0x763286b99840961061a590a38493a98380736072635260525371a05170515031a62176219840321061a575a390a38493)) = box27686_17_gram443_run32 := by decide +kernel

private theorem box27686_17_gram443_run : box27686_17_gram441_right.bind (run row27686Orientation.signs 56 0x763286b99840961061a590a38493a98380736072635260525371a05170515031a62176219840321061a575a390a38493a983a273527321738073507376a284715371a051a62198402130321084a761a587a375a390a38493a983a273a073807350739853954387a175a154a1a471a371) = box27686_17_gram443_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x763286b99840961061a590a38493a98380736072635260525371a05170515031a62176219840321061a575a390a38493a983a273527321738073507376a284715371a051a62198402130321084a761a587a375a390a38493a983a273a073807350739853954387a175a154a1a471a371 box27686_17_gram443_run0_eq (box27686_17_gram443_run32_eq)

private def box27686_17_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram443_run32 0 0 3 7 (-1543093829064) false).map Grid.toRows)
private def box27686_17_gram443_left : Option (Grid 12) := box27686_17_gram443_leftRows.map Grid.ofRows
private theorem box27686_17_gram443_left_eq : splitChild? row27686Orientation.signs box27686_17_gram443_run32 0 0 3 7 (-1543093829064) false = box27686_17_gram443_left := by decide +kernel

private def box27686_17_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram443_run32 0 0 3 7 (-1543093829064) true).map Grid.toRows)
private def box27686_17_gram443_right : Option (Grid 12) := box27686_17_gram443_rightRows.map Grid.ofRows
private theorem box27686_17_gram443_right_eq : splitChild? row27686Orientation.signs box27686_17_gram443_run32 0 0 3 7 (-1543093829064) true = box27686_17_gram443_right := by decide +kernel

private def box27686_17_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram443_left.bind (run row27686Orientation.signs 32 0x8691968198618621914021309610321086b996b898b686a561a590a3a693a983857382738173217360726352637153717621a940984021309610321087a375a390a380a38493a98352732173a07380739143a371537143717031))).map Grid.toRows)
private def box27686_17_gram444_run0 : Option (Grid 12) := box27686_17_gram444_run0Rows.map Grid.ofRows
private theorem box27686_17_gram444_run0_eq : (box27686_17_gram443_left.bind (run row27686Orientation.signs 32 0x8691968198618621914021309610321086b996b898b686a561a590a3a693a983857382738173217360726352637153717621a940984021309610321087a375a390a380a38493a98352732173a07380739143a371537143717031)) = box27686_17_gram444_run0 := by decide +kernel

private def box27686_17_gram444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram444_run0.bind (run row27686Orientation.signs 13 0x8691968198618621914021309610321086b996b898b686a561a5))).map Grid.toRows)
private def box27686_17_gram444_run32 : Option (Grid 12) := box27686_17_gram444_run32Rows.map Grid.ofRows
private theorem box27686_17_gram444_run32_eq : (box27686_17_gram444_run0.bind (run row27686Orientation.signs 13 0x8691968198618621914021309610321086b996b898b686a561a5)) = box27686_17_gram444_run32 := by decide +kernel

private theorem box27686_17_gram444_run : box27686_17_gram443_left.bind (run row27686Orientation.signs 45 0x8691968198618621914021309610321086b996b898b686a561a590a3a693a983857382738173217360726352637153717621a940984021309610321087a375a390a380a38493a98352732173a07380739143a371537143717031) = box27686_17_gram444_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x8691968198618621914021309610321086b996b898b686a561a590a3a693a983857382738173217360726352637153717621a940984021309610321087a375a390a380a38493a98352732173a07380739143a371537143717031 box27686_17_gram444_run0_eq (box27686_17_gram444_run32_eq)

def box27686_17_gram444 : Tree 12 := .close 45 0x8691968198618621914021309610321086b996b898b686a561a590a3a693a983857382738173217360726352637153717621a940984021309610321087a375a390a380a38493a98352732173a07380739143a371537143717031
private theorem box27686_17_gram444_checked : box27686_17_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram443_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram444_run (by decide +kernel)

private def box27686_17_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram443_right.bind (run row27686Orientation.signs 32 0x961061a960a996b898b686a561a590a3a693a9839873857363526052967153719731a6217621a94098409140321097a387a375a390a380a3a983a27352732173a0739143a371637143717031))).map Grid.toRows)
private def box27686_17_gram445_run0 : Option (Grid 12) := box27686_17_gram445_run0Rows.map Grid.ofRows
private theorem box27686_17_gram445_run0_eq : (box27686_17_gram443_right.bind (run row27686Orientation.signs 32 0x961061a960a996b898b686a561a590a3a693a9839873857363526052967153719731a6217621a94098409140321097a387a375a390a380a3a983a27352732173a0739143a371637143717031)) = box27686_17_gram445_run0 := by decide +kernel

private def box27686_17_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram445_run0.bind (run row27686Orientation.signs 6 0x961061a960a996b898b686a5))).map Grid.toRows)
private def box27686_17_gram445_run32 : Option (Grid 12) := box27686_17_gram445_run32Rows.map Grid.ofRows
private theorem box27686_17_gram445_run32_eq : (box27686_17_gram445_run0.bind (run row27686Orientation.signs 6 0x961061a960a996b898b686a5)) = box27686_17_gram445_run32 := by decide +kernel

private theorem box27686_17_gram445_run : box27686_17_gram443_right.bind (run row27686Orientation.signs 38 0x961061a960a996b898b686a561a590a3a693a9839873857363526052967153719731a6217621a94098409140321097a387a375a390a380a3a983a27352732173a0739143a371637143717031) = box27686_17_gram445_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x961061a960a996b898b686a561a590a3a693a9839873857363526052967153719731a6217621a94098409140321097a387a375a390a380a3a983a27352732173a0739143a371637143717031 box27686_17_gram445_run0_eq (box27686_17_gram445_run32_eq)

def box27686_17_gram445 : Tree 12 := .close 38 0x961061a960a996b898b686a561a590a3a693a9839873857363526052967153719731a6217621a94098409140321097a387a375a390a380a3a983a27352732173a0739143a371637143717031
private theorem box27686_17_gram445_checked : box27686_17_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram443_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram445_run (by decide +kernel)

def box27686_17_gram443 : Tree 12 := .split 56 0x763286b99840961061a590a38493a98380736072635260525371a05170515031a62176219840321061a575a390a38493a983a273527321738073507376a284715371a051a62198402130321084a761a587a375a390a38493a983a273a073807350739853954387a175a154a1a471a371 3 7 (-1543093829064) box27686_17_gram444 box27686_17_gram445
private theorem box27686_17_gram443_checked : box27686_17_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram441_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram443_run box27686_17_gram443_left_eq box27686_17_gram443_right_eq box27686_17_gram444_checked box27686_17_gram445_checked

def box27686_17_gram441 : Tree 12 := .split 55 0x61a5a2732173a6212130321061a5a2732173a6212130321061a5a2732173a6212130321061a5a2732130321085732173a653635253712130321075a3527321735371a94021306320321075a3217340312130321087a32173a0739143607287a175a1a471a3715371437170312130 1 10 (126464569001375) box27686_17_gram442 box27686_17_gram443
private theorem box27686_17_gram441_checked : box27686_17_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram435_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram441_run box27686_17_gram441_left_eq box27686_17_gram441_right_eq box27686_17_gram442_checked box27686_17_gram443_checked

def box27686_17_gram435 : Tree 12 := .split 2 0x32707031 1 7 (-80379861973071) box27686_17_gram436 box27686_17_gram441
private theorem box27686_17_gram435_checked : box27686_17_gram435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram434_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram435_run box27686_17_gram435_left_eq box27686_17_gram435_right_eq box27686_17_gram436_checked box27686_17_gram441_checked

private theorem box27686_17_gram446_run : box27686_17_gram434_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram434_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram434_right

private def box27686_17_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram434_right 0 0 1 7 (-80379861973071) false).map Grid.toRows)
private def box27686_17_gram446_left : Option (Grid 12) := box27686_17_gram446_leftRows.map Grid.ofRows
private theorem box27686_17_gram446_left_eq : splitChild? row27686Orientation.signs box27686_17_gram434_right 0 0 1 7 (-80379861973071) false = box27686_17_gram446_left := by decide +kernel

private def box27686_17_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram434_right 0 0 1 7 (-80379861973071) true).map Grid.toRows)
private def box27686_17_gram446_right : Option (Grid 12) := box27686_17_gram446_rightRows.map Grid.ofRows
private theorem box27686_17_gram446_right_eq : splitChild? row27686Orientation.signs box27686_17_gram434_right 0 0 1 7 (-80379861973071) true = box27686_17_gram446_right := by decide +kernel

private def box27686_17_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram446_left.bind (run row27686Orientation.signs 29 0x817387418493984084718793984097408493847397415031a9409140981087a32173a0738073a3414031327087a39143a471a371537143717031))).map Grid.toRows)
private def box27686_17_gram447_run0 : Option (Grid 12) := box27686_17_gram447_run0Rows.map Grid.ofRows
private theorem box27686_17_gram447_run0_eq : (box27686_17_gram446_left.bind (run row27686Orientation.signs 29 0x817387418493984084718793984097408493847397415031a9409140981087a32173a0738073a3414031327087a39143a471a371537143717031)) = box27686_17_gram447_run0 := by decide +kernel

private theorem box27686_17_gram447_run : box27686_17_gram446_left.bind (run row27686Orientation.signs 29 0x817387418493984084718793984097408493847397415031a9409140981087a32173a0738073a3414031327087a39143a471a371537143717031) = box27686_17_gram447_run0 :=
  box27686_17_gram447_run0_eq

private def box27686_17_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram447_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram447_left : Option (Grid 12) := box27686_17_gram447_leftRows.map Grid.ofRows
private theorem box27686_17_gram447_left_eq : splitChild? row27686Orientation.signs box27686_17_gram447_run0 0 0 1 10 (126464569001375) false = box27686_17_gram447_left := by decide +kernel

private def box27686_17_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram447_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram447_right : Option (Grid 12) := box27686_17_gram447_rightRows.map Grid.ofRows
private theorem box27686_17_gram447_right_eq : splitChild? row27686Orientation.signs box27686_17_gram447_run0 0 0 1 10 (126464569001375) true = box27686_17_gram447_right := by decide +kernel

private def box27686_17_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram447_left.bind (run row27686Orientation.signs 32 0xb372b781b75132a0b398b198a098b785b265b794a094b184917498a387a390a3b193a9839783b5738573a273527381738073857153718741a34132a0a490a940b39884a7b794a09498a387a390a3a983b7839873a2738173a07387a175a1a471a3718741a341))).map Grid.toRows)
private def box27686_17_gram448_run0 : Option (Grid 12) := box27686_17_gram448_run0Rows.map Grid.ofRows
private theorem box27686_17_gram448_run0_eq : (box27686_17_gram447_left.bind (run row27686Orientation.signs 32 0xb372b781b75132a0b398b198a098b785b265b794a094b184917498a387a390a3b193a9839783b5738573a273527381738073857153718741a34132a0a490a940b39884a7b794a09498a387a390a3a983b7839873a2738173a07387a175a1a471a3718741a341)) = box27686_17_gram448_run0 := by decide +kernel

private def box27686_17_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram448_run0.bind (run row27686Orientation.signs 19 0xb372b781b75132a0b398b198a098b785b265b794a094b184917498a387a390a3b193a9839783))).map Grid.toRows)
private def box27686_17_gram448_run32 : Option (Grid 12) := box27686_17_gram448_run32Rows.map Grid.ofRows
private theorem box27686_17_gram448_run32_eq : (box27686_17_gram448_run0.bind (run row27686Orientation.signs 19 0xb372b781b75132a0b398b198a098b785b265b794a094b184917498a387a390a3b193a9839783)) = box27686_17_gram448_run32 := by decide +kernel

private theorem box27686_17_gram448_run : box27686_17_gram447_left.bind (run row27686Orientation.signs 51 0xb372b781b75132a0b398b198a098b785b265b794a094b184917498a387a390a3b193a9839783b5738573a273527381738073857153718741a34132a0a490a940b39884a7b794a09498a387a390a3a983b7839873a2738173a07387a175a1a471a3718741a341) = box27686_17_gram448_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xb372b781b75132a0b398b198a098b785b265b794a094b184917498a387a390a3b193a9839783b5738573a273527381738073857153718741a34132a0a490a940b39884a7b794a09498a387a390a3a983b7839873a2738173a07387a175a1a471a3718741a341 box27686_17_gram448_run0_eq (box27686_17_gram448_run32_eq)

def box27686_17_gram448 : Tree 12 := .close 51 0xb372b781b75132a0b398b198a098b785b265b794a094b184917498a387a390a3b193a9839783b5738573a273527381738073857153718741a34132a0a490a940b39884a7b794a09498a387a390a3a983b7839873a2738173a07387a175a1a471a3718741a341
private theorem box27686_17_gram448_checked : box27686_17_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram447_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram448_run (by decide +kernel)

private def box27686_17_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram447_right.bind (run row27686Orientation.signs 32 0xa965a69395629671957163b996b8b3988621a940984061a5917492a390a39783827381738073a653765363528471632087a3a983a27352738173a073605253718741a34187a3527375a1a471a341))).map Grid.toRows)
private def box27686_17_gram449_run0 : Option (Grid 12) := box27686_17_gram449_run0Rows.map Grid.ofRows
private theorem box27686_17_gram449_run0_eq : (box27686_17_gram447_right.bind (run row27686Orientation.signs 32 0xa965a69395629671957163b996b8b3988621a940984061a5917492a390a39783827381738073a653765363528471632087a3a983a27352738173a073605253718741a34187a3527375a1a471a341)) = box27686_17_gram449_run0 := by decide +kernel

private def box27686_17_gram449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram449_run0.bind (run row27686Orientation.signs 7 0xa965a69395629671957163b996b8))).map Grid.toRows)
private def box27686_17_gram449_run32 : Option (Grid 12) := box27686_17_gram449_run32Rows.map Grid.ofRows
private theorem box27686_17_gram449_run32_eq : (box27686_17_gram449_run0.bind (run row27686Orientation.signs 7 0xa965a69395629671957163b996b8)) = box27686_17_gram449_run32 := by decide +kernel

private theorem box27686_17_gram449_run : box27686_17_gram447_right.bind (run row27686Orientation.signs 39 0xa965a69395629671957163b996b8b3988621a940984061a5917492a390a39783827381738073a653765363528471632087a3a983a27352738173a073605253718741a34187a3527375a1a471a341) = box27686_17_gram449_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa965a69395629671957163b996b8b3988621a940984061a5917492a390a39783827381738073a653765363528471632087a3a983a27352738173a073605253718741a34187a3527375a1a471a341 box27686_17_gram449_run0_eq (box27686_17_gram449_run32_eq)

def box27686_17_gram449 : Tree 12 := .close 39 0xa965a69395629671957163b996b8b3988621a940984061a5917492a390a39783827381738073a653765363528471632087a3a983a27352738173a073605253718741a34187a3527375a1a471a341
private theorem box27686_17_gram449_checked : box27686_17_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram447_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram449_run (by decide +kernel)

def box27686_17_gram447 : Tree 12 := .split 29 0x817387418493984084718793984097408493847397415031a9409140981087a32173a0738073a3414031327087a39143a471a371537143717031 1 10 (126464569001375) box27686_17_gram448 box27686_17_gram449
private theorem box27686_17_gram447_checked : box27686_17_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram446_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram447_run box27686_17_gram447_left_eq box27686_17_gram447_right_eq box27686_17_gram448_checked box27686_17_gram449_checked

private def box27686_17_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram446_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a6536352321052732173321021733210217353716320321075a3849321736052503198403210849384735273217380735073985395438571547153714031327087a3914387a175a1a471a371637143717031))).map Grid.toRows)
private def box27686_17_gram450_run0 : Option (Grid 12) := box27686_17_gram450_run0Rows.map Grid.ofRows
private theorem box27686_17_gram450_run0_eq : (box27686_17_gram446_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a6536352321052732173321021733210217353716320321075a3849321736052503198403210849384735273217380735073985395438571547153714031327087a3914387a175a1a471a371637143717031)) = box27686_17_gram450_run0 := by decide +kernel

private def box27686_17_gram450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram450_run0.bind (run row27686Orientation.signs 12 0x61a5a2732173a65363523210527321733210217332102173))).map Grid.toRows)
private def box27686_17_gram450_run32 : Option (Grid 12) := box27686_17_gram450_run32Rows.map Grid.ofRows
private theorem box27686_17_gram450_run32_eq : (box27686_17_gram450_run0.bind (run row27686Orientation.signs 12 0x61a5a2732173a65363523210527321733210217332102173)) = box27686_17_gram450_run32 := by decide +kernel

private theorem box27686_17_gram450_run : box27686_17_gram446_right.bind (run row27686Orientation.signs 44 0x61a5a2732173a6536352321052732173321021733210217353716320321075a3849321736052503198403210849384735273217380735073985395438571547153714031327087a3914387a175a1a471a371637143717031) = box27686_17_gram450_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x61a5a2732173a6536352321052732173321021733210217353716320321075a3849321736052503198403210849384735273217380735073985395438571547153714031327087a3914387a175a1a471a371637143717031 box27686_17_gram450_run0_eq (box27686_17_gram450_run32_eq)

private def box27686_17_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram450_run32 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram450_left : Option (Grid 12) := box27686_17_gram450_leftRows.map Grid.ofRows
private theorem box27686_17_gram450_left_eq : splitChild? row27686Orientation.signs box27686_17_gram450_run32 0 0 1 10 (126464569001375) false = box27686_17_gram450_left := by decide +kernel

private def box27686_17_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram450_run32 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram450_right : Option (Grid 12) := box27686_17_gram450_rightRows.map Grid.ofRows
private theorem box27686_17_gram450_right_eq : splitChild? row27686Orientation.signs box27686_17_gram450_run32 0 0 1 10 (126464569001375) true = box27686_17_gram450_right := by decide +kernel

private def box27686_17_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram450_left.bind (run row27686Orientation.signs 32 0x63a996b8a39898b696a5957498a397839573635296a1a6218621a940984096b861a5917487a390a38493a9839783a2738273527381732173a0738471547153717051a341a6218621a9409840321084a761a5a67587a382a380a3a27382732173a0738073507387a175a1a471a371a341a6213210))).map Grid.toRows)
private def box27686_17_gram451_run0 : Option (Grid 12) := box27686_17_gram451_run0Rows.map Grid.ofRows
private theorem box27686_17_gram451_run0_eq : (box27686_17_gram450_left.bind (run row27686Orientation.signs 32 0x63a996b8a39898b696a5957498a397839573635296a1a6218621a940984096b861a5917487a390a38493a9839783a2738273527381732173a0738471547153717051a341a6218621a9409840321084a761a5a67587a382a380a3a27382732173a0738073507387a175a1a471a371a341a6213210)) = box27686_17_gram451_run0 := by decide +kernel

private def box27686_17_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram451_run0.bind (run row27686Orientation.signs 26 0x63a996b8a39898b696a5957498a397839573635296a1a6218621a940984096b861a5917487a390a38493a9839783a27382735273))).map Grid.toRows)
private def box27686_17_gram451_run32 : Option (Grid 12) := box27686_17_gram451_run32Rows.map Grid.ofRows
private theorem box27686_17_gram451_run32_eq : (box27686_17_gram451_run0.bind (run row27686Orientation.signs 26 0x63a996b8a39898b696a5957498a397839573635296a1a6218621a940984096b861a5917487a390a38493a9839783a27382735273)) = box27686_17_gram451_run32 := by decide +kernel

private theorem box27686_17_gram451_run : box27686_17_gram450_left.bind (run row27686Orientation.signs 58 0x63a996b8a39898b696a5957498a397839573635296a1a6218621a940984096b861a5917487a390a38493a9839783a2738273527381732173a0738471547153717051a341a6218621a9409840321084a761a5a67587a382a380a3a27382732173a0738073507387a175a1a471a371a341a6213210) = box27686_17_gram451_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x63a996b8a39898b696a5957498a397839573635296a1a6218621a940984096b861a5917487a390a38493a9839783a2738273527381732173a0738471547153717051a341a6218621a9409840321084a761a5a67587a382a380a3a27382732173a0738073507387a175a1a471a371a341a6213210 box27686_17_gram451_run0_eq (box27686_17_gram451_run32_eq)

def box27686_17_gram451 : Tree 12 := .close 58 0x63a996b8a39898b696a5957498a397839573635296a1a6218621a940984096b861a5917487a390a38493a9839783a2738273527381732173a0738471547153717051a341a6218621a9409840321084a761a5a67587a382a380a3a27382732173a0738073507387a175a1a471a371a341a6213210
private theorem box27686_17_gram451_checked : box27686_17_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram450_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram451_run (by decide +kernel)

private def box27686_17_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram450_right.bind (run row27686Orientation.signs 32 0x98b696a586a5a693857395626352321086b996b892a39671974187418621a94098409540914061a597a390a38493a9838273527381732173807376a287a18471a05170515031a621a9409840321061a587a3a2738173217380735073847154715371a341a621321084a761a587a3a273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram452_run0 : Option (Grid 12) := box27686_17_gram452_run0Rows.map Grid.ofRows
private theorem box27686_17_gram452_run0_eq : (box27686_17_gram450_right.bind (run row27686Orientation.signs 32 0x98b696a586a5a693857395626352321086b996b892a39671974187418621a94098409540914061a597a390a38493a9838273527381732173807376a287a18471a05170515031a621a9409840321061a587a3a2738173217380735073847154715371a341a621321084a761a587a3a273a07387a175a1a471a371)) = box27686_17_gram452_run0 := by decide +kernel

private def box27686_17_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram452_run0.bind (run row27686Orientation.signs 29 0x98b696a586a5a693857395626352321086b996b892a39671974187418621a94098409540914061a597a390a38493a98382735273817321738073))).map Grid.toRows)
private def box27686_17_gram452_run32 : Option (Grid 12) := box27686_17_gram452_run32Rows.map Grid.ofRows
private theorem box27686_17_gram452_run32_eq : (box27686_17_gram452_run0.bind (run row27686Orientation.signs 29 0x98b696a586a5a693857395626352321086b996b892a39671974187418621a94098409540914061a597a390a38493a98382735273817321738073)) = box27686_17_gram452_run32 := by decide +kernel

private theorem box27686_17_gram452_run : box27686_17_gram450_right.bind (run row27686Orientation.signs 61 0x98b696a586a5a693857395626352321086b996b892a39671974187418621a94098409540914061a597a390a38493a9838273527381732173807376a287a18471a05170515031a621a9409840321061a587a3a2738173217380735073847154715371a341a621321084a761a587a3a273a07387a175a1a471a371) = box27686_17_gram452_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x98b696a586a5a693857395626352321086b996b892a39671974187418621a94098409540914061a597a390a38493a9838273527381732173807376a287a18471a05170515031a621a9409840321061a587a3a2738173217380735073847154715371a341a621321084a761a587a3a273a07387a175a1a471a371 box27686_17_gram452_run0_eq (box27686_17_gram452_run32_eq)

def box27686_17_gram452 : Tree 12 := .close 61 0x98b696a586a5a693857395626352321086b996b892a39671974187418621a94098409540914061a597a390a38493a9838273527381732173807376a287a18471a05170515031a621a9409840321061a587a3a2738173217380735073847154715371a341a621321084a761a587a3a273a07387a175a1a471a371
private theorem box27686_17_gram452_checked : box27686_17_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram450_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram452_run (by decide +kernel)

def box27686_17_gram450 : Tree 12 := .split 44 0x61a5a2732173a6536352321052732173321021733210217353716320321075a3849321736052503198403210849384735273217380735073985395438571547153714031327087a3914387a175a1a471a371637143717031 1 10 (126464569001375) box27686_17_gram451 box27686_17_gram452
private theorem box27686_17_gram450_checked : box27686_17_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram446_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram450_run box27686_17_gram450_left_eq box27686_17_gram450_right_eq box27686_17_gram451_checked box27686_17_gram452_checked

def box27686_17_gram446 : Tree 12 := .split 0 0x0 1 7 (-80379861973071) box27686_17_gram447 box27686_17_gram450
private theorem box27686_17_gram446_checked : box27686_17_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram434_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram446_run box27686_17_gram446_left_eq box27686_17_gram446_right_eq box27686_17_gram447_checked box27686_17_gram450_checked

def box27686_17_gram434 : Tree 12 := .split 1 0xa941 3 7 (4418503317507) box27686_17_gram435 box27686_17_gram446
theorem box27686_17_gram434_checked : box27686_17_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram433_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram434_run box27686_17_gram434_left_eq box27686_17_gram434_right_eq box27686_17_gram435_checked box27686_17_gram446_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
