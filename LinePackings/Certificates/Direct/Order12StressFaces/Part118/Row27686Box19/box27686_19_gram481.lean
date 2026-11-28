module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram480_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_19_gram481_run0 : Option (Grid 12) := box27686_19_gram481_run0Rows.map Grid.ofRows
private theorem box27686_19_gram481_run0_eq : (box27686_19_gram480_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_19_gram481_run0 := by decide +kernel

private theorem box27686_19_gram481_run : box27686_19_gram480_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_19_gram481_run0 :=
  box27686_19_gram481_run0_eq

private def box27686_19_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram481_run0 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram481_left : Option (Grid 12) := box27686_19_gram481_leftRows.map Grid.ofRows
private theorem box27686_19_gram481_left_eq : splitChild? row27686Orientation.signs box27686_19_gram481_run0 0 0 1 7 (-81242858479229) false = box27686_19_gram481_left := by decide +kernel

private def box27686_19_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram481_run0 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram481_right : Option (Grid 12) := box27686_19_gram481_rightRows.map Grid.ofRows
private theorem box27686_19_gram481_right_eq : splitChild? row27686Orientation.signs box27686_19_gram481_run0 0 0 1 7 (-81242858479229) true = box27686_19_gram481_right := by decide +kernel

private def box27686_19_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram481_left.bind (run row27686Orientation.signs 13 0x50312173537198314031327075a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_19_gram482_run0 : Option (Grid 12) := box27686_19_gram482_run0Rows.map Grid.ofRows
private theorem box27686_19_gram482_run0_eq : (box27686_19_gram481_left.bind (run row27686Orientation.signs 13 0x50312173537198314031327075a3914375a1a471a37143717031)) = box27686_19_gram482_run0 := by decide +kernel

private theorem box27686_19_gram482_run : box27686_19_gram481_left.bind (run row27686Orientation.signs 13 0x50312173537198314031327075a3914375a1a471a37143717031) = box27686_19_gram482_run0 :=
  box27686_19_gram482_run0_eq

private def box27686_19_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram482_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram482_left : Option (Grid 12) := box27686_19_gram482_leftRows.map Grid.ofRows
private theorem box27686_19_gram482_left_eq : splitChild? row27686Orientation.signs box27686_19_gram482_run0 0 0 1 10 (127148088925996) false = box27686_19_gram482_left := by decide +kernel

private def box27686_19_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram482_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram482_right : Option (Grid 12) := box27686_19_gram482_rightRows.map Grid.ofRows
private theorem box27686_19_gram482_right_eq : splitChild? row27686Orientation.signs box27686_19_gram482_run0 0 0 1 10 (127148088925996) true = box27686_19_gram482_right := by decide +kernel

private def box27686_19_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram482_left.bind (run row27686Orientation.signs 32 0xa965957496a3a6939783a6539562635287a196a13270a94063b996b8b398917498a392a3a983a27352738173a073a653635270518741503186213270a9409840632087a390a38493a983978382738173a07380735073615260528471547153717051a341a041a940981084a7a67587a380a35273a0738073507387a175a1a471a371a341))).map Grid.toRows)
private def box27686_19_gram483_run0 : Option (Grid 12) := box27686_19_gram483_run0Rows.map Grid.ofRows
private theorem box27686_19_gram483_run0_eq : (box27686_19_gram482_left.bind (run row27686Orientation.signs 32 0xa965957496a3a6939783a6539562635287a196a13270a94063b996b8b398917498a392a3a983a27352738173a073a653635270518741503186213270a9409840632087a390a38493a983978382738173a07380735073615260528471547153717051a341a041a940981084a7a67587a380a35273a0738073507387a175a1a471a371a341)) = box27686_19_gram483_run0 := by decide +kernel

private def box27686_19_gram483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram483_run0.bind (run row27686Orientation.signs 32 0xa965957496a3a6939783a6539562635287a196a13270a94063b996b8b398917498a392a3a983a27352738173a073a653635270518741503186213270a9409840632087a3))).map Grid.toRows)
private def box27686_19_gram483_run32 : Option (Grid 12) := box27686_19_gram483_run32Rows.map Grid.ofRows
private theorem box27686_19_gram483_run32_eq : (box27686_19_gram483_run0.bind (run row27686Orientation.signs 32 0xa965957496a3a6939783a6539562635287a196a13270a94063b996b8b398917498a392a3a983a27352738173a073a653635270518741503186213270a9409840632087a3)) = box27686_19_gram483_run32 := by decide +kernel

private def box27686_19_gram483_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram483_run32.bind (run row27686Orientation.signs 2 0xa9659574))).map Grid.toRows)
private def box27686_19_gram483_run64 : Option (Grid 12) := box27686_19_gram483_run64Rows.map Grid.ofRows
private theorem box27686_19_gram483_run64_eq : (box27686_19_gram483_run32.bind (run row27686Orientation.signs 2 0xa9659574)) = box27686_19_gram483_run64 := by decide +kernel

private theorem box27686_19_gram483_run : box27686_19_gram482_left.bind (run row27686Orientation.signs 66 0xa965957496a3a6939783a6539562635287a196a13270a94063b996b8b398917498a392a3a983a27352738173a073a653635270518741503186213270a9409840632087a390a38493a983978382738173a07380735073615260528471547153717051a341a041a940981084a7a67587a380a35273a0738073507387a175a1a471a371a341) = box27686_19_gram483_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xa965957496a3a6939783a6539562635287a196a13270a94063b996b8b398917498a392a3a983a27352738173a073a653635270518741503186213270a9409840632087a390a38493a983978382738173a07380735073615260528471547153717051a341a041a940981084a7a67587a380a35273a0738073507387a175a1a471a371a341 box27686_19_gram483_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xa965957496a3a6939783a6539562635287a196a13270a94063b996b8b398917498a392a3a983a27352738173a073a653635270518741503186213270a9409840632087a3 box27686_19_gram483_run32_eq (box27686_19_gram483_run64_eq))

def box27686_19_gram483 : Tree 12 := .close 66 0xa965957496a3a6939783a6539562635287a196a13270a94063b996b8b398917498a392a3a983a27352738173a073a653635270518741503186213270a9409840632087a390a38493a983978382738173a07380735073615260528471547153717051a341a041a940981084a7a67587a380a35273a0738073507387a175a1a471a371a341
private theorem box27686_19_gram483_checked : box27686_19_gram483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram482_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram483_run (by decide +kernel)

private def box27686_19_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram482_right.bind (run row27686Orientation.signs 23 0x8741817387418493a9409840632087a3849352738073605284715371a34184a787a35273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram484_run0 : Option (Grid 12) := box27686_19_gram484_run0Rows.map Grid.ofRows
private theorem box27686_19_gram484_run0_eq : (box27686_19_gram482_right.bind (run row27686Orientation.signs 23 0x8741817387418493a9409840632087a3849352738073605284715371a34184a787a35273a07387a175a1a471a371)) = box27686_19_gram484_run0 := by decide +kernel

private theorem box27686_19_gram484_run : box27686_19_gram482_right.bind (run row27686Orientation.signs 23 0x8741817387418493a9409840632087a3849352738073605284715371a34184a787a35273a07387a175a1a471a371) = box27686_19_gram484_run0 :=
  box27686_19_gram484_run0_eq

private def box27686_19_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram484_run0 0 0 3 7 (-670740049417) false).map Grid.toRows)
private def box27686_19_gram484_left : Option (Grid 12) := box27686_19_gram484_leftRows.map Grid.ofRows
private theorem box27686_19_gram484_left_eq : splitChild? row27686Orientation.signs box27686_19_gram484_run0 0 0 3 7 (-670740049417) false = box27686_19_gram484_left := by decide +kernel

private def box27686_19_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram484_run0 0 0 3 7 (-670740049417) true).map Grid.toRows)
private def box27686_19_gram484_right : Option (Grid 12) := box27686_19_gram484_rightRows.map Grid.ofRows
private theorem box27686_19_gram484_right_eq : splitChild? row27686Orientation.signs box27686_19_gram484_run0 0 0 3 7 (-670740049417) true = box27686_19_gram484_right := by decide +kernel

private def box27686_19_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram484_left.bind (run row27686Orientation.signs 32 0xa971a9619761a6517651a6906190961060a996b861a5a675a69391737692635260527632967163718621a94096b861a5917492a397839873a2738273527381732173a653769263525371a05187415031403186213270a940974061a597a387a375a392a390a38493a983a2738273527381732173a0735073a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_19_gram485_run0 : Option (Grid 12) := box27686_19_gram485_run0Rows.map Grid.ofRows
private theorem box27686_19_gram485_run0_eq : (box27686_19_gram484_left.bind (run row27686Orientation.signs 32 0xa971a9619761a6517651a6906190961060a996b861a5a675a69391737692635260527632967163718621a94096b861a5917492a397839873a2738273527381732173a653769263525371a05187415031403186213270a940974061a597a387a375a392a390a38493a983a2738273527381732173a0735073a6536352a3715371437170313270)) = box27686_19_gram485_run0 := by decide +kernel

private def box27686_19_gram485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram485_run0.bind (run row27686Orientation.signs 32 0xa971a9619761a6517651a6906190961060a996b861a5a675a69391737692635260527632967163718621a94096b861a5917492a397839873a2738273527381732173a6537692))).map Grid.toRows)
private def box27686_19_gram485_run32 : Option (Grid 12) := box27686_19_gram485_run32Rows.map Grid.ofRows
private theorem box27686_19_gram485_run32_eq : (box27686_19_gram485_run0.bind (run row27686Orientation.signs 32 0xa971a9619761a6517651a6906190961060a996b861a5a675a69391737692635260527632967163718621a94096b861a5917492a397839873a2738273527381732173a6537692)) = box27686_19_gram485_run32 := by decide +kernel

private def box27686_19_gram485_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram485_run32.bind (run row27686Orientation.signs 3 0xa971a9619761))).map Grid.toRows)
private def box27686_19_gram485_run64 : Option (Grid 12) := box27686_19_gram485_run64Rows.map Grid.ofRows
private theorem box27686_19_gram485_run64_eq : (box27686_19_gram485_run32.bind (run row27686Orientation.signs 3 0xa971a9619761)) = box27686_19_gram485_run64 := by decide +kernel

private theorem box27686_19_gram485_run : box27686_19_gram484_left.bind (run row27686Orientation.signs 67 0xa971a9619761a6517651a6906190961060a996b861a5a675a69391737692635260527632967163718621a94096b861a5917492a397839873a2738273527381732173a653769263525371a05187415031403186213270a940974061a597a387a375a392a390a38493a983a2738273527381732173a0735073a6536352a3715371437170313270) = box27686_19_gram485_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0xa971a9619761a6517651a6906190961060a996b861a5a675a69391737692635260527632967163718621a94096b861a5917492a397839873a2738273527381732173a653769263525371a05187415031403186213270a940974061a597a387a375a392a390a38493a983a2738273527381732173a0735073a6536352a3715371437170313270 box27686_19_gram485_run0_eq (run_from_eq row27686Orientation.signs 32 3 0xa971a9619761a6517651a6906190961060a996b861a5a675a69391737692635260527632967163718621a94096b861a5917492a397839873a2738273527381732173a6537692 box27686_19_gram485_run32_eq (box27686_19_gram485_run64_eq))

def box27686_19_gram485 : Tree 12 := .close 67 0xa971a9619761a6517651a6906190961060a996b861a5a675a69391737692635260527632967163718621a94096b861a5917492a397839873a2738273527381732173a653769263525371a05187415031403186213270a940974061a597a387a375a392a390a38493a983a2738273527381732173a0735073a6536352a3715371437170313270
private theorem box27686_19_gram485_checked : box27686_19_gram485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram484_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram485_run (by decide +kernel)

private def box27686_19_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram484_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a6939562635296719571a940974096b8917492a397839873a273403186213270974061a597a387a390a3a9838273527381732173a073a65376536352a37163715371437170313270))).map Grid.toRows)
private def box27686_19_gram486_run0 : Option (Grid 12) := box27686_19_gram486_run0Rows.map Grid.ofRows
private theorem box27686_19_gram486_run0_eq : (box27686_19_gram484_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a6939562635296719571a940974096b8917492a397839873a273403186213270974061a597a387a390a3a9838273527381732173a073a65376536352a37163715371437170313270)) = box27686_19_gram486_run0 := by decide +kernel

private def box27686_19_gram486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram486_run0.bind (run row27686Orientation.signs 8 0x529696a5a67592a3a693956263529671))).map Grid.toRows)
private def box27686_19_gram486_run32 : Option (Grid 12) := box27686_19_gram486_run32Rows.map Grid.ofRows
private theorem box27686_19_gram486_run32_eq : (box27686_19_gram486_run0.bind (run row27686Orientation.signs 8 0x529696a5a67592a3a693956263529671)) = box27686_19_gram486_run32 := by decide +kernel

private theorem box27686_19_gram486_run : box27686_19_gram484_right.bind (run row27686Orientation.signs 40 0x529696a5a67592a3a6939562635296719571a940974096b8917492a397839873a273403186213270974061a597a387a390a3a9838273527381732173a073a65376536352a37163715371437170313270) = box27686_19_gram486_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x529696a5a67592a3a6939562635296719571a940974096b8917492a397839873a273403186213270974061a597a387a390a3a9838273527381732173a073a65376536352a37163715371437170313270 box27686_19_gram486_run0_eq (box27686_19_gram486_run32_eq)

def box27686_19_gram486 : Tree 12 := .close 40 0x529696a5a67592a3a6939562635296719571a940974096b8917492a397839873a273403186213270974061a597a387a390a3a9838273527381732173a073a65376536352a37163715371437170313270
private theorem box27686_19_gram486_checked : box27686_19_gram486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram484_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram486_run (by decide +kernel)

def box27686_19_gram484 : Tree 12 := .split 23 0x8741817387418493a9409840632087a3849352738073605284715371a34184a787a35273a07387a175a1a471a371 3 7 (-670740049417) box27686_19_gram485 box27686_19_gram486
private theorem box27686_19_gram484_checked : box27686_19_gram484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram482_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram484_run box27686_19_gram484_left_eq box27686_19_gram484_right_eq box27686_19_gram485_checked box27686_19_gram486_checked

def box27686_19_gram482 : Tree 12 := .split 13 0x50312173537198314031327075a3914375a1a471a37143717031 1 10 (127148088925996) box27686_19_gram483 box27686_19_gram484
private theorem box27686_19_gram482_checked : box27686_19_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram481_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram482_run box27686_19_gram482_left_eq box27686_19_gram482_right_eq box27686_19_gram483_checked box27686_19_gram484_checked

private def box27686_19_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram481_right.bind (run row27686Orientation.signs 21 0x2130321085732173537121303210403121306320321087a375a321739143607287a175a1437170312130))).map Grid.toRows)
private def box27686_19_gram487_run0 : Option (Grid 12) := box27686_19_gram487_run0Rows.map Grid.ofRows
private theorem box27686_19_gram487_run0_eq : (box27686_19_gram481_right.bind (run row27686Orientation.signs 21 0x2130321085732173537121303210403121306320321087a375a321739143607287a175a1437170312130)) = box27686_19_gram487_run0 := by decide +kernel

private theorem box27686_19_gram487_run : box27686_19_gram481_right.bind (run row27686Orientation.signs 21 0x2130321085732173537121303210403121306320321087a375a321739143607287a175a1437170312130) = box27686_19_gram487_run0 :=
  box27686_19_gram487_run0_eq

private def box27686_19_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram487_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram487_left : Option (Grid 12) := box27686_19_gram487_leftRows.map Grid.ofRows
private theorem box27686_19_gram487_left_eq : splitChild? row27686Orientation.signs box27686_19_gram487_run0 0 0 1 10 (127148088925996) false = box27686_19_gram487_left := by decide +kernel

private def box27686_19_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram487_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram487_right : Option (Grid 12) := box27686_19_gram487_rightRows.map Grid.ofRows
private theorem box27686_19_gram487_right_eq : splitChild? row27686Orientation.signs box27686_19_gram487_run0 0 0 1 10 (127148088925996) true = box27686_19_gram487_right := by decide +kernel

private def box27686_19_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram487_left.bind (run row27686Orientation.signs 32 0x91749154549391739753956296a196b892a3a983a27352738621a940984095402130321061a5a67582a390a38493a983a2738273817321738073a6536352847154715371a051a94098402130321084a787a380a3849352732173a073807350739853954387a175a154a1a471a37121303210))).map Grid.toRows)
private def box27686_19_gram488_run0 : Option (Grid 12) := box27686_19_gram488_run0Rows.map Grid.ofRows
private theorem box27686_19_gram488_run0_eq : (box27686_19_gram487_left.bind (run row27686Orientation.signs 32 0x91749154549391739753956296a196b892a3a983a27352738621a940984095402130321061a5a67582a390a38493a983a2738273817321738073a6536352847154715371a051a94098402130321084a787a380a3849352732173a073807350739853954387a175a154a1a471a37121303210)) = box27686_19_gram488_run0 := by decide +kernel

private def box27686_19_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram488_run0.bind (run row27686Orientation.signs 25 0x91749154549391739753956296a196b892a3a983a27352738621a940984095402130321061a5a67582a390a38493a983a273))).map Grid.toRows)
private def box27686_19_gram488_run32 : Option (Grid 12) := box27686_19_gram488_run32Rows.map Grid.ofRows
private theorem box27686_19_gram488_run32_eq : (box27686_19_gram488_run0.bind (run row27686Orientation.signs 25 0x91749154549391739753956296a196b892a3a983a27352738621a940984095402130321061a5a67582a390a38493a983a273)) = box27686_19_gram488_run32 := by decide +kernel

private theorem box27686_19_gram488_run : box27686_19_gram487_left.bind (run row27686Orientation.signs 57 0x91749154549391739753956296a196b892a3a983a27352738621a940984095402130321061a5a67582a390a38493a983a2738273817321738073a6536352847154715371a051a94098402130321084a787a380a3849352732173a073807350739853954387a175a154a1a471a37121303210) = box27686_19_gram488_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x91749154549391739753956296a196b892a3a983a27352738621a940984095402130321061a5a67582a390a38493a983a2738273817321738073a6536352847154715371a051a94098402130321084a787a380a3849352732173a073807350739853954387a175a154a1a471a37121303210 box27686_19_gram488_run0_eq (box27686_19_gram488_run32_eq)

def box27686_19_gram488 : Tree 12 := .close 57 0x91749154549391739753956296a196b892a3a983a27352738621a940984095402130321061a5a67582a390a38493a983a2738273817321738073a6536352847154715371a051a94098402130321084a787a380a3849352732173a073807350739853954387a175a154a1a471a37121303210
private theorem box27686_19_gram488_checked : box27686_19_gram488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram487_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram488_run (by decide +kernel)

private def box27686_19_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram487_right.bind (run row27686Orientation.signs 32 0xa94098406352605261a584935031a621321061a5a2735273a62121303210a2732173807350736152847153712130321084a787a375a352732173a0739853954387a175a154a1a471a37121303210))).map Grid.toRows)
private def box27686_19_gram489_run0 : Option (Grid 12) := box27686_19_gram489_run0Rows.map Grid.ofRows
private theorem box27686_19_gram489_run0_eq : (box27686_19_gram487_right.bind (run row27686Orientation.signs 32 0xa94098406352605261a584935031a621321061a5a2735273a62121303210a2732173807350736152847153712130321084a787a375a352732173a0739853954387a175a154a1a471a37121303210)) = box27686_19_gram489_run0 := by decide +kernel

private def box27686_19_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram489_run0.bind (run row27686Orientation.signs 7 0xa94098406352605261a584935031))).map Grid.toRows)
private def box27686_19_gram489_run32 : Option (Grid 12) := box27686_19_gram489_run32Rows.map Grid.ofRows
private theorem box27686_19_gram489_run32_eq : (box27686_19_gram489_run0.bind (run row27686Orientation.signs 7 0xa94098406352605261a584935031)) = box27686_19_gram489_run32 := by decide +kernel

private theorem box27686_19_gram489_run : box27686_19_gram487_right.bind (run row27686Orientation.signs 39 0xa94098406352605261a584935031a621321061a5a2735273a62121303210a2732173807350736152847153712130321084a787a375a352732173a0739853954387a175a154a1a471a37121303210) = box27686_19_gram489_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa94098406352605261a584935031a621321061a5a2735273a62121303210a2732173807350736152847153712130321084a787a375a352732173a0739853954387a175a154a1a471a37121303210 box27686_19_gram489_run0_eq (box27686_19_gram489_run32_eq)

private def box27686_19_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram489_run32 0 0 3 7 (-670740049417) false).map Grid.toRows)
private def box27686_19_gram489_left : Option (Grid 12) := box27686_19_gram489_leftRows.map Grid.ofRows
private theorem box27686_19_gram489_left_eq : splitChild? row27686Orientation.signs box27686_19_gram489_run32 0 0 3 7 (-670740049417) false = box27686_19_gram489_left := by decide +kernel

private def box27686_19_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram489_run32 0 0 3 7 (-670740049417) true).map Grid.toRows)
private def box27686_19_gram489_right : Option (Grid 12) := box27686_19_gram489_rightRows.map Grid.ofRows
private theorem box27686_19_gram489_right_eq : splitChild? row27686Orientation.signs box27686_19_gram489_run32 0 0 3 7 (-670740049417) true = box27686_19_gram489_right := by decide +kernel

private def box27686_19_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram489_left.bind (run row27686Orientation.signs 32 0x6490961060a996b898b661a5a6936352605264a1a621862198409610321086b964a561a590a3a6938493a98382735273217360726352605282a18471637150317621a94098409610321061a590a38493a983527381732173807360528471537150314031a62198402130321087a375a3a27352732173a073807376539143a371537143717031))).map Grid.toRows)
private def box27686_19_gram490_run0 : Option (Grid 12) := box27686_19_gram490_run0Rows.map Grid.ofRows
private theorem box27686_19_gram490_run0_eq : (box27686_19_gram489_left.bind (run row27686Orientation.signs 32 0x6490961060a996b898b661a5a6936352605264a1a621862198409610321086b964a561a590a3a6938493a98382735273217360726352605282a18471637150317621a94098409610321061a590a38493a983527381732173807360528471537150314031a62198402130321087a375a3a27352732173a073807376539143a371537143717031)) = box27686_19_gram490_run0 := by decide +kernel

private def box27686_19_gram490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram490_run0.bind (run row27686Orientation.signs 32 0x6490961060a996b898b661a5a6936352605264a1a621862198409610321086b964a561a590a3a6938493a98382735273217360726352605282a18471637150317621a9409840))).map Grid.toRows)
private def box27686_19_gram490_run32 : Option (Grid 12) := box27686_19_gram490_run32Rows.map Grid.ofRows
private theorem box27686_19_gram490_run32_eq : (box27686_19_gram490_run0.bind (run row27686Orientation.signs 32 0x6490961060a996b898b661a5a6936352605264a1a621862198409610321086b964a561a590a3a6938493a98382735273217360726352605282a18471637150317621a9409840)) = box27686_19_gram490_run32 := by decide +kernel

private def box27686_19_gram490_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram490_run32.bind (run row27686Orientation.signs 3 0x6490961060a9))).map Grid.toRows)
private def box27686_19_gram490_run64 : Option (Grid 12) := box27686_19_gram490_run64Rows.map Grid.ofRows
private theorem box27686_19_gram490_run64_eq : (box27686_19_gram490_run32.bind (run row27686Orientation.signs 3 0x6490961060a9)) = box27686_19_gram490_run64 := by decide +kernel

private theorem box27686_19_gram490_run : box27686_19_gram489_left.bind (run row27686Orientation.signs 67 0x6490961060a996b898b661a5a6936352605264a1a621862198409610321086b964a561a590a3a6938493a98382735273217360726352605282a18471637150317621a94098409610321061a590a38493a983527381732173807360528471537150314031a62198402130321087a375a3a27352732173a073807376539143a371537143717031) = box27686_19_gram490_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x6490961060a996b898b661a5a6936352605264a1a621862198409610321086b964a561a590a3a6938493a98382735273217360726352605282a18471637150317621a94098409610321061a590a38493a983527381732173807360528471537150314031a62198402130321087a375a3a27352732173a073807376539143a371537143717031 box27686_19_gram490_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x6490961060a996b898b661a5a6936352605264a1a621862198409610321086b964a561a590a3a6938493a98382735273217360726352605282a18471637150317621a9409840 box27686_19_gram490_run32_eq (box27686_19_gram490_run64_eq))

def box27686_19_gram490 : Tree 12 := .close 67 0x6490961060a996b898b661a5a6936352605264a1a621862198409610321086b964a561a590a3a6938493a98382735273217360726352605282a18471637150317621a94098409610321061a590a38493a983527381732173807360528471537150314031a62198402130321087a375a3a27352732173a073807376539143a371537143717031
private theorem box27686_19_gram490_checked : box27686_19_gram490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram489_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram490_run (by decide +kernel)

private def box27686_19_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram489_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6635296718621762198409140321086b961a58493978398738273527381732173807376328471537197314031a62198409610321097a387a375a390a380a38493a983a2732173a07376539143a37143717031))).map Grid.toRows)
private def box27686_19_gram491_run0 : Option (Grid 12) := box27686_19_gram491_run0Rows.map Grid.ofRows
private theorem box27686_19_gram491_run0_eq : (box27686_19_gram489_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6635296718621762198409140321086b961a58493978398738273527381732173807376328471537197314031a62198409610321097a387a375a390a380a38493a983a2732173a07376539143a37143717031)) = box27686_19_gram491_run0 := by decide +kernel

private def box27686_19_gram491_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram491_run0.bind (run row27686Orientation.signs 12 0x63b8b39898b6635296718621762198409140321086b961a5))).map Grid.toRows)
private def box27686_19_gram491_run32 : Option (Grid 12) := box27686_19_gram491_run32Rows.map Grid.ofRows
private theorem box27686_19_gram491_run32_eq : (box27686_19_gram491_run0.bind (run row27686Orientation.signs 12 0x63b8b39898b6635296718621762198409140321086b961a5)) = box27686_19_gram491_run32 := by decide +kernel

private theorem box27686_19_gram491_run : box27686_19_gram489_right.bind (run row27686Orientation.signs 44 0x63b8b39898b6635296718621762198409140321086b961a58493978398738273527381732173807376328471537197314031a62198409610321097a387a375a390a380a38493a983a2732173a07376539143a37143717031) = box27686_19_gram491_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b8b39898b6635296718621762198409140321086b961a58493978398738273527381732173807376328471537197314031a62198409610321097a387a375a390a380a38493a983a2732173a07376539143a37143717031 box27686_19_gram491_run0_eq (box27686_19_gram491_run32_eq)

def box27686_19_gram491 : Tree 12 := .close 44 0x63b8b39898b6635296718621762198409140321086b961a58493978398738273527381732173807376328471537197314031a62198409610321097a387a375a390a380a38493a983a2732173a07376539143a37143717031
private theorem box27686_19_gram491_checked : box27686_19_gram491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram489_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram491_run (by decide +kernel)

def box27686_19_gram489 : Tree 12 := .split 39 0xa94098406352605261a584935031a621321061a5a2735273a62121303210a2732173807350736152847153712130321084a787a375a352732173a0739853954387a175a154a1a471a37121303210 3 7 (-670740049417) box27686_19_gram490 box27686_19_gram491
private theorem box27686_19_gram489_checked : box27686_19_gram489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram487_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram489_run box27686_19_gram489_left_eq box27686_19_gram489_right_eq box27686_19_gram490_checked box27686_19_gram491_checked

def box27686_19_gram487 : Tree 12 := .split 21 0x2130321085732173537121303210403121306320321087a375a321739143607287a175a1437170312130 1 10 (127148088925996) box27686_19_gram488 box27686_19_gram489
private theorem box27686_19_gram487_checked : box27686_19_gram487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram481_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram487_run box27686_19_gram487_left_eq box27686_19_gram487_right_eq box27686_19_gram488_checked box27686_19_gram489_checked

def box27686_19_gram481 : Tree 12 := .split 2 0x32707031 1 7 (-81242858479229) box27686_19_gram482 box27686_19_gram487
theorem box27686_19_gram481_checked : box27686_19_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram480_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram481_run box27686_19_gram481_left_eq box27686_19_gram481_right_eq box27686_19_gram482_checked box27686_19_gram487_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
