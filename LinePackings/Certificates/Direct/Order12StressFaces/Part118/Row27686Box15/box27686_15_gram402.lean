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
private def box27686_15_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram401_left.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
private def box27686_15_gram402_run0 : Option (Grid 12) := box27686_15_gram402_run0Rows.map Grid.ofRows
private theorem box27686_15_gram402_run0_eq : (box27686_15_gram401_left.bind (run row27686Orientation.signs 1 0xa941)) = box27686_15_gram402_run0 := by decide +kernel

private theorem box27686_15_gram402_run : box27686_15_gram401_left.bind (run row27686Orientation.signs 1 0xa941) = box27686_15_gram402_run0 :=
  box27686_15_gram402_run0_eq

private def box27686_15_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram402_run0 0 0 3 7 (3565060736462) false).map Grid.toRows)
private def box27686_15_gram402_left : Option (Grid 12) := box27686_15_gram402_leftRows.map Grid.ofRows
private theorem box27686_15_gram402_left_eq : splitChild? row27686Orientation.signs box27686_15_gram402_run0 0 0 3 7 (3565060736462) false = box27686_15_gram402_left := by decide +kernel

private def box27686_15_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram402_run0 0 0 3 7 (3565060736462) true).map Grid.toRows)
private def box27686_15_gram402_right : Option (Grid 12) := box27686_15_gram402_rightRows.map Grid.ofRows
private theorem box27686_15_gram402_right_eq : splitChild? row27686Orientation.signs box27686_15_gram402_run0 0 0 3 7 (3565060736462) true = box27686_15_gram402_right := by decide +kernel

private def box27686_15_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram402_left.bind (run row27686Orientation.signs 8 0x21732130321021732130321021732130))).map Grid.toRows)
private def box27686_15_gram403_run0 : Option (Grid 12) := box27686_15_gram403_run0Rows.map Grid.ofRows
private theorem box27686_15_gram403_run0_eq : (box27686_15_gram402_left.bind (run row27686Orientation.signs 8 0x21732130321021732130321021732130)) = box27686_15_gram403_run0 := by decide +kernel

private theorem box27686_15_gram403_run : box27686_15_gram402_left.bind (run row27686Orientation.signs 8 0x21732130321021732130321021732130) = box27686_15_gram403_run0 :=
  box27686_15_gram403_run0_eq

private def box27686_15_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram403_run0 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram403_left : Option (Grid 12) := box27686_15_gram403_leftRows.map Grid.ofRows
private theorem box27686_15_gram403_left_eq : splitChild? row27686Orientation.signs box27686_15_gram403_run0 0 0 1 7 (-79518198899638) false = box27686_15_gram403_left := by decide +kernel

private def box27686_15_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram403_run0 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram403_right : Option (Grid 12) := box27686_15_gram403_rightRows.map Grid.ofRows
private theorem box27686_15_gram403_right_eq : splitChild? row27686Orientation.signs box27686_15_gram403_run0 0 0 1 7 (-79518198899638) true = box27686_15_gram403_right := by decide +kernel

private def box27686_15_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram403_left.bind (run row27686Orientation.signs 32 0x5273217332102173632032108493217360525031a9409840321084938473527321738073537198314031321087a375a32173a0735073914375a1a471a3715371437170313210))).map Grid.toRows)
private def box27686_15_gram404_run0 : Option (Grid 12) := box27686_15_gram404_run0Rows.map Grid.ofRows
private theorem box27686_15_gram404_run0_eq : (box27686_15_gram403_left.bind (run row27686Orientation.signs 32 0x5273217332102173632032108493217360525031a9409840321084938473527321738073537198314031321087a375a32173a0735073914375a1a471a3715371437170313210)) = box27686_15_gram404_run0 := by decide +kernel

private def box27686_15_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram404_run0.bind (run row27686Orientation.signs 3 0x527321733210))).map Grid.toRows)
private def box27686_15_gram404_run32 : Option (Grid 12) := box27686_15_gram404_run32Rows.map Grid.ofRows
private theorem box27686_15_gram404_run32_eq : (box27686_15_gram404_run0.bind (run row27686Orientation.signs 3 0x527321733210)) = box27686_15_gram404_run32 := by decide +kernel

private theorem box27686_15_gram404_run : box27686_15_gram403_left.bind (run row27686Orientation.signs 35 0x5273217332102173632032108493217360525031a9409840321084938473527321738073537198314031321087a375a32173a0735073914375a1a471a3715371437170313210) = box27686_15_gram404_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x5273217332102173632032108493217360525031a9409840321084938473527321738073537198314031321087a375a32173a0735073914375a1a471a3715371437170313210 box27686_15_gram404_run0_eq (box27686_15_gram404_run32_eq)

private def box27686_15_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram404_run32 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram404_left : Option (Grid 12) := box27686_15_gram404_leftRows.map Grid.ofRows
private theorem box27686_15_gram404_left_eq : splitChild? row27686Orientation.signs box27686_15_gram404_run32 0 0 1 10 (125781897624851) false = box27686_15_gram404_left := by decide +kernel

private def box27686_15_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram404_run32 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram404_right : Option (Grid 12) := box27686_15_gram404_rightRows.map Grid.ofRows
private theorem box27686_15_gram404_right_eq : splitChild? row27686Orientation.signs box27686_15_gram404_run32 0 0 1 10 (125781897624851) true = box27686_15_gram404_right := by decide +kernel

private def box27686_15_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram404_left.bind (run row27686Orientation.signs 32 0xa6919671a961a65176519731a69061909140961061a996b861a5917498a390a3a98397839873a65376536352605253719741a341a0418621a9409840914084a561a5a67587a382a390a380a3a9838573a27382735273a073a653635287a175a154a1a471a371a3413210))).map Grid.toRows)
private def box27686_15_gram405_run0 : Option (Grid 12) := box27686_15_gram405_run0Rows.map Grid.ofRows
private theorem box27686_15_gram405_run0_eq : (box27686_15_gram404_left.bind (run row27686Orientation.signs 32 0xa6919671a961a65176519731a69061909140961061a996b861a5917498a390a3a98397839873a65376536352605253719741a341a0418621a9409840914084a561a5a67587a382a390a380a3a9838573a27382735273a073a653635287a175a154a1a471a371a3413210)) = box27686_15_gram405_run0 := by decide +kernel

private def box27686_15_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram405_run0.bind (run row27686Orientation.signs 21 0xa6919671a961a65176519731a69061909140961061a996b861a5917498a390a3a98397839873a6537653))).map Grid.toRows)
private def box27686_15_gram405_run32 : Option (Grid 12) := box27686_15_gram405_run32Rows.map Grid.ofRows
private theorem box27686_15_gram405_run32_eq : (box27686_15_gram405_run0.bind (run row27686Orientation.signs 21 0xa6919671a961a65176519731a69061909140961061a996b861a5917498a390a3a98397839873a6537653)) = box27686_15_gram405_run32 := by decide +kernel

private theorem box27686_15_gram405_run : box27686_15_gram404_left.bind (run row27686Orientation.signs 53 0xa6919671a961a65176519731a69061909140961061a996b861a5917498a390a3a98397839873a65376536352605253719741a341a0418621a9409840914084a561a5a67587a382a390a380a3a9838573a27382735273a073a653635287a175a154a1a471a371a3413210) = box27686_15_gram405_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xa6919671a961a65176519731a69061909140961061a996b861a5917498a390a3a98397839873a65376536352605253719741a341a0418621a9409840914084a561a5a67587a382a390a380a3a9838573a27382735273a073a653635287a175a154a1a471a371a3413210 box27686_15_gram405_run0_eq (box27686_15_gram405_run32_eq)

def box27686_15_gram405 : Tree 12 := .close 53 0xa6919671a961a65176519731a69061909140961061a996b861a5917498a390a3a98397839873a65376536352605253719741a341a0418621a9409840914084a561a5a67587a382a390a380a3a9838573a27382735273a073a653635287a175a154a1a471a371a3413210
private theorem box27686_15_gram405_checked : box27686_15_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram404_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram405_run (by decide +kernel)

private def box27686_15_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram404_right.bind (run row27686Orientation.signs 32 0xa9659574a6939753956296a16371a690961096b861a5a6757632a6218621a940984061a5917492a390a38493a9839783a27382735273817321738073635260528471a051874180415031a621a94098409140321061a587a390a38493a983a273527381732173a6536352847154715371a051a3419840321084a787a390a380a3a98352732173507387a175a1a471a371a0413210))).map Grid.toRows)
private def box27686_15_gram406_run0 : Option (Grid 12) := box27686_15_gram406_run0Rows.map Grid.ofRows
private theorem box27686_15_gram406_run0_eq : (box27686_15_gram404_right.bind (run row27686Orientation.signs 32 0xa9659574a6939753956296a16371a690961096b861a5a6757632a6218621a940984061a5917492a390a38493a9839783a27382735273817321738073635260528471a051874180415031a621a94098409140321061a587a390a38493a983a273527381732173a6536352847154715371a051a3419840321084a787a390a380a3a98352732173507387a175a1a471a371a0413210)) = box27686_15_gram406_run0 := by decide +kernel

private def box27686_15_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram406_run0.bind (run row27686Orientation.signs 32 0xa9659574a6939753956296a16371a690961096b861a5a6757632a6218621a940984061a5917492a390a38493a9839783a27382735273817321738073635260528471a051874180415031a621a940984091403210))).map Grid.toRows)
private def box27686_15_gram406_run32 : Option (Grid 12) := box27686_15_gram406_run32Rows.map Grid.ofRows
private theorem box27686_15_gram406_run32_eq : (box27686_15_gram406_run0.bind (run row27686Orientation.signs 32 0xa9659574a6939753956296a16371a690961096b861a5a6757632a6218621a940984061a5917492a390a38493a9839783a27382735273817321738073635260528471a051874180415031a621a940984091403210)) = box27686_15_gram406_run32 := by decide +kernel

private def box27686_15_gram406_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram406_run32.bind (run row27686Orientation.signs 10 0xa9659574a6939753956296a16371a690961096b8))).map Grid.toRows)
private def box27686_15_gram406_run64 : Option (Grid 12) := box27686_15_gram406_run64Rows.map Grid.ofRows
private theorem box27686_15_gram406_run64_eq : (box27686_15_gram406_run32.bind (run row27686Orientation.signs 10 0xa9659574a6939753956296a16371a690961096b8)) = box27686_15_gram406_run64 := by decide +kernel

private theorem box27686_15_gram406_run : box27686_15_gram404_right.bind (run row27686Orientation.signs 74 0xa9659574a6939753956296a16371a690961096b861a5a6757632a6218621a940984061a5917492a390a38493a9839783a27382735273817321738073635260528471a051874180415031a621a94098409140321061a587a390a38493a983a273527381732173a6536352847154715371a051a3419840321084a787a390a380a3a98352732173507387a175a1a471a371a0413210) = box27686_15_gram406_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0xa9659574a6939753956296a16371a690961096b861a5a6757632a6218621a940984061a5917492a390a38493a9839783a27382735273817321738073635260528471a051874180415031a621a94098409140321061a587a390a38493a983a273527381732173a6536352847154715371a051a3419840321084a787a390a380a3a98352732173507387a175a1a471a371a0413210 box27686_15_gram406_run0_eq (run_from_eq row27686Orientation.signs 32 10 0xa9659574a6939753956296a16371a690961096b861a5a6757632a6218621a940984061a5917492a390a38493a9839783a27382735273817321738073635260528471a051874180415031a621a940984091403210 box27686_15_gram406_run32_eq (box27686_15_gram406_run64_eq))

def box27686_15_gram406 : Tree 12 := .close 74 0xa9659574a6939753956296a16371a690961096b861a5a6757632a6218621a940984061a5917492a390a38493a9839783a27382735273817321738073635260528471a051874180415031a621a94098409140321061a587a390a38493a983a273527381732173a6536352847154715371a051a3419840321084a787a390a380a3a98352732173507387a175a1a471a371a0413210
private theorem box27686_15_gram406_checked : box27686_15_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram404_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram406_run (by decide +kernel)

def box27686_15_gram404 : Tree 12 := .split 35 0x5273217332102173632032108493217360525031a9409840321084938473527321738073537198314031321087a375a32173a0735073914375a1a471a3715371437170313210 1 10 (125781897624851) box27686_15_gram405 box27686_15_gram406
private theorem box27686_15_gram404_checked : box27686_15_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram403_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram404_run box27686_15_gram404_left_eq box27686_15_gram404_right_eq box27686_15_gram405_checked box27686_15_gram406_checked

private def box27686_15_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram403_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a6212130321061a52173a6212130321061a5a273a6212130321021736152503132108573a27352732173537197414031a94021306320321087a375a32173a073914387a175a1a471a3715371437170313210))).map Grid.toRows)
private def box27686_15_gram407_run0 : Option (Grid 12) := box27686_15_gram407_run0Rows.map Grid.ofRows
private theorem box27686_15_gram407_run0_eq : (box27686_15_gram403_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a6212130321061a52173a6212130321061a5a273a6212130321021736152503132108573a27352732173537197414031a94021306320321087a375a32173a073914387a175a1a471a3715371437170313210)) = box27686_15_gram407_run0 := by decide +kernel

private def box27686_15_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram407_run0.bind (run row27686Orientation.signs 12 0x61a5a2732173a6212130321061a52173a6212130321061a5))).map Grid.toRows)
private def box27686_15_gram407_run32 : Option (Grid 12) := box27686_15_gram407_run32Rows.map Grid.ofRows
private theorem box27686_15_gram407_run32_eq : (box27686_15_gram407_run0.bind (run row27686Orientation.signs 12 0x61a5a2732173a6212130321061a52173a6212130321061a5)) = box27686_15_gram407_run32 := by decide +kernel

private theorem box27686_15_gram407_run : box27686_15_gram403_right.bind (run row27686Orientation.signs 44 0x61a5a2732173a6212130321061a52173a6212130321061a5a273a6212130321021736152503132108573a27352732173537197414031a94021306320321087a375a32173a073914387a175a1a471a3715371437170313210) = box27686_15_gram407_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x61a5a2732173a6212130321061a52173a6212130321061a5a273a6212130321021736152503132108573a27352732173537197414031a94021306320321087a375a32173a073914387a175a1a471a3715371437170313210 box27686_15_gram407_run0_eq (box27686_15_gram407_run32_eq)

private def box27686_15_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram407_run32 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram407_left : Option (Grid 12) := box27686_15_gram407_leftRows.map Grid.ofRows
private theorem box27686_15_gram407_left_eq : splitChild? row27686Orientation.signs box27686_15_gram407_run32 0 0 1 10 (125781897624851) false = box27686_15_gram407_left := by decide +kernel

private def box27686_15_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram407_run32 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram407_right : Option (Grid 12) := box27686_15_gram407_rightRows.map Grid.ofRows
private theorem box27686_15_gram407_right_eq : splitChild? row27686Orientation.signs box27686_15_gram407_run32 0 0 1 10 (125781897624851) true = box27686_15_gram407_right := by decide +kernel

private def box27686_15_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram407_left.bind (run row27686Orientation.signs 32 0x643164906190961063a960a996b863b8b398a09898b696a564a59574917495a390a3a9839783807363526052967154715371a051a62186217621a94098402130321084a761a597a387a382a390a380a38493a983a273827352732173a073807350739853954376a287a175a154a1a471a371a62121303210))).map Grid.toRows)
private def box27686_15_gram408_run0 : Option (Grid 12) := box27686_15_gram408_run0Rows.map Grid.ofRows
private theorem box27686_15_gram408_run0_eq : (box27686_15_gram407_left.bind (run row27686Orientation.signs 32 0x643164906190961063a960a996b863b8b398a09898b696a564a59574917495a390a3a9839783807363526052967154715371a051a62186217621a94098402130321084a761a597a387a382a390a380a38493a983a273827352732173a073807350739853954376a287a175a154a1a471a371a62121303210)) = box27686_15_gram408_run0 := by decide +kernel

private def box27686_15_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram408_run0.bind (run row27686Orientation.signs 28 0x643164906190961063a960a996b863b8b398a09898b696a564a59574917495a390a3a9839783807363526052967154715371a051a6218621))).map Grid.toRows)
private def box27686_15_gram408_run32 : Option (Grid 12) := box27686_15_gram408_run32Rows.map Grid.ofRows
private theorem box27686_15_gram408_run32_eq : (box27686_15_gram408_run0.bind (run row27686Orientation.signs 28 0x643164906190961063a960a996b863b8b398a09898b696a564a59574917495a390a3a9839783807363526052967154715371a051a6218621)) = box27686_15_gram408_run32 := by decide +kernel

private theorem box27686_15_gram408_run : box27686_15_gram407_left.bind (run row27686Orientation.signs 60 0x643164906190961063a960a996b863b8b398a09898b696a564a59574917495a390a3a9839783807363526052967154715371a051a62186217621a94098402130321084a761a597a387a382a390a380a38493a983a273827352732173a073807350739853954376a287a175a154a1a471a371a62121303210) = box27686_15_gram408_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x643164906190961063a960a996b863b8b398a09898b696a564a59574917495a390a3a9839783807363526052967154715371a051a62186217621a94098402130321084a761a597a387a382a390a380a38493a983a273827352732173a073807350739853954376a287a175a154a1a471a371a62121303210 box27686_15_gram408_run0_eq (box27686_15_gram408_run32_eq)

def box27686_15_gram408 : Tree 12 := .close 60 0x643164906190961063a960a996b863b8b398a09898b696a564a59574917495a390a3a9839783807363526052967154715371a051a62186217621a94098402130321084a761a597a387a382a390a380a38493a983a273827352732173a073807350739853954376a287a175a154a1a471a371a62121303210
private theorem box27686_15_gram408_checked : box27686_15_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram407_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram408_run (by decide +kernel)

private def box27686_15_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram407_right.bind (run row27686Orientation.signs 32 0x86a5a695a965957497a3a693a983a38295628261a6219840961086b996b898b661a592a390a3a6938493a983857363528621a9409840961061a590a38493a983a273827352738073605284715471a0517051a62198402130321084a787a375a390a38493a983a2735273a073807350739853954387a175a154a1a471a3716371))).map Grid.toRows)
private def box27686_15_gram409_run0 : Option (Grid 12) := box27686_15_gram409_run0Rows.map Grid.ofRows
private theorem box27686_15_gram409_run0_eq : (box27686_15_gram407_right.bind (run row27686Orientation.signs 32 0x86a5a695a965957497a3a693a983a38295628261a6219840961086b996b898b661a592a390a3a6938493a983857363528621a9409840961061a590a38493a983a273827352738073605284715471a0517051a62198402130321084a787a375a390a38493a983a2735273a073807350739853954387a175a154a1a471a3716371)) = box27686_15_gram409_run0 := by decide +kernel

private def box27686_15_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram409_run0.bind (run row27686Orientation.signs 32 0x86a5a695a965957497a3a693a983a38295628261a6219840961086b996b898b661a592a390a3a6938493a983857363528621a9409840961061a590a38493a983))).map Grid.toRows)
private def box27686_15_gram409_run32 : Option (Grid 12) := box27686_15_gram409_run32Rows.map Grid.ofRows
private theorem box27686_15_gram409_run32_eq : (box27686_15_gram409_run0.bind (run row27686Orientation.signs 32 0x86a5a695a965957497a3a693a983a38295628261a6219840961086b996b898b661a592a390a3a6938493a983857363528621a9409840961061a590a38493a983)) = box27686_15_gram409_run32 := by decide +kernel

private theorem box27686_15_gram409_run : box27686_15_gram407_right.bind (run row27686Orientation.signs 64 0x86a5a695a965957497a3a693a983a38295628261a6219840961086b996b898b661a592a390a3a6938493a983857363528621a9409840961061a590a38493a983a273827352738073605284715471a0517051a62198402130321084a787a375a390a38493a983a2735273a073807350739853954387a175a154a1a471a3716371) = box27686_15_gram409_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x86a5a695a965957497a3a693a983a38295628261a6219840961086b996b898b661a592a390a3a6938493a983857363528621a9409840961061a590a38493a983a273827352738073605284715471a0517051a62198402130321084a787a375a390a38493a983a2735273a073807350739853954387a175a154a1a471a3716371 box27686_15_gram409_run0_eq (box27686_15_gram409_run32_eq)

def box27686_15_gram409 : Tree 12 := .close 64 0x86a5a695a965957497a3a693a983a38295628261a6219840961086b996b898b661a592a390a3a6938493a983857363528621a9409840961061a590a38493a983a273827352738073605284715471a0517051a62198402130321084a787a375a390a38493a983a2735273a073807350739853954387a175a154a1a471a3716371
private theorem box27686_15_gram409_checked : box27686_15_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram407_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram409_run (by decide +kernel)

def box27686_15_gram407 : Tree 12 := .split 44 0x61a5a2732173a6212130321061a52173a6212130321061a5a273a6212130321021736152503132108573a27352732173537197414031a94021306320321087a375a32173a073914387a175a1a471a3715371437170313210 1 10 (125781897624851) box27686_15_gram408 box27686_15_gram409
private theorem box27686_15_gram407_checked : box27686_15_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram403_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram407_run box27686_15_gram407_left_eq box27686_15_gram407_right_eq box27686_15_gram408_checked box27686_15_gram409_checked

def box27686_15_gram403 : Tree 12 := .split 8 0x21732130321021732130321021732130 1 7 (-79518198899638) box27686_15_gram404 box27686_15_gram407
private theorem box27686_15_gram403_checked : box27686_15_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram402_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram403_run box27686_15_gram403_left_eq box27686_15_gram403_right_eq box27686_15_gram404_checked box27686_15_gram407_checked

private theorem box27686_15_gram410_run : box27686_15_gram402_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram402_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram402_right

private def box27686_15_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram402_right 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram410_left : Option (Grid 12) := box27686_15_gram410_leftRows.map Grid.ofRows
private theorem box27686_15_gram410_left_eq : splitChild? row27686Orientation.signs box27686_15_gram402_right 0 0 1 7 (-79518198899638) false = box27686_15_gram410_left := by decide +kernel

private def box27686_15_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram402_right 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram410_right : Option (Grid 12) := box27686_15_gram410_rightRows.map Grid.ofRows
private theorem box27686_15_gram410_right_eq : splitChild? row27686Orientation.signs box27686_15_gram402_right 0 0 1 7 (-79518198899638) true = box27686_15_gram410_right := by decide +kernel

private def box27686_15_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram410_left.bind (run row27686Orientation.signs 27 0x81738741849398408073809184719741a940914087a3849384732173a0735371a3414031327087a3914375a1a471a371637143717031))).map Grid.toRows)
private def box27686_15_gram411_run0 : Option (Grid 12) := box27686_15_gram411_run0Rows.map Grid.ofRows
private theorem box27686_15_gram411_run0_eq : (box27686_15_gram410_left.bind (run row27686Orientation.signs 27 0x81738741849398408073809184719741a940914087a3849384732173a0735371a3414031327087a3914375a1a471a371637143717031)) = box27686_15_gram411_run0 := by decide +kernel

private theorem box27686_15_gram411_run : box27686_15_gram410_left.bind (run row27686Orientation.signs 27 0x81738741849398408073809184719741a940914087a3849384732173a0735371a3414031327087a3914375a1a471a371637143717031) = box27686_15_gram411_run0 :=
  box27686_15_gram411_run0_eq

private def box27686_15_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram411_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram411_left : Option (Grid 12) := box27686_15_gram411_leftRows.map Grid.ofRows
private theorem box27686_15_gram411_left_eq : splitChild? row27686Orientation.signs box27686_15_gram411_run0 0 0 1 10 (125781897624851) false = box27686_15_gram411_left := by decide +kernel

private def box27686_15_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram411_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram411_right : Option (Grid 12) := box27686_15_gram411_rightRows.map Grid.ofRows
private theorem box27686_15_gram411_right_eq : splitChild? row27686Orientation.signs box27686_15_gram411_run0 0 0 1 10 (125781897624851) true = box27686_15_gram411_right := by decide +kernel

private def box27686_15_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram411_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a2735273b79297a15371a341973192a032a0a490a940b39891a490a4b794a09498a390a3a98397839873a273a07387a175a1a471a371a341))).map Grid.toRows)
private def box27686_15_gram412_run0 : Option (Grid 12) := box27686_15_gram412_run0Rows.map Grid.ofRows
private theorem box27686_15_gram412_run0_eq : (box27686_15_gram411_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a2735273b79297a15371a341973192a032a0a490a940b39891a490a4b794a09498a390a3a98397839873a273a07387a175a1a471a371a341)) = box27686_15_gram412_run0 := by decide +kernel

private theorem box27686_15_gram412_run : box27686_15_gram411_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a2735273b79297a15371a341973192a032a0a490a940b39891a490a4b794a09498a390a3a98397839873a273a07387a175a1a471a371a341) = box27686_15_gram412_run0 :=
  box27686_15_gram412_run0_eq

def box27686_15_gram412 : Tree 12 := .close 31 0x52b6b2a3b573a2735273b79297a15371a341973192a032a0a490a940b39891a490a4b794a09498a390a3a98397839873a273a07387a175a1a471a371a341
private theorem box27686_15_gram412_checked : box27686_15_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram411_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram412_run (by decide +kernel)

private def box27686_15_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram411_right.bind (run row27686Orientation.signs 32 0x529696a592a3a693956296719571a94096b861a5917492a390a39783a65376926352a05150318621a94098409740632087a392a382a390a3a9839783a273827352738173a073807350736152605284715371a341a67587a3527375a1a471a341))).map Grid.toRows)
private def box27686_15_gram413_run0 : Option (Grid 12) := box27686_15_gram413_run0Rows.map Grid.ofRows
private theorem box27686_15_gram413_run0_eq : (box27686_15_gram411_right.bind (run row27686Orientation.signs 32 0x529696a592a3a693956296719571a94096b861a5917492a390a39783a65376926352a05150318621a94098409740632087a392a382a390a3a9839783a273827352738173a073807350736152605284715371a341a67587a3527375a1a471a341)) = box27686_15_gram413_run0 := by decide +kernel

private def box27686_15_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram413_run0.bind (run row27686Orientation.signs 16 0x529696a592a3a693956296719571a94096b861a5917492a390a39783a6537692))).map Grid.toRows)
private def box27686_15_gram413_run32 : Option (Grid 12) := box27686_15_gram413_run32Rows.map Grid.ofRows
private theorem box27686_15_gram413_run32_eq : (box27686_15_gram413_run0.bind (run row27686Orientation.signs 16 0x529696a592a3a693956296719571a94096b861a5917492a390a39783a6537692)) = box27686_15_gram413_run32 := by decide +kernel

private theorem box27686_15_gram413_run : box27686_15_gram411_right.bind (run row27686Orientation.signs 48 0x529696a592a3a693956296719571a94096b861a5917492a390a39783a65376926352a05150318621a94098409740632087a392a382a390a3a9839783a273827352738173a073807350736152605284715371a341a67587a3527375a1a471a341) = box27686_15_gram413_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x529696a592a3a693956296719571a94096b861a5917492a390a39783a65376926352a05150318621a94098409740632087a392a382a390a3a9839783a273827352738173a073807350736152605284715371a341a67587a3527375a1a471a341 box27686_15_gram413_run0_eq (box27686_15_gram413_run32_eq)

def box27686_15_gram413 : Tree 12 := .close 48 0x529696a592a3a693956296719571a94096b861a5917492a390a39783a65376926352a05150318621a94098409740632087a392a382a390a3a9839783a273827352738173a073807350736152605284715371a341a67587a3527375a1a471a341
private theorem box27686_15_gram413_checked : box27686_15_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram411_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram413_run (by decide +kernel)

def box27686_15_gram411 : Tree 12 := .split 27 0x81738741849398408073809184719741a940914087a3849384732173a0735371a3414031327087a3914375a1a471a371637143717031 1 10 (125781897624851) box27686_15_gram412 box27686_15_gram413
private theorem box27686_15_gram411_checked : box27686_15_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram410_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram411_run box27686_15_gram411_left_eq box27686_15_gram411_right_eq box27686_15_gram412_checked box27686_15_gram413_checked

private def box27686_15_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram410_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a621321061a5a2732173a621321061a5a273217332102173a653635298403210849352736372a94098402130321075a38493847321738073537198314031327087a375a3a073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_15_gram414_run0 : Option (Grid 12) := box27686_15_gram414_run0Rows.map Grid.ofRows
private theorem box27686_15_gram414_run0_eq : (box27686_15_gram410_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a621321061a5a2732173a621321061a5a273217332102173a653635298403210849352736372a94098402130321075a38493847321738073537198314031327087a375a3a073914375a1a471a371537143717031)) = box27686_15_gram414_run0 := by decide +kernel

private def box27686_15_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram414_run0.bind (run row27686Orientation.signs 13 0x61a5a2732173a621321061a5a2732173a621321061a5a2732173))).map Grid.toRows)
private def box27686_15_gram414_run32 : Option (Grid 12) := box27686_15_gram414_run32Rows.map Grid.ofRows
private theorem box27686_15_gram414_run32_eq : (box27686_15_gram414_run0.bind (run row27686Orientation.signs 13 0x61a5a2732173a621321061a5a2732173a621321061a5a2732173)) = box27686_15_gram414_run32 := by decide +kernel

private theorem box27686_15_gram414_run : box27686_15_gram410_right.bind (run row27686Orientation.signs 45 0x61a5a2732173a621321061a5a2732173a621321061a5a273217332102173a653635298403210849352736372a94098402130321075a38493847321738073537198314031327087a375a3a073914375a1a471a371537143717031) = box27686_15_gram414_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x61a5a2732173a621321061a5a2732173a621321061a5a273217332102173a653635298403210849352736372a94098402130321075a38493847321738073537198314031327087a375a3a073914375a1a471a371537143717031 box27686_15_gram414_run0_eq (box27686_15_gram414_run32_eq)

private def box27686_15_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram414_run32 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram414_left : Option (Grid 12) := box27686_15_gram414_leftRows.map Grid.ofRows
private theorem box27686_15_gram414_left_eq : splitChild? row27686Orientation.signs box27686_15_gram414_run32 0 0 1 10 (125781897624851) false = box27686_15_gram414_left := by decide +kernel

private def box27686_15_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram414_run32 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram414_right : Option (Grid 12) := box27686_15_gram414_rightRows.map Grid.ofRows
private theorem box27686_15_gram414_right_eq : splitChild? row27686Orientation.signs box27686_15_gram414_run32 0 0 1 10 (125781897624851) true = box27686_15_gram414_right := by decide +kernel

private def box27686_15_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram414_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a5957495a3a98397839873635296a1547153719741a341a6218621a94098409140321084a761a5a67597a387a382a390a380a3a983a2738273527381732173a07387a175a1a471a371a341a6213210))).map Grid.toRows)
private def box27686_15_gram415_run0 : Option (Grid 12) := box27686_15_gram415_run0Rows.map Grid.ofRows
private theorem box27686_15_gram415_run0_eq : (box27686_15_gram414_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a5957495a3a98397839873635296a1547153719741a341a6218621a94098409140321084a761a5a67597a387a382a390a380a3a983a2738273527381732173a07387a175a1a471a371a341a6213210)) = box27686_15_gram415_run0 := by decide +kernel

private def box27686_15_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram415_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696a5957495a3a98397839873635296a1))).map Grid.toRows)
private def box27686_15_gram415_run32 : Option (Grid 12) := box27686_15_gram415_run32Rows.map Grid.ofRows
private theorem box27686_15_gram415_run32_eq : (box27686_15_gram415_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696a5957495a3a98397839873635296a1)) = box27686_15_gram415_run32 := by decide +kernel

private theorem box27686_15_gram415_run : box27686_15_gram414_left.bind (run row27686Orientation.signs 44 0x63b996b8b39898b696a5957495a3a98397839873635296a1547153719741a341a6218621a94098409140321084a761a5a67597a387a382a390a380a3a983a2738273527381732173a07387a175a1a471a371a341a6213210) = box27686_15_gram415_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b696a5957495a3a98397839873635296a1547153719741a341a6218621a94098409140321084a761a5a67597a387a382a390a380a3a983a2738273527381732173a07387a175a1a471a371a341a6213210 box27686_15_gram415_run0_eq (box27686_15_gram415_run32_eq)

def box27686_15_gram415 : Tree 12 := .close 44 0x63b996b8b39898b696a5957495a3a98397839873635296a1547153719741a341a6218621a94098409140321084a761a5a67597a387a382a390a380a3a983a2738273527381732173a07387a175a1a471a371a341a6213210
private theorem box27686_15_gram415_checked : box27686_15_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram414_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram415_run (by decide +kernel)

private def box27686_15_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram414_right.bind (run row27686Orientation.signs 30 0x86b996b898b696719741862176219840914061a597a382a390a38493a98382738173807376a28471a341a621984084a761a587a3a27387a1a471a371))).map Grid.toRows)
private def box27686_15_gram416_run0 : Option (Grid 12) := box27686_15_gram416_run0Rows.map Grid.ofRows
private theorem box27686_15_gram416_run0_eq : (box27686_15_gram414_right.bind (run row27686Orientation.signs 30 0x86b996b898b696719741862176219840914061a597a382a390a38493a98382738173807376a28471a341a621984084a761a587a3a27387a1a471a371)) = box27686_15_gram416_run0 := by decide +kernel

private theorem box27686_15_gram416_run : box27686_15_gram414_right.bind (run row27686Orientation.signs 30 0x86b996b898b696719741862176219840914061a597a382a390a38493a98382738173807376a28471a341a621984084a761a587a3a27387a1a471a371) = box27686_15_gram416_run0 :=
  box27686_15_gram416_run0_eq

def box27686_15_gram416 : Tree 12 := .close 30 0x86b996b898b696719741862176219840914061a597a382a390a38493a98382738173807376a28471a341a621984084a761a587a3a27387a1a471a371
private theorem box27686_15_gram416_checked : box27686_15_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram414_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram416_run (by decide +kernel)

def box27686_15_gram414 : Tree 12 := .split 45 0x61a5a2732173a621321061a5a2732173a621321061a5a273217332102173a653635298403210849352736372a94098402130321075a38493847321738073537198314031327087a375a3a073914375a1a471a371537143717031 1 10 (125781897624851) box27686_15_gram415 box27686_15_gram416
private theorem box27686_15_gram414_checked : box27686_15_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram410_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram414_run box27686_15_gram414_left_eq box27686_15_gram414_right_eq box27686_15_gram415_checked box27686_15_gram416_checked

def box27686_15_gram410 : Tree 12 := .split 0 0x0 1 7 (-79518198899638) box27686_15_gram411 box27686_15_gram414
private theorem box27686_15_gram410_checked : box27686_15_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram402_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram410_run box27686_15_gram410_left_eq box27686_15_gram410_right_eq box27686_15_gram411_checked box27686_15_gram414_checked

def box27686_15_gram402 : Tree 12 := .split 1 0xa941 3 7 (3565060736462) box27686_15_gram403 box27686_15_gram410
theorem box27686_15_gram402_checked : box27686_15_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram401_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram402_run box27686_15_gram402_left_eq box27686_15_gram402_right_eq box27686_15_gram403_checked box27686_15_gram410_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
