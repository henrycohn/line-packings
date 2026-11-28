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
private def box27686_15_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1033_left.bind (run row27686Orientation.signs 6 0xa9419541437575a154a1a471))).map Grid.toRows)
private def box27686_15_gram1034_run0 : Option (Grid 12) := box27686_15_gram1034_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1034_run0_eq : (box27686_15_gram1033_left.bind (run row27686Orientation.signs 6 0xa9419541437575a154a1a471)) = box27686_15_gram1034_run0 := by decide +kernel

private theorem box27686_15_gram1034_run : box27686_15_gram1033_left.bind (run row27686Orientation.signs 6 0xa9419541437575a154a1a471) = box27686_15_gram1034_run0 :=
  box27686_15_gram1034_run0_eq

private def box27686_15_gram1034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1034_run0 0 0 3 7 (27468391284405) false).map Grid.toRows)
private def box27686_15_gram1034_left : Option (Grid 12) := box27686_15_gram1034_leftRows.map Grid.ofRows
private theorem box27686_15_gram1034_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1034_run0 0 0 3 7 (27468391284405) false = box27686_15_gram1034_left := by decide +kernel

private def box27686_15_gram1034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1034_run0 0 0 3 7 (27468391284405) true).map Grid.toRows)
private def box27686_15_gram1034_right : Option (Grid 12) := box27686_15_gram1034_rightRows.map Grid.ofRows
private theorem box27686_15_gram1034_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1034_run0 0 0 3 7 (27468391284405) true = box27686_15_gram1034_right := by decide +kernel

private def box27686_15_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1034_left.bind (run row27686Orientation.signs 32 0x61a52173a621213061a5a62161a5a273a621321061a5217376536352a6212130321061a5a2735273a6536352213032105273217321306320321021736072a37153717031))).map Grid.toRows)
private def box27686_15_gram1035_run0 : Option (Grid 12) := box27686_15_gram1035_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1035_run0_eq : (box27686_15_gram1034_left.bind (run row27686Orientation.signs 32 0x61a52173a621213061a5a62161a5a273a621321061a5217376536352a6212130321061a5a2735273a6536352213032105273217321306320321021736072a37153717031)) = box27686_15_gram1035_run0 := by decide +kernel

private def box27686_15_gram1035_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1035_run0.bind (run row27686Orientation.signs 2 0x61a52173))).map Grid.toRows)
private def box27686_15_gram1035_run32 : Option (Grid 12) := box27686_15_gram1035_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1035_run32_eq : (box27686_15_gram1035_run0.bind (run row27686Orientation.signs 2 0x61a52173)) = box27686_15_gram1035_run32 := by decide +kernel

private theorem box27686_15_gram1035_run : box27686_15_gram1034_left.bind (run row27686Orientation.signs 34 0x61a52173a621213061a5a62161a5a273a621321061a5217376536352a6212130321061a5a2735273a6536352213032105273217321306320321021736072a37153717031) = box27686_15_gram1035_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x61a52173a621213061a5a62161a5a273a621321061a5217376536352a6212130321061a5a2735273a6536352213032105273217321306320321021736072a37153717031 box27686_15_gram1035_run0_eq (box27686_15_gram1035_run32_eq)

private def box27686_15_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1035_run32 0 0 1 7 (-56386349537031) false).map Grid.toRows)
private def box27686_15_gram1035_left : Option (Grid 12) := box27686_15_gram1035_leftRows.map Grid.ofRows
private theorem box27686_15_gram1035_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1035_run32 0 0 1 7 (-56386349537031) false = box27686_15_gram1035_left := by decide +kernel

private def box27686_15_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1035_run32 0 0 1 7 (-56386349537031) true).map Grid.toRows)
private def box27686_15_gram1035_right : Option (Grid 12) := box27686_15_gram1035_rightRows.map Grid.ofRows
private theorem box27686_15_gram1035_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1035_run32 0 0 1 7 (-56386349537031) true = box27686_15_gram1035_right := by decide +kernel

private def box27686_15_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1035_left.bind (run row27686Orientation.signs 11 0x8571403187a3a2739143a37143717031762121303210))).map Grid.toRows)
private def box27686_15_gram1036_run0 : Option (Grid 12) := box27686_15_gram1036_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1036_run0_eq : (box27686_15_gram1035_left.bind (run row27686Orientation.signs 11 0x8571403187a3a2739143a37143717031762121303210)) = box27686_15_gram1036_run0 := by decide +kernel

private theorem box27686_15_gram1036_run : box27686_15_gram1035_left.bind (run row27686Orientation.signs 11 0x8571403187a3a2739143a37143717031762121303210) = box27686_15_gram1036_run0 :=
  box27686_15_gram1036_run0_eq

private def box27686_15_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1036_run0 0 0 1 10 (125747291568416) false).map Grid.toRows)
private def box27686_15_gram1036_left : Option (Grid 12) := box27686_15_gram1036_leftRows.map Grid.ofRows
private theorem box27686_15_gram1036_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1036_run0 0 0 1 10 (125747291568416) false = box27686_15_gram1036_left := by decide +kernel

private def box27686_15_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1036_run0 0 0 1 10 (125747291568416) true).map Grid.toRows)
private def box27686_15_gram1036_right : Option (Grid 12) := box27686_15_gram1036_rightRows.map Grid.ofRows
private theorem box27686_15_gram1036_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1036_run0 0 0 1 10 (125747291568416) true = box27686_15_gram1036_right := by decide +kernel

private def box27686_15_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1036_left.bind (run row27686Orientation.signs 22 0x86b996b898b69671973186219840914084a761a587a382a380a3a27382738173a073807387a1a471a371a621))).map Grid.toRows)
private def box27686_15_gram1037_run0 : Option (Grid 12) := box27686_15_gram1037_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1037_run0_eq : (box27686_15_gram1036_left.bind (run row27686Orientation.signs 22 0x86b996b898b69671973186219840914084a761a587a382a380a3a27382738173a073807387a1a471a371a621)) = box27686_15_gram1037_run0 := by decide +kernel

private theorem box27686_15_gram1037_run : box27686_15_gram1036_left.bind (run row27686Orientation.signs 22 0x86b996b898b69671973186219840914084a761a587a382a380a3a27382738173a073807387a1a471a371a621) = box27686_15_gram1037_run0 :=
  box27686_15_gram1037_run0_eq

def box27686_15_gram1037 : Tree 12 := .close 22 0x86b996b898b69671973186219840914084a761a587a382a380a3a27382738173a073807387a1a471a371a621
private theorem box27686_15_gram1037_checked : box27686_15_gram1037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1036_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1037_run (by decide +kernel)

private def box27686_15_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1036_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967197419731862163219840914086b998b686a561a582a390a38493a9838573827381738073967184715371a3419731a621a9409840914084a761a587a380a38493a273a07380739853954387a175a154a182a1a471a371a621))).map Grid.toRows)
private def box27686_15_gram1038_run0 : Option (Grid 12) := box27686_15_gram1038_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1038_run0_eq : (box27686_15_gram1036_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967197419731862163219840914086b998b686a561a582a390a38493a9838573827381738073967184715371a3419731a621a9409840914084a761a587a380a38493a273a07380739853954387a175a154a182a1a471a371a621)) = box27686_15_gram1038_run0 := by decide +kernel

private def box27686_15_gram1038_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1038_run0.bind (run row27686Orientation.signs 16 0x63b8b39898b6967197419731862163219840914086b998b686a561a582a390a3))).map Grid.toRows)
private def box27686_15_gram1038_run32 : Option (Grid 12) := box27686_15_gram1038_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1038_run32_eq : (box27686_15_gram1038_run0.bind (run row27686Orientation.signs 16 0x63b8b39898b6967197419731862163219840914086b998b686a561a582a390a3)) = box27686_15_gram1038_run32 := by decide +kernel

private theorem box27686_15_gram1038_run : box27686_15_gram1036_right.bind (run row27686Orientation.signs 48 0x63b8b39898b6967197419731862163219840914086b998b686a561a582a390a38493a9838573827381738073967184715371a3419731a621a9409840914084a761a587a380a38493a273a07380739853954387a175a154a182a1a471a371a621) = box27686_15_gram1038_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63b8b39898b6967197419731862163219840914086b998b686a561a582a390a38493a9838573827381738073967184715371a3419731a621a9409840914084a761a587a380a38493a273a07380739853954387a175a154a182a1a471a371a621 box27686_15_gram1038_run0_eq (box27686_15_gram1038_run32_eq)

def box27686_15_gram1038 : Tree 12 := .close 48 0x63b8b39898b6967197419731862163219840914086b998b686a561a582a390a38493a9838573827381738073967184715371a3419731a621a9409840914084a761a587a380a38493a273a07380739853954387a175a154a182a1a471a371a621
private theorem box27686_15_gram1038_checked : box27686_15_gram1038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1036_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1038_run (by decide +kernel)

def box27686_15_gram1036 : Tree 12 := .split 11 0x8571403187a3a2739143a37143717031762121303210 1 10 (125747291568416) box27686_15_gram1037 box27686_15_gram1038
private theorem box27686_15_gram1036_checked : box27686_15_gram1036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1035_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1036_run box27686_15_gram1036_left_eq box27686_15_gram1036_right_eq box27686_15_gram1037_checked box27686_15_gram1038_checked

private def box27686_15_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1035_right.bind (run row27686Orientation.signs 32 0x98b664a5a94021303210a27382732173a0737032967186217621a0212130321082732173213032102173a0732130321061a5857321735371974197314031a6212130321087a3a2732173914387a175a1a471a3714371))).map Grid.toRows)
private def box27686_15_gram1039_run0 : Option (Grid 12) := box27686_15_gram1039_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1039_run0_eq : (box27686_15_gram1035_right.bind (run row27686Orientation.signs 32 0x98b664a5a94021303210a27382732173a0737032967186217621a0212130321082732173213032102173a0732130321061a5857321735371974197314031a6212130321087a3a2732173914387a175a1a471a3714371)) = box27686_15_gram1039_run0 := by decide +kernel

private def box27686_15_gram1039_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1039_run0.bind (run row27686Orientation.signs 11 0x98b664a5a94021303210a27382732173a07370329671))).map Grid.toRows)
private def box27686_15_gram1039_run32 : Option (Grid 12) := box27686_15_gram1039_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1039_run32_eq : (box27686_15_gram1039_run0.bind (run row27686Orientation.signs 11 0x98b664a5a94021303210a27382732173a07370329671)) = box27686_15_gram1039_run32 := by decide +kernel

private theorem box27686_15_gram1039_run : box27686_15_gram1035_right.bind (run row27686Orientation.signs 43 0x98b664a5a94021303210a27382732173a0737032967186217621a0212130321082732173213032102173a0732130321061a5857321735371974197314031a6212130321087a3a2732173914387a175a1a471a3714371) = box27686_15_gram1039_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b664a5a94021303210a27382732173a0737032967186217621a0212130321082732173213032102173a0732130321061a5857321735371974197314031a6212130321087a3a2732173914387a175a1a471a3714371 box27686_15_gram1039_run0_eq (box27686_15_gram1039_run32_eq)

private def box27686_15_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1039_run32 0 0 1 10 (125747291568416) false).map Grid.toRows)
private def box27686_15_gram1039_left : Option (Grid 12) := box27686_15_gram1039_leftRows.map Grid.ofRows
private theorem box27686_15_gram1039_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1039_run32 0 0 1 10 (125747291568416) false = box27686_15_gram1039_left := by decide +kernel

private def box27686_15_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1039_run32 0 0 1 10 (125747291568416) true).map Grid.toRows)
private def box27686_15_gram1039_right : Option (Grid 12) := box27686_15_gram1039_rightRows.map Grid.ofRows
private theorem box27686_15_gram1039_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1039_run32 0 0 1 10 (125747291568416) true = box27686_15_gram1039_right := by decide +kernel

private def box27686_15_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1039_left.bind (run row27686Orientation.signs 16 0x96b898b6967186217621984084a761a587a382a380a3807387a1a471a371a621))).map Grid.toRows)
private def box27686_15_gram1040_run0 : Option (Grid 12) := box27686_15_gram1040_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1040_run0_eq : (box27686_15_gram1039_left.bind (run row27686Orientation.signs 16 0x96b898b6967186217621984084a761a587a382a380a3807387a1a471a371a621)) = box27686_15_gram1040_run0 := by decide +kernel

private theorem box27686_15_gram1040_run : box27686_15_gram1039_left.bind (run row27686Orientation.signs 16 0x96b898b6967186217621984084a761a587a382a380a3807387a1a471a371a621) = box27686_15_gram1040_run0 :=
  box27686_15_gram1040_run0_eq

def box27686_15_gram1040 : Tree 12 := .close 16 0x96b898b6967186217621984084a761a587a382a380a3807387a1a471a371a621
private theorem box27686_15_gram1040_checked : box27686_15_gram1040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1039_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1040_run (by decide +kernel)

private def box27686_15_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1039_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39843a798b6609490a36493a983a0739853a3829671647163718261a05197315031862176216021a940914086b998b661a590a3857382739853954391439671547153718261a05197314031a62186217621a940914043a761a5647587a390a3a9838573a273a07350739853954387a175a164a154a182a1a471a371a621a021))).map Grid.toRows)
private def box27686_15_gram1041_run0 : Option (Grid 12) := box27686_15_gram1041_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1041_run0_eq : (box27686_15_gram1039_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39843a798b6609490a36493a983a0739853a3829671647163718261a05197315031862176216021a940914086b998b661a590a3857382739853954391439671547153718261a05197314031a62186217621a940914043a761a5647587a390a3a9838573a273a07350739853954387a175a164a154a182a1a471a371a621a021)) = box27686_15_gram1041_run0 := by decide +kernel

private def box27686_15_gram1041_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1041_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39843a798b6609490a36493a983a0739853a3829671647163718261a05197315031862176216021a940914086b998b661a590a3857382739853954391439671))).map Grid.toRows)
private def box27686_15_gram1041_run32 : Option (Grid 12) := box27686_15_gram1041_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1041_run32_eq : (box27686_15_gram1041_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39843a798b6609490a36493a983a0739853a3829671647163718261a05197315031862176216021a940914086b998b661a590a3857382739853954391439671)) = box27686_15_gram1041_run32 := by decide +kernel

private def box27686_15_gram1041_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1041_run32.bind (run row27686Orientation.signs 4 0x6431649063b996b8))).map Grid.toRows)
private def box27686_15_gram1041_run64 : Option (Grid 12) := box27686_15_gram1041_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1041_run64_eq : (box27686_15_gram1041_run32.bind (run row27686Orientation.signs 4 0x6431649063b996b8)) = box27686_15_gram1041_run64 := by decide +kernel

private theorem box27686_15_gram1041_run : box27686_15_gram1039_right.bind (run row27686Orientation.signs 68 0x6431649063b996b8b39843a798b6609490a36493a983a0739853a3829671647163718261a05197315031862176216021a940914086b998b661a590a3857382739853954391439671547153718261a05197314031a62186217621a940914043a761a5647587a390a3a9838573a273a07350739853954387a175a164a154a182a1a471a371a621a021) = box27686_15_gram1041_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x6431649063b996b8b39843a798b6609490a36493a983a0739853a3829671647163718261a05197315031862176216021a940914086b998b661a590a3857382739853954391439671547153718261a05197314031a62186217621a940914043a761a5647587a390a3a9838573a273a07350739853954387a175a164a154a182a1a471a371a621a021 box27686_15_gram1041_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x6431649063b996b8b39843a798b6609490a36493a983a0739853a3829671647163718261a05197315031862176216021a940914086b998b661a590a3857382739853954391439671 box27686_15_gram1041_run32_eq (box27686_15_gram1041_run64_eq))

def box27686_15_gram1041 : Tree 12 := .close 68 0x6431649063b996b8b39843a798b6609490a36493a983a0739853a3829671647163718261a05197315031862176216021a940914086b998b661a590a3857382739853954391439671547153718261a05197314031a62186217621a940914043a761a5647587a390a3a9838573a273a07350739853954387a175a164a154a182a1a471a371a621a021
private theorem box27686_15_gram1041_checked : box27686_15_gram1041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1039_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1041_run (by decide +kernel)

def box27686_15_gram1039 : Tree 12 := .split 43 0x98b664a5a94021303210a27382732173a0737032967186217621a0212130321082732173213032102173a0732130321061a5857321735371974197314031a6212130321087a3a2732173914387a175a1a471a3714371 1 10 (125747291568416) box27686_15_gram1040 box27686_15_gram1041
private theorem box27686_15_gram1039_checked : box27686_15_gram1039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1035_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1039_run box27686_15_gram1039_left_eq box27686_15_gram1039_right_eq box27686_15_gram1040_checked box27686_15_gram1041_checked

def box27686_15_gram1035 : Tree 12 := .split 34 0x61a52173a621213061a5a62161a5a273a621321061a5217376536352a6212130321061a5a2735273a6536352213032105273217321306320321021736072a37153717031 1 7 (-56386349537031) box27686_15_gram1036 box27686_15_gram1039
private theorem box27686_15_gram1035_checked : box27686_15_gram1035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1034_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1035_run box27686_15_gram1035_left_eq box27686_15_gram1035_right_eq box27686_15_gram1036_checked box27686_15_gram1039_checked

private def box27686_15_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1034_right.bind (run row27686Orientation.signs 3 0x637232102173))).map Grid.toRows)
private def box27686_15_gram1042_run0 : Option (Grid 12) := box27686_15_gram1042_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1042_run0_eq : (box27686_15_gram1034_right.bind (run row27686Orientation.signs 3 0x637232102173)) = box27686_15_gram1042_run0 := by decide +kernel

private theorem box27686_15_gram1042_run : box27686_15_gram1034_right.bind (run row27686Orientation.signs 3 0x637232102173) = box27686_15_gram1042_run0 :=
  box27686_15_gram1042_run0_eq

private def box27686_15_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1042_run0 0 0 1 7 (-56386349537031) false).map Grid.toRows)
private def box27686_15_gram1042_left : Option (Grid 12) := box27686_15_gram1042_leftRows.map Grid.ofRows
private theorem box27686_15_gram1042_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1042_run0 0 0 1 7 (-56386349537031) false = box27686_15_gram1042_left := by decide +kernel

private def box27686_15_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1042_run0 0 0 1 7 (-56386349537031) true).map Grid.toRows)
private def box27686_15_gram1042_right : Option (Grid 12) := box27686_15_gram1042_rightRows.map Grid.ofRows
private theorem box27686_15_gram1042_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1042_run0 0 0 1 7 (-56386349537031) true = box27686_15_gram1042_right := by decide +kernel

private def box27686_15_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1042_left.bind (run row27686Orientation.signs 32 0x61a5a273a621321061a52173a621321061a5a2732173a621321061a52173a62161a5a273a621321061a58493a273217376536352a621a94098408430321061a5849387a3a27352732173a07380735073a653635298715371a341973150314031321087a352732173914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_15_gram1043_run0 : Option (Grid 12) := box27686_15_gram1043_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1043_run0_eq : (box27686_15_gram1042_left.bind (run row27686Orientation.signs 32 0x61a5a273a621321061a52173a621321061a5a2732173a621321061a52173a62161a5a273a621321061a58493a273217376536352a621a94098408430321061a5849387a3a27352732173a07380735073a653635298715371a341973150314031321087a352732173914375a1a471a371537143717031)) = box27686_15_gram1043_run0 := by decide +kernel

private def box27686_15_gram1043_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1043_run0.bind (run row27686Orientation.signs 27 0x61a5a273a621321061a52173a621321061a5a2732173a621321061a52173a62161a5a273a621321061a58493a273217376536352a621))).map Grid.toRows)
private def box27686_15_gram1043_run32 : Option (Grid 12) := box27686_15_gram1043_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1043_run32_eq : (box27686_15_gram1043_run0.bind (run row27686Orientation.signs 27 0x61a5a273a621321061a52173a621321061a5a2732173a621321061a52173a62161a5a273a621321061a58493a273217376536352a621)) = box27686_15_gram1043_run32 := by decide +kernel

private theorem box27686_15_gram1043_run : box27686_15_gram1042_left.bind (run row27686Orientation.signs 59 0x61a5a273a621321061a52173a621321061a5a2732173a621321061a52173a62161a5a273a621321061a58493a273217376536352a621a94098408430321061a5849387a3a27352732173a07380735073a653635298715371a341973150314031321087a352732173914375a1a471a371537143717031) = box27686_15_gram1043_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x61a5a273a621321061a52173a621321061a5a2732173a621321061a52173a62161a5a273a621321061a58493a273217376536352a621a94098408430321061a5849387a3a27352732173a07380735073a653635298715371a341973150314031321087a352732173914375a1a471a371537143717031 box27686_15_gram1043_run0_eq (box27686_15_gram1043_run32_eq)

private def box27686_15_gram1043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1043_run32 0 0 1 10 (125747291568416) false).map Grid.toRows)
private def box27686_15_gram1043_left : Option (Grid 12) := box27686_15_gram1043_leftRows.map Grid.ofRows
private theorem box27686_15_gram1043_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1043_run32 0 0 1 10 (125747291568416) false = box27686_15_gram1043_left := by decide +kernel

private def box27686_15_gram1043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1043_run32 0 0 1 10 (125747291568416) true).map Grid.toRows)
private def box27686_15_gram1043_right : Option (Grid 12) := box27686_15_gram1043_rightRows.map Grid.ofRows
private theorem box27686_15_gram1043_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1043_run32 0 0 1 10 (125747291568416) true = box27686_15_gram1043_right := by decide +kernel

private def box27686_15_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1043_left.bind (run row27686Orientation.signs 18 0x86b996b898b698439671847186217621984084a761a587a382a3827387a1a471a371a621))).map Grid.toRows)
private def box27686_15_gram1044_run0 : Option (Grid 12) := box27686_15_gram1044_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1044_run0_eq : (box27686_15_gram1043_left.bind (run row27686Orientation.signs 18 0x86b996b898b698439671847186217621984084a761a587a382a3827387a1a471a371a621)) = box27686_15_gram1044_run0 := by decide +kernel

private theorem box27686_15_gram1044_run : box27686_15_gram1043_left.bind (run row27686Orientation.signs 18 0x86b996b898b698439671847186217621984084a761a587a382a3827387a1a471a371a621) = box27686_15_gram1044_run0 :=
  box27686_15_gram1044_run0_eq

def box27686_15_gram1044 : Tree 12 := .close 18 0x86b996b898b698439671847186217621984084a761a587a382a3827387a1a471a371a621
private theorem box27686_15_gram1044_checked : box27686_15_gram1044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1043_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1044_run (by decide +kernel)

private def box27686_15_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1043_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a582a3a273817396719741a3419731a621862176219840914084a761a587a382a390a3a983a273827381732173807387a182a1a471a051a341a621))).map Grid.toRows)
private def box27686_15_gram1045_run0 : Option (Grid 12) := box27686_15_gram1045_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1045_run0_eq : (box27686_15_gram1043_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a582a3a273817396719741a3419731a621862176219840914084a761a587a382a390a3a983a273827381732173807387a182a1a471a051a341a621)) = box27686_15_gram1045_run0 := by decide +kernel

private def box27686_15_gram1045_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1045_run0.bind (run row27686Orientation.signs 2 0x826186b9))).map Grid.toRows)
private def box27686_15_gram1045_run32 : Option (Grid 12) := box27686_15_gram1045_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1045_run32_eq : (box27686_15_gram1045_run0.bind (run row27686Orientation.signs 2 0x826186b9)) = box27686_15_gram1045_run32 := by decide +kernel

private theorem box27686_15_gram1045_run : box27686_15_gram1043_right.bind (run row27686Orientation.signs 34 0x826186b996b898b661a582a3a273817396719741a3419731a621862176219840914084a761a587a382a390a3a983a273827381732173807387a182a1a471a051a341a621) = box27686_15_gram1045_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x826186b996b898b661a582a3a273817396719741a3419731a621862176219840914084a761a587a382a390a3a983a273827381732173807387a182a1a471a051a341a621 box27686_15_gram1045_run0_eq (box27686_15_gram1045_run32_eq)

def box27686_15_gram1045 : Tree 12 := .close 34 0x826186b996b898b661a582a3a273817396719741a3419731a621862176219840914084a761a587a382a390a3a983a273827381732173807387a182a1a471a051a341a621
private theorem box27686_15_gram1045_checked : box27686_15_gram1045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1043_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1045_run (by decide +kernel)

def box27686_15_gram1043 : Tree 12 := .split 59 0x61a5a273a621321061a52173a621321061a5a2732173a621321061a52173a62161a5a273a621321061a58493a273217376536352a621a94098408430321061a5849387a3a27352732173a07380735073a653635298715371a341973150314031321087a352732173914375a1a471a371537143717031 1 10 (125747291568416) box27686_15_gram1044 box27686_15_gram1045
private theorem box27686_15_gram1043_checked : box27686_15_gram1043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1042_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1043_run box27686_15_gram1043_left_eq box27686_15_gram1043_right_eq box27686_15_gram1044_checked box27686_15_gram1045_checked

private def box27686_15_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1042_right.bind (run row27686Orientation.signs 30 0x76212130321061a52173a6212130321061a5a27321739731a6219140615240312130321087a3a273527321737653914375a1a3715371437170312130))).map Grid.toRows)
private def box27686_15_gram1046_run0 : Option (Grid 12) := box27686_15_gram1046_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1046_run0_eq : (box27686_15_gram1042_right.bind (run row27686Orientation.signs 30 0x76212130321061a52173a6212130321061a5a27321739731a6219140615240312130321087a3a273527321737653914375a1a3715371437170312130)) = box27686_15_gram1046_run0 := by decide +kernel

private theorem box27686_15_gram1046_run : box27686_15_gram1042_right.bind (run row27686Orientation.signs 30 0x76212130321061a52173a6212130321061a5a27321739731a6219140615240312130321087a3a273527321737653914375a1a3715371437170312130) = box27686_15_gram1046_run0 :=
  box27686_15_gram1046_run0_eq

private def box27686_15_gram1046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1046_run0 0 0 1 10 (125747291568416) false).map Grid.toRows)
private def box27686_15_gram1046_left : Option (Grid 12) := box27686_15_gram1046_leftRows.map Grid.ofRows
private theorem box27686_15_gram1046_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1046_run0 0 0 1 10 (125747291568416) false = box27686_15_gram1046_left := by decide +kernel

private def box27686_15_gram1046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1046_run0 0 0 1 10 (125747291568416) true).map Grid.toRows)
private def box27686_15_gram1046_right : Option (Grid 12) := box27686_15_gram1046_rightRows.map Grid.ofRows
private theorem box27686_15_gram1046_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1046_run0 0 0 1 10 (125747291568416) true = box27686_15_gram1046_right := by decide +kernel

private def box27686_15_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1046_left.bind (run row27686Orientation.signs 21 0x63b996b8b39898b6967186216321984084a761a587a382a380a3a27382738173a07387a1a471a371a621))).map Grid.toRows)
private def box27686_15_gram1047_run0 : Option (Grid 12) := box27686_15_gram1047_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1047_run0_eq : (box27686_15_gram1046_left.bind (run row27686Orientation.signs 21 0x63b996b8b39898b6967186216321984084a761a587a382a380a3a27382738173a07387a1a471a371a621)) = box27686_15_gram1047_run0 := by decide +kernel

private theorem box27686_15_gram1047_run : box27686_15_gram1046_left.bind (run row27686Orientation.signs 21 0x63b996b8b39898b6967186216321984084a761a587a382a380a3a27382738173a07387a1a471a371a621) = box27686_15_gram1047_run0 :=
  box27686_15_gram1047_run0_eq

def box27686_15_gram1047 : Tree 12 := .close 21 0x63b996b8b39898b6967186216321984084a761a587a382a380a3a27382738173a07387a1a471a371a621
private theorem box27686_15_gram1047_checked : box27686_15_gram1047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1046_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1047_run (by decide +kernel)

private def box27686_15_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1046_right.bind (run row27686Orientation.signs 25 0x71a3a382826186b996b898b661a582a38273817396718671a621984084a7617587a380a3a273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_15_gram1048_run0 : Option (Grid 12) := box27686_15_gram1048_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1048_run0_eq : (box27686_15_gram1046_right.bind (run row27686Orientation.signs 25 0x71a3a382826186b996b898b661a582a38273817396718671a621984084a7617587a380a3a273a073807387a175a1a471a371)) = box27686_15_gram1048_run0 := by decide +kernel

private theorem box27686_15_gram1048_run : box27686_15_gram1046_right.bind (run row27686Orientation.signs 25 0x71a3a382826186b996b898b661a582a38273817396718671a621984084a7617587a380a3a273a073807387a175a1a471a371) = box27686_15_gram1048_run0 :=
  box27686_15_gram1048_run0_eq

def box27686_15_gram1048 : Tree 12 := .close 25 0x71a3a382826186b996b898b661a582a38273817396718671a621984084a7617587a380a3a273a073807387a175a1a471a371
private theorem box27686_15_gram1048_checked : box27686_15_gram1048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1046_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1048_run (by decide +kernel)

def box27686_15_gram1046 : Tree 12 := .split 30 0x76212130321061a52173a6212130321061a5a27321739731a6219140615240312130321087a3a273527321737653914375a1a3715371437170312130 1 10 (125747291568416) box27686_15_gram1047 box27686_15_gram1048
private theorem box27686_15_gram1046_checked : box27686_15_gram1046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1042_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1046_run box27686_15_gram1046_left_eq box27686_15_gram1046_right_eq box27686_15_gram1047_checked box27686_15_gram1048_checked

def box27686_15_gram1042 : Tree 12 := .split 3 0x637232102173 1 7 (-56386349537031) box27686_15_gram1043 box27686_15_gram1046
private theorem box27686_15_gram1042_checked : box27686_15_gram1042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1034_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1042_run box27686_15_gram1042_left_eq box27686_15_gram1042_right_eq box27686_15_gram1043_checked box27686_15_gram1046_checked

def box27686_15_gram1034 : Tree 12 := .split 6 0xa9419541437575a154a1a471 3 7 (27468391284405) box27686_15_gram1035 box27686_15_gram1042
theorem box27686_15_gram1034_checked : box27686_15_gram1034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1033_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1034_run box27686_15_gram1034_left_eq box27686_15_gram1034_right_eq box27686_15_gram1035_checked box27686_15_gram1042_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
