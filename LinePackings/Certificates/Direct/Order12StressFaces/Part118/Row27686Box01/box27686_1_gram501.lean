module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram489_right.bind (run row27686Orientation.signs 7 0x9541327043a7a4715471a3717031))).map Grid.toRows)
private def box27686_1_gram501_run0 : Option (Grid 12) := box27686_1_gram501_run0Rows.map Grid.ofRows
private theorem box27686_1_gram501_run0_eq : (box27686_1_gram489_right.bind (run row27686Orientation.signs 7 0x9541327043a7a4715471a3717031)) = box27686_1_gram501_run0 := by decide +kernel

private theorem box27686_1_gram501_run : box27686_1_gram489_right.bind (run row27686Orientation.signs 7 0x9541327043a7a4715471a3717031) = box27686_1_gram501_run0 :=
  box27686_1_gram501_run0_eq

private def box27686_1_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram501_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram501_left : Option (Grid 12) := box27686_1_gram501_leftRows.map Grid.ofRows
private theorem box27686_1_gram501_left_eq : splitChild? row27686Orientation.signs box27686_1_gram501_run0 0 0 1 10 (132902723294452) false = box27686_1_gram501_left := by decide +kernel

private def box27686_1_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram501_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram501_right : Option (Grid 12) := box27686_1_gram501_rightRows.map Grid.ofRows
private theorem box27686_1_gram501_right_eq : splitChild? row27686Orientation.signs box27686_1_gram501_run0 0 0 1 10 (132902723294452) true = box27686_1_gram501_right := by decide +kernel

private def box27686_1_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram501_left.bind (run row27686Orientation.signs 2 0x75a1a941))).map Grid.toRows)
private def box27686_1_gram502_run0 : Option (Grid 12) := box27686_1_gram502_run0Rows.map Grid.ofRows
private theorem box27686_1_gram502_run0_eq : (box27686_1_gram501_left.bind (run row27686Orientation.signs 2 0x75a1a941)) = box27686_1_gram502_run0 := by decide +kernel

private theorem box27686_1_gram502_run : box27686_1_gram501_left.bind (run row27686Orientation.signs 2 0x75a1a941) = box27686_1_gram502_run0 :=
  box27686_1_gram502_run0_eq

private def box27686_1_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram502_run0 0 0 3 7 (22004502664668) false).map Grid.toRows)
private def box27686_1_gram502_left : Option (Grid 12) := box27686_1_gram502_leftRows.map Grid.ofRows
private theorem box27686_1_gram502_left_eq : splitChild? row27686Orientation.signs box27686_1_gram502_run0 0 0 3 7 (22004502664668) false = box27686_1_gram502_left := by decide +kernel

private def box27686_1_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram502_run0 0 0 3 7 (22004502664668) true).map Grid.toRows)
private def box27686_1_gram502_right : Option (Grid 12) := box27686_1_gram502_rightRows.map Grid.ofRows
private theorem box27686_1_gram502_right_eq : splitChild? row27686Orientation.signs box27686_1_gram502_run0 0 0 3 7 (22004502664668) true = box27686_1_gram502_right := by decide +kernel

private def box27686_1_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram502_left.bind (run row27686Orientation.signs 7 0x217321303210217387a3a3712130))).map Grid.toRows)
private def box27686_1_gram503_run0 : Option (Grid 12) := box27686_1_gram503_run0Rows.map Grid.ofRows
private theorem box27686_1_gram503_run0_eq : (box27686_1_gram502_left.bind (run row27686Orientation.signs 7 0x217321303210217387a3a3712130)) = box27686_1_gram503_run0 := by decide +kernel

private theorem box27686_1_gram503_run : box27686_1_gram502_left.bind (run row27686Orientation.signs 7 0x217321303210217387a3a3712130) = box27686_1_gram503_run0 :=
  box27686_1_gram503_run0_eq

private def box27686_1_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram503_run0 0 0 1 7 (-73523893501957) false).map Grid.toRows)
private def box27686_1_gram503_left : Option (Grid 12) := box27686_1_gram503_leftRows.map Grid.ofRows
private theorem box27686_1_gram503_left_eq : splitChild? row27686Orientation.signs box27686_1_gram503_run0 0 0 1 7 (-73523893501957) false = box27686_1_gram503_left := by decide +kernel

private def box27686_1_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram503_run0 0 0 1 7 (-73523893501957) true).map Grid.toRows)
private def box27686_1_gram503_right : Option (Grid 12) := box27686_1_gram503_rightRows.map Grid.ofRows
private theorem box27686_1_gram503_right_eq : splitChild? row27686Orientation.signs box27686_1_gram503_run0 0 0 1 7 (-73523893501957) true = box27686_1_gram503_right := by decide +kernel

private def box27686_1_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram503_left.bind (run row27686Orientation.signs 28 0x80a4a084a083807380918471a490a9409140a094917487a38493a98397838173a073a3414031981087a38073914387a1a471a37143717031))).map Grid.toRows)
private def box27686_1_gram504_run0 : Option (Grid 12) := box27686_1_gram504_run0Rows.map Grid.ofRows
private theorem box27686_1_gram504_run0_eq : (box27686_1_gram503_left.bind (run row27686Orientation.signs 28 0x80a4a084a083807380918471a490a9409140a094917487a38493a98397838173a073a3414031981087a38073914387a1a471a37143717031)) = box27686_1_gram504_run0 := by decide +kernel

private theorem box27686_1_gram504_run : box27686_1_gram503_left.bind (run row27686Orientation.signs 28 0x80a4a084a083807380918471a490a9409140a094917487a38493a98397838173a073a3414031981087a38073914387a1a471a37143717031) = box27686_1_gram504_run0 :=
  box27686_1_gram504_run0_eq

def box27686_1_gram504 : Tree 12 := .close 28 0x80a4a084a083807380918471a490a9409140a094917487a38493a98397838173a073a3414031981087a38073914387a1a471a37143717031
private theorem box27686_1_gram504_checked : box27686_1_gram504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram503_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram504_run (by decide +kernel)

private def box27686_1_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram503_right.bind (run row27686Orientation.signs 32 0x61a996b898b686a561a5a6859174a9839783857396a185718741a6218621a94098402130321061a591748493a9839783a2738273817321738073a653635280919871847197314031321087a3847352732173a0739143637287a175a1a471a37153714371703121303210))).map Grid.toRows)
private def box27686_1_gram505_run0 : Option (Grid 12) := box27686_1_gram505_run0Rows.map Grid.ofRows
private theorem box27686_1_gram505_run0_eq : (box27686_1_gram503_right.bind (run row27686Orientation.signs 32 0x61a996b898b686a561a5a6859174a9839783857396a185718741a6218621a94098402130321061a591748493a9839783a2738273817321738073a653635280919871847197314031321087a3847352732173a0739143637287a175a1a471a37153714371703121303210)) = box27686_1_gram505_run0 := by decide +kernel

private def box27686_1_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram505_run0.bind (run row27686Orientation.signs 21 0x61a996b898b686a561a5a6859174a9839783857396a185718741a6218621a94098402130321061a59174))).map Grid.toRows)
private def box27686_1_gram505_run32 : Option (Grid 12) := box27686_1_gram505_run32Rows.map Grid.ofRows
private theorem box27686_1_gram505_run32_eq : (box27686_1_gram505_run0.bind (run row27686Orientation.signs 21 0x61a996b898b686a561a5a6859174a9839783857396a185718741a6218621a94098402130321061a59174)) = box27686_1_gram505_run32 := by decide +kernel

private theorem box27686_1_gram505_run : box27686_1_gram503_right.bind (run row27686Orientation.signs 53 0x61a996b898b686a561a5a6859174a9839783857396a185718741a6218621a94098402130321061a591748493a9839783a2738273817321738073a653635280919871847197314031321087a3847352732173a0739143637287a175a1a471a37153714371703121303210) = box27686_1_gram505_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x61a996b898b686a561a5a6859174a9839783857396a185718741a6218621a94098402130321061a591748493a9839783a2738273817321738073a653635280919871847197314031321087a3847352732173a0739143637287a175a1a471a37153714371703121303210 box27686_1_gram505_run0_eq (box27686_1_gram505_run32_eq)

def box27686_1_gram505 : Tree 12 := .close 53 0x61a996b898b686a561a5a6859174a9839783857396a185718741a6218621a94098402130321061a591748493a9839783a2738273817321738073a653635280919871847197314031321087a3847352732173a0739143637287a175a1a471a37153714371703121303210
private theorem box27686_1_gram505_checked : box27686_1_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram503_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram505_run (by decide +kernel)

def box27686_1_gram503 : Tree 12 := .split 7 0x217321303210217387a3a3712130 1 7 (-73523893501957) box27686_1_gram504 box27686_1_gram505
private theorem box27686_1_gram503_checked : box27686_1_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram502_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram503_run box27686_1_gram503_left_eq box27686_1_gram503_right_eq box27686_1_gram504_checked box27686_1_gram505_checked

private def box27686_1_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram502_right.bind (run row27686Orientation.signs 20 0x21739840213032108493217321309810321084732173807387a14031213087a39143a37143717031))).map Grid.toRows)
private def box27686_1_gram506_run0 : Option (Grid 12) := box27686_1_gram506_run0Rows.map Grid.ofRows
private theorem box27686_1_gram506_run0_eq : (box27686_1_gram502_right.bind (run row27686Orientation.signs 20 0x21739840213032108493217321309810321084732173807387a14031213087a39143a37143717031)) = box27686_1_gram506_run0 := by decide +kernel

private theorem box27686_1_gram506_run : box27686_1_gram502_right.bind (run row27686Orientation.signs 20 0x21739840213032108493217321309810321084732173807387a14031213087a39143a37143717031) = box27686_1_gram506_run0 :=
  box27686_1_gram506_run0_eq

private def box27686_1_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram506_run0 0 0 1 7 (-73523893501957) false).map Grid.toRows)
private def box27686_1_gram506_left : Option (Grid 12) := box27686_1_gram506_leftRows.map Grid.ofRows
private theorem box27686_1_gram506_left_eq : splitChild? row27686Orientation.signs box27686_1_gram506_run0 0 0 1 7 (-73523893501957) false = box27686_1_gram506_left := by decide +kernel

private def box27686_1_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram506_run0 0 0 1 7 (-73523893501957) true).map Grid.toRows)
private def box27686_1_gram506_right : Option (Grid 12) := box27686_1_gram506_rightRows.map Grid.ofRows
private theorem box27686_1_gram506_right_eq : splitChild? row27686Orientation.signs box27686_1_gram506_run0 0 0 1 7 (-73523893501957) true = box27686_1_gram506_right := by decide +kernel

private def box27686_1_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram506_left.bind (run row27686Orientation.signs 24 0x80a4a0948493a983a073807384718741a341403184a0a490a940981087a38493a983a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_1_gram507_run0 : Option (Grid 12) := box27686_1_gram507_run0Rows.map Grid.ofRows
private theorem box27686_1_gram507_run0_eq : (box27686_1_gram506_left.bind (run row27686Orientation.signs 24 0x80a4a0948493a983a073807384718741a341403184a0a490a940981087a38493a983a07380739143a471a37143717031)) = box27686_1_gram507_run0 := by decide +kernel

private theorem box27686_1_gram507_run : box27686_1_gram506_left.bind (run row27686Orientation.signs 24 0x80a4a0948493a983a073807384718741a341403184a0a490a940981087a38493a983a07380739143a471a37143717031) = box27686_1_gram507_run0 :=
  box27686_1_gram507_run0_eq

def box27686_1_gram507 : Tree 12 := .close 24 0x80a4a0948493a983a073807384718741a341403184a0a490a940981087a38493a983a07380739143a471a37143717031
private theorem box27686_1_gram507_checked : box27686_1_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram506_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram507_run (by decide +kernel)

private def box27686_1_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram506_right.bind (run row27686Orientation.signs 32 0xb763b7537653b56263527632b7818741321063b996b8b398b19884a752b69174b2a3b1939783b573a27352738173217387a1b7818741a3418621a490a940984021303210b398b794b194917498a38493a98397838273817321738073984363726152809184718741a3414031a94098402130321084a587a38493857352732173a073914375a1a4715471a37153714371703121303210))).map Grid.toRows)
private def box27686_1_gram508_run0 : Option (Grid 12) := box27686_1_gram508_run0Rows.map Grid.ofRows
private theorem box27686_1_gram508_run0_eq : (box27686_1_gram506_right.bind (run row27686Orientation.signs 32 0xb763b7537653b56263527632b7818741321063b996b8b398b19884a752b69174b2a3b1939783b573a27352738173217387a1b7818741a3418621a490a940984021303210b398b794b194917498a38493a98397838273817321738073984363726152809184718741a3414031a94098402130321084a587a38493857352732173a073914375a1a4715471a37153714371703121303210)) = box27686_1_gram508_run0 := by decide +kernel

private def box27686_1_gram508_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram508_run0.bind (run row27686Orientation.signs 32 0xb763b7537653b56263527632b7818741321063b996b8b398b19884a752b69174b2a3b1939783b573a27352738173217387a1b7818741a3418621a490a940984021303210b398b794b194917498a38493a98397838273))).map Grid.toRows)
private def box27686_1_gram508_run32 : Option (Grid 12) := box27686_1_gram508_run32Rows.map Grid.ofRows
private theorem box27686_1_gram508_run32_eq : (box27686_1_gram508_run0.bind (run row27686Orientation.signs 32 0xb763b7537653b56263527632b7818741321063b996b8b398b19884a752b69174b2a3b1939783b573a27352738173217387a1b7818741a3418621a490a940984021303210b398b794b194917498a38493a98397838273)) = box27686_1_gram508_run32 := by decide +kernel

private def box27686_1_gram508_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram508_run32.bind (run row27686Orientation.signs 11 0xb763b7537653b56263527632b7818741321063b996b8))).map Grid.toRows)
private def box27686_1_gram508_run64 : Option (Grid 12) := box27686_1_gram508_run64Rows.map Grid.ofRows
private theorem box27686_1_gram508_run64_eq : (box27686_1_gram508_run32.bind (run row27686Orientation.signs 11 0xb763b7537653b56263527632b7818741321063b996b8)) = box27686_1_gram508_run64 := by decide +kernel

private theorem box27686_1_gram508_run : box27686_1_gram506_right.bind (run row27686Orientation.signs 75 0xb763b7537653b56263527632b7818741321063b996b8b398b19884a752b69174b2a3b1939783b573a27352738173217387a1b7818741a3418621a490a940984021303210b398b794b194917498a38493a98397838273817321738073984363726152809184718741a3414031a94098402130321084a587a38493857352732173a073914375a1a4715471a37153714371703121303210) = box27686_1_gram508_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0xb763b7537653b56263527632b7818741321063b996b8b398b19884a752b69174b2a3b1939783b573a27352738173217387a1b7818741a3418621a490a940984021303210b398b794b194917498a38493a98397838273817321738073984363726152809184718741a3414031a94098402130321084a587a38493857352732173a073914375a1a4715471a37153714371703121303210 box27686_1_gram508_run0_eq (run_from_eq row27686Orientation.signs 32 11 0xb763b7537653b56263527632b7818741321063b996b8b398b19884a752b69174b2a3b1939783b573a27352738173217387a1b7818741a3418621a490a940984021303210b398b794b194917498a38493a98397838273 box27686_1_gram508_run32_eq (box27686_1_gram508_run64_eq))

def box27686_1_gram508 : Tree 12 := .close 75 0xb763b7537653b56263527632b7818741321063b996b8b398b19884a752b69174b2a3b1939783b573a27352738173217387a1b7818741a3418621a490a940984021303210b398b794b194917498a38493a98397838273817321738073984363726152809184718741a3414031a94098402130321084a587a38493857352732173a073914375a1a4715471a37153714371703121303210
private theorem box27686_1_gram508_checked : box27686_1_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram506_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram508_run (by decide +kernel)

def box27686_1_gram506 : Tree 12 := .split 20 0x21739840213032108493217321309810321084732173807387a14031213087a39143a37143717031 1 7 (-73523893501957) box27686_1_gram507 box27686_1_gram508
private theorem box27686_1_gram506_checked : box27686_1_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram502_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram506_run box27686_1_gram506_left_eq box27686_1_gram506_right_eq box27686_1_gram507_checked box27686_1_gram508_checked

def box27686_1_gram502 : Tree 12 := .split 2 0x75a1a941 3 7 (22004502664668) box27686_1_gram503 box27686_1_gram506
private theorem box27686_1_gram502_checked : box27686_1_gram502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram501_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram502_run box27686_1_gram502_left_eq box27686_1_gram502_right_eq box27686_1_gram503_checked box27686_1_gram506_checked

private def box27686_1_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram501_right.bind (run row27686Orientation.signs 4 0x61a575a1a471a941))).map Grid.toRows)
private def box27686_1_gram509_run0 : Option (Grid 12) := box27686_1_gram509_run0Rows.map Grid.ofRows
private theorem box27686_1_gram509_run0_eq : (box27686_1_gram501_right.bind (run row27686Orientation.signs 4 0x61a575a1a471a941)) = box27686_1_gram509_run0 := by decide +kernel

private theorem box27686_1_gram509_run : box27686_1_gram501_right.bind (run row27686Orientation.signs 4 0x61a575a1a471a941) = box27686_1_gram509_run0 :=
  box27686_1_gram509_run0_eq

private def box27686_1_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram509_run0 0 0 3 7 (22004502664668) false).map Grid.toRows)
private def box27686_1_gram509_left : Option (Grid 12) := box27686_1_gram509_leftRows.map Grid.ofRows
private theorem box27686_1_gram509_left_eq : splitChild? row27686Orientation.signs box27686_1_gram509_run0 0 0 3 7 (22004502664668) false = box27686_1_gram509_left := by decide +kernel

private def box27686_1_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram509_run0 0 0 3 7 (22004502664668) true).map Grid.toRows)
private def box27686_1_gram509_right : Option (Grid 12) := box27686_1_gram509_rightRows.map Grid.ofRows
private theorem box27686_1_gram509_right_eq : splitChild? row27686Orientation.signs box27686_1_gram509_run0 0 0 3 7 (22004502664668) true = box27686_1_gram509_right := by decide +kernel

private def box27686_1_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram509_left.bind (run row27686Orientation.signs 30 0x61a52173a6212130321061a5a2732173a6536352213032105273217363722130321021732130321087a32173a3414031213032102173537143712130))).map Grid.toRows)
private def box27686_1_gram510_run0 : Option (Grid 12) := box27686_1_gram510_run0Rows.map Grid.ofRows
private theorem box27686_1_gram510_run0_eq : (box27686_1_gram509_left.bind (run row27686Orientation.signs 30 0x61a52173a6212130321061a5a2732173a6536352213032105273217363722130321021732130321087a32173a3414031213032102173537143712130)) = box27686_1_gram510_run0 := by decide +kernel

private theorem box27686_1_gram510_run : box27686_1_gram509_left.bind (run row27686Orientation.signs 30 0x61a52173a6212130321061a5a2732173a6536352213032105273217363722130321021732130321087a32173a3414031213032102173537143712130) = box27686_1_gram510_run0 :=
  box27686_1_gram510_run0_eq

private def box27686_1_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram510_run0 0 0 1 7 (-73523893501957) false).map Grid.toRows)
private def box27686_1_gram510_left : Option (Grid 12) := box27686_1_gram510_leftRows.map Grid.ofRows
private theorem box27686_1_gram510_left_eq : splitChild? row27686Orientation.signs box27686_1_gram510_run0 0 0 1 7 (-73523893501957) false = box27686_1_gram510_left := by decide +kernel

private def box27686_1_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram510_run0 0 0 1 7 (-73523893501957) true).map Grid.toRows)
private def box27686_1_gram510_right : Option (Grid 12) := box27686_1_gram510_rightRows.map Grid.ofRows
private theorem box27686_1_gram510_right_eq : splitChild? row27686Orientation.signs box27686_1_gram510_run0 0 0 1 7 (-73523893501957) true = box27686_1_gram510_right := by decide +kernel

private def box27686_1_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram510_left.bind (run row27686Orientation.signs 32 0x719696a561a5a67576949574917497a376a395a375a3a693a983a382967164718261a6516321a94098409740321086b998b661a5a2738273217380739671a0519741a621862176219840974091408430321061a587a38493a27382732173807350738091547153716451a34150314031a6219840321061a587a384938473a2732173807398539543914376a275a18571a4715471a3716371537143717031a6213210))).map Grid.toRows)
private def box27686_1_gram511_run0 : Option (Grid 12) := box27686_1_gram511_run0Rows.map Grid.ofRows
private theorem box27686_1_gram511_run0_eq : (box27686_1_gram510_left.bind (run row27686Orientation.signs 32 0x719696a561a5a67576949574917497a376a395a375a3a693a983a382967164718261a6516321a94098409740321086b998b661a5a2738273217380739671a0519741a621862176219840974091408430321061a587a38493a27382732173807350738091547153716451a34150314031a6219840321061a587a384938473a2732173807398539543914376a275a18571a4715471a3716371537143717031a6213210)) = box27686_1_gram511_run0 := by decide +kernel

private def box27686_1_gram511_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram511_run0.bind (run row27686Orientation.signs 32 0x719696a561a5a67576949574917497a376a395a375a3a693a983a382967164718261a6516321a94098409740321086b998b661a5a2738273217380739671a0519741a621862176219840974091408430321061a587a38493a2738273217380735073))).map Grid.toRows)
private def box27686_1_gram511_run32 : Option (Grid 12) := box27686_1_gram511_run32Rows.map Grid.ofRows
private theorem box27686_1_gram511_run32_eq : (box27686_1_gram511_run0.bind (run row27686Orientation.signs 32 0x719696a561a5a67576949574917497a376a395a375a3a693a983a382967164718261a6516321a94098409740321086b998b661a5a2738273217380739671a0519741a621862176219840974091408430321061a587a38493a2738273217380735073)) = box27686_1_gram511_run32 := by decide +kernel

private def box27686_1_gram511_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram511_run32.bind (run row27686Orientation.signs 17 0x719696a561a5a67576949574917497a376a395a375a3a693a983a382967164718261))).map Grid.toRows)
private def box27686_1_gram511_run64 : Option (Grid 12) := box27686_1_gram511_run64Rows.map Grid.ofRows
private theorem box27686_1_gram511_run64_eq : (box27686_1_gram511_run32.bind (run row27686Orientation.signs 17 0x719696a561a5a67576949574917497a376a395a375a3a693a983a382967164718261)) = box27686_1_gram511_run64 := by decide +kernel

private theorem box27686_1_gram511_run : box27686_1_gram510_left.bind (run row27686Orientation.signs 81 0x719696a561a5a67576949574917497a376a395a375a3a693a983a382967164718261a6516321a94098409740321086b998b661a5a2738273217380739671a0519741a621862176219840974091408430321061a587a38493a27382732173807350738091547153716451a34150314031a6219840321061a587a384938473a2732173807398539543914376a275a18571a4715471a3716371537143717031a6213210) = box27686_1_gram511_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x719696a561a5a67576949574917497a376a395a375a3a693a983a382967164718261a6516321a94098409740321086b998b661a5a2738273217380739671a0519741a621862176219840974091408430321061a587a38493a27382732173807350738091547153716451a34150314031a6219840321061a587a384938473a2732173807398539543914376a275a18571a4715471a3716371537143717031a6213210 box27686_1_gram511_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x719696a561a5a67576949574917497a376a395a375a3a693a983a382967164718261a6516321a94098409740321086b998b661a5a2738273217380739671a0519741a621862176219840974091408430321061a587a38493a2738273217380735073 box27686_1_gram511_run32_eq (box27686_1_gram511_run64_eq))

def box27686_1_gram511 : Tree 12 := .close 81 0x719696a561a5a67576949574917497a376a395a375a3a693a983a382967164718261a6516321a94098409740321086b998b661a5a2738273217380739671a0519741a621862176219840974091408430321061a587a38493a27382732173807350738091547153716451a34150314031a6219840321061a587a384938473a2732173807398539543914376a275a18571a4715471a3716371537143717031a6213210
private theorem box27686_1_gram511_checked : box27686_1_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram510_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram511_run (by decide +kernel)

private def box27686_1_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram510_right.bind (run row27686Orientation.signs 32 0x769197619731763176212130321063b9b39898b661a5a693a983a382967163718261974186216321a940984091402130321098b661a584938473a2738273217380739671a0519741973150314031a621862176212130321061a587a3a27382732173507398539543914376a287a175a18571a4715471a371537143717031a621))).map Grid.toRows)
private def box27686_1_gram512_run0 : Option (Grid 12) := box27686_1_gram512_run0Rows.map Grid.ofRows
private theorem box27686_1_gram512_run0_eq : (box27686_1_gram510_right.bind (run row27686Orientation.signs 32 0x769197619731763176212130321063b9b39898b661a5a693a983a382967163718261974186216321a940984091402130321098b661a584938473a2738273217380739671a0519741973150314031a621862176212130321061a587a3a27382732173507398539543914376a287a175a18571a4715471a371537143717031a621)) = box27686_1_gram512_run0 := by decide +kernel

private def box27686_1_gram512_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram512_run0.bind (run row27686Orientation.signs 32 0x769197619731763176212130321063b9b39898b661a5a693a983a382967163718261974186216321a940984091402130321098b661a584938473a27382732173))).map Grid.toRows)
private def box27686_1_gram512_run32 : Option (Grid 12) := box27686_1_gram512_run32Rows.map Grid.ofRows
private theorem box27686_1_gram512_run32_eq : (box27686_1_gram512_run0.bind (run row27686Orientation.signs 32 0x769197619731763176212130321063b9b39898b661a5a693a983a382967163718261974186216321a940984091402130321098b661a584938473a27382732173)) = box27686_1_gram512_run32 := by decide +kernel

private theorem box27686_1_gram512_run : box27686_1_gram510_right.bind (run row27686Orientation.signs 64 0x769197619731763176212130321063b9b39898b661a5a693a983a382967163718261974186216321a940984091402130321098b661a584938473a2738273217380739671a0519741973150314031a621862176212130321061a587a3a27382732173507398539543914376a287a175a18571a4715471a371537143717031a621) = box27686_1_gram512_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x769197619731763176212130321063b9b39898b661a5a693a983a382967163718261974186216321a940984091402130321098b661a584938473a2738273217380739671a0519741973150314031a621862176212130321061a587a3a27382732173507398539543914376a287a175a18571a4715471a371537143717031a621 box27686_1_gram512_run0_eq (box27686_1_gram512_run32_eq)

def box27686_1_gram512 : Tree 12 := .close 64 0x769197619731763176212130321063b9b39898b661a5a693a983a382967163718261974186216321a940984091402130321098b661a584938473a2738273217380739671a0519741973150314031a621862176212130321061a587a3a27382732173507398539543914376a287a175a18571a4715471a371537143717031a621
private theorem box27686_1_gram512_checked : box27686_1_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram510_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram512_run (by decide +kernel)

def box27686_1_gram510 : Tree 12 := .split 30 0x61a52173a6212130321061a5a2732173a6536352213032105273217363722130321021732130321087a32173a3414031213032102173537143712130 1 7 (-73523893501957) box27686_1_gram511 box27686_1_gram512
private theorem box27686_1_gram510_checked : box27686_1_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram509_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram510_run box27686_1_gram510_left_eq box27686_1_gram510_right_eq box27686_1_gram511_checked box27686_1_gram512_checked

private def box27686_1_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram509_right.bind (run row27686Orientation.signs 10 0x2173213032102173213032102173321021732130))).map Grid.toRows)
private def box27686_1_gram513_run0 : Option (Grid 12) := box27686_1_gram513_run0Rows.map Grid.ofRows
private theorem box27686_1_gram513_run0_eq : (box27686_1_gram509_right.bind (run row27686Orientation.signs 10 0x2173213032102173213032102173321021732130)) = box27686_1_gram513_run0 := by decide +kernel

private theorem box27686_1_gram513_run : box27686_1_gram509_right.bind (run row27686Orientation.signs 10 0x2173213032102173213032102173321021732130) = box27686_1_gram513_run0 :=
  box27686_1_gram513_run0_eq

private def box27686_1_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram513_run0 0 0 1 7 (-73523893501957) false).map Grid.toRows)
private def box27686_1_gram513_left : Option (Grid 12) := box27686_1_gram513_leftRows.map Grid.ofRows
private theorem box27686_1_gram513_left_eq : splitChild? row27686Orientation.signs box27686_1_gram513_run0 0 0 1 7 (-73523893501957) false = box27686_1_gram513_left := by decide +kernel

private def box27686_1_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram513_run0 0 0 1 7 (-73523893501957) true).map Grid.toRows)
private def box27686_1_gram513_right : Option (Grid 12) := box27686_1_gram513_rightRows.map Grid.ofRows
private theorem box27686_1_gram513_right_eq : splitChild? row27686Orientation.signs box27686_1_gram513_run0 0 0 1 7 (-73523893501957) true = box27686_1_gram513_right := by decide +kernel

private def box27686_1_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram513_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b861a598739671a621862161a597a3a983827376a2a621a940984084a761a58793849380739871a6219740914087a3a2732173a073a3419731403132709143a471a37143717031))).map Grid.toRows)
private def box27686_1_gram514_run0 : Option (Grid 12) := box27686_1_gram514_run0Rows.map Grid.ofRows
private theorem box27686_1_gram514_run0_eq : (box27686_1_gram513_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b861a598739671a621862161a597a3a983827376a2a621a940984084a761a58793849380739871a6219740914087a3a2732173a073a3419731403132709143a471a37143717031)) = box27686_1_gram514_run0 := by decide +kernel

private def box27686_1_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram514_run0.bind (run row27686Orientation.signs 9 0xa283a273a382826186b996b861a598739671))).map Grid.toRows)
private def box27686_1_gram514_run32 : Option (Grid 12) := box27686_1_gram514_run32Rows.map Grid.ofRows
private theorem box27686_1_gram514_run32_eq : (box27686_1_gram514_run0.bind (run row27686Orientation.signs 9 0xa283a273a382826186b996b861a598739671)) = box27686_1_gram514_run32 := by decide +kernel

private theorem box27686_1_gram514_run : box27686_1_gram513_left.bind (run row27686Orientation.signs 41 0xa283a273a382826186b996b861a598739671a621862161a597a3a983827376a2a621a940984084a761a58793849380739871a6219740914087a3a2732173a073a3419731403132709143a471a37143717031) = box27686_1_gram514_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa283a273a382826186b996b861a598739671a621862161a597a3a983827376a2a621a940984084a761a58793849380739871a6219740914087a3a2732173a073a3419731403132709143a471a37143717031 box27686_1_gram514_run0_eq (box27686_1_gram514_run32_eq)

def box27686_1_gram514 : Tree 12 := .close 41 0xa283a273a382826186b996b861a598739671a621862161a597a3a983827376a2a621a940984084a761a58793849380739871a6219740914087a3a2732173a073a3419731403132709143a471a37143717031
private theorem box27686_1_gram514_checked : box27686_1_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram513_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram514_run (by decide +kernel)

private def box27686_1_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram513_right.bind (run row27686Orientation.signs 32 0x719661a5a675917497a375a3a693a983a173a3829671826176216321321086b998b661a5a273827321739671a621862176219840321061a58493a27382732173807376a297419731a621a940984091402130321084a761a587a38493a2732173a0738073a653635280915371a051a341503140316320321087a3527321735073985395439143607287a175a18571a4715471a37153714371703121303210))).map Grid.toRows)
private def box27686_1_gram515_run0 : Option (Grid 12) := box27686_1_gram515_run0Rows.map Grid.ofRows
private theorem box27686_1_gram515_run0_eq : (box27686_1_gram513_right.bind (run row27686Orientation.signs 32 0x719661a5a675917497a375a3a693a983a173a3829671826176216321321086b998b661a5a273827321739671a621862176219840321061a58493a27382732173807376a297419731a621a940984091402130321084a761a587a38493a2732173a0738073a653635280915371a051a341503140316320321087a3527321735073985395439143607287a175a18571a4715471a37153714371703121303210)) = box27686_1_gram515_run0 := by decide +kernel

private def box27686_1_gram515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram515_run0.bind (run row27686Orientation.signs 32 0x719661a5a675917497a375a3a693a983a173a3829671826176216321321086b998b661a5a273827321739671a621862176219840321061a58493a27382732173807376a297419731a621a940984091402130321084a761a587a38493a273))).map Grid.toRows)
private def box27686_1_gram515_run32 : Option (Grid 12) := box27686_1_gram515_run32Rows.map Grid.ofRows
private theorem box27686_1_gram515_run32_eq : (box27686_1_gram515_run0.bind (run row27686Orientation.signs 32 0x719661a5a675917497a375a3a693a983a173a3829671826176216321321086b998b661a5a273827321739671a621862176219840321061a58493a27382732173807376a297419731a621a940984091402130321084a761a587a38493a273)) = box27686_1_gram515_run32 := by decide +kernel

private def box27686_1_gram515_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram515_run32.bind (run row27686Orientation.signs 15 0x719661a5a675917497a375a3a693a983a173a38296718261762163213210))).map Grid.toRows)
private def box27686_1_gram515_run64 : Option (Grid 12) := box27686_1_gram515_run64Rows.map Grid.ofRows
private theorem box27686_1_gram515_run64_eq : (box27686_1_gram515_run32.bind (run row27686Orientation.signs 15 0x719661a5a675917497a375a3a693a983a173a38296718261762163213210)) = box27686_1_gram515_run64 := by decide +kernel

private theorem box27686_1_gram515_run : box27686_1_gram513_right.bind (run row27686Orientation.signs 79 0x719661a5a675917497a375a3a693a983a173a3829671826176216321321086b998b661a5a273827321739671a621862176219840321061a58493a27382732173807376a297419731a621a940984091402130321084a761a587a38493a2732173a0738073a653635280915371a051a341503140316320321087a3527321735073985395439143607287a175a18571a4715471a37153714371703121303210) = box27686_1_gram515_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x719661a5a675917497a375a3a693a983a173a3829671826176216321321086b998b661a5a273827321739671a621862176219840321061a58493a27382732173807376a297419731a621a940984091402130321084a761a587a38493a2732173a0738073a653635280915371a051a341503140316320321087a3527321735073985395439143607287a175a18571a4715471a37153714371703121303210 box27686_1_gram515_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x719661a5a675917497a375a3a693a983a173a3829671826176216321321086b998b661a5a273827321739671a621862176219840321061a58493a27382732173807376a297419731a621a940984091402130321084a761a587a38493a273 box27686_1_gram515_run32_eq (box27686_1_gram515_run64_eq))

def box27686_1_gram515 : Tree 12 := .close 79 0x719661a5a675917497a375a3a693a983a173a3829671826176216321321086b998b661a5a273827321739671a621862176219840321061a58493a27382732173807376a297419731a621a940984091402130321084a761a587a38493a2732173a0738073a653635280915371a051a341503140316320321087a3527321735073985395439143607287a175a18571a4715471a37153714371703121303210
private theorem box27686_1_gram515_checked : box27686_1_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram513_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram515_run (by decide +kernel)

def box27686_1_gram513 : Tree 12 := .split 10 0x2173213032102173213032102173321021732130 1 7 (-73523893501957) box27686_1_gram514 box27686_1_gram515
private theorem box27686_1_gram513_checked : box27686_1_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram509_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram513_run box27686_1_gram513_left_eq box27686_1_gram513_right_eq box27686_1_gram514_checked box27686_1_gram515_checked

def box27686_1_gram509 : Tree 12 := .split 4 0x61a575a1a471a941 3 7 (22004502664668) box27686_1_gram510 box27686_1_gram513
private theorem box27686_1_gram509_checked : box27686_1_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram501_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram509_run box27686_1_gram509_left_eq box27686_1_gram509_right_eq box27686_1_gram510_checked box27686_1_gram513_checked

def box27686_1_gram501 : Tree 12 := .split 7 0x9541327043a7a4715471a3717031 1 10 (132902723294452) box27686_1_gram502 box27686_1_gram509
theorem box27686_1_gram501_checked : box27686_1_gram501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram489_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram501_run box27686_1_gram501_left_eq box27686_1_gram501_right_eq box27686_1_gram502_checked box27686_1_gram509_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
