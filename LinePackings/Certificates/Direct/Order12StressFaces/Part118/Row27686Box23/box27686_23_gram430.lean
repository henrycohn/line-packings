module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram412_right.bind (run row27686Orientation.signs 32 0x75a143727132423121303210a273527321734372423143a7a471a3714371732121303210217371328231732121303210217373212130321021737653637221303210217321303210))).map Grid.toRows)
private def box27686_23_gram430_run0 : Option (Grid 12) := box27686_23_gram430_run0Rows.map Grid.ofRows
private theorem box27686_23_gram430_run0_eq : (box27686_23_gram412_right.bind (run row27686Orientation.signs 32 0x75a143727132423121303210a273527321734372423143a7a471a3714371732121303210217371328231732121303210217373212130321021737653637221303210217321303210)) = box27686_23_gram430_run0 := by decide +kernel

private def box27686_23_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram430_run0.bind (run row27686Orientation.signs 4 0x75a1437271324231))).map Grid.toRows)
private def box27686_23_gram430_run32 : Option (Grid 12) := box27686_23_gram430_run32Rows.map Grid.ofRows
private theorem box27686_23_gram430_run32_eq : (box27686_23_gram430_run0.bind (run row27686Orientation.signs 4 0x75a1437271324231)) = box27686_23_gram430_run32 := by decide +kernel

private theorem box27686_23_gram430_run : box27686_23_gram412_right.bind (run row27686Orientation.signs 36 0x75a143727132423121303210a273527321734372423143a7a471a3714371732121303210217371328231732121303210217373212130321021737653637221303210217321303210) = box27686_23_gram430_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x75a143727132423121303210a273527321734372423143a7a471a3714371732121303210217371328231732121303210217373212130321021737653637221303210217321303210 box27686_23_gram430_run0_eq (box27686_23_gram430_run32_eq)

private def box27686_23_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram430_run32 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram430_left : Option (Grid 12) := box27686_23_gram430_leftRows.map Grid.ofRows
private theorem box27686_23_gram430_left_eq : splitChild? row27686Orientation.signs box27686_23_gram430_run32 0 0 1 10 (94359057447178) false = box27686_23_gram430_left := by decide +kernel

private def box27686_23_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram430_run32 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram430_right : Option (Grid 12) := box27686_23_gram430_rightRows.map Grid.ofRows
private theorem box27686_23_gram430_right_eq : splitChild? row27686Orientation.signs box27686_23_gram430_run32 0 0 1 10 (94359057447178) true = box27686_23_gram430_right := by decide +kernel

private def box27686_23_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram430_left.bind (run row27686Orientation.signs 32 0x98b69671973186217621984096b861a591748493978382737632803287a1847197314031a6218621984082738173807391436352615287a184a1a471847152738173843287a175a182a153714371a2714031732121303210))).map Grid.toRows)
private def box27686_23_gram431_run0 : Option (Grid 12) := box27686_23_gram431_run0Rows.map Grid.ofRows
private theorem box27686_23_gram431_run0_eq : (box27686_23_gram430_left.bind (run row27686Orientation.signs 32 0x98b69671973186217621984096b861a591748493978382737632803287a1847197314031a6218621984082738173807391436352615287a184a1a471847152738173843287a175a182a153714371a2714031732121303210)) = box27686_23_gram431_run0 := by decide +kernel

private def box27686_23_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram431_run0.bind (run row27686Orientation.signs 12 0x98b69671973186217621984096b861a59174849397838273))).map Grid.toRows)
private def box27686_23_gram431_run32 : Option (Grid 12) := box27686_23_gram431_run32Rows.map Grid.ofRows
private theorem box27686_23_gram431_run32_eq : (box27686_23_gram431_run0.bind (run row27686Orientation.signs 12 0x98b69671973186217621984096b861a59174849397838273)) = box27686_23_gram431_run32 := by decide +kernel

private theorem box27686_23_gram431_run : box27686_23_gram430_left.bind (run row27686Orientation.signs 44 0x98b69671973186217621984096b861a591748493978382737632803287a1847197314031a6218621984082738173807391436352615287a184a1a471847152738173843287a175a182a153714371a2714031732121303210) = box27686_23_gram431_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b69671973186217621984096b861a591748493978382737632803287a1847197314031a6218621984082738173807391436352615287a184a1a471847152738173843287a175a182a153714371a2714031732121303210 box27686_23_gram431_run0_eq (box27686_23_gram431_run32_eq)

def box27686_23_gram431 : Tree 12 := .close 44 0x98b69671973186217621984096b861a591748493978382737632803287a1847197314031a6218621984082738173807391436352615287a184a1a471847152738173843287a175a182a153714371a2714031732121303210
private theorem box27686_23_gram431_checked : box27686_23_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram430_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram431_run (by decide +kernel)

private def box27686_23_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram430_right.bind (run row27686Orientation.signs 29 0x602161a587a3647142314031a6217621617575a18471a371437170317621a2732173a07361527632713287a152a1a371a2717321632121303210))).map Grid.toRows)
private def box27686_23_gram432_run0 : Option (Grid 12) := box27686_23_gram432_run0Rows.map Grid.ofRows
private theorem box27686_23_gram432_run0_eq : (box27686_23_gram430_right.bind (run row27686Orientation.signs 29 0x602161a587a3647142314031a6217621617575a18471a371437170317621a2732173a07361527632713287a152a1a371a2717321632121303210)) = box27686_23_gram432_run0 := by decide +kernel

private theorem box27686_23_gram432_run : box27686_23_gram430_right.bind (run row27686Orientation.signs 29 0x602161a587a3647142314031a6217621617575a18471a371437170317621a2732173a07361527632713287a152a1a371a2717321632121303210) = box27686_23_gram432_run0 :=
  box27686_23_gram432_run0_eq

private def box27686_23_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram432_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram432_left : Option (Grid 12) := box27686_23_gram432_leftRows.map Grid.ofRows
private theorem box27686_23_gram432_left_eq : splitChild? row27686Orientation.signs box27686_23_gram432_run0 0 0 1 10 (105745263104631) false = box27686_23_gram432_left := by decide +kernel

private def box27686_23_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram432_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram432_right : Option (Grid 12) := box27686_23_gram432_rightRows.map Grid.ofRows
private theorem box27686_23_gram432_right_eq : splitChild? row27686Orientation.signs box27686_23_gram432_run0 0 0 1 10 (105745263104631) true = box27686_23_gram432_right := by decide +kernel

private def box27686_23_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram432_left.bind (run row27686Orientation.signs 32 0x86418490649086b996b898b661a58173607287a184a1a621862160219840964064a561a582a380a3a273827381738073843287a154a182a1a471a621a321a021))).map Grid.toRows)
private def box27686_23_gram433_run0 : Option (Grid 12) := box27686_23_gram433_run0Rows.map Grid.ofRows
private theorem box27686_23_gram433_run0_eq : (box27686_23_gram432_left.bind (run row27686Orientation.signs 32 0x86418490649086b996b898b661a58173607287a184a1a621862160219840964064a561a582a380a3a273827381738073843287a154a182a1a471a621a321a021)) = box27686_23_gram433_run0 := by decide +kernel

private theorem box27686_23_gram433_run : box27686_23_gram432_left.bind (run row27686Orientation.signs 32 0x86418490649086b996b898b661a58173607287a184a1a621862160219840964064a561a582a380a3a273827381738073843287a154a182a1a471a621a321a021) = box27686_23_gram433_run0 :=
  box27686_23_gram433_run0_eq

def box27686_23_gram433 : Tree 12 := .close 32 0x86418490649086b996b898b661a58173607287a184a1a621862160219840964064a561a582a380a3a273827381738073843287a154a182a1a471a621a321a021
private theorem box27686_23_gram433_checked : box27686_23_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram432_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram433_run (by decide +kernel)

private def box27686_23_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram432_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6862163219840964064a561a582a38173607284328032847164715471a621a3216021617587a382a3a2738273807387a175a1a471a371a321))).map Grid.toRows)
private def box27686_23_gram434_run0 : Option (Grid 12) := box27686_23_gram434_run0Rows.map Grid.ofRows
private theorem box27686_23_gram434_run0_eq : (box27686_23_gram432_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6862163219840964064a561a582a38173607284328032847164715471a621a3216021617587a382a3a2738273807387a175a1a471a371a321)) = box27686_23_gram434_run0 := by decide +kernel

private theorem box27686_23_gram434_run : box27686_23_gram432_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6862163219840964064a561a582a38173607284328032847164715471a621a3216021617587a382a3a2738273807387a175a1a471a371a321) = box27686_23_gram434_run0 :=
  box27686_23_gram434_run0_eq

def box27686_23_gram434 : Tree 12 := .close 32 0x63b996b8b39898b6862163219840964064a561a582a38173607284328032847164715471a621a3216021617587a382a3a2738273807387a175a1a471a371a321
private theorem box27686_23_gram434_checked : box27686_23_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram432_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram434_run (by decide +kernel)

def box27686_23_gram432 : Tree 12 := .split 29 0x602161a587a3647142314031a6217621617575a18471a371437170317621a2732173a07361527632713287a152a1a371a2717321632121303210 1 10 (105745263104631) box27686_23_gram433 box27686_23_gram434
private theorem box27686_23_gram432_checked : box27686_23_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram430_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram432_run box27686_23_gram432_left_eq box27686_23_gram432_right_eq box27686_23_gram433_checked box27686_23_gram434_checked

def box27686_23_gram430 : Tree 12 := .split 36 0x75a143727132423121303210a273527321734372423143a7a471a3714371732121303210217371328231732121303210217373212130321021737653637221303210217321303210 1 10 (94359057447178) box27686_23_gram431 box27686_23_gram432
theorem box27686_23_gram430_checked : box27686_23_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram412_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram430_run box27686_23_gram430_left_eq box27686_23_gram430_right_eq box27686_23_gram431_checked box27686_23_gram432_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
