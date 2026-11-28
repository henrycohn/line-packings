module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30323 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30323_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30323Pattern row30323Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box30323_1_start : Option (Grid 12) := box30323_1_startRows.map Grid.ofRows
private theorem box30323_1_start_eq : (some (angleStart row30323Pattern row30323Cuts (205265626766245, 206743370393976))) = box30323_1_start := by decide +kernel

private def box30323_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_1_start.bind (run row30323Orientation.signs 15 0x3260a175a19571956032326095ba95b753a782a632a671b572a591b498a3))).map Grid.toRows)
private def box30323_1_gram0_run0 : Option (Grid 12) := box30323_1_gram0_run0Rows.map Grid.ofRows
private theorem box30323_1_gram0_run0_eq : (box30323_1_start.bind (run row30323Orientation.signs 15 0x3260a175a19571956032326095ba95b753a782a632a671b572a591b498a3)) = box30323_1_gram0_run0 := by decide +kernel

private theorem box30323_1_gram0_run : box30323_1_start.bind (run row30323Orientation.signs 15 0x3260a175a19571956032326095ba95b753a782a632a671b572a591b498a3) = box30323_1_gram0_run0 :=
  box30323_1_gram0_run0_eq

private def box30323_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_1_gram0_run0 0 0 8 9 (83165736629213) false).map Grid.toRows)
private def box30323_1_gram0_left : Option (Grid 12) := box30323_1_gram0_leftRows.map Grid.ofRows
private theorem box30323_1_gram0_left_eq : splitChild? row30323Orientation.signs box30323_1_gram0_run0 0 0 8 9 (83165736629213) false = box30323_1_gram0_left := by decide +kernel

private def box30323_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_1_gram0_run0 0 0 8 9 (83165736629213) true).map Grid.toRows)
private def box30323_1_gram0_right : Option (Grid 12) := box30323_1_gram0_rightRows.map Grid.ofRows
private theorem box30323_1_gram0_right_eq : splitChild? row30323Orientation.signs box30323_1_gram0_run0 0 0 8 9 (83165736629213) true = box30323_1_gram0_right := by decide +kernel

private def box30323_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_1_gram0_left.bind (run row30323Orientation.signs 1 0x85b9))).map Grid.toRows)
private def box30323_1_gram1_run0 : Option (Grid 12) := box30323_1_gram1_run0Rows.map Grid.ofRows
private theorem box30323_1_gram1_run0_eq : (box30323_1_gram0_left.bind (run row30323Orientation.signs 1 0x85b9)) = box30323_1_gram1_run0 := by decide +kernel

private theorem box30323_1_gram1_run : box30323_1_gram0_left.bind (run row30323Orientation.signs 1 0x85b9) = box30323_1_gram1_run0 :=
  box30323_1_gram1_run0_eq

private def box30323_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_1_gram1_run0 0 0 8 9 (50535338278561) false).map Grid.toRows)
private def box30323_1_gram1_left : Option (Grid 12) := box30323_1_gram1_leftRows.map Grid.ofRows
private theorem box30323_1_gram1_left_eq : splitChild? row30323Orientation.signs box30323_1_gram1_run0 0 0 8 9 (50535338278561) false = box30323_1_gram1_left := by decide +kernel

private def box30323_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_1_gram1_run0 0 0 8 9 (50535338278561) true).map Grid.toRows)
private def box30323_1_gram1_right : Option (Grid 12) := box30323_1_gram1_rightRows.map Grid.ofRows
private theorem box30323_1_gram1_right_eq : splitChild? row30323Orientation.signs box30323_1_gram1_run0 0 0 8 9 (50535338278561) true = box30323_1_gram1_right := by decide +kernel

private def box30323_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_1_gram1_left.bind (run row30323Orientation.signs 1 0x9684))).map Grid.toRows)
private def box30323_1_gram2_run0 : Option (Grid 12) := box30323_1_gram2_run0Rows.map Grid.ofRows
private theorem box30323_1_gram2_run0_eq : (box30323_1_gram1_left.bind (run row30323Orientation.signs 1 0x9684)) = box30323_1_gram2_run0 := by decide +kernel

private theorem box30323_1_gram2_run : box30323_1_gram1_left.bind (run row30323Orientation.signs 1 0x9684) = box30323_1_gram2_run0 :=
  box30323_1_gram2_run0_eq

def box30323_1_gram2 : Tree 12 := .close 1 0x9684
private theorem box30323_1_gram2_checked : box30323_1_gram2.checkToFrom row30323Orientation.signs (fun _ => false) box30323_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box30323_1_gram2_run (by decide +kernel)

private def box30323_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_1_gram1_right.bind (run row30323Orientation.signs 32 0x321031b932a8b398a8b7a3b7b38721a68296b3959385a285928598759375a17591b482a3857387533260532032a8508782a6b1957195a28591b482a380a37083807380526032a05170515021213032a882a631a6a285618482a363a853a882a681a5a285a8b987b985b9b49864988795))).map Grid.toRows)
private def box30323_1_gram3_run0 : Option (Grid 12) := box30323_1_gram3_run0Rows.map Grid.ofRows
private theorem box30323_1_gram3_run0_eq : (box30323_1_gram1_right.bind (run row30323Orientation.signs 32 0x321031b932a8b398a8b7a3b7b38721a68296b3959385a285928598759375a17591b482a3857387533260532032a8508782a6b1957195a28591b482a380a37083807380526032a05170515021213032a882a631a6a285618482a363a853a882a681a5a285a8b987b985b9b49864988795)) = box30323_1_gram3_run0 := by decide +kernel

private def box30323_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_1_gram3_run0.bind (run row30323Orientation.signs 24 0x321031b932a8b398a8b7a3b7b38721a68296b3959385a285928598759375a17591b482a3857387533260532032a85087))).map Grid.toRows)
private def box30323_1_gram3_run32 : Option (Grid 12) := box30323_1_gram3_run32Rows.map Grid.ofRows
private theorem box30323_1_gram3_run32_eq : (box30323_1_gram3_run0.bind (run row30323Orientation.signs 24 0x321031b932a8b398a8b7a3b7b38721a68296b3959385a285928598759375a17591b482a3857387533260532032a85087)) = box30323_1_gram3_run32 := by decide +kernel

private theorem box30323_1_gram3_run : box30323_1_gram1_right.bind (run row30323Orientation.signs 56 0x321031b932a8b398a8b7a3b7b38721a68296b3959385a285928598759375a17591b482a3857387533260532032a8508782a6b1957195a28591b482a380a37083807380526032a05170515021213032a882a631a6a285618482a363a853a882a681a5a285a8b987b985b9b49864988795) = box30323_1_gram3_run32 :=
  run_from_eq row30323Orientation.signs 32 24 0x321031b932a8b398a8b7a3b7b38721a68296b3959385a285928598759375a17591b482a3857387533260532032a8508782a6b1957195a28591b482a380a37083807380526032a05170515021213032a882a631a6a285618482a363a853a882a681a5a285a8b987b985b9b49864988795 box30323_1_gram3_run0_eq (box30323_1_gram3_run32_eq)

def box30323_1_gram3 : Tree 12 := .close 56 0x321031b932a8b398a8b7a3b7b38721a68296b3959385a285928598759375a17591b482a3857387533260532032a8508782a6b1957195a28591b482a380a37083807380526032a05170515021213032a882a631a6a285618482a363a853a882a681a5a285a8b987b985b9b49864988795
private theorem box30323_1_gram3_checked : box30323_1_gram3.checkToFrom row30323Orientation.signs (fun _ => false) box30323_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box30323_1_gram3_run (by decide +kernel)

def box30323_1_gram1 : Tree 12 := .split 1 0x85b9 8 9 (50535338278561) box30323_1_gram2 box30323_1_gram3
private theorem box30323_1_gram1_checked : box30323_1_gram1.checkToFrom row30323Orientation.signs (fun _ => false) box30323_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30323_1_gram1_run box30323_1_gram1_left_eq box30323_1_gram1_right_eq box30323_1_gram2_checked box30323_1_gram3_checked

private def box30323_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_1_gram0_right.bind (run row30323Orientation.signs 4 0x92a393b793a8b398))).map Grid.toRows)
private def box30323_1_gram4_run0 : Option (Grid 12) := box30323_1_gram4_run0Rows.map Grid.ofRows
private theorem box30323_1_gram4_run0_eq : (box30323_1_gram0_right.bind (run row30323Orientation.signs 4 0x92a393b793a8b398)) = box30323_1_gram4_run0 := by decide +kernel

private theorem box30323_1_gram4_run : box30323_1_gram0_right.bind (run row30323Orientation.signs 4 0x92a393b793a8b398) = box30323_1_gram4_run0 :=
  box30323_1_gram4_run0_eq

private def box30323_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_1_gram4_run0 0 0 8 9 (115796134979865) false).map Grid.toRows)
private def box30323_1_gram4_left : Option (Grid 12) := box30323_1_gram4_leftRows.map Grid.ofRows
private theorem box30323_1_gram4_left_eq : splitChild? row30323Orientation.signs box30323_1_gram4_run0 0 0 8 9 (115796134979865) false = box30323_1_gram4_left := by decide +kernel

private def box30323_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_1_gram4_run0 0 0 8 9 (115796134979865) true).map Grid.toRows)
private def box30323_1_gram4_right : Option (Grid 12) := box30323_1_gram4_rightRows.map Grid.ofRows
private theorem box30323_1_gram4_right_eq : splitChild? row30323Orientation.signs box30323_1_gram4_run0 0 0 8 9 (115796134979865) true = box30323_1_gram4_right := by decide +kernel

private def box30323_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_1_gram4_left.bind (run row30323Orientation.signs 32 0x932032a882969286a2859375928482a342b1b2519051502132a02130532032a850a882964296b1953195b28592859375217591b480a38073a063906360524251a051705150212130532032a88296b1957195319592855021213031b963a853a832a8659893b7829687959285728591b482a3a8b987b985b954b9b4986498b398))).map Grid.toRows)
private def box30323_1_gram5_run0 : Option (Grid 12) := box30323_1_gram5_run0Rows.map Grid.ofRows
private theorem box30323_1_gram5_run0_eq : (box30323_1_gram4_left.bind (run row30323Orientation.signs 32 0x932032a882969286a2859375928482a342b1b2519051502132a02130532032a850a882964296b1953195b28592859375217591b480a38073a063906360524251a051705150212130532032a88296b1957195319592855021213031b963a853a832a8659893b7829687959285728591b482a3a8b987b985b954b9b4986498b398)) = box30323_1_gram5_run0 := by decide +kernel

private def box30323_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_1_gram5_run0.bind (run row30323Orientation.signs 32 0x932032a882969286a2859375928482a342b1b2519051502132a02130532032a850a882964296b1953195b28592859375217591b480a38073a063906360524251))).map Grid.toRows)
private def box30323_1_gram5_run32 : Option (Grid 12) := box30323_1_gram5_run32Rows.map Grid.ofRows
private theorem box30323_1_gram5_run32_eq : (box30323_1_gram5_run0.bind (run row30323Orientation.signs 32 0x932032a882969286a2859375928482a342b1b2519051502132a02130532032a850a882964296b1953195b28592859375217591b480a38073a063906360524251)) = box30323_1_gram5_run32 := by decide +kernel

private theorem box30323_1_gram5_run : box30323_1_gram4_left.bind (run row30323Orientation.signs 64 0x932032a882969286a2859375928482a342b1b2519051502132a02130532032a850a882964296b1953195b28592859375217591b480a38073a063906360524251a051705150212130532032a88296b1957195319592855021213031b963a853a832a8659893b7829687959285728591b482a3a8b987b985b954b9b4986498b398) = box30323_1_gram5_run32 :=
  run_from_eq row30323Orientation.signs 32 32 0x932032a882969286a2859375928482a342b1b2519051502132a02130532032a850a882964296b1953195b28592859375217591b480a38073a063906360524251a051705150212130532032a88296b1957195319592855021213031b963a853a832a8659893b7829687959285728591b482a3a8b987b985b954b9b4986498b398 box30323_1_gram5_run0_eq (box30323_1_gram5_run32_eq)

def box30323_1_gram5 : Tree 12 := .close 64 0x932032a882969286a2859375928482a342b1b2519051502132a02130532032a850a882964296b1953195b28592859375217591b480a38073a063906360524251a051705150212130532032a88296b1957195319592855021213031b963a853a832a8659893b7829687959285728591b482a3a8b987b985b954b9b4986498b398
private theorem box30323_1_gram5_checked : box30323_1_gram5.checkToFrom row30323Orientation.signs (fun _ => false) box30323_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box30323_1_gram5_run (by decide +kernel)

private def box30323_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_1_gram4_right.bind (run row30323Orientation.signs 32 0x9321923021303120321032a893b78296928621b5b1953195b2859375918492a382a3a8938593906381a2603290515021213085b953b931b993a832a8b398a3988296a893))).map Grid.toRows)
private def box30323_1_gram6_run0 : Option (Grid 12) := box30323_1_gram6_run0Rows.map Grid.ofRows
private theorem box30323_1_gram6_run0_eq : (box30323_1_gram4_right.bind (run row30323Orientation.signs 32 0x9321923021303120321032a893b78296928621b5b1953195b2859375918492a382a3a8938593906381a2603290515021213085b953b931b993a832a8b398a3988296a893)) = box30323_1_gram6_run0 := by decide +kernel

private def box30323_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_1_gram6_run0.bind (run row30323Orientation.signs 2 0x93219230))).map Grid.toRows)
private def box30323_1_gram6_run32 : Option (Grid 12) := box30323_1_gram6_run32Rows.map Grid.ofRows
private theorem box30323_1_gram6_run32_eq : (box30323_1_gram6_run0.bind (run row30323Orientation.signs 2 0x93219230)) = box30323_1_gram6_run32 := by decide +kernel

private theorem box30323_1_gram6_run : box30323_1_gram4_right.bind (run row30323Orientation.signs 34 0x9321923021303120321032a893b78296928621b5b1953195b2859375918492a382a3a8938593906381a2603290515021213085b953b931b993a832a8b398a3988296a893) = box30323_1_gram6_run32 :=
  run_from_eq row30323Orientation.signs 32 2 0x9321923021303120321032a893b78296928621b5b1953195b2859375918492a382a3a8938593906381a2603290515021213085b953b931b993a832a8b398a3988296a893 box30323_1_gram6_run0_eq (box30323_1_gram6_run32_eq)

def box30323_1_gram6 : Tree 12 := .close 34 0x9321923021303120321032a893b78296928621b5b1953195b2859375918492a382a3a8938593906381a2603290515021213085b953b931b993a832a8b398a3988296a893
private theorem box30323_1_gram6_checked : box30323_1_gram6.checkToFrom row30323Orientation.signs (fun _ => false) box30323_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box30323_1_gram6_run (by decide +kernel)

def box30323_1_gram4 : Tree 12 := .split 4 0x92a393b793a8b398 8 9 (115796134979865) box30323_1_gram5 box30323_1_gram6
private theorem box30323_1_gram4_checked : box30323_1_gram4.checkToFrom row30323Orientation.signs (fun _ => false) box30323_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30323_1_gram4_run box30323_1_gram4_left_eq box30323_1_gram4_right_eq box30323_1_gram5_checked box30323_1_gram6_checked

def box30323_1_gram0 : Tree 12 := .split 15 0x3260a175a19571956032326095ba95b753a782a632a671b572a591b498a3 8 9 (83165736629213) box30323_1_gram1 box30323_1_gram4
private theorem box30323_1_gram0_checked : box30323_1_gram0.checkToFrom row30323Orientation.signs (fun _ => false) box30323_1_start = true :=
  Tree.checkToFrom_split_eq box30323_1_gram0_run box30323_1_gram0_left_eq box30323_1_gram0_right_eq box30323_1_gram1_checked box30323_1_gram4_checked

def box30323_1 : CoherenceTree 12 := .box box30323_1_gram0

theorem box30323_1_checked : box30323_1.withAngles row30323Pattern row30323Orientation.signs row30323Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30323Pattern) (s := row30323Orientation.signs) (cuts := row30323Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box30323_1_gram0)
    box30323_1_start_eq box30323_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
