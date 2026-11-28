module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30323 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30323_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30323Pattern row30323Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box30323_3_start : Option (Grid 12) := box30323_3_startRows.map Grid.ofRows
private theorem box30323_3_start_eq : (some (angleStart row30323Pattern row30323Cuts (207482242207841, 208221114021707))) = box30323_3_start := by decide +kernel

private def box30323_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_3_start.bind (run row30323Orientation.signs 17 0x326092a5b195a19591756032326095ba95b7a4b753a782a671b572a591b498a387a3))).map Grid.toRows)
private def box30323_3_gram0_run0 : Option (Grid 12) := box30323_3_gram0_run0Rows.map Grid.ofRows
private theorem box30323_3_gram0_run0_eq : (box30323_3_start.bind (run row30323Orientation.signs 17 0x326092a5b195a19591756032326095ba95b7a4b753a782a671b572a591b498a387a3)) = box30323_3_gram0_run0 := by decide +kernel

private theorem box30323_3_gram0_run : box30323_3_start.bind (run row30323Orientation.signs 17 0x326092a5b195a19591756032326095ba95b7a4b753a782a671b572a591b498a387a3) = box30323_3_gram0_run0 :=
  box30323_3_gram0_run0_eq

private def box30323_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_3_gram0_run0 0 0 8 9 (81495919686145) false).map Grid.toRows)
private def box30323_3_gram0_left : Option (Grid 12) := box30323_3_gram0_leftRows.map Grid.ofRows
private theorem box30323_3_gram0_left_eq : splitChild? row30323Orientation.signs box30323_3_gram0_run0 0 0 8 9 (81495919686145) false = box30323_3_gram0_left := by decide +kernel

private def box30323_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_3_gram0_run0 0 0 8 9 (81495919686145) true).map Grid.toRows)
private def box30323_3_gram0_right : Option (Grid 12) := box30323_3_gram0_rightRows.map Grid.ofRows
private theorem box30323_3_gram0_right_eq : splitChild? row30323Orientation.signs box30323_3_gram0_run0 0 0 8 9 (81495919686145) true = box30323_3_gram0_right := by decide +kernel

private def box30323_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_3_gram0_left.bind (run row30323Orientation.signs 8 0x928582a6a8b985b99864649898646498))).map Grid.toRows)
private def box30323_3_gram1_run0 : Option (Grid 12) := box30323_3_gram1_run0Rows.map Grid.ofRows
private theorem box30323_3_gram1_run0_eq : (box30323_3_gram0_left.bind (run row30323Orientation.signs 8 0x928582a6a8b985b99864649898646498)) = box30323_3_gram1_run0 := by decide +kernel

private theorem box30323_3_gram1_run : box30323_3_gram0_left.bind (run row30323Orientation.signs 8 0x928582a6a8b985b99864649898646498) = box30323_3_gram1_run0 :=
  box30323_3_gram1_run0_eq

private def box30323_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_3_gram1_run0 0 0 8 9 (55833679857613) false).map Grid.toRows)
private def box30323_3_gram1_left : Option (Grid 12) := box30323_3_gram1_leftRows.map Grid.ofRows
private theorem box30323_3_gram1_left_eq : splitChild? row30323Orientation.signs box30323_3_gram1_run0 0 0 8 9 (55833679857613) false = box30323_3_gram1_left := by decide +kernel

private def box30323_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_3_gram1_run0 0 0 8 9 (55833679857613) true).map Grid.toRows)
private def box30323_3_gram1_right : Option (Grid 12) := box30323_3_gram1_rightRows.map Grid.ofRows
private theorem box30323_3_gram1_right_eq : splitChild? row30323Orientation.signs box30323_3_gram1_run0 0 0 8 9 (55833679857613) true = box30323_3_gram1_right := by decide +kernel

private def box30323_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_3_gram1_left.bind (run row30323Orientation.signs 1 0x9684))).map Grid.toRows)
private def box30323_3_gram2_run0 : Option (Grid 12) := box30323_3_gram2_run0Rows.map Grid.ofRows
private theorem box30323_3_gram2_run0_eq : (box30323_3_gram1_left.bind (run row30323Orientation.signs 1 0x9684)) = box30323_3_gram2_run0 := by decide +kernel

private theorem box30323_3_gram2_run : box30323_3_gram1_left.bind (run row30323Orientation.signs 1 0x9684) = box30323_3_gram2_run0 :=
  box30323_3_gram2_run0_eq

def box30323_3_gram2 : Tree 12 := .close 1 0x9684
private theorem box30323_3_gram2_checked : box30323_3_gram2.checkToFrom row30323Orientation.signs (fun _ => false) box30323_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box30323_3_gram2_run (by decide +kernel)

private def box30323_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_3_gram1_right.bind (run row30323Orientation.signs 32 0x71838173875353203120321032a850a8829692a53195a285928593752174725482a380a38073a063706360524271a0515021213074a963a853a832a8a3b731b7b38782a6429692a581a57195a2859285728591b46594a8b987b985b9a4b954b9b49864988296))).map Grid.toRows)
private def box30323_3_gram3_run0 : Option (Grid 12) := box30323_3_gram3_run0Rows.map Grid.ofRows
private theorem box30323_3_gram3_run0_eq : (box30323_3_gram1_right.bind (run row30323Orientation.signs 32 0x71838173875353203120321032a850a8829692a53195a285928593752174725482a380a38073a063706360524271a0515021213074a963a853a832a8a3b731b7b38782a6429692a581a57195a2859285728591b46594a8b987b985b9a4b954b9b49864988296)) = box30323_3_gram3_run0 := by decide +kernel

private def box30323_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_3_gram3_run0.bind (run row30323Orientation.signs 19 0x71838173875353203120321032a850a8829692a53195a285928593752174725482a380a38073))).map Grid.toRows)
private def box30323_3_gram3_run32 : Option (Grid 12) := box30323_3_gram3_run32Rows.map Grid.ofRows
private theorem box30323_3_gram3_run32_eq : (box30323_3_gram3_run0.bind (run row30323Orientation.signs 19 0x71838173875353203120321032a850a8829692a53195a285928593752174725482a380a38073)) = box30323_3_gram3_run32 := by decide +kernel

private theorem box30323_3_gram3_run : box30323_3_gram1_right.bind (run row30323Orientation.signs 51 0x71838173875353203120321032a850a8829692a53195a285928593752174725482a380a38073a063706360524271a0515021213074a963a853a832a8a3b731b7b38782a6429692a581a57195a2859285728591b46594a8b987b985b9a4b954b9b49864988296) = box30323_3_gram3_run32 :=
  run_from_eq row30323Orientation.signs 32 19 0x71838173875353203120321032a850a8829692a53195a285928593752174725482a380a38073a063706360524271a0515021213074a963a853a832a8a3b731b7b38782a6429692a581a57195a2859285728591b46594a8b987b985b9a4b954b9b49864988296 box30323_3_gram3_run0_eq (box30323_3_gram3_run32_eq)

def box30323_3_gram3 : Tree 12 := .close 51 0x71838173875353203120321032a850a8829692a53195a285928593752174725482a380a38073a063706360524271a0515021213074a963a853a832a8a3b731b7b38782a6429692a581a57195a2859285728591b46594a8b987b985b9a4b954b9b49864988296
private theorem box30323_3_gram3_checked : box30323_3_gram3.checkToFrom row30323Orientation.signs (fun _ => false) box30323_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box30323_3_gram3_run (by decide +kernel)

def box30323_3_gram1 : Tree 12 := .split 8 0x928582a6a8b985b99864649898646498 8 9 (55833679857613) box30323_3_gram2 box30323_3_gram3
private theorem box30323_3_gram1_checked : box30323_3_gram1.checkToFrom row30323Orientation.signs (fun _ => false) box30323_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30323_3_gram1_run box30323_3_gram1_left_eq box30323_3_gram1_right_eq box30323_3_gram2_checked box30323_3_gram3_checked

private def box30323_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_3_gram0_right.bind (run row30323Orientation.signs 4 0x93b753b793a8b398))).map Grid.toRows)
private def box30323_3_gram4_run0 : Option (Grid 12) := box30323_3_gram4_run0Rows.map Grid.ofRows
private theorem box30323_3_gram4_run0_eq : (box30323_3_gram0_right.bind (run row30323Orientation.signs 4 0x93b753b793a8b398)) = box30323_3_gram4_run0 := by decide +kernel

private theorem box30323_3_gram4_run : box30323_3_gram0_right.bind (run row30323Orientation.signs 4 0x93b753b793a8b398) = box30323_3_gram4_run0 :=
  box30323_3_gram4_run0_eq

private def box30323_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_3_gram4_run0 0 0 8 9 (110041020097092) false).map Grid.toRows)
private def box30323_3_gram4_left : Option (Grid 12) := box30323_3_gram4_leftRows.map Grid.ofRows
private theorem box30323_3_gram4_left_eq : splitChild? row30323Orientation.signs box30323_3_gram4_run0 0 0 8 9 (110041020097092) false = box30323_3_gram4_left := by decide +kernel

private def box30323_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_3_gram4_run0 0 0 8 9 (110041020097092) true).map Grid.toRows)
private def box30323_3_gram4_right : Option (Grid 12) := box30323_3_gram4_rightRows.map Grid.ofRows
private theorem box30323_3_gram4_right_eq : splitChild? row30323Orientation.signs box30323_3_gram4_run0 0 0 8 9 (110041020097092) true = box30323_3_gram4_right := by decide +kernel

private def box30323_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_3_gram4_left.bind (run row30323Orientation.signs 32 0x9321329031909230913021309320312021b932a88296928690863195a2859285937582a380a360525071a051905132a071305320312032a890a85097829621b53195b285a28592859375a0837083906380a26052a05190517051502132602130532032a8829621b57195b285a2859285a17591b4a0636052a0515021213032a8829621b5b19571953195b285928565a863a853a893b78296928591b46594a8b987b985b954b9b4986498b398))).map Grid.toRows)
private def box30323_3_gram5_run0 : Option (Grid 12) := box30323_3_gram5_run0Rows.map Grid.ofRows
private theorem box30323_3_gram5_run0_eq : (box30323_3_gram4_left.bind (run row30323Orientation.signs 32 0x9321329031909230913021309320312021b932a88296928690863195a2859285937582a380a360525071a051905132a071305320312032a890a85097829621b53195b285a28592859375a0837083906380a26052a05190517051502132602130532032a8829621b57195b285a2859285a17591b4a0636052a0515021213032a8829621b5b19571953195b285928565a863a853a893b78296928591b46594a8b987b985b954b9b4986498b398)) = box30323_3_gram5_run0 := by decide +kernel

private def box30323_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_3_gram5_run0.bind (run row30323Orientation.signs 32 0x9321329031909230913021309320312021b932a88296928690863195a2859285937582a380a360525071a051905132a071305320312032a890a85097829621b53195b285a28592859375a0837083906380a26052a05190517051502132602130532032a8829621b57195b285))).map Grid.toRows)
private def box30323_3_gram5_run32 : Option (Grid 12) := box30323_3_gram5_run32Rows.map Grid.ofRows
private theorem box30323_3_gram5_run32_eq : (box30323_3_gram5_run0.bind (run row30323Orientation.signs 32 0x9321329031909230913021309320312021b932a88296928690863195a2859285937582a380a360525071a051905132a071305320312032a890a85097829621b53195b285a28592859375a0837083906380a26052a05190517051502132602130532032a8829621b57195b285)) = box30323_3_gram5_run32 := by decide +kernel

private def box30323_3_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_3_gram5_run32.bind (run row30323Orientation.signs 22 0x9321329031909230913021309320312021b932a88296928690863195a2859285937582a380a360525071a051))).map Grid.toRows)
private def box30323_3_gram5_run64 : Option (Grid 12) := box30323_3_gram5_run64Rows.map Grid.ofRows
private theorem box30323_3_gram5_run64_eq : (box30323_3_gram5_run32.bind (run row30323Orientation.signs 22 0x9321329031909230913021309320312021b932a88296928690863195a2859285937582a380a360525071a051)) = box30323_3_gram5_run64 := by decide +kernel

private theorem box30323_3_gram5_run : box30323_3_gram4_left.bind (run row30323Orientation.signs 86 0x9321329031909230913021309320312021b932a88296928690863195a2859285937582a380a360525071a051905132a071305320312032a890a85097829621b53195b285a28592859375a0837083906380a26052a05190517051502132602130532032a8829621b57195b285a2859285a17591b4a0636052a0515021213032a8829621b5b19571953195b285928565a863a853a893b78296928591b46594a8b987b985b954b9b4986498b398) = box30323_3_gram5_run64 :=
  run_from_eq row30323Orientation.signs 32 54 0x9321329031909230913021309320312021b932a88296928690863195a2859285937582a380a360525071a051905132a071305320312032a890a85097829621b53195b285a28592859375a0837083906380a26052a05190517051502132602130532032a8829621b57195b285a2859285a17591b4a0636052a0515021213032a8829621b5b19571953195b285928565a863a853a893b78296928591b46594a8b987b985b954b9b4986498b398 box30323_3_gram5_run0_eq (run_from_eq row30323Orientation.signs 32 22 0x9321329031909230913021309320312021b932a88296928690863195a2859285937582a380a360525071a051905132a071305320312032a890a85097829621b53195b285a28592859375a0837083906380a26052a05190517051502132602130532032a8829621b57195b285 box30323_3_gram5_run32_eq (box30323_3_gram5_run64_eq))

def box30323_3_gram5 : Tree 12 := .close 86 0x9321329031909230913021309320312021b932a88296928690863195a2859285937582a380a360525071a051905132a071305320312032a890a85097829621b53195b285a28592859375a0837083906380a26052a05190517051502132602130532032a8829621b57195b285a2859285a17591b4a0636052a0515021213032a8829621b5b19571953195b285928565a863a853a893b78296928591b46594a8b987b985b954b9b4986498b398
private theorem box30323_3_gram5_checked : box30323_3_gram5.checkToFrom row30323Orientation.signs (fun _ => false) box30323_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box30323_3_gram5_run (by decide +kernel)

private def box30323_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_3_gram4_right.bind (run row30323Orientation.signs 28 0x908680a390636052a05190515021213032a8829621b53195b285937592a3a89385936593806385b953b993a863a832a8b398a3988296a893))).map Grid.toRows)
private def box30323_3_gram6_run0 : Option (Grid 12) := box30323_3_gram6_run0Rows.map Grid.ofRows
private theorem box30323_3_gram6_run0_eq : (box30323_3_gram4_right.bind (run row30323Orientation.signs 28 0x908680a390636052a05190515021213032a8829621b53195b285937592a3a89385936593806385b953b993a863a832a8b398a3988296a893)) = box30323_3_gram6_run0 := by decide +kernel

private theorem box30323_3_gram6_run : box30323_3_gram4_right.bind (run row30323Orientation.signs 28 0x908680a390636052a05190515021213032a8829621b53195b285937592a3a89385936593806385b953b993a863a832a8b398a3988296a893) = box30323_3_gram6_run0 :=
  box30323_3_gram6_run0_eq

def box30323_3_gram6 : Tree 12 := .close 28 0x908680a390636052a05190515021213032a8829621b53195b285937592a3a89385936593806385b953b993a863a832a8b398a3988296a893
private theorem box30323_3_gram6_checked : box30323_3_gram6.checkToFrom row30323Orientation.signs (fun _ => false) box30323_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box30323_3_gram6_run (by decide +kernel)

def box30323_3_gram4 : Tree 12 := .split 4 0x93b753b793a8b398 8 9 (110041020097092) box30323_3_gram5 box30323_3_gram6
private theorem box30323_3_gram4_checked : box30323_3_gram4.checkToFrom row30323Orientation.signs (fun _ => false) box30323_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30323_3_gram4_run box30323_3_gram4_left_eq box30323_3_gram4_right_eq box30323_3_gram5_checked box30323_3_gram6_checked

def box30323_3_gram0 : Tree 12 := .split 17 0x326092a5b195a19591756032326095ba95b7a4b753a782a671b572a591b498a387a3 8 9 (81495919686145) box30323_3_gram1 box30323_3_gram4
private theorem box30323_3_gram0_checked : box30323_3_gram0.checkToFrom row30323Orientation.signs (fun _ => false) box30323_3_start = true :=
  Tree.checkToFrom_split_eq box30323_3_gram0_run box30323_3_gram0_left_eq box30323_3_gram0_right_eq box30323_3_gram1_checked box30323_3_gram4_checked

def box30323_3 : CoherenceTree 12 := .box box30323_3_gram0

theorem box30323_3_checked : box30323_3.withAngles row30323Pattern row30323Orientation.signs row30323Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30323Pattern) (s := row30323Orientation.signs) (cuts := row30323Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box30323_3_gram0)
    box30323_3_start_eq box30323_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
