module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27645 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27645_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27645Pattern row27645Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27645_4_start : Option (Grid 12) := box27645_4_startRows.map Grid.ofRows
private theorem box27645_4_start_eq : (some (angleStart row27645Pattern row27645Cuts (207851678114774, 208221114021707))) = box27645_4_start := by decide +kernel

private def box27645_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_4_start.bind (run row27645Orientation.signs 5 0x32102160a29743616031))).map Grid.toRows)
private def box27645_4_gram0_run0 : Option (Grid 12) := box27645_4_gram0_run0Rows.map Grid.ofRows
private theorem box27645_4_gram0_run0_eq : (box27645_4_start.bind (run row27645Orientation.signs 5 0x32102160a29743616031)) = box27645_4_gram0_run0 := by decide +kernel

private theorem box27645_4_gram0_run : box27645_4_start.bind (run row27645Orientation.signs 5 0x32102160a29743616031) = box27645_4_gram0_run0 :=
  box27645_4_gram0_run0_eq

private def box27645_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_4_gram0_run0 0 0 3 4 (131280148111517) false).map Grid.toRows)
private def box27645_4_gram0_left : Option (Grid 12) := box27645_4_gram0_leftRows.map Grid.ofRows
private theorem box27645_4_gram0_left_eq : splitChild? row27645Orientation.signs box27645_4_gram0_run0 0 0 3 4 (131280148111517) false = box27645_4_gram0_left := by decide +kernel

private def box27645_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_4_gram0_run0 0 0 3 4 (131280148111517) true).map Grid.toRows)
private def box27645_4_gram0_right : Option (Grid 12) := box27645_4_gram0_rightRows.map Grid.ofRows
private theorem box27645_4_gram0_right_eq : splitChild? row27645Orientation.signs box27645_4_gram0_run0 0 0 3 4 (131280148111517) true = box27645_4_gram0_right := by decide +kernel

private def box27645_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_4_gram0_left.bind (run row27645Orientation.signs 32 0x643163212130321043966132436132616321213032103261213061203210609440813261849021303210326121303210326121306120321060948043408143613261849021304081326184902130612032106094804340814361326184902180823061203210609440818490218082303210408184903280218082308043))).map Grid.toRows)
private def box27645_4_gram1_run0 : Option (Grid 12) := box27645_4_gram1_run0Rows.map Grid.ofRows
private theorem box27645_4_gram1_run0_eq : (box27645_4_gram0_left.bind (run row27645Orientation.signs 32 0x643163212130321043966132436132616321213032103261213061203210609440813261849021303210326121303210326121306120321060948043408143613261849021304081326184902130612032106094804340814361326184902180823061203210609440818490218082303210408184903280218082308043)) = box27645_4_gram1_run0 := by decide +kernel

private def box27645_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_4_gram1_run0.bind (run row27645Orientation.signs 31 0x6431632121303210439661324361326163212130321032612130612032106094408132618490213032103261213032103261213061203210609480434081))).map Grid.toRows)
private def box27645_4_gram1_run32 : Option (Grid 12) := box27645_4_gram1_run32Rows.map Grid.ofRows
private theorem box27645_4_gram1_run32_eq : (box27645_4_gram1_run0.bind (run row27645Orientation.signs 31 0x6431632121303210439661324361326163212130321032612130612032106094408132618490213032103261213032103261213061203210609480434081)) = box27645_4_gram1_run32 := by decide +kernel

private theorem box27645_4_gram1_run : box27645_4_gram0_left.bind (run row27645Orientation.signs 63 0x643163212130321043966132436132616321213032103261213061203210609440813261849021303210326121303210326121306120321060948043408143613261849021304081326184902130612032106094804340814361326184902180823061203210609440818490218082303210408184903280218082308043) = box27645_4_gram1_run32 :=
  run_from_eq row27645Orientation.signs 32 31 0x643163212130321043966132436132616321213032103261213061203210609440813261849021303210326121303210326121306120321060948043408143613261849021304081326184902130612032106094804340814361326184902180823061203210609440818490218082303210408184903280218082308043 box27645_4_gram1_run0_eq (box27645_4_gram1_run32_eq)

def box27645_4_gram1 : Tree 12 := .close 63 0x643163212130321043966132436132616321213032103261213061203210609440813261849021303210326121303210326121306120321060948043408143613261849021304081326184902130612032106094804340814361326184902180823061203210609440818490218082303210408184903280218082308043
private theorem box27645_4_gram1_checked : box27645_4_gram1.checkToFrom row27645Orientation.signs (fun _ => false) box27645_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box27645_4_gram1_run (by decide +kernel)

private theorem box27645_4_gram2_run : box27645_4_gram0_right.bind (run row27645Orientation.signs 0 0x0) = box27645_4_gram0_right :=
  run_from_zero row27645Orientation.signs 0 box27645_4_gram0_right

private def box27645_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_4_gram0_right 0 0 3 4 (169750631066612) false).map Grid.toRows)
private def box27645_4_gram2_left : Option (Grid 12) := box27645_4_gram2_leftRows.map Grid.ofRows
private theorem box27645_4_gram2_left_eq : splitChild? row27645Orientation.signs box27645_4_gram0_right 0 0 3 4 (169750631066612) false = box27645_4_gram2_left := by decide +kernel

private def box27645_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_4_gram0_right 0 0 3 4 (169750631066612) true).map Grid.toRows)
private def box27645_4_gram2_right : Option (Grid 12) := box27645_4_gram2_rightRows.map Grid.ofRows
private theorem box27645_4_gram2_right_eq : splitChild? row27645Orientation.signs box27645_4_gram0_right 0 0 3 4 (169750631066612) true = box27645_4_gram2_right := by decide +kernel

private def box27645_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_4_gram2_left.bind (run row27645Orientation.signs 20 0x60323261602121303210613232612130321032612130321032612190914061206394609491434031))).map Grid.toRows)
private def box27645_4_gram3_run0 : Option (Grid 12) := box27645_4_gram3_run0Rows.map Grid.ofRows
private theorem box27645_4_gram3_run0_eq : (box27645_4_gram2_left.bind (run row27645Orientation.signs 20 0x60323261602121303210613232612130321032612130321032612190914061206394609491434031)) = box27645_4_gram3_run0 := by decide +kernel

private theorem box27645_4_gram3_run : box27645_4_gram2_left.bind (run row27645Orientation.signs 20 0x60323261602121303210613232612130321032612130321032612190914061206394609491434031) = box27645_4_gram3_run0 :=
  box27645_4_gram3_run0_eq

def box27645_4_gram3 : Tree 12 := .close 20 0x60323261602121303210613232612130321032612130321032612190914061206394609491434031
private theorem box27645_4_gram3_checked : box27645_4_gram3.checkToFrom row27645Orientation.signs (fun _ => false) box27645_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27645_4_gram3_run (by decide +kernel)

private def box27645_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_4_gram2_right.bind (run row27645Orientation.signs 32 0x4320321042bab2a943b8a28784b6b496b986a2b486b38693b263ba53a392a29142815361b261926182613261a841a341423163212130321043b8b3986398a287b4968496b986b1869186618486b365b38693ba638163a653a192536182613261a841a34121303210b39863988496b986618486b365b38163a192326121303210b398b98661848693816386913261219086b4639491848493864391434031))).map Grid.toRows)
private def box27645_4_gram4_run0 : Option (Grid 12) := box27645_4_gram4_run0Rows.map Grid.ofRows
private theorem box27645_4_gram4_run0_eq : (box27645_4_gram2_right.bind (run row27645Orientation.signs 32 0x4320321042bab2a943b8a28784b6b496b986a2b486b38693b263ba53a392a29142815361b261926182613261a841a341423163212130321043b8b3986398a287b4968496b986b1869186618486b365b38693ba638163a653a192536182613261a841a34121303210b39863988496b986618486b365b38163a192326121303210b398b98661848693816386913261219086b4639491848493864391434031)) = box27645_4_gram4_run0 := by decide +kernel

private def box27645_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_4_gram4_run0.bind (run row27645Orientation.signs 32 0x4320321042bab2a943b8a28784b6b496b986a2b486b38693b263ba53a392a29142815361b261926182613261a841a341423163212130321043b8b3986398a287b4968496b986b1869186618486b365b38693ba638163a653a19253618261))).map Grid.toRows)
private def box27645_4_gram4_run32 : Option (Grid 12) := box27645_4_gram4_run32Rows.map Grid.ofRows
private theorem box27645_4_gram4_run32_eq : (box27645_4_gram4_run0.bind (run row27645Orientation.signs 32 0x4320321042bab2a943b8a28784b6b496b986a2b486b38693b263ba53a392a29142815361b261926182613261a841a341423163212130321043b8b3986398a287b4968496b986b1869186618486b365b38693ba638163a653a19253618261)) = box27645_4_gram4_run32 := by decide +kernel

private def box27645_4_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_4_gram4_run32.bind (run row27645Orientation.signs 15 0x4320321042bab2a943b8a28784b6b496b986a2b486b38693b263ba53a392))).map Grid.toRows)
private def box27645_4_gram4_run64 : Option (Grid 12) := box27645_4_gram4_run64Rows.map Grid.ofRows
private theorem box27645_4_gram4_run64_eq : (box27645_4_gram4_run32.bind (run row27645Orientation.signs 15 0x4320321042bab2a943b8a28784b6b496b986a2b486b38693b263ba53a392)) = box27645_4_gram4_run64 := by decide +kernel

private theorem box27645_4_gram4_run : box27645_4_gram2_right.bind (run row27645Orientation.signs 79 0x4320321042bab2a943b8a28784b6b496b986a2b486b38693b263ba53a392a29142815361b261926182613261a841a341423163212130321043b8b3986398a287b4968496b986b1869186618486b365b38693ba638163a653a192536182613261a841a34121303210b39863988496b986618486b365b38163a192326121303210b398b98661848693816386913261219086b4639491848493864391434031) = box27645_4_gram4_run64 :=
  run_from_eq row27645Orientation.signs 32 47 0x4320321042bab2a943b8a28784b6b496b986a2b486b38693b263ba53a392a29142815361b261926182613261a841a341423163212130321043b8b3986398a287b4968496b986b1869186618486b365b38693ba638163a653a192536182613261a841a34121303210b39863988496b986618486b365b38163a192326121303210b398b98661848693816386913261219086b4639491848493864391434031 box27645_4_gram4_run0_eq (run_from_eq row27645Orientation.signs 32 15 0x4320321042bab2a943b8a28784b6b496b986a2b486b38693b263ba53a392a29142815361b261926182613261a841a341423163212130321043b8b3986398a287b4968496b986b1869186618486b365b38693ba638163a653a19253618261 box27645_4_gram4_run32_eq (box27645_4_gram4_run64_eq))

def box27645_4_gram4 : Tree 12 := .close 79 0x4320321042bab2a943b8a28784b6b496b986a2b486b38693b263ba53a392a29142815361b261926182613261a841a341423163212130321043b8b3986398a287b4968496b986b1869186618486b365b38693ba638163a653a192536182613261a841a34121303210b39863988496b986618486b365b38163a192326121303210b398b98661848693816386913261219086b4639491848493864391434031
private theorem box27645_4_gram4_checked : box27645_4_gram4.checkToFrom row27645Orientation.signs (fun _ => false) box27645_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box27645_4_gram4_run (by decide +kernel)

def box27645_4_gram2 : Tree 12 := .split 0 0x0 3 4 (169750631066612) box27645_4_gram3 box27645_4_gram4
private theorem box27645_4_gram2_checked : box27645_4_gram2.checkToFrom row27645Orientation.signs (fun _ => false) box27645_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27645_4_gram2_run box27645_4_gram2_left_eq box27645_4_gram2_right_eq box27645_4_gram3_checked box27645_4_gram4_checked

def box27645_4_gram0 : Tree 12 := .split 5 0x32102160a29743616031 3 4 (131280148111517) box27645_4_gram1 box27645_4_gram2
private theorem box27645_4_gram0_checked : box27645_4_gram0.checkToFrom row27645Orientation.signs (fun _ => false) box27645_4_start = true :=
  Tree.checkToFrom_split_eq box27645_4_gram0_run box27645_4_gram0_left_eq box27645_4_gram0_right_eq box27645_4_gram1_checked box27645_4_gram2_checked

def box27645_4 : CoherenceTree 12 := .box box27645_4_gram0

theorem box27645_4_checked : box27645_4.withAngles row27645Pattern row27645Orientation.signs row27645Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27645Pattern) (s := row27645Orientation.signs) (cuts := row27645Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27645_4_gram0)
    box27645_4_start_eq box27645_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
