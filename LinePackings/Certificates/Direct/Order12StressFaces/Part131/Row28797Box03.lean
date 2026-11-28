module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28797Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28797Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28797 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28797_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28797Pattern row28797Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box28797_3_start : Option (Grid 12) := box28797_3_startRows.map Grid.ofRows
private theorem box28797_3_start_eq : (some (angleStart row28797Pattern row28797Cuts (207482242207841, 208221114021707))) = box28797_3_start := by decide +kernel

private def box28797_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_3_start.bind (run row28797Orientation.signs 32 0x2190321061749273764292815281328142312190321092733281548192812190923052103210a684849392739073b8539143504354814281328121909470927073409240714071302130))).map Grid.toRows)
private def box28797_3_gram0_run0 : Option (Grid 12) := box28797_3_gram0_run0Rows.map Grid.ofRows
private theorem box28797_3_gram0_run0_eq : (box28797_3_start.bind (run row28797Orientation.signs 32 0x2190321061749273764292815281328142312190321092733281548192812190923052103210a684849392739073b8539143504354814281328121909470927073409240714071302130)) = box28797_3_gram0_run0 := by decide +kernel

private def box28797_3_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_3_gram0_run0.bind (run row28797Orientation.signs 5 0x21903210617492737642))).map Grid.toRows)
private def box28797_3_gram0_run32 : Option (Grid 12) := box28797_3_gram0_run32Rows.map Grid.ofRows
private theorem box28797_3_gram0_run32_eq : (box28797_3_gram0_run0.bind (run row28797Orientation.signs 5 0x21903210617492737642)) = box28797_3_gram0_run32 := by decide +kernel

private theorem box28797_3_gram0_run : box28797_3_start.bind (run row28797Orientation.signs 37 0x2190321061749273764292815281328142312190321092733281548192812190923052103210a684849392739073b8539143504354814281328121909470927073409240714071302130) = box28797_3_gram0_run32 :=
  run_from_eq row28797Orientation.signs 32 5 0x2190321061749273764292815281328142312190321092733281548192812190923052103210a684849392739073b8539143504354814281328121909470927073409240714071302130 box28797_3_gram0_run0_eq (box28797_3_gram0_run32_eq)

private def box28797_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_3_gram0_run32 0 0 2 4 (-92697763139865) false).map Grid.toRows)
private def box28797_3_gram0_left : Option (Grid 12) := box28797_3_gram0_leftRows.map Grid.ofRows
private theorem box28797_3_gram0_left_eq : splitChild? row28797Orientation.signs box28797_3_gram0_run32 0 0 2 4 (-92697763139865) false = box28797_3_gram0_left := by decide +kernel

private def box28797_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_3_gram0_run32 0 0 2 4 (-92697763139865) true).map Grid.toRows)
private def box28797_3_gram0_right : Option (Grid 12) := box28797_3_gram0_rightRows.map Grid.ofRows
private theorem box28797_3_gram0_right_eq : splitChild? row28797Orientation.signs box28797_3_gram0_run32 0 0 2 4 (-92697763139865) true = box28797_3_gram0_right := by decide +kernel

private def box28797_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_3_gram0_left.bind (run row28797Orientation.signs 6 0xba91a186a672a28461747642))).map Grid.toRows)
private def box28797_3_gram1_run0 : Option (Grid 12) := box28797_3_gram1_run0Rows.map Grid.ofRows
private theorem box28797_3_gram1_run0_eq : (box28797_3_gram0_left.bind (run row28797Orientation.signs 6 0xba91a186a672a28461747642)) = box28797_3_gram1_run0 := by decide +kernel

private theorem box28797_3_gram1_run : box28797_3_gram0_left.bind (run row28797Orientation.signs 6 0xba91a186a672a28461747642) = box28797_3_gram1_run0 :=
  box28797_3_gram1_run0_eq

private def box28797_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_3_gram1_run0 0 0 2 4 (-115352349460152) false).map Grid.toRows)
private def box28797_3_gram1_left : Option (Grid 12) := box28797_3_gram1_leftRows.map Grid.ofRows
private theorem box28797_3_gram1_left_eq : splitChild? row28797Orientation.signs box28797_3_gram1_run0 0 0 2 4 (-115352349460152) false = box28797_3_gram1_left := by decide +kernel

private def box28797_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_3_gram1_run0 0 0 2 4 (-115352349460152) true).map Grid.toRows)
private def box28797_3_gram1_right : Option (Grid 12) := box28797_3_gram1_rightRows.map Grid.ofRows
private theorem box28797_3_gram1_right_eq : splitChild? row28797Orientation.signs box28797_3_gram1_run0 0 0 2 4 (-115352349460152) true = box28797_3_gram1_right := by decide +kernel

private def box28797_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_3_gram1_left.bind (run row28797Orientation.signs 32 0x9651952165b995b696b5954391439681658192819861926186215321947065b995b696b565845284218461749073954391437082867276429681658154814281874186218421532194709840734071405284218461748764708286728742764281428042874184213240))).map Grid.toRows)
private def box28797_3_gram2_run0 : Option (Grid 12) := box28797_3_gram2_run0Rows.map Grid.ofRows
private theorem box28797_3_gram2_run0_eq : (box28797_3_gram1_left.bind (run row28797Orientation.signs 32 0x9651952165b995b696b5954391439681658192819861926186215321947065b995b696b565845284218461749073954391437082867276429681658154814281874186218421532194709840734071405284218461748764708286728742764281428042874184213240)) = box28797_3_gram2_run0 := by decide +kernel

private def box28797_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_3_gram2_run0.bind (run row28797Orientation.signs 21 0x9651952165b995b696b5954391439681658192819861926186215321947065b995b696b5658452842184))).map Grid.toRows)
private def box28797_3_gram2_run32 : Option (Grid 12) := box28797_3_gram2_run32Rows.map Grid.ofRows
private theorem box28797_3_gram2_run32_eq : (box28797_3_gram2_run0.bind (run row28797Orientation.signs 21 0x9651952165b995b696b5954391439681658192819861926186215321947065b995b696b5658452842184)) = box28797_3_gram2_run32 := by decide +kernel

private theorem box28797_3_gram2_run : box28797_3_gram1_left.bind (run row28797Orientation.signs 53 0x9651952165b995b696b5954391439681658192819861926186215321947065b995b696b565845284218461749073954391437082867276429681658154814281874186218421532194709840734071405284218461748764708286728742764281428042874184213240) = box28797_3_gram2_run32 :=
  run_from_eq row28797Orientation.signs 32 21 0x9651952165b995b696b5954391439681658192819861926186215321947065b995b696b565845284218461749073954391437082867276429681658154814281874186218421532194709840734071405284218461748764708286728742764281428042874184213240 box28797_3_gram2_run0_eq (box28797_3_gram2_run32_eq)

def box28797_3_gram2 : Tree 12 := .close 53 0x9651952165b995b696b5954391439681658192819861926186215321947065b995b696b565845284218461749073954391437082867276429681658154814281874186218421532194709840734071405284218461748764708286728742764281428042874184213240
private theorem box28797_3_gram2_checked : box28797_3_gram2.checkToFrom row28797Orientation.signs (fun _ => false) box28797_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box28797_3_gram2_run (by decide +kernel)

private def box28797_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_3_gram1_right.bind (run row28797Orientation.signs 32 0x2195529395b292b1b291b261526165b995b696b5b1856174954391437192658154819281b8619821962186219521947065b9b8a996b5b185658452846174849392739543914370626042ba9165819281b861982196218621947073407140b8a9a186b1656174607492737192a6727642704265819281528198218621924032402140))).map Grid.toRows)
private def box28797_3_gram3_run0 : Option (Grid 12) := box28797_3_gram3_run0Rows.map Grid.ofRows
private theorem box28797_3_gram3_run0_eq : (box28797_3_gram1_right.bind (run row28797Orientation.signs 32 0x2195529395b292b1b291b261526165b995b696b5b1856174954391437192658154819281b8619821962186219521947065b9b8a996b5b185658452846174849392739543914370626042ba9165819281b861982196218621947073407140b8a9a186b1656174607492737192a6727642704265819281528198218621924032402140)) = box28797_3_gram3_run0 := by decide +kernel

private def box28797_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_3_gram3_run0.bind (run row28797Orientation.signs 32 0x2195529395b292b1b291b261526165b995b696b5b1856174954391437192658154819281b8619821962186219521947065b9b8a996b5b18565845284617484939273))).map Grid.toRows)
private def box28797_3_gram3_run32 : Option (Grid 12) := box28797_3_gram3_run32Rows.map Grid.ofRows
private theorem box28797_3_gram3_run32_eq : (box28797_3_gram3_run0.bind (run row28797Orientation.signs 32 0x2195529395b292b1b291b261526165b995b696b5b1856174954391437192658154819281b8619821962186219521947065b9b8a996b5b18565845284617484939273)) = box28797_3_gram3_run32 := by decide +kernel

private def box28797_3_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_3_gram3_run32.bind (run row28797Orientation.signs 1 0x2195))).map Grid.toRows)
private def box28797_3_gram3_run64 : Option (Grid 12) := box28797_3_gram3_run64Rows.map Grid.ofRows
private theorem box28797_3_gram3_run64_eq : (box28797_3_gram3_run32.bind (run row28797Orientation.signs 1 0x2195)) = box28797_3_gram3_run64 := by decide +kernel

private theorem box28797_3_gram3_run : box28797_3_gram1_right.bind (run row28797Orientation.signs 65 0x2195529395b292b1b291b261526165b995b696b5b1856174954391437192658154819281b8619821962186219521947065b9b8a996b5b185658452846174849392739543914370626042ba9165819281b861982196218621947073407140b8a9a186b1656174607492737192a6727642704265819281528198218621924032402140) = box28797_3_gram3_run64 :=
  run_from_eq row28797Orientation.signs 32 33 0x2195529395b292b1b291b261526165b995b696b5b1856174954391437192658154819281b8619821962186219521947065b9b8a996b5b185658452846174849392739543914370626042ba9165819281b861982196218621947073407140b8a9a186b1656174607492737192a6727642704265819281528198218621924032402140 box28797_3_gram3_run0_eq (run_from_eq row28797Orientation.signs 32 1 0x2195529395b292b1b291b261526165b995b696b5b1856174954391437192658154819281b8619821962186219521947065b9b8a996b5b18565845284617484939273 box28797_3_gram3_run32_eq (box28797_3_gram3_run64_eq))

def box28797_3_gram3 : Tree 12 := .close 65 0x2195529395b292b1b291b261526165b995b696b5b1856174954391437192658154819281b8619821962186219521947065b9b8a996b5b185658452846174849392739543914370626042ba9165819281b861982196218621947073407140b8a9a186b1656174607492737192a6727642704265819281528198218621924032402140
private theorem box28797_3_gram3_checked : box28797_3_gram3.checkToFrom row28797Orientation.signs (fun _ => false) box28797_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box28797_3_gram3_run (by decide +kernel)

def box28797_3_gram1 : Tree 12 := .split 6 0xba91a186a672a28461747642 2 4 (-115352349460152) box28797_3_gram2 box28797_3_gram3
private theorem box28797_3_gram1_checked : box28797_3_gram1.checkToFrom row28797Orientation.signs (fun _ => false) box28797_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box28797_3_gram1_run box28797_3_gram1_left_eq box28797_3_gram1_right_eq box28797_3_gram2_checked box28797_3_gram3_checked

private def box28797_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_3_gram0_right.bind (run row28797Orientation.signs 32 0x918696b56584618484939543914381328621542153212190947092405240324094308120321065b952845084617484939083954391439043719270829672947287427642804287919281423198219621952121909240))).map Grid.toRows)
private def box28797_3_gram4_run0 : Option (Grid 12) := box28797_3_gram4_run0Rows.map Grid.ofRows
private theorem box28797_3_gram4_run0_eq : (box28797_3_gram0_right.bind (run row28797Orientation.signs 32 0x918696b56584618484939543914381328621542153212190947092405240324094308120321065b952845084617484939083954391439043719270829672947287427642804287919281423198219621952121909240)) = box28797_3_gram4_run0 := by decide +kernel

private def box28797_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_3_gram4_run0.bind (run row28797Orientation.signs 11 0x918696b5658461848493954391438132862154215321))).map Grid.toRows)
private def box28797_3_gram4_run32 : Option (Grid 12) := box28797_3_gram4_run32Rows.map Grid.ofRows
private theorem box28797_3_gram4_run32_eq : (box28797_3_gram4_run0.bind (run row28797Orientation.signs 11 0x918696b5658461848493954391438132862154215321)) = box28797_3_gram4_run32 := by decide +kernel

private theorem box28797_3_gram4_run : box28797_3_gram0_right.bind (run row28797Orientation.signs 43 0x918696b56584618484939543914381328621542153212190947092405240324094308120321065b952845084617484939083954391439043719270829672947287427642804287919281423198219621952121909240) = box28797_3_gram4_run32 :=
  run_from_eq row28797Orientation.signs 32 11 0x918696b56584618484939543914381328621542153212190947092405240324094308120321065b952845084617484939083954391439043719270829672947287427642804287919281423198219621952121909240 box28797_3_gram4_run0_eq (box28797_3_gram4_run32_eq)

def box28797_3_gram4 : Tree 12 := .close 43 0x918696b56584618484939543914381328621542153212190947092405240324094308120321065b952845084617484939083954391439043719270829672947287427642804287919281423198219621952121909240
private theorem box28797_3_gram4_checked : box28797_3_gram4.checkToFrom row28797Orientation.signs (fun _ => false) box28797_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box28797_3_gram4_run (by decide +kernel)

def box28797_3_gram0 : Tree 12 := .split 37 0x2190321061749273764292815281328142312190321092733281548192812190923052103210a684849392739073b8539143504354814281328121909470927073409240714071302130 2 4 (-92697763139865) box28797_3_gram1 box28797_3_gram4
private theorem box28797_3_gram0_checked : box28797_3_gram0.checkToFrom row28797Orientation.signs (fun _ => false) box28797_3_start = true :=
  Tree.checkToFrom_split_eq box28797_3_gram0_run box28797_3_gram0_left_eq box28797_3_gram0_right_eq box28797_3_gram1_checked box28797_3_gram4_checked

def box28797_3 : CoherenceTree 12 := .box box28797_3_gram0

theorem box28797_3_checked : box28797_3.withAngles row28797Pattern row28797Orientation.signs row28797Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28797Pattern) (s := row28797Orientation.signs) (cuts := row28797Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box28797_3_gram0)
    box28797_3_start_eq box28797_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
