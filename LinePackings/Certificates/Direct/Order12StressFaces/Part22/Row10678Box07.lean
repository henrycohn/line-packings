module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10678 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10678_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10678Pattern row10678Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box10678_7_start : Option (Grid 12) := box10678_7_startRows.map Grid.ofRows
private theorem box10678_7_start_eq : (some (angleStart row10678Pattern row10678Cuts (206743370393976, 207112806300908))) = box10678_7_start := by decide +kernel

private def box10678_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_7_start.bind (run row10678Orientation.signs 10 0x4031213032102130321074ba9083439121303210))).map Grid.toRows)
private def box10678_7_gram0_run0 : Option (Grid 12) := box10678_7_gram0_run0Rows.map Grid.ofRows
private theorem box10678_7_gram0_run0_eq : (box10678_7_start.bind (run row10678Orientation.signs 10 0x4031213032102130321074ba9083439121303210)) = box10678_7_gram0_run0 := by decide +kernel

private theorem box10678_7_gram0_run : box10678_7_start.bind (run row10678Orientation.signs 10 0x4031213032102130321074ba9083439121303210) = box10678_7_gram0_run0 :=
  box10678_7_gram0_run0_eq

private def box10678_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_7_gram0_run0 0 0 4 7 (-99142224510929) false).map Grid.toRows)
private def box10678_7_gram0_left : Option (Grid 12) := box10678_7_gram0_leftRows.map Grid.ofRows
private theorem box10678_7_gram0_left_eq : splitChild? row10678Orientation.signs box10678_7_gram0_run0 0 0 4 7 (-99142224510929) false = box10678_7_gram0_left := by decide +kernel

private def box10678_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_7_gram0_run0 0 0 4 7 (-99142224510929) true).map Grid.toRows)
private def box10678_7_gram0_right : Option (Grid 12) := box10678_7_gram0_rightRows.map Grid.ofRows
private theorem box10678_7_gram0_right_eq : splitChild? row10678Orientation.signs box10678_7_gram0_run0 0 0 4 7 (-99142224510929) true = box10678_7_gram0_right := by decide +kernel

private def box10678_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_7_gram0_left.bind (run row10678Orientation.signs 32 0xb064b05450626052b0415041403164b943b7b4a75487b985b87575b465b451b460b4b9a4b1a4b8749574b174a174b0748754a193b073403174ba43b7b4a7b875b37575b497845384a974708374ba43b7b4a78794978474bab4a7))).map Grid.toRows)
private def box10678_7_gram1_run0 : Option (Grid 12) := box10678_7_gram1_run0Rows.map Grid.ofRows
private theorem box10678_7_gram1_run0_eq : (box10678_7_gram0_left.bind (run row10678Orientation.signs 32 0xb064b05450626052b0415041403164b943b7b4a75487b985b87575b465b451b460b4b9a4b1a4b8749574b174a174b0748754a193b073403174ba43b7b4a7b875b37575b497845384a974708374ba43b7b4a78794978474bab4a7)) = box10678_7_gram1_run0 := by decide +kernel

private def box10678_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_7_gram1_run0.bind (run row10678Orientation.signs 13 0xb064b05450626052b0415041403164b943b7b4a75487b985b875))).map Grid.toRows)
private def box10678_7_gram1_run32 : Option (Grid 12) := box10678_7_gram1_run32Rows.map Grid.ofRows
private theorem box10678_7_gram1_run32_eq : (box10678_7_gram1_run0.bind (run row10678Orientation.signs 13 0xb064b05450626052b0415041403164b943b7b4a75487b985b875)) = box10678_7_gram1_run32 := by decide +kernel

private theorem box10678_7_gram1_run : box10678_7_gram0_left.bind (run row10678Orientation.signs 45 0xb064b05450626052b0415041403164b943b7b4a75487b985b87575b465b451b460b4b9a4b1a4b8749574b174a174b0748754a193b073403174ba43b7b4a7b875b37575b497845384a974708374ba43b7b4a78794978474bab4a7) = box10678_7_gram1_run32 :=
  run_from_eq row10678Orientation.signs 32 13 0xb064b05450626052b0415041403164b943b7b4a75487b985b87575b465b451b460b4b9a4b1a4b8749574b174a174b0748754a193b073403174ba43b7b4a7b875b37575b497845384a974708374ba43b7b4a78794978474bab4a7 box10678_7_gram1_run0_eq (box10678_7_gram1_run32_eq)

def box10678_7_gram1 : Tree 12 := .close 45 0xb064b05450626052b0415041403164b943b7b4a75487b985b87575b465b451b460b4b9a4b1a4b8749574b174a174b0748754a193b073403174ba43b7b4a7b875b37575b497845384a974708374ba43b7b4a78794978474bab4a7
private theorem box10678_7_gram1_checked : box10678_7_gram1.checkToFrom row10678Orientation.signs (fun _ => false) box10678_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box10678_7_gram1_run (by decide +kernel)

private def box10678_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_7_gram0_right.bind (run row10678Orientation.signs 9 0x431040314310403143104031431040314310))).map Grid.toRows)
private def box10678_7_gram2_run0 : Option (Grid 12) := box10678_7_gram2_run0Rows.map Grid.ofRows
private theorem box10678_7_gram2_run0_eq : (box10678_7_gram0_right.bind (run row10678Orientation.signs 9 0x431040314310403143104031431040314310)) = box10678_7_gram2_run0 := by decide +kernel

private theorem box10678_7_gram2_run : box10678_7_gram0_right.bind (run row10678Orientation.signs 9 0x431040314310403143104031431040314310) = box10678_7_gram2_run0 :=
  box10678_7_gram2_run0_eq

private def box10678_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_7_gram2_run0 0 0 3 4 (93456412107459) false).map Grid.toRows)
private def box10678_7_gram2_left : Option (Grid 12) := box10678_7_gram2_leftRows.map Grid.ofRows
private theorem box10678_7_gram2_left_eq : splitChild? row10678Orientation.signs box10678_7_gram2_run0 0 0 3 4 (93456412107459) false = box10678_7_gram2_left := by decide +kernel

private def box10678_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_7_gram2_run0 0 0 3 4 (93456412107459) true).map Grid.toRows)
private def box10678_7_gram2_right : Option (Grid 12) := box10678_7_gram2_rightRows.map Grid.ofRows
private theorem box10678_7_gram2_right_eq : splitChild? row10678Orientation.signs box10678_7_gram2_run0 0 0 3 4 (93456412107459) true = box10678_7_gram2_right := by decide +kernel

private def box10678_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_7_gram2_left.bind (run row10678Orientation.signs 15 0x75ba70935183a54390844031b1a4938453845043439153849184a1838143))).map Grid.toRows)
private def box10678_7_gram3_run0 : Option (Grid 12) := box10678_7_gram3_run0Rows.map Grid.ofRows
private theorem box10678_7_gram3_run0_eq : (box10678_7_gram2_left.bind (run row10678Orientation.signs 15 0x75ba70935183a54390844031b1a4938453845043439153849184a1838143)) = box10678_7_gram3_run0 := by decide +kernel

private theorem box10678_7_gram3_run : box10678_7_gram2_left.bind (run row10678Orientation.signs 15 0x75ba70935183a54390844031b1a4938453845043439153849184a1838143) = box10678_7_gram3_run0 :=
  box10678_7_gram3_run0_eq

private def box10678_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_7_gram3_run0 0 0 4 7 (-60686629454511) false).map Grid.toRows)
private def box10678_7_gram3_left : Option (Grid 12) := box10678_7_gram3_leftRows.map Grid.ofRows
private theorem box10678_7_gram3_left_eq : splitChild? row10678Orientation.signs box10678_7_gram3_run0 0 0 4 7 (-60686629454511) false = box10678_7_gram3_left := by decide +kernel

private def box10678_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_7_gram3_run0 0 0 4 7 (-60686629454511) true).map Grid.toRows)
private def box10678_7_gram3_right : Option (Grid 12) := box10678_7_gram3_rightRows.map Grid.ofRows
private theorem box10678_7_gram3_right_eq : splitChild? row10678Orientation.signs box10678_7_gram3_run0 0 0 4 7 (-60686629454511) true = box10678_7_gram3_right := by decide +kernel

private def box10678_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_7_gram3_left.bind (run row10678Orientation.signs 32 0xb0969076b98570b460b497a49084b074b054a9439543506297514031b84043b753b460b4b354b0545183534153745174b0747054b073b37575b465b451b4b154b4a7))).map Grid.toRows)
private def box10678_7_gram4_run0 : Option (Grid 12) := box10678_7_gram4_run0Rows.map Grid.ofRows
private theorem box10678_7_gram4_run0_eq : (box10678_7_gram3_left.bind (run row10678Orientation.signs 32 0xb0969076b98570b460b497a49084b074b054a9439543506297514031b84043b753b460b4b354b0545183534153745174b0747054b073b37575b465b451b4b154b4a7)) = box10678_7_gram4_run0 := by decide +kernel

private def box10678_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_7_gram4_run0.bind (run row10678Orientation.signs 1 0xb096))).map Grid.toRows)
private def box10678_7_gram4_run32 : Option (Grid 12) := box10678_7_gram4_run32Rows.map Grid.ofRows
private theorem box10678_7_gram4_run32_eq : (box10678_7_gram4_run0.bind (run row10678Orientation.signs 1 0xb096)) = box10678_7_gram4_run32 := by decide +kernel

private theorem box10678_7_gram4_run : box10678_7_gram3_left.bind (run row10678Orientation.signs 33 0xb0969076b98570b460b497a49084b074b054a9439543506297514031b84043b753b460b4b354b0545183534153745174b0747054b073b37575b465b451b4b154b4a7) = box10678_7_gram4_run32 :=
  run_from_eq row10678Orientation.signs 32 1 0xb0969076b98570b460b497a49084b074b054a9439543506297514031b84043b753b460b4b354b0545183534153745174b0747054b073b37575b465b451b4b154b4a7 box10678_7_gram4_run0_eq (box10678_7_gram4_run32_eq)

def box10678_7_gram4 : Tree 12 := .close 33 0xb0969076b98570b460b497a49084b074b054a9439543506297514031b84043b753b460b4b354b0545183534153745174b0747054b073b37575b465b451b4b154b4a7
private theorem box10678_7_gram4_checked : box10678_7_gram4.checkToFrom row10678Orientation.signs (fun _ => false) box10678_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box10678_7_gram4_run (by decide +kernel)

private def box10678_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_7_gram3_right.bind (run row10678Orientation.signs 3 0x907397437043))).map Grid.toRows)
private def box10678_7_gram5_run0 : Option (Grid 12) := box10678_7_gram5_run0Rows.map Grid.ofRows
private theorem box10678_7_gram5_run0_eq : (box10678_7_gram3_right.bind (run row10678Orientation.signs 3 0x907397437043)) = box10678_7_gram5_run0 := by decide +kernel

private theorem box10678_7_gram5_run : box10678_7_gram3_right.bind (run row10678Orientation.signs 3 0x907397437043) = box10678_7_gram5_run0 :=
  box10678_7_gram5_run0_eq

def box10678_7_gram5 : Tree 12 := .close 3 0x907397437043
private theorem box10678_7_gram5_checked : box10678_7_gram5.checkToFrom row10678Orientation.signs (fun _ => false) box10678_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box10678_7_gram5_run (by decide +kernel)

def box10678_7_gram3 : Tree 12 := .split 15 0x75ba70935183a54390844031b1a4938453845043439153849184a1838143 4 7 (-60686629454511) box10678_7_gram4 box10678_7_gram5
private theorem box10678_7_gram3_checked : box10678_7_gram3.checkToFrom row10678Orientation.signs (fun _ => false) box10678_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box10678_7_gram3_run box10678_7_gram3_left_eq box10678_7_gram3_right_eq box10678_7_gram4_checked box10678_7_gram5_checked

private def box10678_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_7_gram2_right.bind (run row10678Orientation.signs 32 0x31909062923160b4b0a493849184b0747054814340317430431075baa5b7b4a75084709380434031a5407430431075ba908450847093a04380434031a5404310938490845084a0438043a04140314310a1838143403143104031))).map Grid.toRows)
private def box10678_7_gram6_run0 : Option (Grid 12) := box10678_7_gram6_run0Rows.map Grid.ofRows
private theorem box10678_7_gram6_run0_eq : (box10678_7_gram2_right.bind (run row10678Orientation.signs 32 0x31909062923160b4b0a493849184b0747054814340317430431075baa5b7b4a75084709380434031a5407430431075ba908450847093a04380434031a5404310938490845084a0438043a04140314310a1838143403143104031)) = box10678_7_gram6_run0 := by decide +kernel

private def box10678_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_7_gram6_run0.bind (run row10678Orientation.signs 13 0x31909062923160b4b0a493849184b07470548143403174304310))).map Grid.toRows)
private def box10678_7_gram6_run32 : Option (Grid 12) := box10678_7_gram6_run32Rows.map Grid.ofRows
private theorem box10678_7_gram6_run32_eq : (box10678_7_gram6_run0.bind (run row10678Orientation.signs 13 0x31909062923160b4b0a493849184b07470548143403174304310)) = box10678_7_gram6_run32 := by decide +kernel

private theorem box10678_7_gram6_run : box10678_7_gram2_right.bind (run row10678Orientation.signs 45 0x31909062923160b4b0a493849184b0747054814340317430431075baa5b7b4a75084709380434031a5407430431075ba908450847093a04380434031a5404310938490845084a0438043a04140314310a1838143403143104031) = box10678_7_gram6_run32 :=
  run_from_eq row10678Orientation.signs 32 13 0x31909062923160b4b0a493849184b0747054814340317430431075baa5b7b4a75084709380434031a5407430431075ba908450847093a04380434031a5404310938490845084a0438043a04140314310a1838143403143104031 box10678_7_gram6_run0_eq (box10678_7_gram6_run32_eq)

def box10678_7_gram6 : Tree 12 := .close 45 0x31909062923160b4b0a493849184b0747054814340317430431075baa5b7b4a75084709380434031a5407430431075ba908450847093a04380434031a5404310938490845084a0438043a04140314310a1838143403143104031
private theorem box10678_7_gram6_checked : box10678_7_gram6.checkToFrom row10678Orientation.signs (fun _ => false) box10678_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box10678_7_gram6_run (by decide +kernel)

def box10678_7_gram2 : Tree 12 := .split 9 0x431040314310403143104031431040314310 3 4 (93456412107459) box10678_7_gram3 box10678_7_gram6
private theorem box10678_7_gram2_checked : box10678_7_gram2.checkToFrom row10678Orientation.signs (fun _ => false) box10678_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box10678_7_gram2_run box10678_7_gram2_left_eq box10678_7_gram2_right_eq box10678_7_gram3_checked box10678_7_gram6_checked

def box10678_7_gram0 : Tree 12 := .split 10 0x4031213032102130321074ba9083439121303210 4 7 (-99142224510929) box10678_7_gram1 box10678_7_gram2
private theorem box10678_7_gram0_checked : box10678_7_gram0.checkToFrom row10678Orientation.signs (fun _ => false) box10678_7_start = true :=
  Tree.checkToFrom_split_eq box10678_7_gram0_run box10678_7_gram0_left_eq box10678_7_gram0_right_eq box10678_7_gram1_checked box10678_7_gram2_checked

def box10678_7 : CoherenceTree 12 := .box box10678_7_gram0

theorem box10678_7_checked : box10678_7.withAngles row10678Pattern row10678Orientation.signs row10678Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10678Pattern) (s := row10678Orientation.signs) (cuts := row10678Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box10678_7_gram0)
    box10678_7_start_eq box10678_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
