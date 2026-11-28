module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28709Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28709Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28709 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28709_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28709Pattern row28709Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box28709_3_start : Option (Grid 12) := box28709_3_startRows.map Grid.ofRows
private theorem box28709_3_start_eq : (some (angleStart row28709Pattern row28709Cuts (207482242207841, 208221114021707))) = box28709_3_start := by decide +kernel

private def box28709_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_3_start.bind (run row28709Orientation.signs 22 0x719443a997b8b7848493409194a043a9409194a0b0a8b398b6538491b091409194a0b9a8b3a8b1986497b9a3))).map Grid.toRows)
private def box28709_3_gram0_run0 : Option (Grid 12) := box28709_3_gram0_run0Rows.map Grid.ofRows
private theorem box28709_3_gram0_run0_eq : (box28709_3_start.bind (run row28709Orientation.signs 22 0x719443a997b8b7848493409194a043a9409194a0b0a8b398b6538491b091409194a0b9a8b3a8b1986497b9a3)) = box28709_3_gram0_run0 := by decide +kernel

private theorem box28709_3_gram0_run : box28709_3_start.bind (run row28709Orientation.signs 22 0x719443a997b8b7848493409194a043a9409194a0b0a8b398b6538491b091409194a0b9a8b3a8b1986497b9a3) = box28709_3_gram0_run0 :=
  box28709_3_gram0_run0_eq

private def box28709_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_3_gram0_run0 0 0 1 10 (168941064544506) false).map Grid.toRows)
private def box28709_3_gram0_left : Option (Grid 12) := box28709_3_gram0_leftRows.map Grid.ofRows
private theorem box28709_3_gram0_left_eq : splitChild? row28709Orientation.signs box28709_3_gram0_run0 0 0 1 10 (168941064544506) false = box28709_3_gram0_left := by decide +kernel

private def box28709_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_3_gram0_run0 0 0 1 10 (168941064544506) true).map Grid.toRows)
private def box28709_3_gram0_right : Option (Grid 12) := box28709_3_gram0_rightRows.map Grid.ofRows
private theorem box28709_3_gram0_right_eq : splitChild? row28709Orientation.signs box28709_3_gram0_run0 0 0 1 10 (168941064544506) true = box28709_3_gram0_right := by decide +kernel

private def box28709_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_3_gram0_left.bind (run row28709Orientation.signs 32 0x9640643043a96094906464b390436072706243917091409194a043a960a964977694719464b391a39083b653a1439043439140915341a031803194a0762043a960a9b398649754b391a381a39083a14390436072439170914091a031803194a0762043a960a9b9a87194a6b391a381a3a14390436072439170914091a03194a0ba4043a997b8b9a8b0a8719491a39083a143904343914091803194a0ba4097b8b7a891a381a3b04343a1a781a031))).map Grid.toRows)
private def box28709_3_gram1_run0 : Option (Grid 12) := box28709_3_gram1_run0Rows.map Grid.ofRows
private theorem box28709_3_gram1_run0_eq : (box28709_3_gram0_left.bind (run row28709Orientation.signs 32 0x9640643043a96094906464b390436072706243917091409194a043a960a964977694719464b391a39083b653a1439043439140915341a031803194a0762043a960a9b398649754b391a381a39083a14390436072439170914091a031803194a0762043a960a9b9a87194a6b391a381a3a14390436072439170914091a03194a0ba4043a997b8b9a8b0a8719491a39083a143904343914091803194a0ba4097b8b7a891a381a3b04343a1a781a031)) = box28709_3_gram1_run0 := by decide +kernel

private def box28709_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_3_gram1_run0.bind (run row28709Orientation.signs 32 0x9640643043a96094906464b390436072706243917091409194a043a960a964977694719464b391a39083b653a1439043439140915341a031803194a0762043a960a9b398649754b391a381a39083a14390436072439170914091a031803194a0762043a960a9b9a87194a6b391a3))).map Grid.toRows)
private def box28709_3_gram1_run32 : Option (Grid 12) := box28709_3_gram1_run32Rows.map Grid.ofRows
private theorem box28709_3_gram1_run32_eq : (box28709_3_gram1_run0.bind (run row28709Orientation.signs 32 0x9640643043a96094906464b390436072706243917091409194a043a960a964977694719464b391a39083b653a1439043439140915341a031803194a0762043a960a9b398649754b391a381a39083a14390436072439170914091a031803194a0762043a960a9b9a87194a6b391a3)) = box28709_3_gram1_run32 := by decide +kernel

private def box28709_3_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_3_gram1_run32.bind (run row28709Orientation.signs 23 0x9640643043a96094906464b390436072706243917091409194a043a960a964977694719464b391a39083b653a143))).map Grid.toRows)
private def box28709_3_gram1_run64 : Option (Grid 12) := box28709_3_gram1_run64Rows.map Grid.ofRows
private theorem box28709_3_gram1_run64_eq : (box28709_3_gram1_run32.bind (run row28709Orientation.signs 23 0x9640643043a96094906464b390436072706243917091409194a043a960a964977694719464b391a39083b653a143)) = box28709_3_gram1_run64 := by decide +kernel

private theorem box28709_3_gram1_run : box28709_3_gram0_left.bind (run row28709Orientation.signs 87 0x9640643043a96094906464b390436072706243917091409194a043a960a964977694719464b391a39083b653a1439043439140915341a031803194a0762043a960a9b398649754b391a381a39083a14390436072439170914091a031803194a0762043a960a9b9a87194a6b391a381a3a14390436072439170914091a03194a0ba4043a997b8b9a8b0a8719491a39083a143904343914091803194a0ba4097b8b7a891a381a3b04343a1a781a031) = box28709_3_gram1_run64 :=
  run_from_eq row28709Orientation.signs 32 55 0x9640643043a96094906464b390436072706243917091409194a043a960a964977694719464b391a39083b653a1439043439140915341a031803194a0762043a960a9b398649754b391a381a39083a14390436072439170914091a031803194a0762043a960a9b9a87194a6b391a381a3a14390436072439170914091a03194a0ba4043a997b8b9a8b0a8719491a39083a143904343914091803194a0ba4097b8b7a891a381a3b04343a1a781a031 box28709_3_gram1_run0_eq (run_from_eq row28709Orientation.signs 32 23 0x9640643043a96094906464b390436072706243917091409194a043a960a964977694719464b391a39083b653a1439043439140915341a031803194a0762043a960a9b398649754b391a381a39083a14390436072439170914091a031803194a0762043a960a9b9a87194a6b391a3 box28709_3_gram1_run32_eq (box28709_3_gram1_run64_eq))

def box28709_3_gram1 : Tree 12 := .close 87 0x9640643043a96094906464b390436072706243917091409194a043a960a964977694719464b391a39083b653a1439043439140915341a031803194a0762043a960a9b398649754b391a381a39083a14390436072439170914091a031803194a0762043a960a9b9a87194a6b391a381a3a14390436072439170914091a03194a0ba4043a997b8b9a8b0a8719491a39083a143904343914091803194a0ba4097b8b7a891a381a3b04343a1a781a031
private theorem box28709_3_gram1_checked : box28709_3_gram1.checkToFrom row28709Orientation.signs (fun _ => false) box28709_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box28709_3_gram1_run (by decide +kernel)

private def box28709_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_3_gram0_right.bind (run row28709Orientation.signs 31 0xb398b198b04350434091b051543194a043a997b8b9a8b7a85043409194a0ba4054b3b04343a9b0a8908343914091a781803194a0b198719491a381a3a031))).map Grid.toRows)
private def box28709_3_gram2_run0 : Option (Grid 12) := box28709_3_gram2_run0Rows.map Grid.ofRows
private theorem box28709_3_gram2_run0_eq : (box28709_3_gram0_right.bind (run row28709Orientation.signs 31 0xb398b198b04350434091b051543194a043a997b8b9a8b7a85043409194a0ba4054b3b04343a9b0a8908343914091a781803194a0b198719491a381a3a031)) = box28709_3_gram2_run0 := by decide +kernel

private theorem box28709_3_gram2_run : box28709_3_gram0_right.bind (run row28709Orientation.signs 31 0xb398b198b04350434091b051543194a043a997b8b9a8b7a85043409194a0ba4054b3b04343a9b0a8908343914091a781803194a0b198719491a381a3a031) = box28709_3_gram2_run0 :=
  box28709_3_gram2_run0_eq

private def box28709_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_3_gram2_run0 0 0 1 10 (188581089283106) false).map Grid.toRows)
private def box28709_3_gram2_left : Option (Grid 12) := box28709_3_gram2_leftRows.map Grid.ofRows
private theorem box28709_3_gram2_left_eq : splitChild? row28709Orientation.signs box28709_3_gram2_run0 0 0 1 10 (188581089283106) false = box28709_3_gram2_left := by decide +kernel

private def box28709_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_3_gram2_run0 0 0 1 10 (188581089283106) true).map Grid.toRows)
private def box28709_3_gram2_right : Option (Grid 12) := box28709_3_gram2_rightRows.map Grid.ofRows
private theorem box28709_3_gram2_right_eq : splitChild? row28709Orientation.signs box28709_3_gram2_run0 0 0 1 10 (188581089283106) true = box28709_3_gram2_right := by decide +kernel

private def box28709_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_3_gram2_left.bind (run row28709Orientation.signs 32 0x946064204297927676946094906464b3b6536072706240919781534194a0762043a960a9b398a6976497a79476947194709464b354b3b6536072649170914091978194a0762043a960a9b9a8b39861b571947094a6b39083b653607243917091409197819031803194a0ba40b9a8b198719491a381a3b043b051a031ba40))).map Grid.toRows)
private def box28709_3_gram3_run0 : Option (Grid 12) := box28709_3_gram3_run0Rows.map Grid.ofRows
private theorem box28709_3_gram3_run0_eq : (box28709_3_gram2_left.bind (run row28709Orientation.signs 32 0x946064204297927676946094906464b3b6536072706240919781534194a0762043a960a9b398a6976497a79476947194709464b354b3b6536072649170914091978194a0762043a960a9b9a8b39861b571947094a6b39083b653607243917091409197819031803194a0ba40b9a8b198719491a381a3b043b051a031ba40)) = box28709_3_gram3_run0 := by decide +kernel

private def box28709_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_3_gram3_run0.bind (run row28709Orientation.signs 31 0x946064204297927676946094906464b3b6536072706240919781534194a0762043a960a9b398a6976497a79476947194709464b354b3b653607264917091))).map Grid.toRows)
private def box28709_3_gram3_run32 : Option (Grid 12) := box28709_3_gram3_run32Rows.map Grid.ofRows
private theorem box28709_3_gram3_run32_eq : (box28709_3_gram3_run0.bind (run row28709Orientation.signs 31 0x946064204297927676946094906464b3b6536072706240919781534194a0762043a960a9b398a6976497a79476947194709464b354b3b653607264917091)) = box28709_3_gram3_run32 := by decide +kernel

private theorem box28709_3_gram3_run : box28709_3_gram2_left.bind (run row28709Orientation.signs 63 0x946064204297927676946094906464b3b6536072706240919781534194a0762043a960a9b398a6976497a79476947194709464b354b3b6536072649170914091978194a0762043a960a9b9a8b39861b571947094a6b39083b653607243917091409197819031803194a0ba40b9a8b198719491a381a3b043b051a031ba40) = box28709_3_gram3_run32 :=
  run_from_eq row28709Orientation.signs 32 31 0x946064204297927676946094906464b3b6536072706240919781534194a0762043a960a9b398a6976497a79476947194709464b354b3b6536072649170914091978194a0762043a960a9b9a8b39861b571947094a6b39083b653607243917091409197819031803194a0ba40b9a8b198719491a381a3b043b051a031ba40 box28709_3_gram3_run0_eq (box28709_3_gram3_run32_eq)

def box28709_3_gram3 : Tree 12 := .close 63 0x946064204297927676946094906464b3b6536072706240919781534194a0762043a960a9b398a6976497a79476947194709464b354b3b6536072649170914091978194a0762043a960a9b9a8b39861b571947094a6b39083b653607243917091409197819031803194a0ba40b9a8b198719491a381a3b043b051a031ba40
private theorem box28709_3_gram3_checked : box28709_3_gram3.checkToFrom row28709Orientation.signs (fun _ => false) box28709_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box28709_3_gram3_run (by decide +kernel)

private def box28709_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_3_gram2_right.bind (run row28709Orientation.signs 16 0x706276947094609464b36491439140919781903194a091a381a390a3b653a031))).map Grid.toRows)
private def box28709_3_gram4_run0 : Option (Grid 12) := box28709_3_gram4_run0Rows.map Grid.ofRows
private theorem box28709_3_gram4_run0_eq : (box28709_3_gram2_right.bind (run row28709Orientation.signs 16 0x706276947094609464b36491439140919781903194a091a381a390a3b653a031)) = box28709_3_gram4_run0 := by decide +kernel

private theorem box28709_3_gram4_run : box28709_3_gram2_right.bind (run row28709Orientation.signs 16 0x706276947094609464b36491439140919781903194a091a381a390a3b653a031) = box28709_3_gram4_run0 :=
  box28709_3_gram4_run0_eq

def box28709_3_gram4 : Tree 12 := .close 16 0x706276947094609464b36491439140919781903194a091a381a390a3b653a031
private theorem box28709_3_gram4_checked : box28709_3_gram4.checkToFrom row28709Orientation.signs (fun _ => false) box28709_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box28709_3_gram4_run (by decide +kernel)

def box28709_3_gram2 : Tree 12 := .split 31 0xb398b198b04350434091b051543194a043a997b8b9a8b7a85043409194a0ba4054b3b04343a9b0a8908343914091a781803194a0b198719491a381a3a031 1 10 (188581089283106) box28709_3_gram3 box28709_3_gram4
private theorem box28709_3_gram2_checked : box28709_3_gram2.checkToFrom row28709Orientation.signs (fun _ => false) box28709_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box28709_3_gram2_run box28709_3_gram2_left_eq box28709_3_gram2_right_eq box28709_3_gram3_checked box28709_3_gram4_checked

def box28709_3_gram0 : Tree 12 := .split 22 0x719443a997b8b7848493409194a043a9409194a0b0a8b398b6538491b091409194a0b9a8b3a8b1986497b9a3 1 10 (168941064544506) box28709_3_gram1 box28709_3_gram2
private theorem box28709_3_gram0_checked : box28709_3_gram0.checkToFrom row28709Orientation.signs (fun _ => false) box28709_3_start = true :=
  Tree.checkToFrom_split_eq box28709_3_gram0_run box28709_3_gram0_left_eq box28709_3_gram0_right_eq box28709_3_gram1_checked box28709_3_gram2_checked

def box28709_3 : CoherenceTree 12 := .box box28709_3_gram0

theorem box28709_3_checked : box28709_3.withAngles row28709Pattern row28709Orientation.signs row28709Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28709Pattern) (s := row28709Orientation.signs) (cuts := row28709Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box28709_3_gram0)
    box28709_3_start_eq box28709_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
